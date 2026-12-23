/-
The map from boundary colours to symplectic Jacobi diagrams as a weighted gluing.
-/
import Canon.FiniteTypeFoundations.SymplecticJacobi.Phi
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueExpProduct
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingAssoc
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Associativity
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Grading

/-!
# `χ⁻¹ ∘ s ∘ φ` and the product as gluings of coloured diagrams

Diagrams without struts whose legs have colours in `C` go to symplectic Jacobi diagrams once every
colour has a vector.  Through this map both the transport `χ⁻¹ ∘ s ∘ φ` and the product are
weighted gluings in pairs of coloured diagrams, and gluings compose by adding the weights.

## Main definitions and results

* `DiagramSpace.signed`: the sign of the Euler characteristic on coloured diagrams.
* `DiagramSpace.signed_glueExp`: under it a gluing changes the sign of its weight.
* `SymplecticJacobi.Space.colourMap c`: coloured diagrams read with the vectors `c`.
* `SymplecticJacobi.Space.chiInverseSPhi_eq_colourMap`, `star_colourMap`: the two gluings.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts SymplecticJacobi

namespace DiagramSpace

variable {C D : Type}

variable (C) in
/-- The projection to the diagrams without struts. -/
abbrev keepY : DiagramSpace ℚ C →ₗ[ℚ] DiagramSpace ℚ C :=
  keep ℚ (isSubstantial_stable (Set.univ : Set C))

/-- No strut is the same as every leg at a trivalent vertex. -/
theorem isSubstantial_univ_iff {V L : Type} (G : Diagram V L) (col : L → C) :
    IsSubstantial (Set.univ : Set C) G col ↔ G.LegsOnVertices := by
  refine ⟨fun h l => ?_, fun h l l' e => ?_⟩
  · rcases hq : G.pair (Sum.inr l) with q | q
    · exact ⟨q, rfl⟩
    · exact absurd ⟨trivial, trivial⟩ (h l q hq)
  · obtain ⟨q, hq⟩ := h l
    exact absurd (hq.symm.trans e) Sum.inl_ne_inr

theorem keepY_keepY (x : DiagramSpace ℚ C) : keepY C (keepY C x) = keepY C x := by
  refine LinearMap.congr_fun (f := (keepY C).comp (keepY C)) (g := keepY C)
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, keep_of]
  split_ifs with h
  · rw [keep_of, if_pos h]
  · exact map_zero _

open Classical in
theorem keepY_ofSpace {L : Type} [Fintype L] [DecidableEq L] (col : L → C)
    (x : Jacobi.Space ℚ L) : keepY C (ofSpace ℚ col x) = ofSpace ℚ col (strutFree x) := by
  refine LinearMap.congr_fun (f := (keepY C).comp (ofSpace ℚ col))
    (g := (ofSpace ℚ col).comp strutFree) (Jacobi.Space.hom_ext fun n G => ?_) x
  simp only [LinearMap.comp_apply, ofSpace_of, keep_of, strutFree_of, isSubstantial_univ_iff]
  split_ifs <;> simp

theorem keepY_recolour (u : C → D) (x : DiagramSpace ℚ C) :
    keepY D (recolour ℚ u x) = recolour ℚ u (keepY C x) := by
  refine LinearMap.congr_fun (f := (keepY D).comp (recolour ℚ u).toLinearMap)
    (g := (recolour ℚ u).toLinearMap.comp (keepY C)) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolour_of]
  rw [← ofSpace_cls (u ∘ col) G, keepY_ofSpace, ← ofSpace_cls col G, keepY_ofSpace,
    recolour_ofSpace]

/-- A product of diagrams without struts has none. -/
theorem keepY_mul (x y : DiagramSpace ℚ C) :
    keepY C (keepY C x * keepY C y) = keepY C x * keepY C y := by
  refine LinearMap.congr_fun₂
    (f := ((mulHom ℚ C).compl₁₂ (keepY C) (keepY C)).compr₂ (keepY C))
    (g := (mulHom ℚ C).compl₁₂ (keepY C) (keepY C))
    (hom_ext fun n L _ _ G col => hom_ext fun m M _ _ H col' => ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, keep_of]
  split_ifs with h h'
  · rw [mulHom_of_of, keep_of, if_pos]
    rw [isSubstantial_univ_iff] at h h' ⊢
    exact h.sum h'
  all_goals simp

/-- Gluing a diagram without struts makes none. -/
theorem keepY_glueExp (w : Sym2 C → ℚ) (x : DiagramSpace ℚ C) :
    keepY C (glueExp 0 w (keepY C x)) = glueExp 0 w (keepY C x) := by
  refine LinearMap.congr_fun (f := (keepY C).comp ((glueExp 0 w).comp (keepY C)))
    (g := (glueExp 0 w).comp (keepY C)) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply]
  rw [← ofSpace_cls col G, keepY_ofSpace, glueExp_ofSpace, glueExpAt_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, keepY_ofSpace, Space.strutFree_contract]

/-- The sign `(-1) ^ χ` of the Euler characteristic on coloured diagrams. -/
def signed : DiagramSpace ℚ C →ₗ[ℚ] DiagramSpace ℚ C :=
  lift (fun _ _ _ col => (ofSpace ℚ col).comp Space.eulerSign)
    fun _ _ _ _ _ _ e col x => by
      simp only [LinearMap.comp_apply, Space.eulerSign_relabelLegs, ofSpace_relabelLegs]

theorem signed_ofSpace {L : Type} [Fintype L] [DecidableEq L] (col : L → C)
    (x : Jacobi.Space ℚ L) : signed (ofSpace ℚ col x) = ofSpace ℚ col (Space.eulerSign x) := by
  refine LinearMap.congr_fun (f := signed.comp (ofSpace ℚ col))
    (g := (ofSpace ℚ col).comp Space.eulerSign) (Jacobi.Space.hom_ext fun n G => ?_) x
  simp only [LinearMap.comp_apply, ofSpace_of]
  rw [signed, lift_of, Diagram.cls_fin]
  rfl

theorem signed_of {V L : Type} [Fintype V] [Fintype L] (G : Diagram V L) (col : L → C) :
    signed (of ℚ G col) = (-1 : ℚ) ^ (Fintype.card V + Fintype.card L +
      (3 * Fintype.card V + Fintype.card L) / 2) • of ℚ G col := by
  classical
  rw [← ofSpace_cls col G, signed_ofSpace, Diagram.cls, Space.eulerSign_of, map_smul]

theorem signed_recolour (u : C → D) (x : DiagramSpace ℚ C) :
    signed (recolour ℚ u x) = recolour ℚ u (signed x) := by
  refine LinearMap.congr_fun (f := signed.comp (recolour ℚ u).toLinearMap)
    (g := (recolour ℚ u).toLinearMap.comp signed) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolour_of, signed_of, map_smul]

/-- The sign is multiplicative. -/
theorem signed_mul (x y : DiagramSpace ℚ C) : signed (x * y) = signed x * signed y := by
  refine LinearMap.congr_fun₂ (f := (mulHom ℚ C).compr₂ signed)
    (g := (mulHom ℚ C).compl₁₂ signed signed)
    (hom_ext fun n L _ _ G col => hom_ext fun m M _ _ H col' => ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mulHom_of_of, signed_of, map_smul,
    LinearMap.smul_apply, smul_smul, Fintype.card_sum]
  obtain ⟨r, hr⟩ := even_card_vertices G
  obtain ⟨s, hs⟩ := even_card_vertices H
  rw [Fintype.card_fin] at hr hs ⊢
  rw [Fintype.card_fin, ← pow_add]
  congr 2
  omega

theorem signed_keepY (x : DiagramSpace ℚ C) : signed (keepY C x) = keepY C (signed x) := by
  refine LinearMap.congr_fun (f := signed.comp (keepY C)) (g := (keepY C).comp signed)
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, keep_of, signed_of, map_smul]
  split_ifs <;> simp [signed_of]

/-- **A glued pair changes the Euler characteristic by one.** -/
theorem signed_glueExp (w : Sym2 C → ℚ) (x : DiagramSpace ℚ C) :
    signed (glueExp 0 w (keepY C x)) = glueExp 0 (-w) (signed (keepY C x)) := by
  refine LinearMap.congr_fun (f := signed.comp ((glueExp 0 w).comp (keepY C)))
    (g := (glueExp 0 (-w)).comp (signed.comp (keepY C))) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, keep_of]
  split_ifs with h
  swap
  · simp
  rw [isSubstantial_univ_iff] at h
  rw [signed_of, map_smul, glueExp_of, glueExp_of, glueExpAt_apply, glueExpAt_apply, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Jacobi.Space.contract_cls_of_legsOnVertices h m.2, map_smul, ofSpace_cls, signed_of,
    smul_smul, smul_smul]
  refine congrArg (· • _) ?_
  have hcard : Fintype.card L =
      Fintype.card {l : L // m.1 l = l} + 2 * (movedPairs m.1).card := by
    rw [← Fintype.card_congr (Equiv.sumCompl fun l : L => m.1 l = l), Fintype.card_sum,
      ← Fintype.card_congr (pairEnds m), Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
      mul_comm]
  have hw : pairWeight (fun z => (-w) (z.map col)) m.1 =
      (-1) ^ (movedPairs m.1).card * pairWeight (fun z => w (z.map col)) m.1 := by
    rw [pairWeight, pairWeight, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => (neg_one_mul _).symm
  rw [hw, ← mul_assoc, ← pow_add, mul_comm]
  refine congrArg (· * _) (neg_one_pow_congr ?_)
  rw [Fintype.card_fin]
  simp only [← Nat.card_eq_fintype_card] at hcard ⊢
  have hdiv : (3 * n + Nat.card L) / 2 =
      (3 * n + Nat.card {l : L // m.1 l = l}) / 2 + (movedPairs m.1).card := by omega
  rw [hdiv, hcard, Nat.even_iff, Nat.even_iff]
  omega

end DiagramSpace

namespace SymplecticJacobi.Space

open DiagramSpace (keepY signed)

variable {H : Type} [AddCommGroup H] [Module ℚ H] {C D : Type}

/-- Coloured diagrams without struts read with a vector for each colour. -/
def colourMap (c : C → H) : DiagramSpace ℚ C →ₗ[ℚ] SymplecticJacobi.Space H :=
  DiagramSpace.lift (fun _ _ _ col => (ofSpace (c ∘ col)).comp strutFree)
    fun _ _ _ _ _ _ e col x => by
      simp only [LinearMap.comp_apply, strutFree_relabelLegs, ofSpace_relabelLegs,
        Function.comp_assoc]

theorem colourMap_ofSpace (c : C → H) {L : Type} [Fintype L] [DecidableEq L] (col : L → C)
    (x : Jacobi.Space ℚ L) :
    colourMap c (DiagramSpace.ofSpace ℚ col x) = ofSpace (c ∘ col) (strutFree x) := by
  refine LinearMap.congr_fun (f := (colourMap c).comp (DiagramSpace.ofSpace ℚ col))
    (g := (ofSpace (c ∘ col)).comp strutFree) (Jacobi.Space.hom_ext fun n G => ?_) x
  simp only [LinearMap.comp_apply, DiagramSpace.ofSpace_of]
  rw [colourMap, DiagramSpace.lift_of, Diagram.cls_fin]
  rfl

theorem colourMap_recolour (c : D → H) (u : C → D) (x : DiagramSpace ℚ C) :
    colourMap c (DiagramSpace.recolour ℚ u x) = colourMap (c ∘ u) x := by
  refine LinearMap.congr_fun (f := (colourMap c).comp (DiagramSpace.recolour ℚ u).toLinearMap)
    (g := colourMap (c ∘ u)) (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← DiagramSpace.ofSpace_cls col G,
    DiagramSpace.recolour_ofSpace, colourMap_ofSpace, colourMap_ofSpace, Function.comp_assoc]

variable (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ)

/-- The weighted sum over gluings as a gluing of coloured diagrams. -/
theorem glueWeighted_eq_colourMap (k : C → C → ℚ) (c : C → H) {L : Type} [Fintype L]
    [DecidableEq L] (col : L → C) (y : Jacobi.Space ℚ L) :
    glueWeighted ω (fun a b => k (col a) (col b)) (c ∘ col) (strutFree y) =
      colourMap c (DiagramSpace.glueExp 0 (pairFormWeight ω k c)
        (DiagramSpace.ofSpace ℚ col (strutFree y))) := by
  rw [glueWeighted_apply, DiagramSpace.glueExp_ofSpace, DiagramSpace.glueExpAt_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, colourMap_ofSpace, strutFree_contract, pairFormWeight_map]
  rfl

/-- The weight of the transport: one half of the form from a colour `i⁻` to a colour `j⁺`. -/
def transportWeight {g : ℕ} (α β : Fin g → H) : Sym2 (Fin g ⊕ Fin g) → ℚ :=
  pairFormWeight ω (precedingHalf (minusBeforePlus id)) (Sum.elim β α)

/-- **The transport is a gluing.** -/
theorem chiInverseSPhi_eq_colourMap {g : ℕ} (α β : Fin g → H)
    (x : DiagramSpace ℚ (Fin g ⊕ Fin g)) :
    chiInverseSPhi ω α β x = colourMap (Sum.elim β α)
      (DiagramSpace.glueExp 0 (transportWeight ω α β) (signed (keepY (Fin g ⊕ Fin g) x))) := by
  refine LinearMap.congr_fun (f := chiInverseSPhi ω α β)
    (g := (colourMap (Sum.elim β α)).comp ((DiagramSpace.glueExp 0 (transportWeight ω α β)).comp
      (signed.comp (keepY (Fin g ⊕ Fin g))))) (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply]
  rw [phi_of, Diagram.cls_fin, ← DiagramSpace.ofSpace_of col, DiagramSpace.signed_keepY,
    DiagramSpace.signed_ofSpace, DiagramSpace.keepY_ofSpace, transportWeight,
    ← glueWeighted_eq_colourMap, phiPoints, LinearMap.comp_apply, chiInverse, LinearMap.comp_apply,
    contraction_eq_glueWeighted]
  · rfl
  intro a b h
  have hab : minusBeforePlus col a b := by_contra fun hn => h (precedingHalf_of_not hn)
  exact precedingHalf_of_not fun hba => Sum.not_isLeft.2 hab.1 hba.2

/-- The weight of the product: one half of the form from the first factor to the second. -/
def starWeight (c : C → H) (d : D → H) : Sym2 (C ⊕ D) → ℚ :=
  pairFormWeight ω crossHalf (Sum.elim c d)

/-- **The product is a gluing.** -/
theorem star_colourMap (c : C → H) (d : D → H) (x : DiagramSpace ℚ C) (y : DiagramSpace ℚ D) :
    star ω (colourMap c x) (colourMap d y) = colourMap (Sum.elim c d)
      (DiagramSpace.glueExp 0 (starWeight ω c d)
        (DiagramSpace.recolour ℚ Sum.inl (keepY C x) *
          DiagramSpace.recolour ℚ Sum.inr (keepY D y))) := by
  refine LinearMap.congr_fun₂ (f := (star ω).compl₁₂ (colourMap c) (colourMap d))
    (g := (((DiagramSpace.mulHom ℚ (C ⊕ D)).compl₁₂
        ((DiagramSpace.recolour ℚ Sum.inl).toLinearMap.comp (keepY C))
        ((DiagramSpace.recolour ℚ Sum.inr).toLinearMap.comp (keepY D))).compr₂
      (DiagramSpace.glueExp 0 (starWeight ω c d))).compr₂ (colourMap (Sum.elim c d)))
    (DiagramSpace.hom_ext fun n L _ _ G col => DiagramSpace.hom_ext fun m M _ _ H' col' => ?_) x y
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]
  rw [← DiagramSpace.ofSpace_cls col G, ← DiagramSpace.ofSpace_cls col' H', colourMap_ofSpace,
    colourMap_ofSpace, star_ofSpace, DiagramSpace.keepY_ofSpace, DiagramSpace.keepY_ofSpace,
    DiagramSpace.recolour_ofSpace, DiagramSpace.recolour_ofSpace]
  change _ = colourMap _ (DiagramSpace.glueExp 0 _
    (DiagramSpace.ofSpace ℚ (Sum.inl ∘ col) _ * DiagramSpace.ofSpace ℚ (Sum.inr ∘ col') _))
  rw [← DiagramSpace.ofSpace_union]
  rw [
    ← strutFree_union (G.cls ℚ), starWeight]
  rw [show Sum.elim (Sum.inl ∘ col) (Sum.inr ∘ col') = Sum.map col col' from rfl,
    ← glueWeighted_eq_colourMap, strutFree_union]
  congr 2
  · funext a b
    rcases a with a | a <;> rcases b with b | b <;> simp [crossHalf, precedingHalf, leftBeforeRight]
  · funext a
    rcases a with a | a <;> rfl

end SymplecticJacobi.Space

end FiniteTypeFoundations

end
