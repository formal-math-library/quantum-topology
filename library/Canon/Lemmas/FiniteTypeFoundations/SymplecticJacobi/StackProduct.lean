/-
Stacking of diagrams in boundary colours and the product of symplectic Jacobi diagrams.
-/
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.ColourMap

/-!
# Stacking is the product

Of two diagrams in the colours `i⁺`, `i⁻` the stack is the sum over the ways of gluing some legs
`i⁺` of the first to as many legs `i⁻` of the second.  The transport carries it to the product:
in coloured diagrams the weights of the gluings on the two sides agree.

## Main results

* `SymplecticJacobi.Space.chiInverseSPhi_stackGlue`: the transport of a stack is the product.
* `SymplecticJacobi.Space.degreeProj_chiInverseSPhi`: it respects the internal degree.
* `SymplecticJacobi.Space.degreeProj_star`: the product respects the internal degree.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts SymplecticJacobi

namespace DiagramSpace

variable {g : ℕ}

/-- The weight of stacking: a leg `i⁺` of the first factor to a leg `i⁻` of the second. -/
def stackWeight (g : ℕ) : Sym2 ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) → ℚ :=
  Sym2.lift ⟨fun a b => pair a b + pair b a, fun _ _ => add_comm _ _⟩
where
  /-- The coefficient of an ordered pair. -/
  pair : (Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g) → ℚ
    | Sum.inl (Sum.inl i), Sum.inr (Sum.inr j) => if i = j then 1 else 0
    | _, _ => 0

/-- The **stack** of two diagrams without struts in the colours `i⁺`, `i⁻`. -/
def stackGlue : DiagramSpace ℚ (Fin g ⊕ Fin g) →ₗ[ℚ] DiagramSpace ℚ (Fin g ⊕ Fin g) →ₗ[ℚ]
    DiagramSpace ℚ (Fin g ⊕ Fin g) :=
  ((mulHom ℚ _).compl₁₂ ((recolour ℚ Sum.inl).toLinearMap.comp (keepY _))
    ((recolour ℚ Sum.inr).toLinearMap.comp (keepY _))).compr₂
      ((recolour ℚ (Sum.elim id id)).toLinearMap.comp (glueExp 0 (stackWeight g)))

theorem stackGlue_apply (x y : DiagramSpace ℚ (Fin g ⊕ Fin g)) :
    stackGlue x y = recolour ℚ (Sum.elim id id) (glueExp 0 (stackWeight g)
      (recolour ℚ Sum.inl (keepY _ x) * recolour ℚ Sum.inr (keepY _ y))) := rfl

end DiagramSpace

namespace SymplecticJacobi.Space

open DiagramSpace (keepY signed stackGlue stackWeight)

/-- A block weight glues each factor by itself. -/
theorem glueExp_blockWeight_mul {C : Type} (w : Sym2 C → ℚ) (z z' : DiagramSpace ℚ C) :
    DiagramSpace.glueExp 0 (DiagramSpace.blockWeight w w)
        (DiagramSpace.recolour ℚ Sum.inl z * DiagramSpace.recolour ℚ Sum.inr z') =
      DiagramSpace.recolour ℚ Sum.inl (DiagramSpace.glueExp 0 w z) *
        DiagramSpace.recolour ℚ Sum.inr (DiagramSpace.glueExp 0 w z') := by
  have hl : (fun q : Sym2 C => DiagramSpace.blockWeight w w (q.map Sum.inl)) = w := by
    funext q
    induction q using Sym2.ind with
    | _ a b => simp [DiagramSpace.blockWeight]
  have hr : (fun q : Sym2 C => DiagramSpace.blockWeight w w (q.map Sum.inr)) = w := by
    funext q
    induction q using Sym2.ind with
    | _ a b => simp [DiagramSpace.blockWeight]
  rw [DiagramSpace.glueExp_mul 0 (DiagramSpace.blockWeight w w) Sum.inl Sum.inr
    (fun a b => by simp [DiagramSpace.blockWeight]) z z', hl, hr]

variable {H : Type} [AddCommGroup H] [Module ℚ H] (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) {g : ℕ}
  (α β : Fin g → H)

/-- The weights of the two sides agree. -/
theorem weight_stack (hω : ∀ x, ω x x = 0) (hαα : ∀ i j, ω (α i) (α j) = 0)
    (hββ : ∀ i j, ω (β i) (β j) = 0) (hαβ : ∀ i j, ω (α i) (β j) = if i = j then 1 else 0) :
    -stackWeight g + (fun z => transportWeight ω α β (z.map (Sum.elim id id))) =
      DiagramSpace.blockWeight (transportWeight ω α β) (transportWeight ω α β) +
        starWeight ω (Sum.elim β α) (Sum.elim β α) := by
  have hω' : ∀ x y, ω y x = -ω x y := fun x y => by
    have h := hω (x + y)
    simp only [map_add, LinearMap.add_apply, hω, zero_add, add_zero] at h
    linarith
  have hβα : ∀ i j, ω (β i) (α j) = -(if i = j then 1 else 0) := fun i j => by
    rw [hω' (α j) (β i), hαβ]
    simp only [eq_comm]
  funext z
  induction z using Sym2.ind with
  | _ a b =>
    rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j) <;>
      simp [DiagramSpace.stackWeight, DiagramSpace.stackWeight.pair, DiagramSpace.blockWeight,
        transportWeight, starWeight, pairFormWeight, crossHalf, precedingHalf, leftBeforeRight,
        minusBeforePlus, hαα, hββ, hαβ, hβα] <;>
      split_ifs <;> first | (norm_num; done) | (subst_vars; contradiction)

/-- **The transport of a stack is the product of the transports.** -/
theorem chiInverseSPhi_stackGlue (hω : ∀ x, ω x x = 0) (hαα : ∀ i j, ω (α i) (α j) = 0)
    (hββ : ∀ i j, ω (β i) (β j) = 0) (hαβ : ∀ i j, ω (α i) (β j) = if i = j then 1 else 0)
    (x y : DiagramSpace ℚ (Fin g ⊕ Fin g)) :
    chiInverseSPhi ω α β (stackGlue x y) =
      star ω (chiInverseSPhi ω α β x) (chiInverseSPhi ω α β y) := by
  set w := transportWeight ω α β with hw
  set p := DiagramSpace.recolour ℚ (Sum.inl : Fin g ⊕ Fin g → _ ⊕ (Fin g ⊕ Fin g))
    (keepY _ x) * DiagramSpace.recolour ℚ Sum.inr (keepY _ y) with hp
  have hkp : keepY _ p = p := by
    rw [hp, ← DiagramSpace.keepY_recolour, ← DiagramSpace.keepY_recolour, DiagramSpace.keepY_mul]
  have hs : ∀ z, keepY _ (DiagramSpace.glueExp 0 w (signed (keepY _ z))) =
      DiagramSpace.glueExp 0 w (signed (keepY (Fin g ⊕ Fin g) z)) := fun z => by
    rw [DiagramSpace.signed_keepY, DiagramSpace.keepY_glueExp]
  have hl : signed (keepY _ (stackGlue x y)) = DiagramSpace.recolour ℚ (Sum.elim id id)
      (DiagramSpace.glueExp 0 (-stackWeight g) (signed p)) := by
    rw [DiagramSpace.stackGlue_apply, ← hp, DiagramSpace.keepY_recolour, ← hkp,
      DiagramSpace.keepY_glueExp, DiagramSpace.signed_recolour, DiagramSpace.signed_glueExp, hkp]
  have hr : signed p = DiagramSpace.recolour ℚ Sum.inl (signed (keepY _ x)) *
      DiagramSpace.recolour ℚ Sum.inr (signed (keepY (Fin g ⊕ Fin g) y)) := by
    rw [hp, DiagramSpace.signed_mul, DiagramSpace.signed_recolour, DiagramSpace.signed_recolour]
  rw [chiInverseSPhi_eq_colourMap, chiInverseSPhi_eq_colourMap, chiInverseSPhi_eq_colourMap,
    star_colourMap, ← hw, hs, hs, hl, DiagramSpace.glueExp_recolour, colourMap_recolour,
    DiagramSpace.glueExp_glueExp, ← glueExp_blockWeight_mul, ← hr, DiagramSpace.glueExp_glueExp,
    ← weight_stack ω α β hω hαα hββ hαβ]
  refine congrArg (fun c => colourMap c _) (funext fun u => ?_)
  rcases u with u | u <;> rfl

/-- The transport respects the internal degree. -/
theorem degreeProj_chiInverseSPhi (k : ℕ) (x : DiagramSpace ℚ (Fin g ⊕ Fin g)) :
    degreeProj k (chiInverseSPhi ω α β x) =
      chiInverseSPhi ω α β (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k) x) := by
  refine LinearMap.congr_fun (f := (degreeProj k).comp (chiInverseSPhi ω α β))
    (g := (chiInverseSPhi ω α β).comp (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)))
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, DiagramSpace.keep_of, Nat.card_fin]
  rw [phi_of, Diagram.cls_fin, degreeProj_of_mem k (phiPoints_mem_degreePart ω α β col n G)]
  split_ifs
  · rw [phi_of, Diagram.cls_fin]
  · rw [map_zero]

/-- The product respects the internal degree. -/
theorem degreeProj_star (n : ℕ) (x y : SymplecticJacobi.Space H) :
    degreeProj n (star ω x y) = ∑ i ∈ Finset.range (n + 1),
      star ω (degreeProj i x) (degreeProj (n - i) y) := by
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb, Finset.sum_add_distrib]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha, Finset.smul_sum]
  | hof p l D c =>
    induction y using induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb, Finset.sum_add_distrib]
    | hsmul r a ha => simp only [map_smul, ha, Finset.smul_sum]
    | hof q l' D' c' =>
      have hD : ofFin D c ∈ degreePart H p := Submodule.subset_span ⟨l, D, c, rfl⟩
      have hD' : ofFin D' c' ∈ degreePart H q := Submodule.subset_span ⟨l', D', c', rfl⟩
      rw [degreeProj_of_mem n (star_mem_degreePart ω hD hD'),
        Finset.sum_congr rfl fun i _ => by rw [degreeProj_ofFin, degreeProj_ofFin]]
      by_cases h : p + q = n
      · rw [if_pos h, Finset.sum_eq_single p]
        · rw [if_pos rfl, if_pos (by omega)]
        · intro i _ hi
          rw [if_neg (Ne.symm hi), map_zero, LinearMap.zero_apply]
        · exact fun hn => absurd (Finset.mem_range.2 (by omega)) hn
      · rw [if_neg h]
        refine (Finset.sum_eq_zero fun i hi => ?_).symm
        have := Finset.mem_range.1 hi
        split_ifs <;> first | (exfalso; omega) | simp

end SymplecticJacobi.Space

end FiniteTypeFoundations

end
