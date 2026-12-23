/-
The lowest term of the LMO invariant at the bracket of a realisation.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.Entries
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Universality
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LeafSigns

/-!
# The value of the bracket of a realisation

A bracket of a realisation factors through the standard pairs by a cobordism whose linking matrix
is that of the wiring of the diagram, each leaf reversed by the signs of the conventions, so the
bracket starts with the diagram times the product of these signs.

## Main results

* `FiniteTypeFoundations.prod_edgeSigns`: the product of the signs of the leaves of a diagram.
* `FiniteTypeFoundations.iDegreePart_yPart_pairBracket`: the value when the linking is a signed
  wiring.
-/

open Set Clasper Jacobi StrandChord
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f n m : ℕ}

open Classical in
/-- **The product of the signs of the half-edges at vertices**: a sign for each slot and one for
each inner edge. -/
theorem prod_edgeSigns {D : Diagram (Fin n) (Fin m)} (hD : D.LegsOnVertices) (lam : Fin 3 → ℤˣ)
    (τ : ℤˣ) :
    (∏ s : Fin n × Fin 3, lam s.2 *
        if ∃ s', D.pair (Sum.inl s) = Sum.inl s' ∧ toLex s < toLex s' then τ else 1) =
      (∏ i, lam i) ^ n * τ ^ ((3 * n - m) / 2) := by
  classical
  let F := Finset.univ.filter fun s : Fin n × Fin 3 =>
    ∃ s', D.pair (Sum.inl s) = Sum.inl s' ∧ toLex s < toLex s'
  let S := Finset.univ.filter fun s : Fin n × Fin 3 =>
    ∃ s', D.pair (Sum.inl s) = Sum.inl s' ∧ toLex s' < toLex s
  let Z := Finset.univ.filter fun s : Fin n × Fin 3 => ∃ l, D.pair (Sum.inl s) = Sum.inr l
  have hFS : F.card = S.card := by
    refine Finset.card_bij' (fun s _ => (D.pair (Sum.inl s)).elim id fun _ => s)
      (fun s _ => (D.pair (Sum.inl s)).elim id fun _ => s) ?_ ?_ ?_ ?_ <;>
    · intro s hs
      simp only [F, S, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      obtain ⟨s', hs', hlt⟩ := hs
      have hb : D.pair (Sum.inl s') = Sum.inl s := by rw [← hs', D.pair_pair]
      simp [hs', hb, hlt]
  have hZ : Z.card = m := by
    have h := fun l => hD l
    choose t ht using h
    rw [← Fintype.card_fin m, ← Finset.card_univ]
    refine (Finset.card_bij (fun l _ => t l) (fun l _ => ?_) (fun a _ b _ e => ?_)
      fun s hs => ?_).symm
    · simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨l, by rw [← ht l, D.pair_pair]⟩
    · exact Sum.inr_injective (D.pair_injective ((ht a).trans ((congrArg Sum.inl e).trans (ht b).symm)))
    · simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨l, hl⟩ := hs
      exact ⟨l, Finset.mem_univ _, Sum.inl_injective ((ht l).symm.trans (by rw [← hl, D.pair_pair]))⟩
  have htot : F.card + S.card + Z.card = n * 3 := by
    have hd1 : Disjoint F S := Finset.disjoint_filter.2 fun s _ ⟨a, ha, h⟩ ⟨b, hb, h'⟩ => by
      obtain rfl : a = b := Sum.inl_injective (ha.symm.trans hb)
      exact lt_asymm h h'
    have hd2 : Disjoint (F ∪ S) Z := Finset.disjoint_union_left.2
      ⟨Finset.disjoint_filter.2 fun s _ ⟨a, ha, _⟩ ⟨l, hl⟩ => by simp [ha] at hl,
        Finset.disjoint_filter.2 fun s _ ⟨a, ha, _⟩ ⟨l, hl⟩ => by simp [ha] at hl⟩
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
      show (F ∪ S) ∪ Z = Finset.univ from Finset.eq_univ_of_forall fun s => by
        rcases h : D.pair (Sum.inl s) with s' | l
        · have hne : toLex s ≠ toLex s' := fun e => by
            cases toLex.injective e
            exact D.pair_ne _ h
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · simp only [Finset.mem_union, F, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl (Or.inl ⟨s', h, hlt⟩)
          · simp only [Finset.mem_union, S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl (Or.inr ⟨s', h, hlt⟩)
        · simp [Z, h]]
    simp
  rw [Finset.prod_mul_distrib, Fintype.prod_prod_type]
  simp only
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  refine congrArg₂ (· * ·) rfl (congrArg (τ ^ ·) (show F.card = (3 * n - m) / 2 by omega))

/-- **The value of a signed wiring with the leaves turned by one place.** -/
theorem leafValue_signedWiring {E B : LagrangianClass 3 0} (hP : LeafCalculus E B)
    {D : Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f}
    {D' : Matrix (LeafIndex g f n) (LeafIndex g f n) ℤ} (hD' : IsLeafData D')
    {A₀ : Matrix (Fin g) (Fin f) ℤ} {B₀ : Matrix (Fin f) (Fin f) ℤ} (hB₀ : B₀.IsSymm)
    (hsub : D'.submatrix Sum.inl Sum.inl = Matrix.fromBlocks 0 A₀ A₀.transpose B₀)
    (η : Fin n × Fin 3 → ℤˣ)
    (harc : ∀ a s, D' (Sum.inl a) (Sum.inr (s.1, s.2 + 1)) =
      if wiringPartner D col s = Sum.inl a then (η s : ℤ) else 0)
    (hleaf : ∀ t s : Fin n × Fin 3, t ≠ s →
      D' (Sum.inr (t.1, t.2 + 1)) (Sum.inr (s.1, s.2 + 1)) =
        if wiringPartner D col s = Sum.inr t then (η t : ℤ) * η s else 0) :
    leafValue E B D' = ((∏ s, η s : ℤˣ) : ℤ) •
      leafValue E B (wiringData (Matrix.fromBlocks 0 A₀ A₀.transpose B₀) D col) := by
  classical
  set L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ := Matrix.fromBlocks 0 A₀ A₀.transpose B₀
  have hW : IsLeafData (wiringData L₀ D col) := isLeafData_wiringData hB₀ D col
  let ρ' : LeafIndex g f n → LeafIndex g f n := Sum.map id fun s => (s.1, s.2 + 2)
  have hρ : ρ' ∘ Sum.map id (fun s => (s.1, s.2 + 1)) = id := funext fun x => by
    rcases x with x | ⟨u, i⟩
    · rfl
    · simp [ρ', add_assoc, show (1 : Fin 3) + 2 = 0 by decide]
  have hW' : IsLeafData ((wiringData L₀ D col).submatrix ρ' ρ') := hW.submatrix fun _ => rfl
  have hrot := hP.leafValue_rotate hW'
  rw [Matrix.submatrix_submatrix, hρ, Matrix.submatrix_id_id] at hrot
  rw [hrot, ← Equiv.prod_comp (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.addRight (2 : Fin 3))) η]
  refine hP.leafValue_scale _ hW' hD' fun c d hcd => ?_
  have hrole : ∀ s : Fin n × Fin 3, ∃ s₁ : Fin n × Fin 3,
      s = (s₁.1, s₁.2 + 1) ∧ (s.1, s.2 + 2) = s₁ := fun s =>
    ⟨(s.1, s.2 + 2), by simp [add_assoc, show (2 : Fin 3) + 1 = 0 by decide], rfl⟩
  have hw : ∀ t s : Fin n × Fin 3, wiringData L₀ D col (Sum.inr t) (Sum.inr s) =
      if wiringPartner D col t = Sum.inr s then 1 else 0 := fun t s => rfl
  have hw' : ∀ a s, wiringData L₀ D col (Sum.inl a) (Sum.inr s) =
      if wiringPartner D col s = Sum.inl a then 1 else 0 := fun a s => rfl
  rcases c with a | t <;> rcases d with b | s
  · simp only [Sum.elim_inl, one_mul]
    exact congrFun (congrFun hsub a) b
  · obtain ⟨s₁, rfl, hs₁⟩ := hrole s
    rw [harc, Sum.elim_inl, Sum.elim_inr, one_mul]
    show _ = _ * wiringData L₀ D col (Sum.inl a) (Sum.inr ((s₁.1, s₁.2 + 1).1, (s₁.1, s₁.2 + 1).2 + 2))
    rw [hs₁, hw', mul_ite, mul_one, mul_zero]
    rw [show Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.addRight (2 : Fin 3))
      (s₁.1, s₁.2 + 1) = s₁ from hs₁]
  · obtain ⟨t₁, rfl, ht₁⟩ := hrole t
    rw [← hD'.symm.apply, harc, Sum.elim_inr, Sum.elim_inl, mul_one]
    show _ = _ * wiringData L₀ D col (Sum.inr ((t₁.1, t₁.2 + 1).1, (t₁.1, t₁.2 + 1).2 + 2)) (Sum.inl b)
    rw [ht₁, ← hW.symm.apply, hw', mul_ite, mul_one, mul_zero]
    rw [show Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.addRight (2 : Fin 3))
      (t₁.1, t₁.2 + 1) = t₁ from ht₁]
  · obtain ⟨s₁, rfl, hs₁⟩ := hrole s
    obtain ⟨t₁, rfl, ht₁⟩ := hrole t
    have hne : t₁ ≠ s₁ := fun e => by
      obtain ⟨x, hx⟩ := hcd (by rw [e])
      exact Sum.inr_ne_inl hx
    rw [hleaf t₁ s₁ hne, Sum.elim_inr, Sum.elim_inr]
    show _ = _ * wiringData L₀ D col (Sum.inr ((t₁.1, t₁.2 + 1).1, (t₁.1, t₁.2 + 1).2 + 2))
      (Sum.inr ((s₁.1, s₁.2 + 1).1, (s₁.1, s₁.2 + 1).2 + 2))
    rw [ht₁, hs₁, hw, mul_ite, mul_one, mul_zero]
    refine (if_congr ⟨wiringPartner_mutual D col s₁ t₁, wiringPartner_mutual D col t₁ s₁⟩ rfl
      rfl).trans ?_
    rw [show Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.addRight (2 : Fin 3))
      (t₁.1, t₁.2 + 1) = t₁ from ht₁, show Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.addRight (2 : Fin 3))
      (s₁.1, s₁.2 + 1) = s₁ from hs₁]

/-- **The lowest term when the linking is a signed wiring.**  If composites of `R` with the pairs
stay in the class and the linking of `R` is the wiring of `D`, the leaves turned by one place and
reversed by the signs `η`, then the bracket starts with the product of the signs times the
power of the multiple of the tripod times `D`. -/
theorem iDegreePart_yPart_pairBracket {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hΦ : IsAssociator ℚ Φ) (hΦ' : IsGroupLike Φ) {w v : NonAssocWord Unit}
    (hw : w.length = g) (hv : v.length = f) {M₀ : LagrangianClass g f}
    {z : yGraphClass M₀ → topSubstantial ℚ g f} (hz : ∀ c, IsLMOValue Φ w v c.1.1 (z c))
    {E₀ Y₀ : LagrangianClass 3 0} {zE zY : TsA ℚ 3 0}
    (hE : IsLMOValue Φ tripleWord 1 E₀.1 zE) (hY : IsLMOValue Φ tripleWord 1 Y₀.1 zY) {c : ℚ}
    (h1 : JacobiSeries.iDegreePart ℚ _ 1 (zE.1 - zY.1) = c • tripodTsA.1)
    {D : Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f}
    (hD : DiagramSpace.IsSubstantial Set.univ D col) {R : LagrangianClass g (f + 3 * n)}
    (hR : ∀ p, LagrangianClass.comp R (idTensorPair E₀ Y₀ f n p) ∈ yGraphClass M₀)
    {L : Matrix (ArcIndex g (f + 3 * n)) (ArcIndex g (f + 3 * n)) ℤ} (hL : R.HasLinking L)
    (η : Fin n × Fin 3 → ℤˣ)
    (harc : ∀ a s, L (leafArc (Sum.inl a)) (leafArc (Sum.inr (s.1, s.2 + 1))) =
      if wiringPartner D col s = Sum.inl a then (η s : ℤ) else 0)
    (hleaf : ∀ t s : Fin n × Fin 3, t ≠ s →
      L (leafArc (Sum.inr (t.1, t.2 + 1))) (leafArc (Sum.inr (s.1, s.2 + 1))) =
        if wiringPartner D col s = Sum.inr t then (η t : ℤ) * η s else 0) :
    JacobiSeries.iDegreePart ℚ _ n (JacobiSeries.yPart ℚ _
        (zMap z (pairBracket E₀ Y₀ M₀ R))) =
      (c ^ n * ((∏ s, η s : ℤˣ) : ℤ)) • JacobiSeries.ofDiagram ℚ D col := by
  classical
  obtain ⟨hex, huniq, hcomp, hid⟩ := lmoValueLaws hΦ hΦ'
  have hlink : ReadsLinking Φ := readsLinking hΦ hΦ'
  have hlin : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) L z, c.HasLinking L → IsLMOValue Φ w v c.1 z →
      z.1 - JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map (Int.cast : ℤ → ℚ)) ∈
        JacobiSeries.iFilter ℚ _ 1 :=
    fun _ _ c L z hc hz => sub_expStruts_mem_iFilter_of_isLMOValue hΦ hΦ' hlink c L z hc hz
  obtain ⟨E, B, hP, hval⟩ := exists_pairCalculus Φ hΦ hΦ'
  obtain ⟨zB₀, hB₀'⟩ := hex (w := tripleWord) (v := 1) rfl rfl E
  obtain ⟨zB₁, hB₁'⟩ := hex (w := tripleWord) (v := 1) rfl rfl B
  obtain ⟨cB, hcB, h1B⟩ := hval _ _ hB₀' hB₁'
  have hfac : SurgeriesFactor pairE pairY := surgeriesFactor_pair
  obtain ⟨A₀, B₀, hB₀, h₀⟩ := hP.linking.shape M₀
  obtain ⟨A, B', hB', hAB⟩ := hP.linking.shape R
  obtain rfl := hL.unique hAB
  set L₀ : Matrix (ArcIndex g f) (ArcIndex g f) ℤ := Matrix.fromBlocks 0 A₀ A₀.transpose B₀
  let D' : Matrix (LeafIndex g f n) (LeafIndex g f n) ℤ :=
    (Matrix.fromBlocks 0 A A.transpose B').submatrix leafArc leafArc
  have hR' : R.HasLinking (D'.submatrix leafArc.symm leafArc.symm) := by
    simpa [D', Matrix.submatrix_submatrix] using hL
  have hD' : IsLeafData D' :=
    ⟨(Matrix.isSymm_zero.fromBlocks rfl hB').submatrix _, fun _ _ => rfl⟩
  -- the composites with the other pair stay in the class too
  have hblock := (hP.linking.comp_idTensorPair (E := E₀) (Y := Y₀) hL ∅).unique
    ((hP.linking.classify h₀).mp (hR ∅))
  have hRB : ∀ p, LagrangianClass.comp R (idTensorPair E B f n p) ∈ yGraphClass M₀ := fun p =>
    (hP.linking.classify h₀).mpr (hblock ▸ hP.linking.comp_idTensorPair hL p)
  have hsub : D'.submatrix Sum.inl Sum.inl = L₀ := by
    refine Eq.trans ?_ hblock
    ext (x | y) (x' | y') <;> rfl
  have hscale := leafValue_signedWiring hP.toLeafCalculus hD' hB₀ hsub η harc hleaf
  -- the values
  obtain ⟨r, hr⟩ := DiagramSpace.even_card_vertices D
  have hdeg : DiagramSpace.of ℚ D col ∈
      DiagramSpace.degreePart ℚ _ ((Fintype.card (Fin n) + Fintype.card (Fin m)) / 2) :=
    DiagramSpace.of_mem_degreePart D col (by omega)
  have hy : JacobiSeries.expStruts ℚ (leafStruts D') ∈ topSubstantial ℚ g (f + 3 * n) :=
    expStruts_mem_topSubstantial _ fun x y => by simp [leafStruts, D']
  have hgraph := hP.zMap_graphBracket_sub_mem hfac hw hv hex huniq hid hcomp hlin hz hB₀ h₀
    hB₀' hB₁' h1B D col hdeg hD
  have hRB' := hP.linking.zMap_pairBracket_sub_mem hw hv hex huniq hid hcomp hlin hz hB₀' hB₁' h1B
    hR' hRB hy
  have hstd := hP.linking.zMap_pairBracket_sub_mem hw hv hex huniq hid hcomp hlin hz hE hY h1
    hR' hR hy
  have hF := zMap_mem_iFilter hw hv hex huniq hid hcomp hfac
    (fun _ _ => hP.linking.pairValues_sub_mem_iFilter hlin) hz (n + 1)
  have hmod : pairBracket E B M₀ R - ((∏ s, η s : ℤˣ) : ℤ) • graphBracket E B M₀ L₀ D col ∈
      yFiltration M₀ (n + 1) := by
    rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, map_zsmul,
      hP.mkQ_graphBracket, ← map_zsmul, ← hscale, hP.toLeafCalculus.leafValue_eq hR',
      ← hP.linking.toYClass_compL_pairPower]
    rfl
  -- read in internal degree `n` without struts
  set Q := (JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin f) n).comp (JacobiSeries.yPart ℚ _)
  have hQ : ∀ x ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin f) (n + 1), Q x = 0 := fun x hx => by
    simp only [Q, LinearMap.comp_apply]
    rw [← JacobiSeries.yPart_iDegreePart,
      JacobiSeries.iDegreePart_eq_zero (Nat.lt_succ_self n) hx, map_zero]
  have hdiag : Q (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L₀.map (Int.cast : ℤ → ℚ)) *
      GradedCompletion.ofHomogeneous _ _ ⟨DiagramSpace.of ℚ D col, hdeg⟩) =
      JacobiSeries.ofDiagram ℚ D col := by
    have hs := ofDiagram_mem_strutless hD
    obtain ⟨a, ha⟩ := id hs
    have hy : JacobiSeries.yPart ℚ _ (JacobiSeries.ofDiagram ℚ D col) =
        JacobiSeries.ofDiagram ℚ D col := by
      rw [← ha]
      refine GradedCompletion.ext fun d => ?_
      simp only [JacobiSeries.yPart, LinearMap.comp_apply, GradedCompletion.component_mapL,
        DiagramSpace.keep_keep_self]
    simp only [Q, LinearMap.comp_apply, JacobiSeries.yPart_expStruts_mul]
    exact (congrArg _ hy).trans (iDegreePart_of_mem_strutless hs)
  have e₁ := hQ _ hgraph
  have e₂ := hQ _ hRB'
  have e₃ := hQ _ hstd
  have e₄ := hQ _ (hF _ hmod)
  rw [map_sub, map_smul, hdiag, sub_eq_zero] at e₁
  rw [map_sub, map_smul, sub_eq_zero] at e₂ e₃
  rw [map_sub, map_sub, map_zsmul, map_zsmul, sub_eq_zero, e₁, e₂,
    ← Int.cast_smul_eq_zsmul ℚ, smul_comm] at e₄
  show Q _ = _
  rw [e₃, smul_right_injective _ (pow_ne_zero n hcB) e₄, smul_smul]

end FiniteTypeFoundations

end
