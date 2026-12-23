/-
Gluing by integrating out the redshirt fields of any residual fields.
-/
import Canon.Lemmas.Supplements.BVBFV.SeriesPushforward.LineParity
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Cohomological
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.RedshirtForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.FirstStage

/-!
# Gluing by integrating out the redshirt fields

Two states on any residual fields of two pieces are glued: they are paired along the seam, and the
redshirt fields are integrated out.  This leaves the residual fields of the whole and the acyclic
ones of the pieces, and integrating out these gives the glued state on the cohomological residual
fields of the whole.

The pairing can be integrated over the redshirt fields because its exponent is nondegenerate there.
It couples only fields of different kinds, so the number of even redshirt fields is even and no root
of `ħ` occurs.

## Main results

* `FieldTheoryResults.BVBFV.exists_redshirtFields_eq`: redshirt fields are the same for every component.
* `FieldTheoryResults.BVBFV.exists_redshirt_stages`: they can be integrated out first.
* `FieldTheoryResults.BVBFV.isGluedState_iff_redshirtFields`: **gluing on any residual fields.**
-/

open scoped Manifold ContDiff Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV ResidualSpace

section Fields

variable {n : ℕ} {ι ρ ρ₂ ρ₁ ρ₂' ρ₁' : Type} [Fintype ι] [Fintype ρ₂] [Fintype ρ₁] [Fintype ρ₂']
  [Fintype ρ₁'] {deg : ρ₂ ⊕ ρ₁ → ℕ} {deg' : ρ₂' ⊕ ρ₁' → ℕ} {deg'' : ρ → ℕ}
  {R : Bool → ρ → ρ₂ ⊕ ρ₁ → ℝ}

/-- **The redshirt fields are the same for every component.** -/
theorem exists_redshirtFields_eq (hR : ∀ b x r, deg r ≠ deg'' x → R b x r = 0) :
    ∃ U : Bool → Submodule ℝ (ρ₂ ⊕ ρ₁ → ℝ),
      Supplements.redshirtFields n deg (componentMatrix ι R) = componentSubspace ι U ∧
      (∀ b, ∀ v ∈ U b, ∀ r : ρ₂ ⊕ ρ₁, r.isRight = b → v r = 0) ∧
      ∀ b, ∀ v ∈ U b, ∀ c : ℕ → ℝ, (fun r => c (deg r) * v r) ∈ U b := by
  let U : Bool → Submodule ℝ (ρ₂ ⊕ ρ₁ → ℝ) := fun b =>
    { carrier := {v | (∀ r : ρ₂ ⊕ ρ₁, r.isRight = b → v r = 0) ∧ ∀ x, R (!b) x ⬝ᵥ v = 0}
      add_mem' := fun hv hw => ⟨fun r hr => by rw [Pi.add_apply, hv.1 r hr, hw.1 r hr, add_zero],
        fun x => by rw [dotProduct_add, hv.2, hw.2, add_zero]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun x => dotProduct_zero _⟩
      smul_mem' := fun c v hv => ⟨fun r hr => by rw [Pi.smul_apply, hv.1 r hr, smul_zero],
        fun x => by rw [dotProduct_smul, hv.2, smul_zero]⟩ }
  refine ⟨U, ?_, fun b v hv => hv.1, fun b v hv c => ⟨fun r hr => ?_, fun x => ?_⟩⟩
  · have h : {v : Bool × ι × (ρ₂ ⊕ ρ₁) → ℝ | (∀ i r, v (true, i, Sum.inr r) = 0) ∧
        (∀ i r, v (false, i, Sum.inl r) = 0) ∧
          ∀ x, coordinatePairing n deg v (componentMatrix ι R x) = 0} = componentSubspace ι U := by
      ext v
      have hx : ∀ b i x, coordinatePairing n deg v (componentMatrix ι R (b, i, x)) = 0 ↔
          R b x ⬝ᵥ (fun r => v (!b, i, r)) = 0 := fun b i x => by
        rw [coordinatePairing_symm, componentMatrix_eq]
        exact coordinatePairing_componentVector_eq_zero_iff b i (hR b x) v
      refine Iff.trans ?_ (StatementNotions.BVBFV.mem_componentSubspace v).symm
      constructor
      · rintro ⟨h₁, h₂, h⟩ b i
        refine ⟨?_, fun x => ?_⟩
        · rintro (r | r) rfl
          exacts [h₂ i r, h₁ i r]
        · simpa using (hx (!b) i x).1 (h _)
      · intro h
        exact ⟨fun i r => (h true i).1 (Sum.inr r) rfl, fun i r => (h false i).1 (Sum.inl r) rfl,
          fun x => (hx x.1 x.2.1 x.2.2).2 (by simpa using (h (!x.1) x.2.1).2 x.2.2)⟩
    rw [Supplements.redshirtFields, h, Submodule.span_eq]
  · show c (deg r) * v r = 0
    rw [hv.1 r hr, mul_zero]
  · refine (Finset.sum_congr rfl fun r _ => ?_).trans
      ((Finset.mul_sum _ _ (c (deg'' x))).symm.trans (mul_eq_zero_of_right _ (hv.2 x)))
    by_cases hr : deg r = deg'' x
    · exact (congrArg (fun d => _ * (c d * v r)) hr).trans (mul_left_comm _ _ _)
    · rw [hR _ x r hr, zero_mul, zero_mul, mul_zero]

omit [Fintype ι] [Fintype ρ₂] [Fintype ρ₁] in
/-- A matrix that keeps the pieces and the degrees keeps graded subspaces of fields of one piece. -/
theorem map_vecMulLinear_laws {U : Submodule ℝ (ρ₂' ⊕ ρ₁' → ℝ)} {b : Bool}
    {A : Matrix (ρ₂' ⊕ ρ₁') (ρ₂ ⊕ ρ₁) ℝ}
    (hA : ∀ t r, A t r ≠ 0 → deg r = deg' t ∧ r.isRight = t.isRight)
    (hU : ∀ v ∈ U, ∀ r : ρ₂' ⊕ ρ₁', r.isRight = b → v r = 0)
    (hU' : ∀ v ∈ U, ∀ c : ℕ → ℝ, (fun r => c (deg' r) * v r) ∈ U) :
    (∀ v ∈ U.map A.vecMulLinear, ∀ r : ρ₂ ⊕ ρ₁, r.isRight = b → v r = 0) ∧
      ∀ v ∈ U.map A.vecMulLinear, ∀ c : ℕ → ℝ,
        (fun r => c (deg r) * v r) ∈ U.map A.vecMulLinear := by
  constructor
  · rintro _ ⟨u, hu, rfl⟩ r hr
    refine Finset.sum_eq_zero fun t _ => ?_
    show u t * A t r = 0
    by_cases h : A t r = 0
    · rw [h, mul_zero]
    · rw [hU u hu t ((hA t r h).2.symm.trans hr), zero_mul]
  · rintro _ ⟨u, hu, rfl⟩ c
    refine ⟨_, hU' u hu c, funext fun r => (Finset.sum_congr rfl fun t _ => ?_).trans
      (Finset.mul_sum ..).symm⟩
    show c (deg' t) * u t * A t r = c (deg r) * (u t * A t r)
    by_cases h : A t r = 0
    · rw [h, mul_zero, mul_zero, mul_zero]
    · rw [(hA t r h).1, mul_assoc]

end Fields

/-- **A form that couples only lines of different kinds and of opposite degrees** is nondegenerate
only if the number of even lines is even. -/
theorem even_card_of_det_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {de : Fin m → ℤ}
    {k : Fin m → Bool} (hA : ∀ r s, A r s ≠ 0 → k r ≠ k s ∧ de r + de s = 0) (hdet : A.det ≠ 0) :
    Even (Fintype.card {r // Even (de r)}) := by
  obtain ⟨σ, hσ⟩ := Supplements.SeriesPushforward.exists_perm_of_det_ne_zero hdet
  have h : Fintype.card {r // Even (de r) ∧ k r = true} =
      Fintype.card {r // Even (de r) ∧ ¬ k r = true} :=
    Fintype.card_congr (σ.subtypeEquiv fun r => by
      obtain ⟨hk, hd⟩ := hA _ _ (hσ r)
      rw [eq_neg_of_add_eq_zero_left hd, even_neg]
      refine and_congr_right fun _ => ?_
      cases h1 : k r <;> cases h2 : k (σ r) <;> simp_all)
  rw [Fintype.card_subtype, Fintype.card_subtype] at h
  rw [Fintype.card_subtype, ← Finset.card_filter_add_card_filter_not (fun r => k r = true),
    Finset.filter_filter, Finset.filter_filter, h]
  exact ⟨_, rfl⟩

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {gf : GaugeFixing M}
  {c : ResidualBases gf} {gf₂ : GaugeFixing M₂} {gf₁ : GaugeFixing M₁} {c₂ : ResidualBases gf₂}
  {c₁ : ResidualBases gf₁} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V₂ : BFLikeTheory n M₂.M (1 : ι → ℤ)} {V₁ : BFLikeTheory n M₁.M (1 : ι → ℤ)}
  {W₂ : ResidualSpace M₂} {W₁ : ResidualSpace M₁}

/-- The identification of the residual fields keeps their form degrees. -/
theorem reductionMatrix_eq_zero_of_deg_ne (E : ∀ g, ResidualFields M g →ₗ[ℝ] PairResidual M₂ M₁ g)
    (b : Bool) (x : (ofBases c).Res) (r : (ofBases c₂).Res ⊕ (ofBases c₁).Res)
    (h : Sum.elim (ofBases c₂).deg (ofBases c₁).deg r ≠ (ofBases c).deg x) :
    reductionMatrix c₂ c₁ c E b x r = 0 := by
  obtain ⟨p, j⟩ := x
  have hp := p.2
  cases b <;> obtain ⟨p', j'⟩ | ⟨p', j'⟩ := r <;> refine dif_neg fun h' => h ?_ <;>
    show (p' : ℕ) = p <;> have := p'.2 <;> omega

/-- **The redshirt fields can be integrated out first.**  A pushforward of the pairing of two states
over `L`, the acyclic fields of both pieces and the redshirt fields `S`, is a pushforward over `S`
followed by one over the other fields. -/
theorem exists_redshirt_stages (hn : n ≠ 0) {Ψ₂ : List (W₂.fields ι).Point → StateRing}
    {Ψ₁ : List (W₁.fields ι).Point → StateRing} (h₂ : W₂.IsState V₂ Ψ₂) (h₁ : W₁.IsState V₁ Ψ₁)
    {F : List (compositeSpace n M.N ι (W₂.Res ⊕ W₁.Res) M.aPart (Sum.elim W₂.deg W₁.deg)).Point →
      StateRing} (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    {R₂ : Bool → (ofBases c₂).Res → W₂.Res → ℝ} {R₁ : Bool → (ofBases c₁).Res → W₁.Res → ℝ}
    {K₂ : Bool → Submodule ℝ (W₂.Res → ℝ)} {K₁ : Bool → Submodule ℝ (W₁.Res → ℝ)}
    {E : ∀ g, ResidualFields M g →ₗ[ℝ] PairResidual M₂ M₁ g}
    {Φ : List ((ofBases c).fields ι).Point → StateRing}
    (e₂ : ∃ E₂, W₂.IsPushforward (ofBases c₂) R₂ (componentSubspace ι K₂)
      (exponential _ (W₂.freeAction_nil ι)) E₂)
    (e₁ : ∃ E₁, W₁.IsPushforward (ofBases c₁) R₁ (componentSubspace ι K₁)
      (exponential _ (W₁.freeAction_nil ι)) E₁)
    {L S : Submodule ℝ (Bool × ι × (W₂.Res ⊕ W₁.Res) → ℝ)}
    (hS : S = (Supplements.redshirtFields n (Sum.elim (ofBases c₂).deg (ofBases c₁).deg)
      (componentMatrix ι (reductionMatrix c₂ c₁ c E))).map
        (Matrix.of (pairMatrix ι R₂ R₁)).vecMulLinear)
    (hL : L = (componentSubspace ι K₂).map (extendVector (.refl _)) ⊔
      (componentSubspace ι K₁).map (extendVector (.sumComm _ _)) ⊔ S)
    {R : Matrix (Bool × ι × (ofBases c).Res) (Bool × ι × (W₂.Res ⊕ W₁.Res)) ℝ}
    (h : IsSeriesPushforward n M.aPart (Sum.elim W₂.deg W₁.deg) (ofBases c).deg R L F Φ) :
    ∃ (k : ℕ) (deg : Fin k → ℕ) (Q : Matrix (Bool × ι × Fin k) (Bool × ι × (W₂.Res ⊕ W₁.Res)) ℝ)
      (Q₁ : Matrix (Bool × ι × (ofBases c).Res) (Bool × ι × Fin k) ℝ)
      (L₁ : Submodule ℝ (Bool × ι × Fin k → ℝ)) (F₁ : _),
      IsSeriesPushforward n M.aPart (Sum.elim W₂.deg W₁.deg) deg Q S F F₁ ∧
      IsSeriesPushforward n M.aPart deg (ofBases c).deg Q₁ L₁ F₁ Φ ∧ Q₁ * Q = R ∧
      S ⊔ L₁.map Q.vecMulLinear = L := by
  obtain ⟨E₂, e₂⟩ := e₂
  obtain ⟨E₁, e₁⟩ := e₁
  obtain ⟨U, hU, hUs, hUd⟩ := exists_redshirtFields_eq (n := n) (ι := ι)
    (reductionMatrix_eq_zero_of_deg_ne (c₂ := c₂) (c₁ := c₁) (c := c) E)
  rw [hU] at hS
  -- the redshirt fields among the given ones
  have hT := hS.trans (map_componentSubspace _ U)
  have hA : ∀ b (t : (ofBases c₂).Res ⊕ (ofBases c₁).Res) (r : W₂.Res ⊕ W₁.Res),
      Matrix.fromBlocks (R₂ b) 0 0 (R₁ b) t r ≠ 0 →
        Sum.elim W₂.deg W₁.deg r = Sum.elim (ofBases c₂).deg (ofBases c₁).deg t ∧
          r.isRight = t.isRight := by
    rintro b (t | t) (r | r) h
    · exact ⟨of_not_not fun h' => h (e₂.1.1 b t r h'), rfl⟩
    · exact absurd rfl h
    · exact absurd rfl h
    · exact ⟨of_not_not fun h' => h (e₁.1.1 b t r h'), rfl⟩
  have hlaws := fun b => map_vecMulLinear_laws (hA b) (hUs b) (hUd b)
  obtain ⟨k, deg, Q, hQ, hdual, horth, hmax⟩ := exists_reducedCoordinates (fun b => (hlaws b).2)
    fun v hv w hw => Finset.sum_eq_zero fun r _ => by
      cases hr : r.isRight
      · exact mul_eq_zero_of_right _ ((hlaws false).1 w hw r hr)
      · exact mul_eq_zero_of_left ((hlaws true).1 v hv r hr) _
  obtain ⟨m, de, e, f, κ, hf, hκ⟩ := exists_componentFrame (n := n) (ι := ι) (fun b => (hlaws b).2)
    (fun v hv w hw => Finset.sum_eq_zero fun r _ => by
      cases hr : r.isRight
      · exact mul_eq_zero_of_right _ ((hlaws false).1 w hw r hr)
      · exact mul_eq_zero_of_left ((hlaws true).1 v hv r hr) _) hQ hdual horth hmax
  replace hf : IsLagrangianFrame n (Sum.elim W₂.deg W₁.deg) (componentMatrix ι Q) S de e f := by
    rw [hT]
    exact hf
  have hQs := isSymplecticEmbedding_of_dual (n := n) (ι := ι) hQ hdual
  -- the exponent is nondegenerate there
  have hE := hasExponent_of_isSeriesSeamPairing hn h₂ h₁ hF
  have h0 := coeff_zero_nil_ne_zero_of_seamPairing h₂ h₁ hF
  have hB := isExponentForm_seamForm (G := G) (ι := ι) (W₂ := W₂) (W₁ := W₁)
  obtain ⟨m₂, de₂, l₂, f₂, hf₂, -, hdet₂⟩ := exists_isLagrangianFrame_of_freeAction e₂
  obtain ⟨m₁, de₁, l₁, f₁, hf₁, -, hdet₁⟩ := exists_isLagrangianFrame_of_freeAction e₁
  have hdet : (Matrix.of fun r s => seamForm G ι W₂ W₁ (e r) (e s)).det ≠ 0 := by
    refine det_form_ne_zero_of_linearIndependent (hf.linearIndependent hQs) fun u hu hu' => ?_
    rw [hf.1] at hu hu'
    refine eq_zero_of_seamForm_eq_zero e₂.1 e₁.1 (fun _ _ => rfl) (fun _ _ => rfl) (fun v hv => ?_)
      hf₂.1 hdet₂ hf₁.1 hdet₁ hS hL (fun v => h.eq_zero_of_form_eq_zero hE h0 hB) hu hu'
    rw [StatementNotions.BVBFV.mem_componentSubspace] at hv
    exact ⟨fun i r => hUs true _ (hv true i) (Sum.inr r) rfl,
      fun i r => hUs false _ (hv false i) (Sum.inl r) rfl⟩
  have heven := even_card_of_det_ne_zero (de := de) (k := κ) (fun r s hrs => ⟨fun h' => hrs ?_,
    of_not_not fun h' => hrs (hB.eq_zero_of_degree hE.hasDegree (fun y => (hf.2.1 r y).1)
      (fun y => (hf.2.1 s y).1) h')⟩) hdet
  · obtain ⟨Q', Q₁, L₁, F₁, hF₁, hΦ, hR, hL₁⟩ := h.exists_stages hE h0 hB hQs hf
      (hL ▸ le_sup_right) hdet heven
    exact ⟨k, deg, Q', Q₁, L₁, F₁, hF₁, hΦ, hR, hL₁⟩
  · have hk : ∀ r, kindPart (κ r) (e r) = e r := fun r => funext fun y => by
      by_cases hy : y.1 = κ r
      · exact if_pos hy
      · exact (if_neg hy).trans (hκ r y hy).symm
    exact (congrArg₂ (fun v w => seamForm G ι W₂ W₁ v w) (hk r).symm (h' ▸ (hk s).symm)).trans
      (seamForm_kindPart ..)

/-- **Gluing is the pairing along the seam, with the redshirt fields integrated out.**  In dimension
two and more, for any residual fields `W₂` and `W₁` of the pieces, `φ` is the glued state exactly
when the states on them are paired along the seam (`F`), the redshirt fields alone are integrated
out (`F₁`), then the acyclic residual fields of the pieces, which the whole does not have, are
integrated out (`Φ`), and the vertex variable is set to one. -/
theorem isGluedState_iff_redshirtFields (hn : n ≠ 0)
    {φ : List ((ofBases c).fields ι).Point → LaurentSeries ℂ} :
    IsGluedState G c V₂ V₁ W₂ W₁ φ ↔
      ∃ (gf₂ : GaugeFixing M₂) (gf₁ : GaugeFixing M₁) (c₂ : ResidualBases gf₂)
        (c₁ : ResidualBases gf₁) (R₂ : Bool → (ofBases c₂).Res → W₂.Res → ℝ)
        (R₁ : Bool → (ofBases c₁).Res → W₁.Res → ℝ) (K₂ : _) (K₁ : _) (E : _) (Ψ₂ : _) (Ψ₁ : _)
        (F : _) (k : ℕ) (deg : Fin k → ℕ)
        (Q : Matrix (Bool × ι × Fin k) (Bool × ι × (W₂.Res ⊕ W₁.Res)) ℝ)
        (Q₁ : Matrix (Bool × ι × (ofBases c).Res) (Bool × ι × Fin k) ℝ) (L₁ : _) (F₁ : _) (Φ : _),
        (∃ E₂, W₂.IsPushforward (ofBases c₂) R₂ (componentSubspace ι K₂)
          (exponential _ (W₂.freeAction_nil ι)) E₂) ∧
        (∃ E₁, W₁.IsPushforward (ofBases c₁) R₁ (componentSubspace ι K₁)
          (exponential _ (W₁.freeAction_nil ι)) E₁) ∧
        IsReducedEmbedding G E ∧
        W₂.IsState V₂ Ψ₂ ∧ W₁.IsState V₁ Ψ₁ ∧ IsSeriesSeamPairing G Ψ₂ Ψ₁ F ∧
        (let R := Matrix.of (componentMatrix ι (reductionMatrix c₂ c₁ c E))
        let both := Matrix.of (pairMatrix ι R₂ R₁)
        let redshirts := (Supplements.redshirtFields n
          (Sum.elim (ofBases c₂).deg (ofBases c₁).deg) R).map both.vecMulLinear
        IsSeriesPushforward n M.aPart (Sum.elim W₂.deg W₁.deg) deg Q redshirts F F₁ ∧
        IsSeriesPushforward n M.aPart deg (ofBases c).deg Q₁ L₁ F₁ Φ ∧ Q₁ * Q = R * both ∧
        redshirts ⊔ L₁.map Q.vecMulLinear =
          (componentSubspace ι K₂).map (extendVector (.refl _)) ⊔
            (componentSubspace ι K₁).map (extendVector (.sumComm _ _)) ⊔ redshirts) ∧
        IsValueAtOne Φ φ := by
  constructor
  · intro h
    obtain ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, E, Ψ₂, Ψ₁, F, Φ, e₂, e₁, hE, h₂, h₁, hF, h, hφ⟩ :=
      (isGluedState_iff hn).1 h
    obtain ⟨k, deg, Q, Q₁, L₁, F₁, hF₁, hΦ, hR, hL⟩ :=
      exists_redshirt_stages hn h₂ h₁ hF e₂ e₁ rfl rfl h
    exact ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, E, Ψ₂, Ψ₁, F, k, deg, Q, Q₁, L₁, F₁, Φ, e₂, e₁, hE, h₂,
      h₁, hF, ⟨hF₁, hΦ, hR, hL⟩, hφ⟩
  · rintro ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, E, Ψ₂, Ψ₁, F, k, deg, Q, Q₁, L₁, F₁, Φ, e₂, e₁, hE,
      h₂, h₁, hF, ⟨hF₁, hΦ, hR, hL⟩, hφ⟩
    have h := IsSeriesPushforward.trans (M := Q) (M' := Q₁)
      (hasExponent_of_isSeriesSeamPairing hn h₂ h₁ hF)
      (coeff_zero_nil_ne_zero_of_seamPairing h₂ h₁ hF) hF₁ hΦ
    rw [hR, hL] at h
    exact (isGluedState_iff hn).2 ⟨gf₂, gf₁, c₂, c₁, R₂, R₁, K₂, K₁, E, Ψ₂, Ψ₁, F, Φ, e₂, e₁, hE,
      h₂, h₁, hF, h, hφ⟩

end FieldTheoryResults.BVBFV
