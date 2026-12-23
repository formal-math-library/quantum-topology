/-
Singular bundle data glued anew at a point off the singular set.
-/
import Canon.Lemmas.ComplementaryLemmas.InstantonCategory.SheetChart
import Canon.Lemmas.ComplementaryLemmas.MarkedBundle.Reglue
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Singular bundle data glued anew at a point

Singular bundle data may change over a point off the singular set: the reduction and its standard
form at the singular set are carried along.

## Main results

* `ComplementaryLemmas.HasStandardForm.glueAt`: the standard form.
* `ComplementaryLemmas.reduction_glueAt`: the reduction.
* `ComplementaryLemmas.isBundleDataMap_glueAt`: off the point the data are isomorphic to the given ones.
-/

open Set Topology MulOpposite InstantonFloer

namespace ComplementaryLemmas

/-- The plane embeds in each disc about the origin, with its directions unchanged. -/
theorem exists_disc_embedding {r : ℝ} (hr : 0 < r) : ∃ ρ : ℂ → ℂ, IsOpenEmbedding ρ ∧
    (∀ z, ρ z = 0 ↔ z = 0) ∧ ∀ z, ‖ρ z‖ < r ∧ clutchingMap (ρ z) = clutchingMap z := by
  have h1 : ∀ z : ℂ, ‖OpenPartialHomeomorph.univUnitBall z‖ < 1 := fun z =>
    mem_ball_zero_iff.1 ((OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source (mem_univ z))
  have h2 : ∀ z : ℂ, ∃ c : ℝ, 0 < c ∧ r • OpenPartialHomeomorph.univUnitBall z = (c : ℂ) * z :=
    fun z => ⟨r * (√(1 + ‖z‖ ^ 2))⁻¹, by positivity, by
      rw [OpenPartialHomeomorph.univUnitBall_apply, smul_smul, Complex.real_smul]⟩
  refine ⟨fun z => r • OpenPartialHomeomorph.univUnitBall z,
    (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding.comp
      (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl), fun z => ?_, fun z => ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc, h⟩ := h2 z
    simp [h, hc.ne']
  · rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (h1 z)
  · obtain ⟨c, hc, h⟩ := h2 z
    simp only [h, clutchingMap, Complex.arg_real_mul _ hc]

variable {X E D : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace D] {K : Set X}
  {p : E → K} {P P' : SO3Bundle (NonHausdorffDouble K p)} {Φ : P'.E ≃ P.E} {x₀ : X}

/-- The standard form at the points of the singular set does not change if the bundle changes over a
point off this set. -/
theorem HasStandardForm.glueAt (hx₀ : x₀ ∉ K)
    (hL : IsClosed {b : NonHausdorffDouble K p | b.proj = x₀})
    (h1 : ∀ q, P.proj (Φ q) = P'.proj q) (h2 : ∀ (g : SO3) q, Φ (op g • q) = op g • Φ q)
    (h3 : ContinuousOn Φ (P'.proj ⁻¹' {b | b.proj = x₀}ᶜ))
    (h4 : ContinuousOn Φ.symm (P.proj ⁻¹' {b | b.proj = x₀}ᶜ)) {Q : Set P.E} {x : X}
    (h : HasStandardForm D P Q x) :
    HasStandardForm D P' {q | Φ q ∈ Q ∧ (P'.proj q).proj ≠ x₀} x := by
  obtain ⟨φ, hφo, ⟨t₀, rfl⟩, hφ, s, hsc, hst, hsp, τ, hτo, hτp, hτe, hτQ, hτc⟩ := h
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ ∀ t z, φ (t, z) = x₀ → r ≤ ‖z‖ := by
    by_cases h : ∃ q, φ q = x₀
    · obtain ⟨q, rfl⟩ := h
      exact ⟨‖q.2‖, norm_pos_iff.2 fun h => hx₀ ((hφ q).2 h), fun t z h =>
        (congrArg (fun q : D × ℂ => ‖q.2‖) (hφo.injective h)).ge⟩
    · exact ⟨1, one_pos, fun t z h' => (h ⟨_, h'⟩).elim⟩
  obtain ⟨ρ, hρ, hρ0, hρr⟩ := exists_disc_embedding hr
  let j : D × ℂ → D × ℂ := Prod.map id ρ
  have hj : IsOpenEmbedding j := .prodMap .id hρ
  have hφj : ∀ q, φ (j q) ≠ x₀ := fun q h => (hρr q.2).1.not_ge (hr' _ _ h)
  have hj0 : ∀ q, (j q).2 = 0 ↔ q.2 = 0 := fun q => hρ0 q.2
  have hjφ : ∀ q, φ (j q) ∈ K ↔ q.2 = 0 := fun q => (hφ _).trans (hj0 q)
  have hsheet : ∀ b q,
      sheetChart p (fun q => φ (j q)) hjφ (s b) q = sheetChart p φ hφ (s b) (j q) := by
    intro b q
    refine NonHausdorffDouble.ext_toSum ?_
    by_cases hq : q.2 = 0
    · rw [sheetChart_toSum_of_eq hq, sheetChart_toSum_of_eq ((hj0 q).2 hq)]
      rfl
    · rw [sheetChart_toSum_of_ne hq, sheetChart_toSum_of_ne (mt (hj0 q).1 hq)]
  have hj00 : ∀ t, j (t, 0) = (t, 0) := fun t => Prod.ext rfl ((hρ0 0).2 rfl)
  have h5 : ∀ (g : SO3) q, Φ.symm (op g • q) = op g • Φ.symm q := fun g q =>
    Φ.symm_apply_eq.2 (by rw [h2, Φ.apply_symm_apply])
  have h6 : ∀ b q g, P'.proj (Φ.symm (τ b (j q, g))) = sheetChart p φ hφ (s b) (j q) :=
    fun b q g => by rw [← h1, Φ.apply_symm_apply, hτp]
  have h7 : ∀ b q, (sheetChart p φ hφ (s b) (j q)).proj ≠ x₀ := fun b q => by
    rw [proj_sheetChart (hsp b)]
    exact hφj q
  refine ⟨fun q => φ (j q), hφo.comp hj, ⟨t₀, congrArg φ (hj00 t₀)⟩, hjφ, s, hsc, hst,
    fun b t => (hsp b t).trans (congrArg φ (hj00 t)).symm, fun b q => Φ.symm (τ b (j q.1, q.2)),
    fun b => ?_, fun b q g => (h6 b q g).trans (hsheet b q).symm, fun b q g k => ?_,
    fun b q g => ?_, fun q g hq => ?_⟩
  · exact PrincipalBundle.isOpenEmbedding_symm_comp hL h1 h3 h4 ((hτo b).comp (hj.prodMap .id))
      fun y h => h7 b y.1 ((congrArg _ (hτp b (j y.1) y.2)).symm.trans h)
  · exact (congrArg Φ.symm (hτe b (j q) g k)).trans (h5 _ _)
  · rw [mem_ofPred, Φ.apply_symm_apply, h6]
    exact (and_iff_left (h7 b q)).trans (hτQ b _ g)
  · refine congrArg Φ.symm ((hτc (j q) g (mt (hj0 q).1 hq)).trans ?_)
    exact congrArg (fun c => τ true (j q, c * g)) (hρr q.2).2

/-- The frames of a reduction over the points other than `x₀` are a reduction of the bundle that
changes over `x₀`. -/
theorem reduction_glueAt (hL : IsClosed {b : NonHausdorffDouble K p | b.proj = x₀})
    (h1 : ∀ q, P.proj (Φ q) = P'.proj q) (h2 : ∀ (g : SO3) q, Φ (op g • q) = op g • Φ q)
    (h3 : ContinuousOn Φ (P'.proj ⁻¹' {b | b.proj = x₀}ᶜ))
    (h4 : ContinuousOn Φ.symm (P.proj ⁻¹' {b | b.proj = x₀}ᶜ)) {Q : Set P.E}
    (hQ : IsOpen (P.proj '' Q)) (hQs : ∀ x ∈ Q, ∀ k : SO3, op k • x ∈ Q ↔ k ∈ lineStabilizer)
    (hQt : ∀ x ∈ Q, ∃ U ∈ 𝓝 (P.proj x), ∃ τ : U × SO3 → P.E, IsOpenEmbedding τ ∧
      (∀ w g, P.proj (τ (w, g)) = w) ∧ (∀ w g k, τ (w, g * k) = op k • τ (w, g)) ∧
      (∀ y, P.proj y ∈ U → y ∈ range τ) ∧ ∀ w g, τ (w, g) ∈ Q ↔ g ∈ lineStabilizer)
    {Q' : Set P'.E} (hQ' : Q' = {q | Φ q ∈ Q ∧ (P'.proj q).proj ≠ x₀}) :
    IsOpen (P'.proj '' Q') ∧ (∀ x ∈ Q', ∀ k : SO3, op k • x ∈ Q' ↔ k ∈ lineStabilizer) ∧
      ∀ x ∈ Q', ∃ U ∈ 𝓝 (P'.proj x), ∃ τ : U × SO3 → P'.E, IsOpenEmbedding τ ∧
        (∀ w g, P'.proj (τ (w, g)) = w) ∧ (∀ w g k, τ (w, g * k) = op k • τ (w, g)) ∧
        (∀ y, P'.proj y ∈ U → y ∈ range τ) ∧ ∀ w g, τ (w, g) ∈ Q' ↔ g ∈ lineStabilizer := by
  subst hQ'
  refine ⟨?_, fun x hx k => ?_, fun x hx => ?_⟩
  · convert hQ.inter hL.isOpen_compl
    ext b
    constructor
    · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      exact ⟨⟨_, hq, h1 q⟩, hq'⟩
    · rintro ⟨⟨q, hq, rfl⟩, hb⟩
      have h5 : P'.proj (Φ.symm q) = P.proj q := by rw [← h1, Φ.apply_symm_apply]
      exact ⟨Φ.symm q, ⟨(Φ.apply_symm_apply q).symm ▸ hq, h5.symm ▸ hb⟩, h5⟩
  · rw [mem_ofPred, h2, P'.proj_smul]
    exact (and_iff_left hx.2).trans (hQs _ hx.1 k)
  · obtain ⟨U, hU, τ, hτ, hτp, hτe, hτr, hτQ⟩ := hQt _ hx.1
    have h5 : ∀ q, P'.proj (Φ.symm q) = P.proj q := fun q => by rw [← h1, Φ.apply_symm_apply]
    let V : Set (NonHausdorffDouble K p) := U ∩ {b | b.proj = x₀}ᶜ
    let i : V → U := inclusion inter_subset_left
    have hi : IsOpenEmbedding i := .inclusion inter_subset_left (by
      convert hL.isOpen_compl.preimage continuous_subtype_val using 1
      ext w
      simp)
    refine ⟨V, Filter.inter_mem (h1 x ▸ hU) (hL.isOpen_compl.mem_nhds hx.2),
      fun q => Φ.symm (τ (i q.1, q.2)), PrincipalBundle.isOpenEmbedding_symm_comp hL h1 h3 h4
        (hτ.comp (hi.prodMap .id)) fun y h => y.1.2.2 ((congrArg _ (hτp _ _)).symm.trans h),
      fun w g => (h5 _).trans (hτp _ _), fun w g k => ?_, fun y hy => ?_, fun w g => ?_⟩
    · exact Φ.symm_apply_eq.2 (by rw [h2, Φ.apply_symm_apply, hτe])
    · obtain ⟨⟨w, g⟩, hw⟩ := hτr (Φ y) (by rw [h1]; exact hy.1)
      refine ⟨(⟨w, w.2, ?_⟩, g), Φ.symm_apply_eq.2 hw⟩
      rw [← hτp w g, hw, h1]
      exact hy.2
    · rw [mem_ofPred, Φ.apply_symm_apply, h5, hτp]
      exact (and_iff_left w.2.2).trans (hτQ _ _)

/-- Off `x₀` the bundle that changes over `x₀` is isomorphic to the given one. -/
theorem isBundleDataMap_glueAt (h1 : ∀ q, P.proj (Φ q) = P'.proj q)
    (h2 : ∀ (g : SO3) q, Φ (op g • q) = op g • Φ q)
    (h3 : ContinuousOn Φ (P'.proj ⁻¹' {b | b.proj = x₀}ᶜ))
    (h4 : ContinuousOn Φ.symm (P.proj ⁻¹' {b | b.proj = x₀}ᶜ)) {Q : Set P.E} {Q' : Set P'.E}
    (hQ' : Q' = {q | Φ q ∈ Q ∧ (P'.proj q).proj ≠ x₀}) :
    IsBundleDataMap P' Q' P Q {x₀}ᶜ id Φ ∧ IsBundleDataMap P Q P' Q' {x₀}ᶜ id Φ.symm := by
  subst hQ'
  have h5 : ∀ q, P'.proj (Φ.symm q) = P.proj q := fun q => by rw [← h1, Φ.apply_symm_apply]
  refine ⟨⟨h3, fun g q _ => h2 g q, fun q _ => congrArg _ (h1 q), fun q q' _ _ h => Φ.injective h,
    fun q hq _ => (and_iff_left hq).symm⟩, h4, fun g q _ => ?_, fun q _ => congrArg _ (h5 q),
    fun q q' _ _ h => Φ.symm.injective h, fun q hq _ => ?_⟩
  · exact Φ.symm_apply_eq.2 (by rw [h2, Φ.apply_symm_apply])
  · rw [mem_ofPred, Φ.apply_symm_apply, h5]
    exact and_iff_left hq

end ComplementaryLemmas
