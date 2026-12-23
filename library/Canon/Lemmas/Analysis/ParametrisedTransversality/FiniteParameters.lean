/-
Finitely many directions of perturbation make the solutions in a compact piece regular.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.Generic
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Transversality with finitely many parameters

Let `F` be a smooth equation between Banach spaces with Fredholm derivative at its zeros and `b`
a linear map from some space `Q` of perturbations.  If on a piece `K` the zeros of `F + b q` are
compact for small `q` in each finite dimensional family, and no functional kills both the range
of the derivative and all perturbations at a zero in `K`, then arbitrarily small combinations of
finitely many perturbations make all zeros in `K` regular.  No topology on `Q` is used.

## Main results

* `ParametrisedTransversality.exists_finite_directions`: finitely many directions suffice at all
  zeros in the piece.
* `ParametrisedTransversality.exists_small_regular_combination`: small regular combinations.
-/

open Set Filter Topology Function
open scoped ContDiff

namespace ParametrisedTransversality

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {Q : Type*} [AddCommGroup Q] [Module ℝ Q]

/-- The combinations of the perturbations `q i`, as a map to `Z`. -/
noncomputable def combination {ι : Type*} [Fintype ι] (b : Q →ₗ[ℝ] Z) (q : ι → Q) :
    (ι → ℝ) →L[ℝ] Z :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (b (q i))

omit [CompleteSpace Z] in
/-- The value of a combination. -/
theorem combination_apply {ι : Type*} [Fintype ι] (b : Q →ₗ[ℝ] Z) (q : ι → Q) (t : ι → ℝ) :
    combination b q t = b (∑ i, t i • q i) := by
  simp [combination]

omit [CompleteSpace X] [CompleteSpace Z] in
/-- The derivative of the perturbed equation in the variable and in finitely many parameters. -/
theorem hasFDerivAt_add_combination {U : Set X} (hU : IsOpen U) {F : X → Z}
    (hF : ContDiffOn ℝ ∞ F U) {ι : Type*} [Fintype ι] (b : Q →ₗ[ℝ] Z) (q : ι → Q)
    {z : X × (ι → ℝ)} (hz : z.1 ∈ U) :
    HasFDerivAt (fun z : X × (ι → ℝ) => F z.1 + combination b q z.2)
      ((fderiv ℝ F z.1).comp (ContinuousLinearMap.fst ℝ X (ι → ℝ)) +
        (combination b q).comp (ContinuousLinearMap.snd ℝ X (ι → ℝ))) z :=
  (((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z
    hasFDerivAt_fst).add ((combination b q).hasFDerivAt.comp z hasFDerivAt_snd)

omit [CompleteSpace X] [CompleteSpace Z] in
/-- The part along `X` of that derivative is the derivative of the equation. -/
theorem comp_inl_derivative {ι : Type*} [Fintype ι] (D : X →L[ℝ] Z) (C : (ι → ℝ) →L[ℝ] Z) :
    (D.comp (ContinuousLinearMap.fst ℝ X (ι → ℝ)) +
      C.comp (ContinuousLinearMap.snd ℝ X (ι → ℝ))).comp
      (.inl ℝ X (ι → ℝ)) = D := by
  ext x
  simp

omit [CompleteSpace X] [CompleteSpace Z] in
/-- Finitely many perturbations make one zero regular in the family. -/
theorem exists_directions_at {D : X →L[ℝ] Z} (hD : D.IsFredholm) (b : Q →ₗ[ℝ] Z)
    (h : ∀ f : StrongDual ℝ Z, (∀ x, f (D x) = 0) → (∀ q, f (b q) = 0) → f = 0) :
    ∃ s : Finset Q, D.range ⊔ Submodule.span ℝ (b '' s) = ⊤ := by
  classical
  have : FiniteDimensional ℝ (Z ⧸ D.range) := hD.finite_coker
  have : IsClosed (D.range : Set Z) := hD.isClosed_range
  set W : Submodule ℝ (Z ⧸ D.range) := Submodule.map D.range.mkQ (LinearMap.range b)
  have hWc : IsClosed (W : Set (Z ⧸ D.range)) := Submodule.closed_of_finiteDimensional _
  have hclosed : IsClosed ((D.range ⊔ LinearMap.range b : Submodule ℝ Z) : Set Z) := by
    rw [← Submodule.ker_mkQ D.range, sup_comm, ← Submodule.comap_map_eq]
    exact hWc.preimage continuous_quot_mk
  have htop : D.range ⊔ LinearMap.range b = ⊤ := by
    by_contra hne
    obtain ⟨z, hz⟩ : ∃ z, z ∉ D.range ⊔ LinearMap.range b := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.2 fun z _ => hall z)
    obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed
      (D.range ⊔ LinearMap.range b).convex hclosed hz
    have h0 : ∀ y ∈ D.range ⊔ LinearMap.range b, f y = 0 := fun y hy => by
      by_contra hne'
      have h' := hf ((u / f y) • y) (Submodule.smul_mem _ _ hy)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne'] at h'
      exact lt_irrefl _ h'
    have hf0 := h f (fun x => h0 _ (le_sup_left (α := Submodule ℝ Z) ⟨x, rfl⟩))
      fun q => h0 _ (le_sup_right (α := Submodule ℝ Z) ⟨q, rfl⟩)
    have h1 := hf 0 (Submodule.zero_mem _)
    simp only [hf0, zero_apply] at h1 hu
    exact lt_irrefl _ (hu.trans h1)
  obtain ⟨t, htW⟩ := IsNoetherian.noetherian W
  have hlift : ∀ w : t, ∃ q, D.range.mkQ (b q) = w := fun w => by
    obtain ⟨z, ⟨q, rfl⟩, hz⟩ : (w : Z ⧸ D.range) ∈ W := htW ▸ Submodule.subset_span w.2
    exact ⟨q, hz⟩
  choose q hq using hlift
  refine ⟨(Finset.univ.image q), eq_top_iff.2 fun z _ => ?_⟩
  have hz : D.range.mkQ z ∈ W := by
    have : z ∈ D.range ⊔ LinearMap.range b := htop ▸ trivial
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 this
    refine ⟨w, hw, ?_⟩
    rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hy,
      zero_add]
  rw [← htW] at hz
  have hmap : D.range.mkQ z ∈
      Submodule.map D.range.mkQ (Submodule.span ℝ (b '' (Finset.univ.image q : Set Q))) := by
    refine Submodule.span_le.2 (fun w hw => ?_) hz
    refine ⟨b (q ⟨w, hw⟩), Submodule.subset_span ⟨_, by simp, rfl⟩, hq ⟨w, hw⟩⟩
  have h2 : z ∈ Submodule.comap D.range.mkQ
      (Submodule.map D.range.mkQ (Submodule.span ℝ (b '' (Finset.univ.image q : Set Q)))) := hmap
  rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_comm] at h2
  exact h2

/-- **Finitely many directions.**  If the zeros in `K` form a compact set and at each of them no
functional kills the derivative and all perturbations, finitely many perturbations make the
derivative of the family onto near all of them. -/
theorem exists_finite_directions {U : Set X} (hU : IsOpen U) {F : X → Z}
    (hF : ContDiffOn ℝ ∞ F U) (b : Q →ₗ[ℝ] Z) {S : Set X} (hS : IsCompact S) (hSU : S ⊆ U)
    (hfred : ∀ x ∈ S, (fderiv ℝ F x).IsFredholm)
    (hdual : ∀ x ∈ S, ∀ f : StrongDual ℝ Z, (∀ v, f (fderiv ℝ F x v) = 0) →
      (∀ q, f (b q) = 0) → f = 0) :
    ∃ s : Finset Q, ∀ x ∈ S, Surjective ((fderiv ℝ F x).comp (ContinuousLinearMap.fst ℝ X (s → ℝ)) +
      (combination b fun i : s => (i : Q)).comp (ContinuousLinearMap.snd ℝ X (s → ℝ))) := by
  classical
  choose! s hs using fun x (hx : x ∈ S) => exists_directions_at (hfred x hx) b (hdual x hx)
  have hsurj : ∀ x ∈ S, ∀ t : Finset Q, s x ⊆ t →
      Surjective ((fderiv ℝ F x).comp (ContinuousLinearMap.fst ℝ X (t → ℝ)) +
        (combination b fun i : t => (i : Q)).comp (ContinuousLinearMap.snd ℝ X (t → ℝ))) := by
    intro x hx t hst z
    have hz : z ∈ (fderiv ℝ F x).range ⊔ Submodule.span ℝ (b '' s x) := (hs x hx) ▸ trivial
    obtain ⟨_, ⟨v, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
    have hw' : w ∈ (combination b fun i : t => (i : Q)).range := by
      refine Submodule.span_le.2 ?_ hw
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨Pi.single ⟨q, hst hq⟩ 1, by simp [combination_apply, Pi.single_apply]⟩
    obtain ⟨u, hu⟩ := hw'
    exact ⟨(v, u), congrArg (fderiv ℝ F x v + ·) hu⟩
  have hopen : ∀ x ∈ S, {y | Surjective ((fderiv ℝ F y).comp
      (ContinuousLinearMap.fst ℝ X (s x → ℝ)) +
        (combination b fun i : s x => (i : Q)).comp (ContinuousLinearMap.snd ℝ X (s x → ℝ)))} ∈
      𝓝 x := by
    intro x hx
    have hc : ContinuousAt (fun y => (fderiv ℝ F y).comp (ContinuousLinearMap.fst ℝ X (s x → ℝ)) +
        (combination b fun i : s x => (i : Q)).comp (ContinuousLinearMap.snd ℝ X (s x → ℝ))) x :=
      (((ContinuousLinearMap.compL ℝ (X × (s x → ℝ)) X Z).flip
        (ContinuousLinearMap.fst ℝ X (s x → ℝ))).continuous.continuousAt.comp
        ((hF.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
          (hU.mem_nhds (hSU hx)))).add continuousAt_const
    refine hc.eventually (FloerAnalysis.eventually_surjective_of_closedComplemented
      (hsurj x hx (s x) subset_rfl) (FloerAnalysis.closedComplemented_ker_of_isFredholm_inl _
        (hsurj x hx (s x) subset_rfl) ?_))
    rw [comp_inl_derivative]
    exact hfred x hx
  obtain ⟨t, htS, hcover⟩ := hS.elim_nhds_subcover _ hopen
  refine ⟨t.biUnion s, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hx)
  intro z
  obtain ⟨⟨v, u⟩, hvu⟩ := hxy z
  have hsub : s y ⊆ t.biUnion s := Finset.subset_biUnion_of_mem s hy
  obtain ⟨u', hu'⟩ : (combination b fun i : s y => (i : Q)) u ∈
      (combination b fun i : (t.biUnion s) => (i : Q)).range := by
    rw [combination_apply, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ ⟨Pi.single ⟨i, hsub i.2⟩ 1, by
      simp [combination_apply, Pi.single_apply]⟩
  exact ⟨(v, u'), (congrArg (fderiv ℝ F x v + ·) hu').trans hvu⟩

/-- **Small regular combinations.**  If on the piece `K` the zeros over convergent parameters of
every finite family subconverge, finitely many perturbations have arbitrarily small combinations
for which all zeros in `K` are regular. -/
theorem exists_small_regular_combination [TopologicalSpace.SeparableSpace X] {U : Set X}
    (hU : IsOpen U) {F : X → Z} (hF : ContDiffOn ℝ ∞ F U)
    (hfred : ∀ x ∈ U, (fderiv ℝ F x).IsFredholm) (b : Q →ₗ[ℝ] Z) {K : Set X} (hKU : K ⊆ U)
    (hK : ∀ (s : Finset Q) (x : ℕ → X) (t : ℕ → s → ℝ) (t₀ : s → ℝ),
      (∀ n, x n ∈ K ∧ F (x n) + b (∑ i, t n i • (i : Q)) = 0) → Tendsto t atTop (𝓝 t₀) →
        ∃ (φ : ℕ → ℕ) (x₀ : X), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 x₀) ∧ x₀ ∈ K)
    (hdual : ∀ x ∈ K, F x = 0 → ∀ f : StrongDual ℝ Z, (∀ v, f (fderiv ℝ F x v) = 0) →
      (∀ q, f (b q) = 0) → f = 0) :
    ∃ s : Finset Q, ∀ ε > (0 : ℝ), ∃ t : s → ℝ, ‖t‖ < ε ∧ ∀ x ∈ K,
      F x + b (∑ i, t i • (i : Q)) = 0 → Surjective (fderiv ℝ F x) := by
  classical
  have hS : IsCompact {x | x ∈ K ∧ F x = 0} := by
    refine IsSeqCompact.isCompact fun x hx => ?_
    obtain ⟨φ, x₀, hφ, hlim, hx₀⟩ := hK ∅ x (fun _ => 0) 0
      (fun n => ⟨(hx n).1, by simp [(hx n).2]⟩) tendsto_const_nhds
    refine ⟨x₀, ⟨hx₀, ?_⟩, φ, hφ, hlim⟩
    exact tendsto_nhds_unique ((hF.continuousOn.continuousAt (hU.mem_nhds (hKU hx₀))).tendsto.comp
      hlim) (tendsto_const_nhds.congr fun n => ((hx (φ n)).2).symm)
  obtain ⟨s, hs⟩ := exists_finite_directions hU hF b hS (fun x hx => hKU hx.1)
    (fun x hx => hfred x (hKU hx.1)) fun x hx => hdual x hx.1 hx.2
  set q : s → Q := fun i => (i : Q)
  set G : X × (s → ℝ) → Z := fun z => F z.1 + combination b q z.2
  have hGd : ∀ z : X × (s → ℝ), z.1 ∈ U → fderiv ℝ G z =
      (fderiv ℝ F z.1).comp (ContinuousLinearMap.fst ℝ X (s → ℝ)) +
        (combination b q).comp (ContinuousLinearMap.snd ℝ X (s → ℝ)) :=
    fun z hz => (hasFDerivAt_add_combination hU hF b q hz).fderiv
  have hUs : IsOpen (U ×ˢ (univ : Set (s → ℝ))) := hU.prod isOpen_univ
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ univ) :=
    (hF.comp contDiff_fst.contDiffOn fun z hz => hz.1).add
      ((combination b q).contDiff.comp contDiff_snd).contDiffOn
  -- where the derivative of the family is onto
  set W : Set (X × (s → ℝ)) := {z | z ∈ U ×ˢ univ ∧ Surjective (fderiv ℝ G z)}
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have hfz : ((fderiv ℝ G z).comp (.inl ℝ X (s → ℝ))).IsFredholm := by
      rw [hGd z hz.1.1, comp_inl_derivative]
      exact hfred z.1 hz.1.1
    exact Filter.inter_mem (hUs.mem_nhds hz.1)
      (((hG.continuousOn_fderiv_of_isOpen hUs (by simp)).continuousAt
          (hUs.mem_nhds hz.1)).eventually
        (FloerAnalysis.eventually_surjective_of_closedComplemented hz.2
          (FloerAnalysis.closedComplemented_ker_of_isFredholm_inl _ hz.2 hfz)))
  obtain ⟨R, -, hRd, hR⟩ := exists_isGδ_dense_regular_parameters hWo
    (hG.mono fun z hz => hz.1) (fun z hz _ => hz.2) fun z hz _ => by
      rw [hGd z hz.1.1, comp_inl_derivative]
      exact hfred z.1 hz.1.1
  -- for small parameters the zeros in the piece lie there
  have hsmall : ∀ᶠ t : s → ℝ in 𝓝 0, ∀ x ∈ K, G (x, t) = 0 → (x, t) ∈ W := by
    by_contra hns
    obtain ⟨t, ht, htK⟩ := exists_seq_forall_of_frequently (not_eventually.1 hns)
    simp only [not_forall] at htK
    choose x hxK hx0 hxW using htK
    obtain ⟨φ, x₀, hφ, hlim, hx₀⟩ := hK s x t 0
      (fun n => ⟨hxK n, by simpa [G, q, combination_apply] using hx0 n⟩) ht
    have hlim' : Tendsto (fun n => (x (φ n), t (φ n))) atTop (𝓝 (x₀, (0 : s → ℝ))) :=
      hlim.prodMk_nhds (ht.comp hφ.tendsto_atTop)
    have hF₀ : F x₀ = 0 := by
      have h0 : G (x₀, 0) = 0 := tendsto_nhds_unique
        ((hG.continuousOn.continuousAt (hUs.mem_nhds ⟨hKU hx₀, trivial⟩)).tendsto.comp hlim')
        (tendsto_const_nhds.congr fun n => (hx0 (φ n)).symm)
      simpa [G] using h0
    have hmem : (x₀, (0 : s → ℝ)) ∈ W := ⟨⟨hKU hx₀, trivial⟩, by
      rw [hGd _ (hKU hx₀)]
      exact hs x₀ ⟨hx₀, hF₀⟩⟩
    obtain ⟨n, hn⟩ := (hlim'.eventually (hWo.mem_nhds hmem)).exists
    exact hxW (φ n) hn
  refine ⟨s, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hsmall.and (Metric.ball_mem_nhds 0 hε))
  obtain ⟨t, ht, htR⟩ := Metric.dense_iff.1 hRd 0 δ hδ
  obtain ⟨hin, hlt⟩ := hball (Metric.mem_ball.1 ht)
  refine ⟨t, mem_ball_zero_iff.1 hlt, fun x hx h0 => ?_⟩
  have hG0 : G (x, t) = 0 := by simpa [G, q, combination_apply] using h0
  have h := hR t htR x (hin x hx hG0) hG0
  rwa [hGd _ (hKU hx), comp_inl_derivative] at h

end ParametrisedTransversality
