/-
Generic parameters for a family of Fredholm equations between Banach spaces.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FloerAnalysis.SS.CriticalValues
import Canon.Lemmas.FloerAnalysis.SS.ParametrisedLinear
import Canon.Lemmas.FloerAnalysis.SS.Residual
import Canon.Lemmas.FloerAnalysis.SS.Straightening
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.GDelta.Basic

/-!
# Parametrised transversality

Let `F` be a smooth map from an open subset of `X × P` to `Z`, all three Banach spaces, whose
derivative at each zero is onto and restricts on `X` to a Fredholm operator.  The zeros form a
universal space; its projection to `P` is Fredholm, and the parameters `p` for which every zero of
`F (·, p)` is regular contain a dense `G_δ`.

## Main results

* `ParametrisedTransversality.exists_nhds_singular_parameters`: near a zero the parameters with a
  singular zero form a closed set without interior.
* `ParametrisedTransversality.exists_isGδ_dense_regular_parameters`: regular parameters are
  generic.
-/

open Set Filter Topology Function
open scoped ContDiff
open FloerAnalysis

namespace ParametrisedTransversality

variable {X P Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

section Chart

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

omit [CompleteSpace X] [CompleteSpace P] [CompleteSpace Z] in
/-- In coordinates in which `F` is the first projection, the derivative of the parameter along
the zeros is the projection of the kernel of the derivative of `F` to the parameters. -/
theorem exists_kernelEquiv_fderiv {F : X × P → Z}
    (Φ : OpenPartialHomeomorph (X × P) (Z × K)) (hΦc : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦs : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hfst : ∀ z ∈ Φ.source, (Φ z).1 = F z)
    {κ : K} (hκ : ((0 : Z), κ) ∈ Φ.target) :
    ∃ e : K ≃L[ℝ] (fderiv ℝ F (Φ.symm (0, κ))).ker,
      fderiv ℝ (fun κ => (Φ.symm (0, κ)).2) κ =
        ((ContinuousLinearMap.snd ℝ X P).comp (fderiv ℝ F (Φ.symm (0, κ))).ker.subtypeL).comp
          (e : K →L[ℝ] (fderiv ℝ F (Φ.symm (0, κ))).ker) := by
  have hz := Φ.map_target hκ
  set z := Φ.symm (0, κ) with hzdef
  set p : Z × K := ((0 : Z), κ) with hp
  have hS : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm p) p :=
    ((hΦs.contDiffAt (Φ.open_target.mem_nhds hκ)).differentiableAt (by simp)).hasFDerivAt
  have hT : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
    ((hΦc.contDiffAt (Φ.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hΦz : Φ z = p := Φ.right_inv hκ
  set S := fderiv ℝ Φ.symm p
  set T := fderiv ℝ Φ z
  have hTS : T.comp S = ContinuousLinearMap.id ℝ (Z × K) := by
    refine (hT.comp p hS).unique ((hasFDerivAt_id p).congr_of_eventuallyEq ?_)
    filter_upwards [Φ.open_target.mem_nhds hκ] with q hq
    simpa using Φ.right_inv hq
  have hST : S.comp T = ContinuousLinearMap.id ℝ (X × P) := by
    refine ((hΦz.symm ▸ hS : HasFDerivAt Φ.symm S (Φ z)).comp z hT).unique
      ((hasFDerivAt_id z).congr_of_eventuallyEq ?_)
    filter_upwards [Φ.open_source.mem_nhds hz] with q hq
    simpa using Φ.left_inv hq
  have hFT : (ContinuousLinearMap.fst ℝ Z K).comp T = fderiv ℝ F z := by
    refine ((hasFDerivAt_fst.comp z hT).congr_of_eventuallyEq ?_).fderiv.symm
    filter_upwards [Φ.open_source.mem_nhds hz] with q hq
    exact (hfst q hq).symm
  have hFd : ∀ v, fderiv ℝ F z v = (T v).1 := fun v => by rw [← hFT]; rfl
  have hTS' : ∀ v, T (S v) = v := fun v => by
    simpa using congrArg (fun A : Z × K →L[ℝ] Z × K => A v) hTS
  have hST' : ∀ v, S (T v) = v := fun v => by
    simpa using congrArg (fun A : X × P →L[ℝ] X × P => A v) hST
  have hgd : fderiv ℝ (fun κ => (Φ.symm (0, κ)).2) κ =
      ((ContinuousLinearMap.snd ℝ X P).comp S).comp (ContinuousLinearMap.inr ℝ Z K) :=
    ((hasFDerivAt_snd.comp p hS).comp κ (hasFDerivAt_prodMk_right (0 : Z) κ)).fderiv
  have hmem : ∀ δ : K, S.comp (ContinuousLinearMap.inr ℝ Z K) δ ∈ (fderiv ℝ F z).ker :=
    fun δ => by
      change fderiv ℝ F z (S (0, δ)) = 0
      rw [hFd, hTS']
  refine ⟨ContinuousLinearEquiv.equivOfInverse
    ((S.comp (ContinuousLinearMap.inr ℝ Z K)).codRestrict _ hmem)
    (((ContinuousLinearMap.snd ℝ Z K).comp T).comp (fderiv ℝ F z).ker.subtypeL) ?_ ?_, ?_⟩
  · intro δ
    change (T (S (0, δ))).2 = δ
    rw [hTS']
  · intro v
    refine Subtype.ext ?_
    change S (0, (T v.1).2) = v.1
    have h : (T v.1).1 = 0 := (hFd v.1).symm.trans v.2
    rw [← h, Prod.mk.eta, hST']
  · rw [hgd]
    rfl

end Chart


/-- **Singular parameters near a zero.**  If the derivative of `F` at a zero `z₀` is onto and its
part along `X` is Fredholm, then `z₀` has a neighbourhood on which the parameters carrying a
singular zero form a closed set without interior. -/
theorem exists_nhds_singular_parameters {U : Set (X × P)} (hU : IsOpen U) {F : X × P → Z}
    (hF : ContDiffOn ℝ ∞ F U) {z₀ : X × P} (hz₀ : z₀ ∈ U) (hF₀ : F z₀ = 0)
    (hsurj : Surjective (fderiv ℝ F z₀))
    (hD : ((fderiv ℝ F z₀).comp (.inl ℝ X P)).IsFredholm) :
    ∃ N ∈ 𝓝 z₀,
      IsClosed (Prod.snd '' (N ∩ {z | F z = 0 ∧
        ¬ Surjective ((fderiv ℝ F z).comp (.inl ℝ X P))})) ∧
      interior (Prod.snd '' (N ∩ {z | F z = 0 ∧
        ¬ Surjective ((fderiv ℝ F z).comp (.inl ℝ X P))})) = ∅ := by
  obtain ⟨Φ, hz₀Φ, hsub, hΦc, hΦs, hfst, hΦz₀, honto⟩ := exists_straightening (r := ∞) (by simp)
    hU hF hz₀ (LinearMap.range_eq_top.2 hsurj)
    (closedComplemented_ker_of_isFredholm_inl _ hsurj hD)
  have : CompleteSpace (fderiv ℝ F z₀).ker :=
    (fderiv ℝ F z₀).isClosed_ker.completeSpace_coe
  set O : Set (fderiv ℝ F z₀).ker := {κ | ((0 : Z), κ) ∈ Φ.target}
  have hO : IsOpen O := Φ.open_target.preimage (by fun_prop)
  set g : (fderiv ℝ F z₀).ker → P := fun κ => (Φ.symm (0, κ)).2 with hgdef
  have hg : ContDiffOn ℝ ∞ g O := (contDiff_snd.comp_contDiffOn hΦs).comp
    (contDiff_prodMk_right (0 : Z)).contDiffOn fun κ hκ => hκ
  have hΦ₀ : Φ z₀ = (0, 0) := by rw [hΦz₀, hF₀]
  have h₀O : (0 : (fderiv ℝ F z₀).ker) ∈ O := by
    show ((0 : Z), (0 : (fderiv ℝ F z₀).ker)) ∈ Φ.target
    rw [← hΦ₀]
    exact Φ.map_source hz₀Φ
  have hback₀ : Φ.symm (0, 0) = z₀ := by rw [← hΦ₀, Φ.left_inv hz₀Φ]
  have hiff : ∀ κ ∈ O, (Surjective (fderiv ℝ g κ) ↔
      Surjective ((fderiv ℝ F (Φ.symm (0, κ))).comp (.inl ℝ X P))) := by
    intro κ hκ
    obtain ⟨e, he⟩ := exists_kernelEquiv_fderiv Φ hΦc hΦs hfst hκ
    rw [← surjective_paramProjection_iff _ (honto _ (Φ.map_target hκ)), hgdef, he,
      ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, e.surjective.of_comp_iff]
  -- the projection at `z₀` is Fredholm
  have hgT : (fderiv ℝ g 0).IsFredholm := by
    obtain ⟨e, he⟩ := exists_kernelEquiv_fderiv Φ hΦc hΦs hfst h₀O
    rw [hgdef, he]
    have hD' : ((fderiv ℝ F (Φ.symm (0, 0))).comp (.inl ℝ X P)).IsFredholm := by
      rwa [hback₀]
    have h := (isFredholm_equiv_comp (isFredholm_paramProjection _ hD') e
      (ContinuousLinearEquiv.refl ℝ P)).1
    simpa using h
  obtain ⟨k, hk1, hk⟩ : ∃ k : ℕ, 1 ≤ k ∧
      (fderiv ℝ g 0).toLinearMap.index < (k : ℤ) :=
    ⟨(fderiv ℝ g 0).toLinearMap.index.toNat + 1, by omega, by omega⟩
  obtain ⟨N', hN', hN'O, hcl, hint⟩ := exists_nhds_critical_values hO hk1
    (hg.of_le (WithTop.coe_le_coe.2 le_top)) h₀O hgT hk
  refine ⟨Φ.source ∩ Φ ⁻¹' (Prod.snd ⁻¹' N'), Filter.inter_mem (Φ.open_source.mem_nhds hz₀Φ)
    ((Φ.continuousAt hz₀Φ).preimage_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      (by rw [hΦ₀]; exact hN'))), ?_⟩
  suffices heq : Prod.snd '' ((Φ.source ∩ Φ ⁻¹' (Prod.snd ⁻¹' N')) ∩
      {z | F z = 0 ∧ ¬ Surjective ((fderiv ℝ F z).comp (.inl ℝ X P))}) =
      g '' (N' ∩ {κ | ¬ Surjective (fderiv ℝ g κ)}) by
    rw [heq]
    exact ⟨hcl, hint⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, ⟨⟨hzs, hzN⟩, hz0, hzD⟩, rfl⟩
    have hz : Φ z = (0, (Φ z).2) := Prod.ext ((hfst z hzs).trans hz0) rfl
    have hback : Φ.symm (0, (Φ z).2) = z := by rw [← hz, Φ.left_inv hzs]
    exact ⟨(Φ z).2, ⟨hzN, fun h => hzD (hback ▸ (hiff _ (hN'O hzN)).1 h)⟩,
      congrArg Prod.snd hback⟩
  · rintro _ ⟨κ, ⟨hκN, hκ⟩, rfl⟩
    have hκO : κ ∈ O := hN'O hκN
    refine ⟨Φ.symm (0, κ), ⟨⟨Φ.map_target hκO, ?_⟩, ?_, fun h => hκ ((hiff κ hκO).2 h)⟩, rfl⟩
    · show (Φ (Φ.symm (0, κ))).2 ∈ N'
      rw [Φ.right_inv hκO]
      exact hκN
    · rw [← hfst _ (Φ.map_target hκO), Φ.right_inv hκO]

/-- **Parametrised transversality.**  If at each zero in `U` the derivative of `F` is onto and its
part along `X` is Fredholm, then for a dense `G_δ` of parameters `p` every zero of `F (·, p)` in
`U` is regular. -/
theorem exists_isGδ_dense_regular_parameters [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace.SeparableSpace P] {U : Set (X × P)} (hU : IsOpen U) {F : X × P → Z}
    (hF : ContDiffOn ℝ ∞ F U) (hsurj : ∀ z ∈ U, F z = 0 → Surjective (fderiv ℝ F z))
    (hD : ∀ z ∈ U, F z = 0 → ((fderiv ℝ F z).comp (.inl ℝ X P)).IsFredholm) :
    ∃ G : Set P, IsGδ G ∧ Dense G ∧ ∀ p ∈ G, ∀ x : X, (x, p) ∈ U → F (x, p) = 0 →
      Surjective ((fderiv ℝ F (x, p)).comp (.inl ℝ X P)) := by
  have : SecondCountableTopology (X × P) := UniformSpace.secondCountable_of_separable (X × P)
  obtain ⟨S, hSc, hSo, hSd, hSsub⟩ := exists_dense_sInter_subset_compl_image
    (f := (Prod.snd : X × P → P)) (U := U)
    (C := {z | F z = 0 ∧ ¬ Surjective ((fderiv ℝ F z).comp (.inl ℝ X P))}) fun a ha => by
      by_cases h : F a = 0
      · exact exists_nhds_singular_parameters hU hF ha h (hsurj a ha h) (hD a ha h)
      · refine ⟨U ∩ F ⁻¹' {0}ᶜ, Filter.inter_mem (hU.mem_nhds ha)
          ((hF.continuousOn.continuousAt (hU.mem_nhds ha)).preimage_mem_nhds
            (isOpen_compl_singleton.mem_nhds h)), ?_⟩
        have hempty : (U ∩ F ⁻¹' {0}ᶜ) ∩
            {z | F z = 0 ∧ ¬ Surjective ((fderiv ℝ F z).comp (.inl ℝ X P))} = ∅ :=
          eq_empty_of_forall_notMem fun z hz => hz.1.2 hz.2.1
        rw [hempty, image_empty, interior_empty]
        exact ⟨isClosed_empty, rfl⟩
  exact ⟨⋂₀ S, ⟨S, hSo, hSc, rfl⟩, hSd, fun p hp x hx h0 =>
    by_contra fun hns => hSsub hp ⟨(x, p), ⟨hx, h0, hns⟩, rfl⟩⟩

end ParametrisedTransversality
