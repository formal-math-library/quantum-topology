/-
Double points of generic families of closed curves on a manifold are finite in number.
-/
import Canon.Lemmas.Diagram.DoublePoints
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Finiteness of the double points of a generic family of closed curves on a manifold

The version on a Hausdorff manifold of `Diagram.finite_doublePoints`: finitely many periodic
curves of class `C¹` with nowhere vanishing velocity, any two distinct parameter points with the
same image having linearly independent velocities, pass twice through only finitely many points
(`Diagram.finite_doublePoints_of_contMDiff`).  Near a pair of parameters the curves are read in a
chart of the manifold around the common image, and the statement for curves in a normed space is
applied there.
-/

open scoped Manifold ContDiff
open Set Filter Topology

namespace Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A curve of class `C¹` on a manifold, read in the chart around its point at the parameter
`s₀`, has a strict derivative at `s₀`: the value of its manifold derivative on the unit vector of
the line. -/
theorem hasStrictDerivAt_extChartAt_comp {f : ℝ → F} {s₀ : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) J 1 f s₀) :
    HasStrictDerivAt (fun s => extChartAt J (f s₀) (f s))
      (mfderiv 𝓘(ℝ, ℝ) J f s₀ (1 : ℝ) : E) s₀ := by
  have h1 := (contMDiffAt_iff.1 hf).2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, ModelWithCorners.range_eq_univ, id_eq, contDiffWithinAt_univ] at h1
  have h2 := h1.hasStrictDerivAt one_ne_zero
  have h3 : (mfderiv 𝓘(ℝ, ℝ) J f s₀ (1 : ℝ) : E) = deriv (extChartAt J (f s₀) ∘ f) s₀ := by
    rw [(hf.mdifferentiableAt one_ne_zero).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, ModelWithCorners.range_eq_univ, id_eq,
      fderivWithin_univ]
    rfl
  rw [h3]
  exact h2

variable {ι : Type*}

/-- Near any pair of parameters, there is at most one pair of distinct parameter points at which
the `i`-th and the `j`-th curve of a generic family of periodic curves on a Hausdorff manifold
meet. -/
theorem exists_nhds_subsingleton_doubleParams_of_contMDiff [T2Space F] {f : ι → ℝ → F} {T : ℝ}
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J 1 (f i)) (hper : ∀ i, Function.Periodic (f i) T)
    (hd : ∀ i t, mfderiv 𝓘(ℝ, ℝ) J (f i) t ≠ 0)
    (htr : ∀ i j s t, f i s = f j t → ¬ (i = j ∧ ∃ k : ℤ, s - t = k * T) →
      LinearIndependent ℝ (![mfderiv 𝓘(ℝ, ℝ) J (f i) s (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) J (f j) t (1 : ℝ)] : Fin 2 → E)) (i j : ι) (z₀ : ℝ × ℝ) :
    ∃ U ∈ 𝓝 z₀, (U ∩ {z : ℝ × ℝ | f i z.1 = f j z.2 ∧
      ¬ (i = j ∧ ∃ k : ℤ, z.1 - z.2 = k * T)}).Subsingleton := by
  obtain ⟨s₀, t₀⟩ := z₀
  by_cases heq : f i s₀ = f j t₀
  · by_cases hsame : i = j ∧ ∃ k : ℤ, s₀ - t₀ = k * T
    · obtain ⟨rfl, k, hk⟩ := hsame
      have hne : (mfderiv 𝓘(ℝ, ℝ) J (f i) s₀ (1 : ℝ) : E) ≠ 0 := fun h0 =>
        hd i s₀ (ContinuousLinearMap.ext_ring h0)
      obtain ⟨V, hV, hVinj⟩ := exists_nhds_injOn_of_deriv_ne_zero
        (hasStrictDerivAt_extChartAt_comp ((hf i).contMDiffAt (x := s₀))) hne
      have hcont : Continuous fun z : ℝ × ℝ => (z.1, z.2 + k * T) := by fun_prop
      have hU : (fun z : ℝ × ℝ => (z.1, z.2 + k * T)) ⁻¹' (V ×ˢ V) ∈ 𝓝 (s₀, t₀) := by
        refine hcont.continuousAt.preimage_mem_nhds ?_
        have h1 : t₀ + k * T = s₀ := by linarith
        simp only [h1]
        exact prod_mem_nhds hV hV
      refine ⟨_, hU, ?_⟩
      rintro z ⟨hz, hz1, hz2⟩
      exfalso
      apply hz2
      refine ⟨rfl, k, ?_⟩
      have h2 : f i z.1 = f i (z.2 + k * T) := by
        rw [hz1]
        exact ((hper i).int_mul k z.2).symm
      have h3 := hVinj hz.1 hz.2 (congrArg (extChartAt J (f i s₀)) h2)
      linarith
    · have hj := hasStrictDerivAt_extChartAt_comp ((hf j).contMDiffAt (x := t₀))
      rw [← heq] at hj
      obtain ⟨U, hU, hUs⟩ := exists_nhds_subsingleton_of_linearIndependent
        (hasStrictDerivAt_extChartAt_comp ((hf i).contMDiffAt (x := s₀))) hj
        (htr i j s₀ t₀ heq hsame)
      exact ⟨U, hU, fun z hz w hw => hUs z hz.1 w hw.1
        (congrArg (extChartAt J (f i s₀)) hz.2.1) (congrArg (extChartAt J (f i s₀)) hw.2.1)⟩
  · have hcont : Continuous fun z : ℝ × ℝ => (f i z.1, f j z.2) :=
      ((hf i).continuous.comp continuous_fst).prodMk ((hf j).continuous.comp continuous_snd)
    have hopen : IsOpen {z : ℝ × ℝ | f i z.1 ≠ f j z.2} :=
      isOpen_ne_fun (hcont.fst) (hcont.snd)
    refine ⟨_, hopen.mem_nhds heq, ?_⟩
    rintro z ⟨hz, hz1, -⟩
    exact absurd hz1 hz

/-- **Finiteness of double points on a manifold.**  Let `f i : ℝ → F`, for `i` in a finite index
set, be curves of class `C¹` on a Hausdorff manifold, periodic with the same period `T > 0`,
whose velocities vanish nowhere, and such that two distinct parameter points (two parameters on
different curves, or two parameters of one curve that do not differ by a multiple of `T`) with
the same image always have linearly independent velocities there.  Then only finitely many
points of `F` are the common image of two distinct parameter points. -/
theorem finite_doublePoints_of_contMDiff [T2Space F] [Finite ι] {f : ι → ℝ → F} {T : ℝ}
    (hT : 0 < T) (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J 1 (f i))
    (hper : ∀ i, Function.Periodic (f i) T) (hd : ∀ i t, mfderiv 𝓘(ℝ, ℝ) J (f i) t ≠ 0)
    (htr : ∀ i j s t, f i s = f j t → ¬ (i = j ∧ ∃ k : ℤ, s - t = k * T) →
      LinearIndependent ℝ (![mfderiv 𝓘(ℝ, ℝ) J (f i) s (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) J (f j) t (1 : ℝ)] : Fin 2 → E)) :
    {p | ∃ i j s t, f i s = p ∧ f j t = p ∧ ¬ (i = j ∧ ∃ k : ℤ, s - t = k * T)}.Finite := by
  set A : ι → ι → Set (ℝ × ℝ) := fun i j => {z : ℝ × ℝ | f i z.1 = f j z.2 ∧
      ¬ (i = j ∧ ∃ k : ℤ, z.1 - z.2 = k * T)} with hA
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  have hfin : ∀ i j, ((Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) ∩ A i j).Finite := by
    intro i j
    choose U hU hUs using exists_nhds_subsingleton_doubleParams_of_contMDiff hf hper hd htr i j
    obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover U (fun z _ => hU z)
    refine ((t.finite_toSet).biUnion fun z _ => (hUs z).finite).subset ?_
    rintro z ⟨hzK, hzA⟩
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hzK)
    exact mem_iUnion₂.2 ⟨w, hw, hzw, hzA⟩
  have hfin' : (⋃ i, ⋃ j, (fun z : ℝ × ℝ => f i z.1) ''
      ((Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) ∩ A i j)).Finite :=
    finite_iUnion fun i => finite_iUnion fun j => (hfin i j).image _
  refine hfin'.subset ?_
  rintro p ⟨i, j, s, t, hs, ht, hne⟩
  refine mem_iUnion.2 ⟨i, mem_iUnion.2
    ⟨j, (toIcoMod hT 0 s, toIcoMod hT 0 t), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · have := toIcoMod_mem_Ico hT 0 s
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  · have := toIcoMod_mem_Ico hT 0 t
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  · show f i (toIcoMod hT 0 s) = f j (toIcoMod hT 0 t)
    rw [← self_sub_toIcoDiv_zsmul hT 0 s, ← self_sub_toIcoDiv_zsmul hT 0 t,
      (hper i).sub_zsmul_eq, (hper j).sub_zsmul_eq, hs, ht]
  · rintro ⟨hij, k, hk⟩
    apply hne
    refine ⟨hij, k + toIcoDiv hT 0 s - toIcoDiv hT 0 t, ?_⟩
    have h1 := self_sub_toIcoDiv_zsmul hT 0 s
    have h2 := self_sub_toIcoDiv_zsmul hT 0 t
    simp only [zsmul_eq_mul] at h1 h2
    have hk' : toIcoMod hT 0 s - toIcoMod hT 0 t = k * T := hk
    push_cast
    linarith
  · show f i (toIcoMod hT 0 s) = p
    rw [← self_sub_toIcoDiv_zsmul hT 0 s, (hper i).sub_zsmul_eq, hs]

end Diagram
