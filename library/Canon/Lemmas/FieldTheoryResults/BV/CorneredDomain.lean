/-
The homotopy formula on domains with corners.
-/
import Canon.Lemmas.Analysis.TranslationPrimitive

/-!
# Cornered domains

A cornered domain is a set of a vector space which near each of its points is, in smooth
coordinates, a convex set with interior points.  A form on the cylinder over such a domain, closed
over its interior, gives the homotopy formula: a form smooth on the whole domain has for its
derivative on the interior the difference of the slices at the times one and zero, and it vanishes
on the vectors on which at all times the given form with the time direction first does.

## Main definitions

* `FieldTheoryResults.BV.IsCornered`: the domains.

## Main results

* `FieldTheoryResults.BV.exists_timePrimitive`: the homotopy formula.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near each of its points the set is, in smooth coordinates, convex with interior points. -/
def IsCornered (T : Set E) : Prop :=
  ∀ x ∈ T, ∃ (C N : Set E) (ψ ψ' : E → E), Convex ℝ C ∧ (interior C).Nonempty ∧
    MapsTo ψ C T ∧ ContDiffOn ℝ ∞ ψ C ∧ x ∈ N ∧ N ∈ 𝓝[T] x ∧ MapsTo ψ' N C ∧
    ContDiffOn ℝ ∞ ψ' N ∧ ∀ y ∈ N, ψ (ψ' y) = y

variable {T : Set E}

/-- A convex set with interior points is a cornered domain. -/
theorem isCornered_of_convex (hT : Convex ℝ T) (hne : (interior T).Nonempty) : IsCornered T :=
  fun _ hx => ⟨T, T, id, id, hT, hne, mapsTo_id T, contDiffOn_id, hx, self_mem_nhdsWithin,
    mapsTo_id T, contDiffOn_id, fun _ _ => rfl⟩

/-- An open piece of a cornered domain is one. -/
theorem IsCornered.inter_isOpen (hT : IsCornered T) {O : Set E} (hO : IsOpen O) :
    IsCornered (T ∩ O) := by
  rintro x ⟨hxT, hxO⟩
  obtain ⟨C, N, ψ, ψ', hCc, hCi, hψ, hψs, hxN, hN, hψ', hψ's, heq⟩ := hT x hxT
  have hc : ψ ⁻¹' O ∈ 𝓝[C] ψ' x :=
    (hψs.continuousOn (ψ' x) (hψ' hxN)).preimage_mem_nhdsWithin (by
      rw [heq x hxN]; exact hO.mem_nhds hxO)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hc
  refine ⟨C ∩ ball (ψ' x) ε, N ∩ ψ' ⁻¹' ball (ψ' x) ε, ψ, ψ', hCc.inter (convex_ball _ _), ?_,
    fun y hy => ⟨hψ hy.1, hball ⟨hy.2, hy.1⟩⟩, hψs.mono inter_subset_left,
    ⟨hxN, mem_ball_self hε⟩, ?_, fun y hy => ⟨hψ' hy.1, hy.2⟩, hψ's.mono inter_subset_left,
    fun y hy => heq y hy.1⟩
  · rw [interior_inter, isOpen_ball.interior_eq, inter_comm]
    have hcl : ψ' x ∈ closure (interior C) :=
      (hCc.closure_interior_eq_closure_of_nonempty_interior hCi).symm ▸ subset_closure (hψ' hxN)
    exact mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hε)
  · refine nhdsWithin_mono _ inter_subset_left (inter_mem hN ?_)
    exact nhdsWithin_le_of_mem hN
      ((hψ's.continuousOn x hxN).preimage_mem_nhdsWithin (ball_mem_nhds _ hε))

/-- A parametric integral over a cornered domain is smooth. -/
theorem IsCornered.contDiffOn_integral (hT : IsCornered T) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : E × ℝ → V} (hf : ContDiffOn ℝ ∞ f (T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) T := fun x hx => by
  obtain ⟨C, N, ψ, ψ', hCc, hCi, hψ, hψs, hxN, hN, hψ', hψ's, heq⟩ := hT x hx
  have hg : ContDiffOn ℝ ∞ (fun y : E × ℝ => f (ψ y.1, y.2)) (C ×ˢ Icc (0 : ℝ) 1) :=
    hf.comp (ContDiffOn.prodMk (hψs.comp contDiff_fst.contDiffOn fun y hy => hy.1)
      contDiff_snd.contDiffOn) fun y hy => ⟨hψ hy.1, mem_univ _⟩
  have hi := ConvexPrimitive.contDiffOn_parametric_integral hCc (uniqueDiffOn_convex hCc hCi) hg
  refine (((hi.comp hψ's hψ').congr fun y hy => ?_) x hxN).mono_of_mem_nhdsWithin hN
  simp only [Function.comp_apply, heq y hy]

/-- The inclusion of the time zero, on forms. -/
def timeSlice (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ((E × ℝ) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ E ℝ)

/-- **The homotopy formula.**  For a form of positive degree on the cylinder over a cornered
domain, closed over the interior, a form smooth on the domain has on the interior the difference
of the slices at `1` and `0` for its derivative, and vanishes on the vectors on which, at all
times, the given form with the time direction first does. -/
theorem exists_timePrimitive [FiniteDimensional ℝ E] (hT : IsCornered T) {k : ℕ}
    {σ : E × ℝ → (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hσ : ContDiffOn ℝ ∞ σ (T ×ˢ univ))
    (hc : ∀ x ∈ interior T, ∀ t : ℝ, extDeriv σ (x, t) = 0) :
    ∃ ζ : E → E [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ ∞ ζ T ∧
      (∀ x ∈ interior T, extDeriv ζ x = timeSlice E (k + 1) (σ (x, 1)) -
        timeSlice E (k + 1) (σ (x, 0))) ∧
      ∀ x ∈ T, ∀ v : Fin k → E,
        (∀ t : ℝ, σ (x, t) (Matrix.vecCons (0, 1) fun i => (v i, 0)) = 0) → ζ x v = 0 := by
  set u : E × ℝ := (0, 1) with hu_def
  set L : ((E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    (timeSlice E k).comp ((ContinuousLinearMap.apply ℝ ((E × ℝ) [⋀^Fin k]→L[ℝ] ℝ) u).comp
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E × ℝ) (F := ℝ)
        (n := k)).toContinuousLinearMap)
  have hcont : ∀ x ∈ T, Continuous fun t : ℝ => L (σ (x, t)) := fun x hx =>
    L.continuous.comp (hσ.continuousOn.comp_continuous (by fun_prop) fun t => ⟨hx, mem_univ t⟩)
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, L (σ (x, t)),
    hT.contDiffOn_integral (L.contDiff.comp_contDiffOn hσ), fun x hx => ?_, fun x hx v hv => ?_⟩
  · -- a convex cylinder of interior points
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
    set S : Set (E × ℝ) := ball x ε ×ˢ univ
    have hSo : IsOpen S := isOpen_ball.prod isOpen_univ
    have hSc : Convex ℝ S := (convex_ball x ε).prod convex_univ
    have hST : S ⊆ T ×ˢ univ := fun y hy => ⟨interior_subset (hball hy.1), mem_univ _⟩
    have hshift : ∀ y ∈ S, y + u ∈ S := fun y hy =>
      ⟨by simpa [hu_def] using hy.1, mem_univ _⟩
    have hσS : ContDiffOn ℝ ∞ σ S := hσ.mono hST
    have hclosed : ∀ y ∈ S, extDerivWithin σ S y = 0 := fun y hy => by
      rw [extDerivWithin, fderivWithin_of_isOpen hSo hy, ← extDeriv]
      exact hc y.1 (hball hy.1) y.2
    set P := ConvexPrimitive.translationPrimitive u σ
    have hmem : ((x, 0) : E × ℝ) ∈ S := ⟨mem_ball_self hε, mem_univ _⟩
    have hP : ContDiffAt ℝ ∞ P (x, 0) :=
      (ConvexPrimitive.contDiffOn_translationPrimitive hSc hSo.uniqueDiffOn hshift hσS
        (x, 0) hmem).contDiffAt (hSo.mem_nhds hmem)
    have hdP : extDeriv P (x, 0) = σ ((x, 0) + u) - σ (x, 0) := by
      rw [← ConvexPrimitive.extDerivWithin_translationPrimitive hSc hSo.uniqueDiffOn hshift hσS
        hclosed hmem, extDerivWithin, fderivWithin_of_isOpen hSo hmem, ← extDeriv]
    have hev : (fun y => ∫ t in (0 : ℝ)..1, L (σ (y, t))) =ᶠ[𝓝 x] fun y =>
        (P (y, 0)).compContinuousLinearMap (fderiv ℝ (fun z : E => ((z, 0) : E × ℝ)) y) := by
      filter_upwards [ball_mem_nhds x hε] with y hy
      rw [(hasFDerivAt_prodMk_left y (0 : ℝ)).fderiv]
      ext v
      refine Eq.trans ?_ (ConvexPrimitive.translationPrimitive_apply hSc hshift hσS
        (x := ((y, 0) : E × ℝ)) ⟨hy, mem_univ _⟩
        (fun i => ContinuousLinearMap.inl ℝ E ℝ (v i))).symm
      refine ((ContinuousAlternatingMap.apply ℝ E ℝ v).intervalIntegral_comp_comm
        ((hcont y (interior_subset (hball hy))).intervalIntegrable 0 1)).symm.trans
        (intervalIntegral.integral_congr fun t _ => ?_)
      rw [show ((y, 0) : E × ℝ) + t • u = (y, t) by simp [hu_def]]
      rfl
    rw [hev.extDeriv_eq, extDeriv_pullback (f := fun z : E => ((z, 0) : E × ℝ)) (hP.differentiableAt (by simp))
      (contDiff_id.prodMk contDiff_const).contDiffAt
      (r := (∞ : WithTop ℕ∞))
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top), hdP,
      (hasFDerivAt_prodMk_left x (0 : ℝ)).fderiv,
      show ((x, 0) : E × ℝ) + u = (x, 1) by simp [hu_def]]
    rfl
  · refine ((ContinuousAlternatingMap.apply ℝ E ℝ v).intervalIntegral_comp_comm
      ((hcont x hx).intervalIntegrable 0 1)).symm.trans ?_
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_).trans (by simp)
    exact hv t

end FieldTheoryResults.BV
