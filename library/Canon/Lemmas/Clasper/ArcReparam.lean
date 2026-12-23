/-
Two embedded arcs with the same image differ by a smooth change of parameter.
-/
import Canon.Clasper.Link
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Clasper.Interval
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Arcs with the same image

A smooth injective immersion of the interval `[0, 1]` into a Hausdorff manifold, with or without
boundary or corners, determines its parameter smoothly: if a second smooth arc runs in its image,
the change of parameter is smooth, also at the two ends of the interval.

## Main results

* `Clasper.exists_diffeomorph_Icc_of_range_eq`: two such arcs with the same image and the same
  initial point differ by a diffeomorphism of `[0, 1]` that fixes `0`.
* `Clasper.Link.equivalent_of_range_arc_eq`: two links without circles whose arcs have the same
  images are equivalent.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- A smooth function on `[a, b]` agrees there with a smooth function on the line. -/
theorem exists_contDiff_eqOn_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ EqOn g f (Icc a b) := by
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := PUnit.{1}) (S := univ) convex_univ (by rw [interior_univ]; exact univ_nonempty)
    isClosed_univ hab (f := fun x => f x.2)
    (hf.comp contDiff_snd.contDiffOn fun x hx => hx.2)
  rw [univ_prod_univ, contDiffOn_univ] at hg
  exact ⟨fun t => g (PUnit.unit, t), hg.comp (by fun_prop),
    fun t ht => hgf PUnit.unit (mem_univ _) t ht⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {α β : Icc (0 : ℝ) 1 → M}

omit [T2Space M] in
/-- A continuous change of parameter between two smooth arcs is smooth when the arc in which
the parameter is read is an immersion. -/
theorem contMDiffAt_of_comp_eq (hα : ContMDiff (𝓡∂ 1) I ∞ α) (hβ : ContMDiff (𝓡∂ 1) I ∞ β)
    (himm : ∀ t, mfderiv (𝓡∂ 1) I α t ≠ 0) {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (hφ : Continuous φ) (h : ∀ t, α (φ t) = β t) (t₀ : Icc (0 : ℝ) 1) :
    ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun t => (φ t : ℝ)) t₀ := by
  set s₀ := φ t₀ with hs₀
  set e := extChartAt I (α s₀) with he
  have hsrc : e.source ∈ 𝓝 (α s₀) := extChartAt_source_mem_nhds (α s₀)
  -- the velocity in the chart and a functional which is one on it
  have hone : (mfderiv (𝓡∂ 1) I α s₀) 1 ≠ 0 := fun h0 =>
    himm s₀ (eq_zero_of_apply_one_Icc_eq_zero (F := TangentSpace I (α s₀)) s₀ _ h0)
  have : IsManifold I 1 M := IsManifold.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hd : (mfderiv I 𝓘(ℝ, E) e (α s₀)) ((mfderiv (𝓡∂ 1) I α s₀) 1) ≠ 0 := by
    intro h0
    apply hone
    obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source (α s₀))
    have h1 : L ((mfderiv (𝓡∂ 1) I α s₀) 1) = L 0 := by
      rw [map_zero]
      refine Eq.trans ?_ h0
      exact DFunLike.congr_fun hL _
    exact L.injective h1
  let d : E := (mfderiv I 𝓘(ℝ, E) e (α s₀)) ((mfderiv (𝓡∂ 1) I α s₀) 1)
  have hd' : d ≠ 0 := hd
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hd'
  -- the two arcs read by this functional
  set u : Icc (0 : ℝ) 1 → ℝ := fun s => ℓ (e (α s)) with hu
  set v : Icc (0 : ℝ) 1 → ℝ := fun t => ℓ (e (β t)) with hv
  have huAt : ∀ s, α s ∈ e.source → ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ u s := fun s hs =>
    ℓ.contMDiff.contMDiffAt.comp s ((contMDiffAt_extChartAt'
      (by rwa [he, extChartAt_source] at hs)).comp s (hα s))
  have hvAt : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ v t₀ := by
    refine ℓ.contMDiff.contMDiffAt.comp t₀ (ContMDiffAt.comp t₀ ?_ (hβ t₀))
    rw [← h t₀]
    exact contMDiffAt_extChartAt
  -- a segment around the parameter on which the chart is defined
  have hev : ∀ᶠ s in 𝓝 s₀, α s ∈ e.source := hα.continuous.continuousAt.eventually_mem hsrc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set a := max 0 ((s₀ : ℝ) - δ / 2) with ha
  set b := min 1 ((s₀ : ℝ) + δ / 2) with hb
  have hab : a < b := by
    rw [ha, hb, max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨one_pos, ?_⟩, ?_, ?_⟩ <;> linarith [s₀.2.1, s₀.2.2]
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hnear : ∀ r ∈ Icc a b, α (projIcc 0 1 zero_le_one r) ∈ e.source := fun r hr => by
    refine hball ?_
    rw [Subtype.dist_eq, projIcc_of_mem _ (hsub hr), Real.dist_eq, abs_lt]
    have h1 := (le_max_right (0 : ℝ) _).trans hr.1
    have h2 := hr.2.trans (min_le_right (1 : ℝ) _)
    constructor <;> linarith
  have hU : ContDiffOn ℝ ∞ (fun r => u (projIcc 0 1 zero_le_one r)) (Icc a b) := by
    rw [← contMDiffOn_iff_contDiffOn]
    intro r hr
    exact (huAt _ (hnear r hr)).comp_contMDiffWithinAt r
      (((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)) r (hsub hr)).mono hsub)
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_eqOn_Icc hab hU
  -- the extension agrees with the reading near the parameter
  have hgu' : ∀ᶠ s in 𝓝 s₀, u s = g s := by
    refine Metric.eventually_nhds_iff.2 ⟨δ / 2, by linarith, fun s hs => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hs
    have hmem : (s : ℝ) ∈ Icc a b :=
      ⟨max_le s.2.1 (by linarith), le_min s.2.2 (by linarith)⟩
    rw [hgu hmem]
    simp only [projIcc_val]
  have hgd : deriv g (s₀ : ℝ) = 1 := by
    have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) u s₀ =
        mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Icc (0 : ℝ) 1 => g s) s₀ :=
      Filter.EventuallyEq.mfderiv_eq hgu'
    have h2 := mfderiv_comp_subtypeVal_Icc_one s₀ ((hg.differentiable (by simp)) (s₀ : ℝ))
    rw [← h1] at h2
    have d1 : MDifferentiableAt (𝓡∂ 1) I α s₀ := (hα s₀).mdifferentiableAt (by simp)
    have d2 : MDifferentiableAt I 𝓘(ℝ, E) e (α s₀) :=
      (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)
    have h3 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) u s₀ =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℓ (e (α s₀))).comp
          ((mfderiv I 𝓘(ℝ, E) e (α s₀)).comp (mfderiv (𝓡∂ 1) I α s₀)) := by
      rw [← mfderiv_comp s₀ d2 d1]
      exact mfderiv_comp s₀ (ℓ.differentiableAt.mdifferentiableAt) (d2.comp s₀ d1)
    rw [h3] at h2
    refine h2.symm.trans ?_
    have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (⇑ℓ) (e (α s₀)) = ℓ :=
      mfderiv_eq_fderiv.trans ℓ.fderiv
    show (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (⇑ℓ) (e (α s₀))) d = (1 : ℝ)
    exact (DFunLike.congr_fun h4 d).trans hℓ
  -- the local inverse of the extension
  have hf' : HasDerivAt g 1 (s₀ : ℝ) :=
    (((hg.differentiable (by simp)) (s₀ : ℝ)).hasDerivAt).congr_deriv hgd
  set f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ with hf'def
  have hF : HasFDerivAt g (f' : ℝ →L[ℝ] ℝ) (s₀ : ℝ) := by
    refine hf'.hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z => ?_
    simp [hf'def]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set L := (hg.contDiffAt (x := (s₀ : ℝ))).localInverse hF hn with hL
  have hLs : ContDiffAt ℝ ∞ L (g s₀) := hg.contDiffAt.to_localInverse hF hn
  have hLg : ∀ᶠ r in 𝓝 (s₀ : ℝ), L (g r) = r :=
    ((hg.contDiffAt (x := (s₀ : ℝ))).hasStrictFDerivAt' hF hn).eventually_left_inverse
  have hφ₀ : Tendsto φ (𝓝 t₀) (𝓝 s₀) := hφ.continuousAt
  have heq : (fun t => (φ t : ℝ)) =ᶠ[𝓝 t₀] fun t => L (v t) := by
    filter_upwards [hφ₀.eventually hgu',
      ((continuous_subtype_val.tendsto s₀).comp hφ₀).eventually hLg] with t ht ht'
    show (φ t : ℝ) = L (v t)
    rw [show v t = g (φ t) by rw [← ht, hu, hv]; simp only [h t]]
    exact ht'.symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have hv₀ : v t₀ = g s₀ := by
    rw [← hgu'.self_of_nhds, hu, hv]
    simp only [hs₀, h t₀]
  exact ContMDiffAt.comp t₀ (g := L) (hv₀ ▸ hLs.contMDiffAt) hvAt

/-- Two smooth injective immersions of the interval with the same image and the same initial
point differ by a diffeomorphism of the interval that fixes `0`. -/
theorem exists_diffeomorph_Icc_of_range_eq (hα : ContMDiff (𝓡∂ 1) I ∞ α)
    (hβ : ContMDiff (𝓡∂ 1) I ∞ β) (hαi : Injective α) (hβi : Injective β)
    (hαd : ∀ t, mfderiv (𝓡∂ 1) I α t ≠ 0) (hβd : ∀ t, mfderiv (𝓡∂ 1) I β t ≠ 0)
    (hr : range β = range α) (h0 : α (0 : unitInterval) = β (0 : unitInterval)) :
    ∃ φ : Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1,
      φ (0 : unitInterval) = (0 : unitInterval) ∧ ∀ t, β t = α (φ t) := by
  let A := (hα.continuous.isClosedEmbedding hαi).isEmbedding.toHomeomorph
  let B := (hβ.continuous.isClosedEmbedding hβi).isEmbedding.toHomeomorph
  let T : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 := B.trans ((Homeomorph.setCongr hr).trans A.symm)
  have hT : ∀ t, α (T t) = β t := fun t =>
    congrArg Subtype.val (A.apply_symm_apply ((Homeomorph.setCongr hr) (B t)))
  have hT' : ∀ s, β (T.symm s) = α s := fun s => by rw [← hT (T.symm s), T.apply_symm_apply]
  refine ⟨⟨T.toEquiv, ?_, ?_⟩, ?_, fun t => (hT t).symm⟩
  · rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨T.continuous, fun t => contMDiffAt_of_comp_eq hα hβ hαd T.continuous hT t⟩
  · rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨T.symm.continuous, fun t => contMDiffAt_of_comp_eq hβ hα hβd T.symm.continuous hT' t⟩
  · exact hαi ((hT _).trans h0.symm)

namespace Link

/-- Links without circles of one pattern whose arcs have the same images are equivalent: the
parameters of the arcs differ by diffeomorphisms of the interval that fix `0`. -/
theorem equivalent_of_range_arc_eq {a : ℕ} {P : Fin a × Bool → M} {γ γ' : Link I M P 0}
    (h : ∀ i, range (γ'.arc i) = range (γ.arc i)) : γ.Equivalent γ' := by
  refine ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, rfl, fun _ _ => rfl, fun i => ?_,
    fun j => j.elim0⟩
  exact exists_diffeomorph_Icc_of_range_eq (γ.arc_contMDiff i) (γ'.arc_contMDiff i)
    (fun _ _ e => (γ.arc_injective e).2) (fun _ _ e => (γ'.arc_injective e).2)
    (γ.arc_mfderiv_ne_zero i) (γ'.arc_mfderiv_ne_zero i) (h i)
    ((γ.arc_zero i).trans (γ'.arc_zero i).symm)

end Link

end Clasper
