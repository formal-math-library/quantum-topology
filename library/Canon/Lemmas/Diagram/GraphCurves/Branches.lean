/-
The branches of a graph on a surface with double points: its points with their tangent lines.
-/
import Canon.Lemmas.Checks.Diagram.MarkedCorners
import Canon.Lemmas.Geometry.Manifold.Slice.Near
import Canon.Lemmas.Manifold.OneManifold.PeriodicCurves
import Canon.Skein.SurfaceDiagram
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The branches of a graph on a surface

A compact subset `K` of a surface is given that is, in smooth coordinates around each of its points,
one axis or the union of both. The points of `K` with their tangent lines, seen in a Euclidean
space to which the surface is mapped by an immersion, form a compact one-manifold, in which the two
branches through a double point are apart. Its components are closed curves, and these are regular
curves on the surface that run through `K`.

## Main definitions and statements

* `Diagram.GraphCurves.branches`: the points of `K` with their tangent lines.
* `Diagram.GraphCurves.mem_branches_iff`: the branches in coordinates.
* `Diagram.GraphCurves.exists_curves`: they are finitely many closed curves.
* `Diagram.GraphCurves.exists_hasDerivAt`: these curves run along the axes of the coordinates with
  velocities that do not vanish.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram.GraphCurves

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The unit vectors of the axes. -/
def axisVec (k : Fin 2) : Plane := EuclideanSpace.single k 1

/-- The unit vectors are not zero. -/
theorem axisVec_ne_zero (k : Fin 2) : axisVec k ≠ 0 := by simp [axisVec]

/-- The coordinate of a multiple of a unit vector. -/
theorem smul_axisVec_apply (k : Fin 2) (r : ℝ) : (r • axisVec k) k = r := by simp [axisVec]

/-- A differentiable curve on the union of some axes runs along one of them. -/
theorem exists_axis {A : Set (Fin 2)} {a : ℝ → Plane} {a' : Plane} {s : ℝ} (ha : HasDerivAt a a' s)
    (h : ∀ᶠ t in 𝓝 s, ∃ k ∈ A, a t = a t k • axisVec k) :
    ∃ k ∈ A, a s = a s k • axisVec k ∧ a' = a' k • axisVec k := by
  obtain ⟨k, hk, hf⟩ : ∃ k ∈ A, ∃ᶠ t in 𝓝[≠] s, a t = a t k • axisVec k := by
    by_contra hc
    push Not at hc
    have h1 : ∀ᶠ t in 𝓝[≠] s, ∀ k, k ∈ A → a t ≠ a t k • axisVec k := by
      refine eventually_all.2 fun k => ?_
      by_cases hk : k ∈ A
      · filter_upwards [hc k hk] with t ht _ using ht
      · exact .of_forall fun t hk' => absurd hk' hk
    obtain ⟨t, ⟨k, hk, ht⟩, ht'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and h1).exists
    exact ht' k hk ht
  -- the part across the axis
  let P : Plane →L[ℝ] Plane := ContinuousLinearMap.id ℝ Plane -
    (EuclideanSpace.proj k : Plane →L[ℝ] ℝ).smulRight (axisVec k)
  have hP (v : Plane) : P v = v - v k • axisVec k := rfl
  have hb : HasDerivAt (fun t => P (a t)) (P a') s := P.hasFDerivAt.comp_hasDerivAt s ha
  have hf0 : ∃ᶠ t in 𝓝[≠] s, P (a t) = 0 := hf.mono fun t ht => by rw [hP, ← ht, sub_self]
  have h0 : P (a s) = 0 := isClosed_singleton.mem_of_frequently_of_tendsto hf0
    (hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h1 : P a' = 0 := by
    refine isClosed_singleton.mem_of_frequently_of_tendsto (hf0.mono fun t ht => ?_)
      hb.tendsto_slope
    simp [slope, ht, h0]
  exact ⟨k, hk, sub_eq_zero.1 h0, sub_eq_zero.1 h1⟩

open Checks.MarkedCorners Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : F → V} {K : Set F}
  {e : OpenPartialHomeomorph F Plane} {A : Set (Fin 2)}

/-- The branches of `K`: its points with the tangent lines, seen in `V`. -/
def branches (f : F → V) (K : Set F) : Set (F × (V →L[ℝ] V)) :=
  {z | ∃ γ : ℝ → F, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ 0 ∧ γ 0 = z.1 ∧ (∀ᶠ t in 𝓝 0, γ t ∈ K) ∧
    deriv (fun t => f (γ t)) 0 ≠ 0 ∧ line (deriv (fun t => f (γ t)) 0) = z.2}

/-- The velocity of the axis `k` of the chart, seen in `V`. -/
def dir (f : F → V) (e : OpenPartialHomeomorph F Plane) (k : Fin 2) (y : Plane) : V :=
  fderiv ℝ (fun y => f (e.symm y)) y (axisVec k)

/-- The map `f` read in the chart is smooth. -/
theorem contDiffAt_comp_symm (he : IsSmoothChart (𝓡 2) e) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f)
    {y : Plane} (hy : y ∈ e.target) : ContDiffAt ℝ ∞ (fun y => f (e.symm y)) y :=
  (hf.contMDiffAt.comp y (he.2.contMDiffAt (e.open_target.mem_nhds hy))).contDiffAt

/-- The velocity of a curve given in the chart, seen in `V`. -/
theorem hasDerivAt_comp_symm (he : IsSmoothChart (𝓡 2) e) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f)
    {a : ℝ → Plane} {a' : Plane} {s : ℝ} (ha : HasDerivAt a a' s) (hs : a s ∈ e.target) :
    HasDerivAt (fun t => f (e.symm (a t))) (fderiv ℝ (fun y => f (e.symm y)) (a s) a') s :=
  ((contDiffAt_comp_symm he hf hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s ha

/-- The velocities of the axes depend smoothly on the point. -/
theorem contDiffAt_dir (he : IsSmoothChart (𝓡 2) e) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f)
    {y : Plane} (hy : y ∈ e.target) (k : Fin 2) : ContDiffAt ℝ ∞ (dir f e k) y :=
  ((contDiffAt_comp_symm he hf hy).fderiv_right (by simp)).clm_apply contDiffAt_const

/-- The immersion `f` read in the chart is an immersion. -/
theorem injective_fderiv (he : IsSmoothChart (𝓡 2) e) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f) {x : F}
    (hx : x ∈ e.source) (hi : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f x)) :
    Injective (fderiv ℝ (fun y => f (e.symm y)) (e x)) := by
  have hy := e.map_source hx
  have h1 : MDifferentiableAt (𝓡 2) (𝓡∂ 2) e.symm (e x) :=
    (he.2.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡∂ 2) (𝓡 2) e (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact (he.1.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) f (e.symm (e x)) :=
    hf.mdifferentiable (by simp) _
  let S : Plane →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡∂ 2) e.symm (e x)
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] Plane := mfderiv (𝓡∂ 2) (𝓡 2) e (e.symm (e x))
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] V := mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f (e.symm (e x))
  have h3 : T.comp S = ContinuousLinearMap.id ℝ Plane := by
    have h : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
      filter_upwards [e.open_target.mem_nhds hy] with y hy using e.right_inv hy
    exact (mfderiv_comp (e x) h2 h1).symm.trans (h.mfderiv_eq.trans mfderiv_id)
  have h4 : fderiv ℝ (fun y => f (e.symm y)) (e x) = D.comp S := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp (e x) hf' h1
  have h5 : Injective D := by
    show Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f (e.symm (e x)))
    rw [e.left_inv hx]
    exact hi
  rw [h4]
  exact h5.comp (Injective.of_comp (f := T) fun v w h =>
    by simpa using (DFunLike.congr_fun h3 v).symm.trans (Eq.trans h (DFunLike.congr_fun h3 w)))

variable (he : IsSmoothChart (𝓡 2) e) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f)
  (hi : ∀ x ∈ K, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f x))
  (hA : ∀ x ∈ e.source, x ∈ K ↔ ∃ k ∈ A, e x = e x k • axisVec k)
include he hf hi

/-- The velocities of the axes are not zero. -/
theorem dir_ne_zero {x : F} (hx : x ∈ e.source) (hxK : x ∈ K) (k : Fin 2) : dir f e k (e x) ≠ 0 :=
  fun h => axisVec_ne_zero k (injective_fderiv he hf hx (hi x hxK) (h.trans (map_zero _).symm))

/-- The two axes have different directions. -/
theorem line_dir_ne {x : F} (hx : x ∈ e.source) (hxK : x ∈ K) {k l : Fin 2} (hkl : k ≠ l) :
    line (dir f e k (e x)) ≠ line (dir f e l (e x)) := by
  intro h
  obtain ⟨r, hr⟩ := exists_eq_smul_of_line_eq (dir_ne_zero he hf hi hx hxK k) h
  have h1 : axisVec k = r • axisVec l := injective_fderiv he hf hx (hi x hxK)
    (hr.trans (map_smul _ _ _).symm)
  have h2 := congrArg (fun v : Plane => v k) h1
  simp [axisVec, hkl] at h2

include hA

/-- **The branches in coordinates.** Where `K` consists of the axes `A`, its branches are the points
of these axes with the directions of the axes. -/
theorem mem_branches_iff {z : F × (V →L[ℝ] V)} (hz : z.1 ∈ e.source) :
    z ∈ branches f K ↔
      ∃ k ∈ A, e z.1 = e z.1 k • axisVec k ∧ line (dir f e k (e z.1)) = z.2 := by
  constructor
  · rintro ⟨γ, hγ, h0, hγK, hd, hL⟩
    have hs : e.source ∈ 𝓝 (γ 0) := e.open_source.mem_nhds (h0 ▸ hz)
    have ha : ContDiffAt ℝ ∞ (fun t => e (γ t)) 0 :=
      ((he.1.contMDiffAt hs).comp 0 hγ).contDiffAt
    have ha' := (ha.differentiableAt (by simp)).hasDerivAt
    have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ e.source := hγ.continuousAt.eventually_mem hs
    obtain ⟨k, hk, h1, h2⟩ := exists_axis (A := A) ha' (by
      filter_upwards [hsrc, hγK] with t ht htK using (hA _ ht).1 htK)
    rw [h0] at h1
    have h3 : deriv (fun t => f (γ t)) 0 =
        deriv (fun t => e (γ t)) 0 k • dir f e k (e z.1) := by
      have h4 : (fun t => f (γ t)) =ᶠ[𝓝 0] fun t => f (e.symm (e (γ t))) := by
        filter_upwards [hsrc] with t ht
        rw [e.left_inv ht]
      rw [h4.deriv_eq, (hasDerivAt_comp_symm he hf ha' (e.map_source (h0 ▸ hz))).deriv, h0]
      conv_lhs => rw [h2, map_smul]
      rfl
    have h6 : deriv (fun t => e (γ t)) 0 k ≠ 0 := fun h => hd (by rw [h3, h, zero_smul])
    exact ⟨k, hk, h1, by rw [← hL, h3, line_smul h6]⟩
  · rintro ⟨k, hk, h1, h2⟩
    have hzK : z.1 ∈ K := (hA _ hz).2 ⟨k, hk, h1⟩
    let a : ℝ → Plane := fun t => e z.1 + t • axisVec k
    have ha : ContDiff ℝ ∞ a := by fun_prop
    have ha0 : a 0 = e z.1 := by simp [a]
    have hat : a 0 ∈ e.target := ha0 ▸ e.map_source hz
    have ht : ∀ᶠ t in 𝓝 (0 : ℝ), a t ∈ e.target :=
      ha.continuous.continuousAt.eventually_mem (e.open_target.mem_nhds hat)
    have hd : deriv (fun t => f (e.symm (a t))) 0 = dir f e k (e z.1) := by
      have h6 : HasDerivAt a ((1 : ℝ) • axisVec k) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (axisVec k)).const_add (e z.1)
      rw [one_smul] at h6
      rw [(hasDerivAt_comp_symm he hf h6 hat).deriv, ha0]
      rfl
    refine ⟨fun t => e.symm (a t), (he.2.contMDiffAt (e.open_target.mem_nhds hat)).comp 0
      ha.contMDiff.contMDiffAt, by simp [ha0, e.left_inv hz], ?_, ?_, by rw [hd, h2]⟩
    · filter_upwards [ht] with t ht
      refine (hA _ (e.map_target ht)).2 ⟨k, hk, ?_⟩
      rw [e.right_inv ht]
      have h7 : a t = (e z.1 k + t) • axisVec k := by
        rw [add_smul, ← h1]
      rw [h7, smul_axisVec_apply]
    · rw [hd]
      exact dir_ne_zero he hf hi hz hzK k

/-- Next to a branch the others run along the same axis. -/
theorem exists_axis_near {z : F × (V →L[ℝ] V)} (hz : z.1 ∈ e.source) (hzB : z ∈ branches f K) :
    ∃ k ∈ A, line (dir f e k (e z.1)) = z.2 ∧ ∀ᶠ w in 𝓝 z, w ∈ branches f K →
      e w.1 = e w.1 k • axisVec k ∧ line (dir f e k (e w.1)) = w.2 := by
  obtain ⟨k, hk, h1, h2⟩ := (mem_branches_iff he hf hi hA hz).1 hzB
  have hzK : z.1 ∈ K := (hA _ hz).2 ⟨k, hk, h1⟩
  have hsrc : e.source ∈ 𝓝 z.1 := e.open_source.mem_nhds hz
  have hc (l : Fin 2) : ContinuousAt (fun w : F × (V →L[ℝ] V) => line (dir f e l (e w.1))) z := by
    have h3 : ContinuousAt (fun x => line (dir f e l (e x))) z.1 :=
      (contDiffAt_line (dir_ne_zero he hf hi hz hzK l)).continuousAt.comp_of_eq
        ((contDiffAt_dir he hf (e.map_source hz) l).continuousAt.comp (e.continuousAt hz)) rfl
    exact h3.comp continuousAt_fst
  have hne : ∀ᶠ w : F × (V →L[ℝ] V) in 𝓝 z, ∀ l, l ≠ k → line (dir f e l (e w.1)) ≠ w.2 := by
    refine eventually_all.2 fun l => ?_
    by_cases hl : l = k
    · exact .of_forall fun w h => absurd hl h
    · refine (((hc l).ne_iff_eventually_ne continuousAt_snd).1 ?_).mono fun w h _ => h
      rw [← h2]
      exact line_dir_ne he hf hi hz hzK hl
  refine ⟨k, hk, h2, ?_⟩
  filter_upwards [hne, continuousAt_fst.eventually_mem hsrc] with w hw hws hwB
  obtain ⟨l, -, h3, h4⟩ := (mem_branches_iff he hf hi hA hws).1 hwB
  obtain rfl : l = k := by_contra fun h => hw l h h4
  exact ⟨h3, h4⟩

/-- The branches form a one-manifold. -/
theorem nonempty_sliceAt {z : F × (V →L[ℝ] V)} (hz : z.1 ∈ e.source) (hzB : z ∈ branches f K) :
    Nonempty (Manifold.SliceAt ((𝓡∂ 2).prod 𝓘(ℝ, V →L[ℝ] V)) (EuclideanSpace ℝ (Fin 1))
      (branches f K) z) := by
  obtain ⟨k, hk, -, hnear⟩ := exists_axis_near he hf hi hA hz hzB
  let L : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := .ofFinrankEq (by simp)
  let a : EuclideanSpace ℝ (Fin 1) → Plane := fun v => L.symm v • axisVec k
  have ha : ContDiff ℝ ∞ a := L.symm.contDiff.smul contDiff_const
  have hz1 := (hnear.self_of_nhds hzB).1
  have haz : a (L (e z.1 k)) = e z.1 := by
    show L.symm (L (e z.1 k)) • axisVec k = e z.1
    rw [L.symm_apply_apply, ← hz1]
  refine Manifold.nonempty_sliceAt_of_eventually (π := fun w => L (e w.1 k))
    (σ := fun v => (e.symm (a v), line (dir f e k (a v)))) ?_ ?_ ?_
  · filter_upwards [continuousAt_fst.eventually_mem (e.open_source.mem_nhds hz)] with w hw
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (fun x => L (e x k)) w.1 :=
      (L.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contMDiff.contMDiffAt.comp _
        (he.1.contMDiffAt (e.open_source.mem_nhds hw))
    exact h1.comp w contMDiffAt_fst
  · have h1 : ∀ᶠ v in 𝓝 (L (e z.1 k)), a v ∈ e.target :=
      ha.continuous.continuousAt.eventually_mem
        (e.open_target.mem_nhds (by rw [haz]; exact e.map_source hz))
    filter_upwards [h1] with v hv
    have h2 : e (e.symm (a v)) = a v := e.right_inv hv
    have h3 : a v k = L.symm v := smul_axisVec_apply k _
    have h4 : e (e.symm (a v)) = e (e.symm (a v)) k • axisVec k := by rw [h2, h3]
    have hvK : e.symm (a v) ∈ K := (hA _ (e.map_target hv)).2 ⟨k, hk, h4⟩
    have hd : dir f e k (a v) ≠ 0 := h2 ▸ dir_ne_zero he hf hi (e.map_target hv) hvK k
    refine ⟨?_, ?_, ?_⟩
    · refine ContMDiffAt.prodMk ((he.2.contMDiffAt (e.open_target.mem_nhds hv)).comp v
        ha.contMDiff.contMDiffAt) ?_
      exact ((contDiffAt_line hd).comp v ((contDiffAt_dir he hf hv k).comp v
        ha.contDiffAt)).contMDiffAt
    · exact (mem_branches_iff he hf hi hA (e.map_target hv)).2 ⟨k, hk, h4, by rw [h2]⟩
    · rw [h2, h3, L.apply_symm_apply]
  · filter_upwards [hnear, continuousAt_fst.eventually_mem (e.open_source.mem_nhds hz)]
      with w hw hws hwB
    obtain ⟨h1, h2⟩ := hw hwB
    have h3 : a (L (e w.1 k)) = e w.1 := by
      show L.symm (L (e w.1 k)) • axisVec k = e w.1
      rw [L.symm_apply_apply, ← h1]
    exact Prod.ext (by rw [h3, e.left_inv hws]) (by rw [h3, h2])

/-- Next to each point the branches form a compact set. -/
theorem exists_isCompact_near {x : F} (hx : x ∈ e.source) :
    ∃ W ∈ 𝓝 x, ∃ C ⊆ branches f K, IsCompact C ∧ ∀ z ∈ branches f K, z.1 ∈ W → z ∈ C := by
  obtain ⟨N, hN, hNt, hNc⟩ := LocallyCompactSpace.local_compact_nhds _ _
    (e.open_target.mem_nhds (e.map_source hx))
  let σ : Fin 2 → Plane → F × (V →L[ℝ] V) := fun k y => (e.symm y, line (dir f e k y))
  let C : Fin 2 → Set (F × (V →L[ℝ] V)) := fun k => σ k '' (N ∩ {y | k ∈ A ∧ y = y k • axisVec k})
  have hax {k : Fin 2} {y : Plane} (hy : y ∈ N ∩ {y | k ∈ A ∧ y = y k • axisVec k}) :
      e.symm y ∈ e.source ∧ e (e.symm y) = y ∧ e.symm y ∈ K := by
    have h1 := e.map_target (hNt hy.1)
    have h2 := e.right_inv (hNt hy.1)
    exact ⟨h1, h2, (hA _ h1).2 ⟨k, hy.2.1, by rw [h2]; exact hy.2.2⟩⟩
  refine ⟨e.source ∩ e ⁻¹' N, inter_mem (e.open_source.mem_nhds hx) ((e.continuousAt hx) hN),
    ⋃ k, C k, iUnion_subset fun k => ?_, isCompact_iUnion fun k => ?_, fun z hz hzW => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h1, h2, -⟩ := hax hy
    exact (mem_branches_iff he hf hi hA h1).2 ⟨k, hy.2.1, by rw [h2]; exact hy.2.2, by rw [h2]⟩
  · refine IsCompact.image_of_continuousOn (hNc.inter_right ?_) fun y hy => ?_
    · by_cases hk : k ∈ A
      · simp only [hk, true_and]
        exact isClosed_eq continuous_id
          ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.smul continuous_const)
      · simp [hk]
    · obtain ⟨h1, h2, h3⟩ := hax hy
      have hd : dir f e k y ≠ 0 := h2 ▸ dir_ne_zero he hf hi h1 h3 k
      exact ((e.symm.continuousAt (hNt hy.1)).prodMk ((contDiffAt_line hd).continuousAt.comp
        (contDiffAt_dir he hf (hNt hy.1) k).continuousAt)).continuousWithinAt
  · obtain ⟨k, hk, h1, h2⟩ := (mem_branches_iff he hf hi hA hzW.1).1 hz
    exact mem_iUnion.2 ⟨k, e z.1, ⟨hzW.2, hk, h1⟩, Prod.ext (e.left_inv hzW.1) h2⟩

omit he hf hi hA in
/-- The branches lie over `K`. -/
theorem fst_mem_of_mem_branches {z : F × (V →L[ℝ] V)} (hz : z ∈ branches f K) : z.1 ∈ K := by
  obtain ⟨γ, -, h0, hK, -⟩ := hz
  exact h0 ▸ hK.self_of_nhds

omit he hA in
/-- The branches form a compact set. -/
theorem isCompact_branches (hK : IsCompact K) (hloc : ∀ x ∈ K, ∃ (e : OpenPartialHomeomorph F Plane)
    (A : Set (Fin 2)), IsSmoothChart (𝓡 2) e ∧ x ∈ e.source ∧
      ∀ q ∈ e.source, q ∈ K ↔ ∃ k ∈ A, e q = e q k • axisVec k) : IsCompact (branches f K) := by
  obtain ⟨C, hCB, hC, hBC⟩ : ∃ C ⊆ branches f K, IsCompact C ∧
      ∀ z ∈ branches f K, z.1 ∈ K → z ∈ C := by
    refine hK.induction_on (p := fun W => ∃ C ⊆ branches f K, IsCompact C ∧
      ∀ z ∈ branches f K, z.1 ∈ W → z ∈ C) ?_ ?_ ?_ ?_
    · exact ⟨∅, empty_subset _, isCompact_empty, fun z _ h => h⟩
    · rintro s t hst ⟨C, h1, h2, h3⟩
      exact ⟨C, h1, h2, fun z hz h => h3 z hz (hst h)⟩
    · rintro s t ⟨C, h1, h2, h3⟩ ⟨C', h1', h2', h3'⟩
      exact ⟨C ∪ C', union_subset h1 h1', h2.union h2', fun z hz h => h.imp (h3 z hz) (h3' z hz)⟩
    · intro x hx
      obtain ⟨e, A, he, hxe, hA⟩ := hloc x hx
      obtain ⟨W, hW, h⟩ := exists_isCompact_near he hf hi hA hxe
      exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, h⟩
  exact (hCB.antisymm fun z hz => hBC z hz (fst_mem_of_mem_branches hz)) ▸ hC

omit he hA in
/-- **The branches are finitely many closed curves.** -/
theorem exists_curves [T2Space F] (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ (e : OpenPartialHomeomorph F Plane) (A : Set (Fin 2)),
      IsSmoothChart (𝓡 2) e ∧ x ∈ e.source ∧
        ∀ q ∈ e.source, q ∈ K ↔ ∃ k ∈ A, e q = e q k • axisVec k) [IsManifold (𝓡∂ 2) ∞ F] :
    ∃ (n : ℕ) (g : Fin n → ℝ → F × (V →L[ℝ] V)),
      (∀ z, z ∈ branches f K ↔ ∃ i t, g i t = z) ∧
      (∀ i j s t, g i s = g j t ↔ i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ i t, ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, V →L[ℝ] V)) ∞ (g i) t ∧
        Injective (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, V →L[ℝ] V)) (g i) t) := by
  have d (p : branches f K) : Manifold.SliceAt ((𝓡∂ 2).prod 𝓘(ℝ, V →L[ℝ] V))
      (EuclideanSpace ℝ (Fin 1)) (branches f K) p := by
    refine Nonempty.some ?_
    obtain ⟨e, A, he, hx, hA⟩ := hloc _ (fst_mem_of_mem_branches p.2)
    exact nonempty_sliceAt he hf hi hA hx p.2
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (branches f K) := Manifold.sliceChartedSpace d
  have : IsManifold (𝓡 1) ∞ (branches f K) := Manifold.isManifold_slice d
  have : CompactSpace (branches f K) :=
    isCompact_iff_compactSpace.1 (isCompact_branches hf hi hK hloc)
  obtain ⟨n, g, hg, hgs, hgp⟩ := Manifold.exists_periodic_curves (branches f K)
  refine ⟨n, fun i t => (g i t).1, fun z => ⟨fun hz => ?_, ?_⟩, fun i j s t => ?_, fun i t => ?_⟩
  · obtain ⟨i, t, h⟩ := hgs ⟨z, hz⟩
    exact ⟨i, t, congrArg Subtype.val h⟩
  · rintro ⟨i, t, rfl⟩
    exact (g i t).2
  · rw [Subtype.val_inj]
    exact hgp i j s t
  · have h1 := Manifold.contMDiff_slice_val d (g i t)
    have h2 := (hg i t).contMDiffAt
    refine ⟨h1.comp t h2, ?_⟩
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) × (V →L[ℝ] V) :=
      mfderiv (𝓡 1) ((𝓡∂ 2).prod 𝓘(ℝ, V →L[ℝ] V)) (Subtype.val : branches f K → _) (g i t)
    let B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (g i) t
    have hA : Injective A := Manifold.injective_mfderiv_slice_val d _
    have hB : Injective B := by
      show Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (g i) t)
      rw [← (hg i t).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((hg i t).mfderivToContinuousLinearEquiv (by simp)).injective
    have h3 : mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, V →L[ℝ] V)) (fun t => (g i t).1) t = A.comp B :=
      mfderiv_comp t (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))
    rw [h3]
    exact hA.comp hB

/-- A regular curve of branches runs along an axis of the chart. -/
theorem exists_hasDerivAt {g : ℝ → F × (V →L[ℝ] V)} {s : ℝ} (hg : ∀ t, g t ∈ branches f K)
    (hgs : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, V →L[ℝ] V)) ∞ g s)
    (hgi : Injective (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, V →L[ℝ] V)) g s))
    (hs : (g s).1 ∈ e.source) :
    ∃ k ∈ A, line (dir f e k (e (g s).1)) = (g s).2 ∧
      (∀ᶠ t in 𝓝 s, e (g t).1 = e (g t).1 k • axisVec k) ∧
      ∃ r : ℝ, r ≠ 0 ∧ HasDerivAt (fun t => e (g t).1) (r • axisVec k) s := by
  obtain ⟨k, hk, h1, h2⟩ := exists_axis_near he hf hi hA hs (hg s)
  have h3 : ∀ᶠ t in 𝓝 s, e (g t).1 = e (g t).1 k • axisVec k ∧
      line (dir f e k (e (g t).1)) = (g t).2 :=
    (hgs.continuousAt.eventually h2).mono fun t ht => ht (hg t)
  have hsrc : e.source ∈ 𝓝 (g s).1 := e.open_source.mem_nhds hs
  have h4 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => (g t).1) s := contMDiffAt_fst.comp s hgs
  have h5 : ContDiffAt ℝ ∞ (fun t => e (g t).1) s :=
    ((he.1.contMDiffAt hsrc).comp s h4).contDiffAt
  have h6 := (h5.differentiableAt (by simp)).hasDerivAt
  obtain ⟨l, hl, -, h7⟩ := exists_axis (A := {k}) h6 (h3.mono fun t ht => ⟨k, rfl, ht.1⟩)
  obtain rfl : l = k := hl
  refine ⟨l, hk, h1, h3.mono fun t ht => ht.1, _, fun h => ?_, h7 ▸ h6⟩
  -- a curve with velocity zero in the chart has velocity zero
  have h8 : deriv (fun t => e (g t).1) s = 0 := by rw [h7, h, zero_smul]
  have hsK : (g s).1 ∈ K := fst_mem_of_mem_branches (hg s)
  have hst := e.map_source hs
  let σ : Plane → F × (V →L[ℝ] V) := fun y => (e.symm y, line (dir f e l y))
  have hσ : ContMDiffAt (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, V →L[ℝ] V)) ∞ σ (e (g s).1) :=
    (he.2.contMDiffAt (e.open_target.mem_nhds hst)).prodMk
      ((contDiffAt_line (dir_ne_zero he hf hi hs hsK l)).comp _
        (contDiffAt_dir he hf hst l)).contMDiffAt
  have h9 : g =ᶠ[𝓝 s] fun t => σ (e (g t).1) := by
    filter_upwards [h3, h4.continuousAt.eventually_mem hsrc] with t ht hts
    exact Prod.ext (e.left_inv hts).symm ht.2.symm
  let S : Plane →L[ℝ] EuclideanSpace ℝ (Fin 2) × (V →L[ℝ] V) :=
    mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, V →L[ℝ] V)) σ (e (g s).1)
  have h10 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => e (g t).1) s = (0 : ℝ →L[ℝ] Plane) := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring h8
  have h11 : mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, V →L[ℝ] V)) g s = S.comp (0 : ℝ →L[ℝ] Plane) := by
    rw [h9.mfderiv_eq, ← h10]
    exact mfderiv_comp s (hσ.mdifferentiableAt (by simp))
      (h5.contMDiffAt.mdifferentiableAt (by simp))
  rw [h11, S.comp_zero] at hgi
  exact one_ne_zero (α := ℝ) (hgi rfl)

end Diagram.GraphCurves
