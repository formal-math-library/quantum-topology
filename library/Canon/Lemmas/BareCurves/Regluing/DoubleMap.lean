/-
Lemmas only: the map of the doubles of two surfaces.
-/
import Canon.Lemmas.BareCurves.DoubleFunctions
import Canon.Lemmas.BareCurves.HolomorphicEmbedding
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The map of the doubles of two surfaces

## Main definition

* `BareCurves.Double.map`: a map of surfaces on both copies.

## Main result

* `BareCurves.Double.mdifferentiableOn_map`: it is holomorphic where the map is.
-/

open EuclideanHalfSpace Manifold Set SkeinCount TopologicalSpace Topology
open BorderedRiemannSurface (IsHolomorphic)

noncomputable section

namespace BareCurves.Double

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] {f : T → S}

open Classical in
/-- The map `f` on both copies. -/
def map (f : T → S) (x : Double T) : Double S :=
  if x ∈ range upper then upper (f (fold x)) else lower (f (fold x))

theorem fold_map (x : Double T) : fold (map f x) = f (fold x) := by
  unfold map
  split_ifs <;> rfl

theorem map_upper (t : T) : map f (upper t) = upper (f t) := if_pos (mem_range_self t)

theorem map_lower {t : T} (h : t ∈ (𝓡∂ 2).boundary T → f t ∈ (𝓡∂ 2).boundary S) :
    map f (lower t) = lower (f t) := by
  by_cases h1 : lower t ∈ range upper
  · obtain ⟨s, hs⟩ := h1
    obtain ⟨rfl, hb⟩ := upper_eq_lower_iff.1 hs
    rw [← hs, map_upper, upper_eq_lower_iff]
    exact ⟨rfl, h hb⟩
  · exact if_neg h1

theorem map_swap {x : Double T}
    (h : fold x ∈ (𝓡∂ 2).boundary T → f (fold x) ∈ (𝓡∂ 2).boundary S) :
    map f (swap x) = swap (map f x) := by
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := upper_or_lower x
  · rw [swap_upper, map_lower (t := t) h, map_upper, swap_upper]
  · rw [swap_lower, map_lower (t := t) h, map_upper, swap_lower]

/-- The map of the doubles is injective where the map is, if this respects the boundary. -/
theorem injOn_map {O : Set T} (hf : InjOn f O)
    (hb : ∀ t ∈ O, f t ∈ (𝓡∂ 2).boundary S ↔ t ∈ (𝓡∂ 2).boundary T) :
    InjOn (map f) (fold ⁻¹' O) := by
  intro x hx y hy h
  have h1 : fold x = fold y := hf hx hy
    ((fold_map x).symm.trans ((congrArg fold h).trans (fold_map y)))
  obtain ⟨s, hs, rfl | rfl⟩ := exists_of_fold_mem hx <;>
    obtain ⟨t, ht, rfl | rfl⟩ := exists_of_fold_mem hy <;> obtain rfl : s = t := h1
  · rfl
  · rw [map_upper, map_lower (hb s hs).2, upper_eq_lower_iff, hb s hs] at h
    exact upper_eq_lower_iff.2 ⟨rfl, h.2⟩
  · rw [map_upper, map_lower (hb s hs).2, eq_comm, upper_eq_lower_iff, hb s hs] at h
    exact (upper_eq_lower_iff.2 ⟨rfl, h.2⟩).symm
  · rfl

/-- **The map of the doubles is holomorphic.** -/
theorem mdifferentiableOn_map [BorderedRiemannSurface S] [BorderedRiemannSurface T] {O : Opens T}
    (hi : IsOpenEmbedding fun p : O => f p) (hf : IsHolomorphic fun p : O => f p) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (map f) (fold ⁻¹' O) := by
  obtain ⟨h1, h2⟩ := contMDiffOn_of_isHolomorphic hi hf
  intro x hx
  set d := chartAt (EuclideanHalfSpace 2) (f (fold x))
  have hd := chart_mem_atlas (EuclideanHalfSpace 2) (f (fold x))
  let U : Set T := O ∩ f ⁻¹' d.source
  have hU : IsOpen U := h1.continuousOn.isOpen_inter_preimage O.isOpen d.open_source
  let g (t : T) : ℂ := planeEquiv (extChartAt (𝓡∂ 2) (f (fold x)) (f t))
  have hg (t : T) : g t = toComplex (d (f t)) := rfl
  have hgd (t : T) (ht : t ∈ U) : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g t
      ((planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) ∘L
        tangentCoordChange (𝓡∂ 2) (f t) (f (fold x)) (f t) ∘L surfaceDeriv f t) := by
    have h3 := ((h1.contMDiffAt (O.isOpen.mem_nhds ht.1)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) ht.2).hasMFDerivAt
    rw [mfderiv_extChartAt_eq_tangentCoordChange ht.2] at h4
    exact (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasMFDerivAt.comp t (h4.comp t h3)
  have key : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (extend g) (fold ⁻¹' U) := by
    refine mdifferentiableOn_extend hU (fun t ht => (hgd t ht).mdifferentiableAt) (fun t ht => ?_)
      fun t ht hb => ?_
    · have h3 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) =
          turn (EuclideanSpace.single 1 1) := by simp [turn]
      have h4 (v : EuclideanSpace ℝ (Fin 2)) : mvfderiv (𝓡∂ 2) g t v = planeEquiv
          (tangentCoordChange (𝓡∂ 2) (f t) (f (fold x)) (f t) (surfaceDeriv f t v)) :=
        DFunLike.congr_fun (hgd t ht).mfderiv v
      refine (h4 _).trans (Eq.trans ?_ (congrArg (Complex.I * ·) (h4 _)).symm)
      rw [h3, (h2 t ht.1).2.2, tangentCoordChange_turn (mem_extChartAt_source _)
        ((extChartAt_source (𝓡∂ 2) (f (fold x))).symm ▸ ht.2), planeEquiv_turn]
    · exact (im_toComplex_eq_zero hd ht.2).2 ((h2 t ht.1).1.2 hb)
  have hmem {y : Double T} (hy : fold y ∈ U) : map f y ∈ (chart d hd).source ∧
      chart d hd (map f y) = extend g y := by
    refine ⟨by
      show fold (map f y) ∈ d.source
      rw [fold_map]
      exact hy.2, ?_⟩
    obtain ⟨t, ht, rfl | rfl⟩ := exists_of_fold_mem hy
    · rw [map_upper, extend_upper]
      exact coord_upper d (f t)
    · rw [map_lower (h2 t ht.1).1.2, extend_lower (f := g) (s := t) fun hb =>
        (im_toComplex_eq_zero hd ht.2).2 ((h2 t ht.1).1.2 hb)]
      exact coord_lower hd ht.2
  have hdm : chart d hd ∈ atlas ℂ (Double S) := ⟨d, hd, rfl⟩
  have hxU : fold x ∈ U := ⟨hx, mem_chart_source _ _⟩
  have h3 := (key x hxU).mdifferentiableAt ((hU.preimage continuous_fold).mem_nhds hxU)
  refine (MDifferentiableAt.congr_of_eventuallyEq (MDifferentiableAt.comp x (g := (chart d hd).symm)
    (mdifferentiableAt_atlas_symm hdm ?_) h3) ?_).mdifferentiableWithinAt
  · exact (hmem hxU).2 ▸ (chart d hd).map_source (hmem hxU).1
  · filter_upwards [(hU.preimage continuous_fold).mem_nhds hxU] with y hy
    rw [Function.comp_apply, ← (hmem hy).2, (chart d hd).left_inv (hmem hy).1]

end BareCurves.Double
