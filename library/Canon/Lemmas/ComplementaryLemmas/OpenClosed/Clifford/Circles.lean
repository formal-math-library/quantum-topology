/-
Injective maps of circles and of surfaces.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Skein.HalfDiscSide
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Injective maps of circles and of surfaces

Tools for the boundary of a surface which is sewn from two surfaces.

## Main results

* `ComplementaryLemmas.Clifford.not_injective_circle_real`: the circle does not embed in the line.
* `ComplementaryLemmas.Clifford.surjective_of_injective_circle`: an injective map of the circle to itself
  is surjective.
* `ComplementaryLemmas.Clifford.not_chain`: arcs of the line do not form a closed chain.
* `ComplementaryLemmas.Clifford.apply_mem_interior`: an injective map of surfaces carries interior points
  to interior points.
* `ComplementaryLemmas.Clifford.not_mem_both`: two surfaces that meet near a point only on the boundary of
  their union do not meet there.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clifford

/-- A continuous function on the circle takes the same value at two opposite points. -/
theorem exists_eq_neg {g : Circle → ℝ} (hg : Continuous g) : ∃ z, g z = g (-z) := by
  have hpre : IsPreconnected (univ : Set Circle) := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact isPreconnected_univ
  have hc : Continuous fun z => g z - g (-z) := by fun_prop
  rcases le_total (g 1) (g (-1)) with h | h
  · obtain ⟨z, -, hz⟩ := hpre.intermediate_value (mem_univ 1) (mem_univ (-1)) hc.continuousOn
      (show (0 : ℝ) ∈ Icc (g 1 - g (-1)) (g (-1) - g (- -1)) from
        ⟨sub_nonpos.2 h, by rw [neg_neg]; exact sub_nonneg.2 h⟩)
    exact ⟨z, sub_eq_zero.1 hz⟩
  · obtain ⟨z, -, hz⟩ := hpre.intermediate_value (mem_univ (-1)) (mem_univ 1) hc.continuousOn
      (show (0 : ℝ) ∈ Icc (g (-1) - g (- -1)) (g 1 - g (-1)) from
        ⟨by rw [neg_neg]; exact sub_nonpos.2 h, sub_nonneg.2 h⟩)
    exact ⟨z, sub_eq_zero.1 hz⟩

/-- The circle does not embed in the line. -/
theorem not_injective_circle_real {g : Circle → ℝ} (hg : Continuous g) :
    ¬ Function.Injective g := by
  intro hi
  obtain ⟨z, hz⟩ := exists_eq_neg hg
  have h1 := congrArg (fun w : Circle => (w : ℂ)) (hi hz)
  simp only [Circle.coe_neg] at h1
  exact Circle.coe_ne_zero z (self_eq_neg.1 h1)

/-- An injective continuous map of the circle to itself is surjective. -/
theorem surjective_of_injective_circle {g : Circle → Circle} (hg : Continuous g)
    (hi : Function.Injective g) : Function.Surjective g := by
  by_contra h
  obtain ⟨a, ha⟩ := not_forall.1 h
  have ha' : ∀ z, g z ≠ a := fun z hz => ha ⟨z, hz⟩
  -- the argument on the circle without one point
  have hslit : ∀ z, ((-(g z / a) : Circle) : ℂ) ∈ Complex.slitPlane := by
    intro z
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, Circle.coe_ne_zero _⟩
    have h1 : (-(g z / a) : Circle) = -1 := Circle.injective_arg (by
      change Complex.arg _ = Complex.arg ((-1 : Circle) : ℂ)
      rw [h, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one])
    exact ha' z (div_eq_one.1 (neg_injective h1))
  refine not_injective_circle_real (g := fun z => Complex.arg (-(g z / a) : Circle)) ?_ ?_
  · have hc : Continuous fun z => -(g z / a) := (hg.div' continuous_const).neg
    exact continuous_iff_continuousAt.2 fun z =>
      (Complex.continuousAt_arg (hslit z)).comp (f := fun z => ((-(g z / a) : Circle) : ℂ))
        (continuous_subtype_val.comp hc).continuousAt
  · intro z w h
    exact hi (div_left_injective (neg_injective (Circle.injective_arg h)))

/-- Arcs of the line do not form a closed chain in which neighbours have only finitely many common
points. -/
theorem not_chain {Y : Type*} [Finite Y] {ρ : Equiv.Perm Y} {T : Set Y} (hT : T.Nonempty)
    (hρ : ∀ y ∈ T, ρ y ∈ T) {u : Y → ℝ} {A : Y → Set ℝ} (hA : ∀ y ∈ T, IsPreconnected (A y))
    (h0 : ∀ y ∈ T, u y ∈ A y) (h1 : ∀ y ∈ T, u (ρ y) ∈ A y) (hne : ∀ y ∈ T, u y ≠ u (ρ y))
    (hfin : ∀ y ∈ T, (A y ∩ A (ρ y)).Finite) : False := by
  obtain ⟨y, hy, hmin⟩ := T.exists_min_image u T.toFinite hT
  have hpow : ∀ k : ℕ, (ρ ^ k) y ∈ T := fun k => by
    induction k with
    | zero => exact hy
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hρ _ ih
  set z := (ρ ^ (orderOf ρ - 1)) y with hz
  have hzT : z ∈ T := hpow _
  have hzy : ρ z = y := by
    rw [hz, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (orderOf_pos ρ),
      pow_orderOf_eq_one]
    rfl
  have hz1 : u y < u z := lt_of_le_of_ne (hmin z hzT) fun e => hne z hzT (by rw [hzy, e])
  have hy1 : u y < u (ρ y) := lt_of_le_of_ne (hmin _ (hρ y hy)) (hne y hy)
  have hf := hfin z hzT
  rw [hzy] at hf
  refine Icc_infinite (lt_min hz1 hy1) (hf.subset (subset_inter ?_ ?_))
  · exact (Icc_subset_Icc_right (min_le_left _ _)).trans
      ((hA z hzT).Icc_subset (by have := h1 z hzT; rwa [hzy] at this) (h0 z hzT))
  · exact (Icc_subset_Icc_right (min_le_right _ _)).trans
      ((hA y hy).Icc_subset (h0 y hy) (h1 y hy))

section Surfaces

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]

/-- An injective continuous map of surfaces carries interior points to interior points. -/
theorem apply_mem_interior {f : X → Y} (hf : Continuous f) (hi : Function.Injective f) {x : X}
    (hx : x ∈ (𝓡∂ 2).interior X) : f x ∈ (𝓡∂ 2).interior Y := by
  set e := extChartAt (𝓡∂ 2) x
  have h1 : e.target ∈ 𝓝 (e x) := by
    have h2 := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) x
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hx)] at h2
  have h3 := (HalfDiscSide.isOpen_image_and_subset_interior (γ := f ∘ e.symm)
    finrank_euclideanSpace_fin isOpen_interior
    (hf.comp_continuousOn ((continuousOn_extChartAt_symm x).mono interior_subset))
    fun u hu v hv h => e.symm.injOn (interior_subset hu) (interior_subset hv) (hi h)).2
  have h4 := h3 (mem_image_of_mem _ (mem_interior_iff_mem_nhds.2 h1))
  rwa [Function.comp_apply, extChartAt_to_inv] at h4

/-- A point which an injective continuous map of surfaces carries to the boundary lies on the
boundary. -/
theorem mem_boundary_of_apply {f : X → Y} (hf : Continuous f) (hi : Function.Injective f) {x : X}
    (hx : f x ∈ (𝓡∂ 2).boundary Y) : x ∈ (𝓡∂ 2).boundary X := by
  by_contra h
  rw [← mem_compl_iff, ModelWithCorners.compl_boundary] at h
  exact (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨apply_mem_interior hf hi h, hx⟩

variable [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 2) Z] [IsManifold (𝓡∂ 2) ∞ Z]
  [T2Space Z] [CompactSpace X] [CompactSpace Y]

/-- Two surfaces that cover a surface and meet near a point only on its boundary do not both
contain the point. -/
theorem not_mem_both [IsManifold (𝓡∂ 2) ∞ X] [IsManifold (𝓡∂ 2) ∞ Y] {j₁ : X → Z} {j₂ : Y → Z}
    (h₁ : Continuous j₁) (hi₁ : Function.Injective j₁) (h₂ : Continuous j₂)
    (hi₂ : Function.Injective j₂) (hu : range j₁ ∪ range j₂ = univ) {U : Set Z} {p : Z}
    (hU : U ∈ 𝓝 p) (hb : ∀ q ∈ U, q ∈ range j₁ → q ∈ range j₂ → q ∉ (𝓡∂ 2).interior Z) :
    ¬ (p ∈ range j₁ ∧ p ∈ range j₂) := by
  rintro ⟨⟨x, rfl⟩, y, hy⟩
  obtain ⟨B, hB, hp, hBU, hconn⟩ :=
    Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 2) (j₁ x) hU
  -- both surfaces have interior points in `B`
  obtain ⟨x', hx', hx'B⟩ :=
    (ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := X)).inter_open_nonempty
    (j₁ ⁻¹' B) (hB.preimage h₁) ⟨x, hp⟩
  obtain ⟨y', hy', hy'B⟩ :=
    (ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := Y)).inter_open_nonempty
    (j₂ ⁻¹' B) (hB.preimage h₂) ⟨y, by rwa [mem_preimage, hy]⟩
  obtain ⟨q, ⟨hqB, hq⟩, hq₁, hq₂⟩ := isPreconnected_closed_iff.1 hconn _ _
    (isCompact_range h₁).isClosed (isCompact_range h₂).isClosed (by rw [hu]; exact subset_univ _)
    ⟨j₁ x', ⟨hx', apply_mem_interior h₁ hi₁ hx'B⟩, mem_range_self _⟩
    ⟨j₂ y', ⟨hy', apply_mem_interior h₂ hi₂ hy'B⟩, mem_range_self _⟩
  exact hb q (hBU hqB) hq₁ hq₂ hq

end Surfaces

end ComplementaryLemmas.Clifford
