/-
Tests for circles that bound a flat disc.
-/
import Canon.Knot.FlatDiscBoundary
import Canon.Knot.SphereUnknot
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Surface.Curve
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Tests for circles bounding a flat disc

* A circle bounding a flat disc bounds an embedded disc and is a simple closed curve.
* The round circle of the plane in space and the standard unknot of the 3-sphere bound flat discs,
  and homeomorphisms preserve the property.
* The core of the solid torus bounds none; neither does a point, a disc or an unbounded set.
-/

noncomputable section

namespace Knot

open Topology Metric Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C : Set X}

/-- The boundary of a flat disc bounds a disc in the sense of `Surface.BoundsDisk`. -/
theorem BoundsFlatDisc.boundsDisk (h : BoundsFlatDisc C) : Surface.BoundsDisk C := by
  obtain ⟨d, hd, rfl⟩ := h
  refine ⟨fun z => d ((z : ℂ), 0), hd.isEmbedding.comp ((isEmbedding_prodMkLeft 0).comp
    IsEmbedding.subtypeVal), ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨((z : ℂ), 0), ⟨hz, rfl⟩, rfl⟩
  · rintro ⟨⟨z, t⟩, ⟨hz, rfl⟩, rfl⟩
    exact ⟨⟨z, mem_closedBall_zero_iff.2 hz.le⟩, hz, rfl⟩

/-- The boundary of a flat disc is a simple closed curve. -/
theorem BoundsFlatDisc.isSimpleClosedCurve (h : BoundsFlatDisc C) :
    Surface.IsSimpleClosedCurve C :=
  h.boundsDisk.isSimpleClosedCurve

/-- A homeomorphism carries the boundary of a flat disc to one. -/
theorem BoundsFlatDisc.image (h : BoundsFlatDisc C) (e : X ≃ₜ Y) : BoundsFlatDisc (e '' C) := by
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨e ∘ d, e.isOpenEmbedding.comp hd, image_comp _ _ _⟩

/-- The round circle of a plane in space bounds a flat disc. -/
theorem boundsFlatDisc_round :
    BoundsFlatDisc {p : ℂ × ℝ | ‖p.1‖ = 1 ∧ p.2 = 0} :=
  ⟨id, IsOpenEmbedding.id, image_id _⟩

/-- The coordinates of space as a plane and a line. -/
def planeLine : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.1.re, p.1.im, p.2]
  invFun x := (⟨x 0, x 1⟩, x 2)
  left_inv p := by simp
  right_inv x := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) (by fun_prop)

/-- The standard unknot of the 3-sphere bounds a flat disc. -/
theorem boundsFlatDisc_sphereUnknot : BoundsFlatDisc sphereUnknot := by
  refine ⟨stereoInv ∘ planeLine, isOpenEmbedding_stereoInv.comp planeLine.isOpenEmbedding, ?_⟩
  have hnorm : ∀ z : ℂ, ‖(!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3))‖ = ‖z‖ := fun z => by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Fin.sum_univ_three, Complex.normSq_apply]
    simp [sq]
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, ⟨hz, rfl⟩, rfl⟩
    have : ‖(planeLine (z, 0) : EuclideanSpace ℝ (Fin 3))‖ = 1 := (hnorm z).trans hz
    refine ⟨?_, ?_⟩
    · simp [stereoInv, stereoVec, planeLine]
    · simp [stereoInv, stereoVec, this]
  · rintro ⟨h2, h3⟩
    have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, h2, h3] at hx
    have hz : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simpa [sq] using hx
    refine ⟨(⟨x.1 0, x.1 1⟩, 0), ⟨hz, rfl⟩, Subtype.ext ?_⟩
    have h1 := (hnorm ⟨x.1 0, x.1 1⟩).trans hz
    have hv : stereoVec (planeLine (⟨x.1 0, x.1 1⟩, 0)) = (2 : ℝ) • x.1 := by
      ext i
      fin_cases i <;> simp [stereoVec, planeLine, h2, h3, h1]
    show ‖stereoVec (planeLine _)‖⁻¹ • stereoVec (planeLine _) = x.1
    rw [hv, norm_smul, mem_sphere_zero_iff_norm.1 x.2, smul_smul]
    simp

/-- A point bounds no flat disc. -/
theorem not_boundsFlatDisc_singleton : ¬ BoundsFlatDisc ({(0, 0)} : Set (ℂ × ℝ)) := by
  rintro ⟨d, hd, h⟩
  have h1 : d (1, 0) ∈ ({(0, 0)} : Set (ℂ × ℝ)) := h ▸ ⟨(1, 0), by simp, rfl⟩
  have h2 : d (-1, 0) ∈ ({(0, 0)} : Set (ℂ × ℝ)) := h ▸ ⟨(-1, 0), by simp, rfl⟩
  have := congrArg Prod.fst (hd.injective ((mem_singleton_iff.1 h1).trans h2.symm))
  norm_num at this

/-- A closed disc is not the boundary of a flat disc. -/
theorem not_boundsFlatDisc_disc :
    ¬ BoundsFlatDisc {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ p.2 = 0} := by
  intro h
  obtain ⟨γ, hγ, hγr⟩ := h.isSimpleClosedCurve
  have hs : Surface.IsSimpleClosedCurve (closedBall (0 : ℂ) 1) := by
    have hmem : ∀ z, (γ z).2 = 0 := fun z => (hγr.subset (mem_range_self z)).2
    refine ⟨fun z => (γ z).1, ?_, ?_⟩
    · refine (IsEmbedding.of_comp (g := fun w : ℂ => (w, (0 : ℝ))) ?_ (by fun_prop) ?_)
      · exact continuous_fst.comp hγ.continuous
      · convert hγ using 1
        exact funext fun z => Prod.ext rfl (hmem z).symm
    · ext w
      constructor
      · rintro ⟨z, rfl⟩
        exact mem_closedBall_zero_iff.2 (hγr.subset (mem_range_self z)).1
      · intro hw
        obtain ⟨z, hz⟩ := hγr.superset (show (w, (0 : ℝ)) ∈ _ from
          ⟨mem_closedBall_zero_iff.1 hw, rfl⟩)
        exact ⟨z, by simp [hz]⟩
  refine hs.not_isPreconnected_diff_pair (x := (1 : ℂ)) (y := -1) (by simp) (by simp) (by norm_num) ?_
  refine Convex.isPreconnected (convex_iff_openSegment_subset.2 fun x hx y hy => ?_)
  rcases eq_or_ne x y with rfl | hne
  · simpa using hx
  have hi := (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset hx.1 hy.1 hne
  rw [interior_closedBall _ one_ne_zero] at hi
  intro z hz
  refine ⟨ball_subset_closedBall (hi hz), fun hz' => ?_⟩
  have := mem_ball_zero_iff.1 (hi hz)
  rcases hz' with rfl | rfl <;> simp at this

/-- An unbounded set bounds no flat disc. -/
theorem not_boundsFlatDisc_cylinder :
    ¬ BoundsFlatDisc {p : ℂ × ℝ | ‖p.1‖ = 1} := by
  intro h
  obtain ⟨γ, hγ, hγr⟩ := h.isSimpleClosedCurve
  obtain ⟨R, hR⟩ := (isCompact_range hγ.continuous).isBounded.subset_closedBall 0
  have hmem := hR (hγr.superset (show ((1 : ℂ), |R| + 1) ∈ _ from norm_one))
  have := (mem_closedBall_zero_iff.1 hmem).trans (le_abs_self R)
  have h2 : |R| + 1 ≤ ‖((1 : ℂ), |R| + 1)‖ := by
    simp [Prod.norm_def, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |R| + 1)]
  linarith

/-- The core of the solid torus bounds no flat disc in it. -/
theorem not_boundsFlatDisc_solidTorus_core :
    ¬ BoundsFlatDisc {p : Circle × ℂ | p.2 = 0} := by
  intro h
  refine Surface.not_isContractibleCurve_of_retraction
    ⟨fun z : Circle => (z, (0 : ℂ)), by fun_prop⟩ (isEmbedding_prodMkLeft (0 : ℂ))
    ⟨Prod.fst, continuous_fst⟩ (fun _ => rfl) ?_
  convert h.boundsDisk.isContractibleCurve using 1
  ext ⟨z, w⟩
  exact ⟨by rintro ⟨z', h'⟩; exact (congrArg Prod.snd h').symm, fun hw => ⟨z, Prod.ext rfl hw.symm⟩⟩

end Knot

end
