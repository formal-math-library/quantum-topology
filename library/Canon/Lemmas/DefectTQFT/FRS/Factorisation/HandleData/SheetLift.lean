/-
Points of a world sheet lifted to one sheet of its double.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.DefectTQFT.FRS.Cut

/-!
# The two sheets of a double

Inside the world sheet each of the sheets `±t > 0` of a double is a copy of it: the lift to a
sheet is a local diffeomorphism which keeps, on the lower sheet reverses, the orientation.

## Main definitions

* `DefectTQFT.FRS.Double.sheetLift D b`: the lift to the upper or lower sheet.

## Main results

* `DefectTQFT.FRS.Double.sheetLift_spec`: its properties inside.
-/

open CategoryTheory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Double

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} (D : Double X)

theorem exists_incl_eq_sheet (b : Bool) (x : X.carrier) :
    ∃ s, D.incl s = (x, side b * Real.sqrt (D.height x)) := by
  have h : (x, side b * Real.sqrt (D.height x)) ∈ range D.incl := by
    rw [D.range_incl]
    show (side b * Real.sqrt (D.height x)) ^ 2 = D.height x
    rw [mul_pow, Real.sq_sqrt (D.isBoundaryDefining.nonneg x)]
    cases b <;> simp [side]
  exact h

/-- The point over `x` on the sheet `b`. -/
def sheetLift (b : Bool) (x : X.carrier) : D.surface.surface.carrier :=
  (D.exists_incl_eq_sheet b x).choose

@[simp]
theorem incl_sheetLift (b : Bool) (x : X.carrier) :
    D.incl (D.sheetLift b x) = (x, side b * Real.sqrt (D.height x)) :=
  (D.exists_incl_eq_sheet b x).choose_spec

theorem height_pos {x : X.carrier} (hx : x ∈ (𝓡∂ 2).interior X.carrier) : 0 < D.height x := by
  refine (D.isBoundaryDefining.nonneg x).lt_of_ne fun h => ?_
  exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2)).le_bot
    ⟨hx, (D.isBoundaryDefining.eq_zero_iff x).1 h.symm⟩

theorem sheetLift_sign {b : Bool} {x : X.carrier} (hx : x ∈ (𝓡∂ 2).interior X.carrier) :
    0 < side b * (D.incl (D.sheetLift b x)).2 := by
  rw [D.incl_sheetLift]
  have := Real.sqrt_pos.2 (D.height_pos hx)
  cases b <;> simp [side, this]

/-- A point off the middle is the lift of its point to its sheet. -/
theorem eq_sheetLift {b : Bool} {s : D.surface.surface.carrier}
    (h : 0 < side b * (D.incl s).2) : s = D.sheetLift b (D.incl s).1 := by
  refine D.injective_incl (Prod.ext (by rw [D.incl_sheetLift]) ?_)
  have hs : (D.incl s).2 ^ 2 = D.height (D.incl s).1 :=
    (D.range_incl ▸ mem_range_self s : D.incl s ∈ {p : X.carrier × ℝ | p.2 ^ 2 = D.height p.1})
  rw [D.incl_sheetLift, ← hs, Real.sqrt_sq_eq_abs]
  cases b
  · have h' : (D.incl s).2 < 0 := by simpa [side] using h
    simp [side, abs_of_neg h']
  · have h' : 0 < (D.incl s).2 := by simpa [side] using h
    simp [side, abs_of_pos h']

theorem preservesAt_fst {b : Bool} {s : D.surface.surface.carrier}
    (h : 0 < side b * (D.incl s).2) :
    D.surface.surface.orientation.PreservesAt (if b then X.orientation else -X.orientation)
      (fun y => (D.incl y).1) s := by
  cases b
  · exact D.lower_orientation s (by simpa [side] using h)
  · exact D.upper_orientation s (by simpa [side] using h)

/-- Off the middle the projection is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_fst {b : Bool} {s : D.surface.surface.carrier}
    (h : 0 < side b * (D.incl s).2) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ (fun y => (D.incl y).1) s := by
  obtain ⟨A, hA, -⟩ := D.preservesAt_fst h
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => (contMDiff_fst.comp D.contMDiff_incl) y) ?_
  show Function.Bijective fun v => mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s v
  rw [← (funext hA : (fun v => A v) = fun v => mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s v)]
  exact A.bijective

theorem continuous_sheetLift (b : Bool) : Continuous (D.sheetLift b) := by
  rw [(D.incl.continuous.isClosedEmbedding D.injective_incl).isEmbedding.continuous_iff]
  refine Continuous.congr ?_ fun x => (D.incl_sheetLift b x).symm
  exact continuous_id.prodMk
    (continuous_const.mul D.isBoundaryDefining.contMDiff.continuous.sqrt)

/-- **Inside, the lift to a sheet is a local diffeomorphism with the orientation of the sheet.** -/
theorem sheetLift_spec (b : Bool) {x : X.carrier} (hx : x ∈ (𝓡∂ 2).interior X.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ (D.sheetLift b) x ∧
      (if b then X.orientation else -X.orientation).PreservesAt D.surface.surface.orientation
        (D.sheetLift b) x := by
  set π : D.surface.surface.carrier → X.carrier := fun y => (D.incl y).1 with hπ
  have hs := D.sheetLift_sign (b := b) hx
  have hld := D.isLocalDiffeomorphAt_fst hs
  obtain ⟨Φ, hΦs, hΦ⟩ := hld
  have hev : π ∘ D.sheetLift b =ᶠ[𝓝 x] id :=
    Eventually.of_forall fun y => by simp [hπ]
  have hld' : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ (D.sheetLift b) x := by
    have h1 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ Φ.symm x := by
      refine ⟨Φ.symm, ?_, fun _ _ => rfl⟩
      have := Φ.map_source' hΦs
      rw [show Φ.toPartialEquiv (D.sheetLift b x) = x from (hΦ hΦs).symm.trans (by simp)] at this
      exact this
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
    filter_upwards [(D.continuous_sheetLift b).continuousAt.preimage_mem_nhds
      (Φ.open_source.mem_nhds hΦs)] with y hy
    have h2 : Φ.toPartialEquiv (D.sheetLift b y) = y := (hΦ hy).symm.trans (by simp)
    exact ((congrArg Φ.toPartialEquiv.symm h2).symm.trans (Φ.left_inv' hy))
  refine ⟨hld', Manifold.Orientation.PreservesAt.of_comp_left (g := π) (D.preservesAt_fst hs) ?_
    ((contMDiff_fst.comp D.contMDiff_incl).mdifferentiableAt (by simp))
    (hld'.mdifferentiableAt (by simp))⟩
  exact (Manifold.Orientation.preservesAt_id _ x).congr_of_eventuallyEq hev.symm

end DefectTQFT.FRS.Double

end
