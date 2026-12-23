/-
The flat disc with two boundary fields as a two-point disc.
-/
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.FlatFilling

/-!
# The flat two-point disc and its turned double

Every pair of boundary fields sits at the top and the bottom of the flat disc, and the sphere over
this disc, turned so that its marks are over them, is read by its points in space.

## Main definitions

* `DefectTQFT.FRS.TwoPointDisc.flat`: the disc.
* `DefectTQFT.FRS.TwoPointDisc.flatTurned`: its double.

## Main results

* `DefectTQFT.FRS.TwoPointDisc.isDiscDoubleCoord_turned`: the coordinates of the turned sphere.
-/

open CategoryTheory MonoidalCategory MonObj DGGPR Set
open DefectTQFT.FlatDisc DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointDisc

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'}

/-- The flat disc with the fields `ψ` at the top and `ψ'` at the bottom. -/
def flat (ψ : boundaryFields k M N U) (ψ' : boundaryFields k N M U') :
    TwoPointDisc A M N U U' ψ ψ' where
  sheet := discPair (fun b => bif b then M else N) (c := fun b => bif b then U else U')
    (fun | true => ψ.1 | false => ψ'.1) (fun | true => ψ.2 | false => ψ'.2)
  coord := flatCoord
  coord_smooth := contMDiff_flatCoord
  coord_injective := flatCoord_injective
  coord_range := range_flatCoord
  coord_positive _ u v h := (FlatDisc.isPositivePair_iff u v).1 h
  isEmpty_bulk := inferInstanceAs (IsEmpty Empty)
  bdryEquiv := Equiv.refl Bool
  bdry_pole b := ⟨flatCoord_end b, isBoundaryPositive_endVec b⟩
  upper_field := ⟨rfl, rfl, rfl, rfl⟩
  lower_field := ⟨rfl, rfl, rfl, rfl⟩

/-- The turned sphere over the flat disc, as its double. -/
def flatTurned (ψ : boundaryFields k M N U) (ψ' : boundaryFields k N M U') :
    Double (flat ψ ψ').sheet :=
  turnedDouble (fun b => bif b then M else N) (c := fun b => bif b then U else U')
    (fun | true => ψ.1 | false => ψ'.1) (fun | true => ψ.2 | false => ψ'.2)

/-- **The turned sphere is read by its points in space.** -/
theorem isDiscDoubleCoord_turned :
    IsDiscDoubleCoord (flat ψ ψ') (flatTurned ψ ψ') fun s => (0, spacePoint (turn s)) := by
  intro s
  have hs := sqLength_spacePoint (turn s)
  show ((0 : Fin 1), spacePoint (turn s)) = (0, ((flatCoord (flatProj (turn s))).1,
    (if 0 ≤ (spacePoint (turn s)).2.1 then (1 : ℝ) else -1) *
      Real.sqrt (1 - (flatCoord (flatProj (turn s))).1 ^ 2 -
        (flatCoord (flatProj (turn s))).2 ^ 2), (flatCoord (flatProj (turn s))).2))
  rw [flatCoord_flatProj]
  generalize spacePoint (turn s) = p at hs ⊢
  obtain ⟨x, y, z⟩ := p
  simp only [sqLength] at hs
  have he : 1 - x ^ 2 - z ^ 2 = y ^ 2 := by linarith
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  show y = (if 0 ≤ y then (1 : ℝ) else -1) * Real.sqrt (1 - x ^ 2 - z ^ 2)
  rw [he, Real.sqrt_sq_eq_abs]
  split_ifs with h
  · rw [abs_of_nonneg h, _root_.one_mul]
  · rw [abs_of_neg (not_le.1 h), neg_one_mul, neg_neg]

end DefectTQFT.FRS.TwoPointDisc

end
