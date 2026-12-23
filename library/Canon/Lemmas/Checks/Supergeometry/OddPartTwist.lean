/-
Twists of dimension 0|1 given by closed and open parts of the manifold.
-/
import Canon.Lemmas.Checks.Supergeometry.PartLocus
import Canon.Lemmas.Supergeometry.Line.PartTwist
import Canon.Supergeometry.EuclideanFieldTheory

/-!
# Twists of dimension `0|1` of rank at most one

For a closed and open part `P` of a manifold `X` there is the twist over `X` that is constant on the
bordisms in `P` and zero on those with a point outside.

## Main definitions

* `Supermanifold.EuclideanTwist.ofPart I P`: the twist; for `P = X` it is the constant twist.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {S : Supermanifold.{u}} {B₁ B₂ B : EuclideanBordism I X S} {P : Clopens X}

theorem EuclideanBordism.Union.cutProduct_val (w : Union B₁ B₂ B) {U : Opens S.space}
    (x : (cutFunctions (B₁.within P)).sections U) (y : (cutFunctions (B₂.within P)).sections U) :
    ((cutProduct (B₁.within P) (B₂.within P) (B.within P)).app U x y).1 =
      (mulBilinear S).app U x.1 y.1 :=
  Supermanifold.cutProduct_val w.within_eq.ge x y

open EuclideanBordism

variable (I P) in
/-- The twist of a closed and open part of a manifold. -/
def EuclideanTwist.ofPart : EuclideanTwist.{u} I X where
  obj B := cutFunctions (B.within P)
  map {_ _ f} _ _ h := (pullbackMap f).cut h.mem_within
  isPullback_map {_ _ f} _ _ h := (isPullback_pullbackMap f).cut h.mem_within
  map_id _ _ _ _ := rfl
  map_comp _ _ _ _ := rfl
  map_flip _ _ _ _ := rfl
  union {_} B₁ B₂ B _ := cutProduct (B₁.within P) (B₂.within P) (B.within P)
  isTensor_union {S} _ _ _ w := by
    rw [w.within_eq]
    exact (isTensor_mulBilinear S).cut _ _
  union_comm {S} _ _ _ w w' _ _ U x y p q hx hy := Subtype.ext <| by
    refine (w.cutProduct_val x y).trans (Eq.trans ?_ (congrArg ((-1 : ℤ) ^ (p * q) • ·)
      (w'.cutProduct_val y x).symm))
    exact (S.functions U).mul_comm_of_parity (congrArg Subtype.val hx) (congrArg Subtype.val hy)
  union_assoc {S} _ _ _ _ _ _ w₁₂ w w₂₃ w' _ _ _ U x y z := Subtype.ext <| by
    rw [w.cutProduct_val, w₁₂.cutProduct_val, w'.cutProduct_val, w₂₃.cutProduct_val]
    exact mul_assoc (G := S.functions U) _ _ _
  map_union {_ S f} _ _ _ _ _ _ w' w _ _ _ _ _ U x y := Subtype.ext <| by
    refine (congrArg ((pullbackMap f).app U) (w.cutProduct_val x y)).trans
      (Eq.trans ?_ (w'.cutProduct_val _ _).symm)
    exact map_mul (f.pullback U).toAlgHom _ _
  one B _ := cutOne (B.within P)
  isFreeOn_one _ h := isFreeOn_cutOne (within_eq_top h)
  map_one {_ _ f} _ _ h _ _ := Subtype.ext (pullback_indicator f h.mem_within ⊤)
  one_union {S} B₀ _ _ w hB _ _ U x := Subtype.ext <| by
    refine (w.cutProduct_val _ x).trans (Eq.trans ?_ (indicator_mul_val
      (le_top.trans (within_eq_top hB (P := P)).ge) x))
    exact congrArg ((mulBilinear S).app U · x.1) (restrict_indicator _ le_top)

end Supermanifold

end
