/-
The residual fields of the interval in scaled coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalBases
import Canon.Lemmas.FieldTheoryResults.BVBFV.UnitFunctional
import Canon.FieldTheoryResults.BVBFV.ResidualSpace

/-!
# The interval in two coordinates

The cohomological residual fields of the interval with two `B`-ends in the coordinates of the
constants `a` and `1`, and the matrices relating the two.

## Main definitions

* `FieldTheoryResults.BVBFV.IntervalWitness.space`: these residual fields.
* `FieldTheoryResults.BVBFV.IntervalWitness.scaling`: the matrices between them.
-/

open scoped Manifold ContDiff Classical
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.IntervalWitness

open _root_.BVBFV IntervalModel IntervalEdge

/-- The cohomological residual fields of the interval in the coordinates of the constant `a`. -/
abbrev space (a : ℝˣ) : ResidualSpace (interval ∅) := ResidualSpace.ofBases (bases a)

instance (a : ℝˣ) : Subsingleton (space a).Res :=
  ⟨fun r s => match r, s with
    | ⟨⟨0, _⟩, i⟩, ⟨⟨0, _⟩, j⟩ =>
      congrArg (Sigma.mk _) (@Subsingleton.elim (Fin 1) _ i j)
    | ⟨⟨0, _⟩, _⟩, ⟨⟨1, _⟩, j⟩ => (show Fin 0 from j).elim0
    | ⟨⟨1, _⟩, i⟩, _ => (show Fin 0 from i).elim0⟩

/-- The only coordinate. -/
def point (a : ℝˣ) : (space a).Res := ⟨0, ⟨0, Nat.one_pos⟩⟩

/-- The identification: the coordinate of `a` is `a` times that of one on the `A`-side and
`a⁻¹` times on the `B`-side. -/
def scaling (a : ℝˣ) : Bool → (space a).Res → (space 1).Res → ℝ :=
  fun b _ _ => if b then (a : ℝ) else ((a⁻¹ : ℝˣ) : ℝ)

/-- A sum over the coordinates has one term. -/
theorem sum_res (a : ℝˣ) (f : (space a).Res → ℝ) : ∑ r, f r = f (point a) :=
  Fintype.sum_subsingleton f _

/-- The coordinate has form degree zero. -/
theorem deg_point (a : ℝˣ) (r : (space a).Res) : (space a).deg r = 0 := by
  rw [Subsingleton.elim r (point a)]; rfl

/-- The form of the coordinate is `a` times that of the coordinate of one. -/
theorem chi_scaled (a : ℝˣ) (x : (interval ∅).M) (w : Fin 0 → EuclideanSpace ℝ (Fin 1)) :
    wedgeValue [⟨(space a).deg (point a), ((space a).chi (point a)).1 x⟩] w =
      a * wedgeValue [⟨(space 1).deg (point 1), ((space 1).chi (point 1)).1 x⟩] w := by
  refine ((wedgeValue_singleton_apply _ _).trans ?_).trans
    (congrArg (_ * ·) (wedgeValue_singleton_apply _ _).symm)
  show (gauge.repA 0 ((bases a).basisA 0 (point 1).2)).1.1 x w =
    (a : ℝ) * (gauge.repA 0 ((bases 1).basisA 0 (point 1).2)).1.1 x w
  have e : (bases a).basisA 0 (point 1).2 = (a : ℝ) • (bases 1).basisA 0 (point 1).2 := by
    show ((IntervalModel.basisA 0).unitsSMul _) (point 1).2 =
      (a : ℝ) • ((IntervalModel.basisA 0).unitsSMul _) (point 1).2
    exact (Basis.unitsSMul_apply (v := IntervalModel.basisA 0) (w := fun _ => a) _).trans
      (congrArg ((a : ℝ) • ·) ((Basis.unitsSMul_apply (v := IntervalModel.basisA 0)
        (w := fun _ => (1 : ℝˣ)) _).trans (one_smul _ _)).symm)
  exact congrArg (fun u => u.1.1 x w) ((congrArg (gauge.repA 0) e).trans (map_smul _ _ _))

/-- The dual form of the coordinate is `a⁻¹` times that of the coordinate of one. -/
theorem chiDual_scaled (a : ℝˣ) (x : (interval ∅).M) (w : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    wedgeValue [⟨0 + 1 - (space a).deg (point a), ((space a).chiDual (point a)).1 x⟩] w =
      ((a⁻¹ : ℝˣ) : ℝ) *
        wedgeValue [⟨0 + 1 - (space 1).deg (point 1), ((space 1).chiDual (point 1)).1 x⟩] w := by
  refine ((wedgeValue_singleton_apply _ _).trans ?_).trans
    (congrArg (_ * ·) (wedgeValue_singleton_apply _ _).symm)
  show (gauge.repB 1 ((bases a).basisB 0 (point 1).2)).1.1 x w =
    ((a⁻¹ : ℝˣ) : ℝ) * (gauge.repB 1 ((bases 1).basisB 0 (point 1).2)).1.1 x w
  have e : (bases a).basisB 0 (point 1).2 =
      ((a⁻¹ : ℝˣ) : ℝ) • (bases 1).basisB 0 (point 1).2 := by
    show ((IntervalModel.basisB 0).unitsSMul _) (point 1).2 =
      ((a⁻¹ : ℝˣ) : ℝ) • ((IntervalModel.basisB 0).unitsSMul _) (point 1).2
    exact (Basis.unitsSMul_apply (v := IntervalModel.basisB 0) (w := fun _ => a⁻¹) _).trans
      (congrArg (((a⁻¹ : ℝˣ) : ℝ) • ·) ((Basis.unitsSMul_apply (v := IntervalModel.basisB 0)
        (w := fun _ => (1 : ℝˣ)⁻¹) _).trans
          ((congrArg (· • _) inv_one).trans (one_smul _ _))).symm)
  exact congrArg (fun u => u.1.1 x w) ((congrArg (gauge.repB 1) e).trans (map_smul _ _ _))

/-- The class of the coordinate. -/
def unitClass : (interval ∅).cohomologyA 0 := (bases 1).basisA 0 (point 1).2

/-- The form of the coordinate represents its class. -/
theorem wedgeValue_chi_one (x : (interval ∅).M) (w : Fin 0 → EuclideanSpace ℝ (Fin 1)) :
    wedgeValue [⟨(space 1).deg (point 1), ((space 1).chi (point 1)).1 x⟩] w =
      (gauge.repA 0 unitClass).1.1 x w := wedgeValue_singleton_apply _ _

/-- The values of a multiple of the representative. -/
theorem smul_repA_apply (b : ℝ) (x : (interval ∅).M) (w : Fin 0 → EuclideanSpace ℝ (Fin 1)) :
    (b • gauge.repA 0 unitClass).1.1 x w = b * (gauge.repA 0 unitClass).1.1 x w := rfl

/-- The class of a multiple of the representative. -/
theorem classA_smul (b : ℝ) :
    (interval ∅).classA 0 (b • gauge.repA 0 unitClass) = b • unitClass :=
  (((interval ∅).classA 0).map_smul _ _).trans (congrArg (b • ·) (gauge.classA_repA 0 unitClass))

/-- The residual action of cohomological residual fields is zero. -/
theorem residualAction_space (a : ℝˣ) {inst : DecidableEq Unit} :
    @ResidualSpace.residualAction _ _ Unit (space a) inst = 0 := by
  funext l
  match l with
  | [⟨Sum.inl (bx, i, r), v⟩, ⟨Sum.inl (b_y, j, s), w⟩] =>
    cases bx <;> cases b_y <;>
      simp [ResidualSpace.residualAction, ResidualSpace.actionCoefficient,
        constantCoefficient, hbarMonomial,
        show ∀ r s, (space a).differential r s = 0 from fun _ _ => rfl]
  | [] => rfl
  | [_] => simp [ResidualSpace.residualAction]
  | [⟨Sum.inr _, _⟩, _] => simp [ResidualSpace.residualAction]
  | [⟨Sum.inl _, _⟩, ⟨Sum.inr _, _⟩] => simp [ResidualSpace.residualAction]
  | _ :: _ :: _ :: _ => simp [ResidualSpace.residualAction]

/-- The frame of a change of coordinates. -/
def scalingFrame (a : ℝˣ) :
    (Bool × Unit × (space a).Res) ⊕ Fin 0 ⊕ Fin 0 ≃ Bool × Unit × (space 1).Res :=
  (Equiv.sumEmpty _ _).trans ((Equiv.refl Bool).prodCongr ((Equiv.refl Unit).prodCongr
    ⟨fun _ => point 1, fun _ => point a, fun r => Subsingleton.elim _ r,
      fun r => Subsingleton.elim _ r⟩))

end FieldTheoryResults.BVBFV.IntervalWitness
