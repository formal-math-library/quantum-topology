/-
The cylinders of the graded vector spaces whose braiding is a bicharacter.
-/
import Canon.CraneYetter.StateSpace
import Canon.Lemmas.CraneYetter.BicharacterLines
import Canon.Lemmas.LatticeConjectures.CraneYetter.StateSpaceRank
import Canon.Lemmas.TensorCat.VecG.CStarPositive
import Canon.Lemmas.TensorCat.VecG.SimpleFamily

/-!
# The cylinders of a bicharacter

For the graded vector spaces whose braiding is a bicharacter, the lines are the labels of the
Crane–Yetter theory, and a triangulated cylinder has the same operator as for the pointed category
of the bicharacter.

## Main results

* `CraneYetter.isSimpleLabelling_line`: the lines are the simple objects.
* `CraneYetter.cylinderOperator_line`: the operator of a cylinder.
* `CraneYetter.finrank_stateSpace_line`: the dimension of the state space.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

namespace CraneYetter

variable {G : Type v} [AddCommGroup G] {k : Type u} [Field k] (b : Bicharacter G k)

/-- **The lines are the simple objects.** -/
theorem isSimpleLabelling_line : IsSimpleLabelling k (twist (bicharacterCocycle b)) (line b) :=
  ⟨isRibbon_twist _, ⟨inferInstance, inferInstance⟩,
    VecG.isSemisimple _, fun _ => single_simple _,
    fun _ _ h => Multiplicative.ofAdd.injective (single_iso_iff.1 h), fun X hX =>
      (existsUnique_iso_single_of_simple _ X hX).exists, fun g => by
    classical
    exact (finrank_single_hom_single _ _).trans (if_pos rfl)⟩

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- **The operator of a cylinder** is the same for the lines as for the pointed category. -/
theorem cylinderOperator_line {ι : G → G → G → G → Type*}
    (B : ∀ p q r s, Module.Basis (ι p q r s) k (line b p ⊗ line b q ⟶ line b r ⊗ line b s))
    (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o) :
    cylinderOperator k (twist (bicharacterCocycle b)) (line b) B Z ε =
      cylinderOperator k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk
        (fun p q r s => (B p q r s).map (lineEquiv b p q r s)) Z ε := by
  have h (g : G) : ribbonScalarDim k (twist (bicharacterCocycle b)) (line b g) =
      ribbonScalarDim k (TensorCat.Pointed.quadraticTwist b) (TensorCat.Pointed.mk g) :=
    FurtherTheory.LineStateSum.ribbonScalarDim_line.trans
      (TensorCat.Pointed.ribbonScalarDim_quadraticTwist b _).symm
  simp only [cylinderOperator, h, symbol_line]

/-- The operator in the bases of the morphisms of scalar `1`. -/
theorem cylinderOperator_lineBasis (Z : T.Cylinder) {o : T.Orientation 3} (ε : Z.Orientation o) :
    cylinderOperator k (twist (bicharacterCocycle b)) (line b) (lineBasis b) Z ε =
      cylinderOperator k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk
        (fun p q r s => TensorCat.Pointed.homBasis
          ((TensorCat.Pointed.mk p : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk q)
          (TensorCat.Pointed.mk r ⊗ TensorCat.Pointed.mk s)) Z ε := by
  refine (cylinderOperator_line b (lineBasis b) Z ε).trans (congrArg (fun B =>
    cylinderOperator k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk B Z ε) ?_)
  funext p q r s
  exact Module.Basis.eq_of_apply_eq fun i => by simp [lineBasis]

/-- The dimension of the state space of the graded vector spaces is the rank of the operator of the
pointed category. -/
theorem finrank_stateSpace_line [Finite G] (Z : T.Cylinder) {o : T.Orientation 3}
    (ε : Z.Orientation o) :
    Module.finrank k (stateSpace k (twist (bicharacterCocycle b)) (line b)
        (isSimpleLabelling_line b) (lineBasis b) Z ε (isPremodular_twist _)) =
      (cylinderOperator k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk
        (fun p q r s => TensorCat.Pointed.homBasis
          ((TensorCat.Pointed.mk p : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk q)
          (TensorCat.Pointed.mk r ⊗ TensorCat.Pointed.mk s)) Z ε).rank :=
  (LatticeConjectures.finrank_stateSpace_eq_rank _ _ _ _ _ _).trans
    (congrArg Matrix.rank (cylinderOperator_lineBasis b Z ε))

end CraneYetter
