/-
Stabilisation of framed bordisms and rotation of the new direction.
-/
import Canon.CobordismGeneral.Slices.Proofs.Point
import Canon.FusionFieldTheory.GradedVect.Proofs.Rotation.ContinuousAction

/-!
# Stabilisation and rotations

A framed family of dimension `n` and a family of stable frames give sliced values. With the
standard frame their product with the interval is the stabilised family, the family times the
interval framed by the last direction. The orthogonal group `O(n)` is bordered into `O(n + 1)`.

## Main definitions

* `FusionFieldTheory.Rotation.slicedFamily u σ`: the sliced values of frames and a framing.
* `FusionFieldTheory.Rotation.stabilisation n`: the stabilised families, as a map of diagrams.
* `FusionFieldTheory.Rotation.borderMap n`: `O(n)` in `O(n + 1)` as a continuous homomorphism.
* `FusionFieldTheory.Rotation.standardSliced n`: the sliced values with the standard frame.

## Main results

* `FusionFieldTheory.Rotation.stabilisation_continuousPoint`: the point goes to the point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismLow (continuousBord continuousPoint objectIndex stdRestrict Opens.fieldBord)
open CobordismGeneral.Slices

noncomputable section

namespace FusionFieldTheory.Rotation

variable {n m m' : ℕ} {a b : SimplexCategory}

/-- A stable frame as an orthogonal matrix. -/
def frameMatrix : C(StableFrames n, Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :=
  ⟨fun A ↦ A, continuous_id⟩

/-- The sliced values given by a family of stable frames and a framing. -/
def slicedFamily {k : Fin n → ℕ} (u : C(Canon.TopologicalSimplex a.len, StableFrames n))
    (σ : StructuredFamily (framingStructure n) m k a) :
    StructuredFamily (fieldStructure (slicedType n)) m k a :=
  ⟨σ.family, ({
    value := fun p ↦ (slicedVectors (u p.1.2) ((σ.str : Framing _).vec p),
      (StableFrames.direction (u p.1.2)).toLastTimes)
    continuous_value := by
      have hu : Continuous fun p : σ.family.total ↦ u p.1.2 :=
        u.continuous.comp (continuous_snd.comp continuous_subtype_val)
      refine (continuous_pi fun j ↦ ?_).prodMk
        ((Directions.toLastTimes.comp StableFrames.direction).continuous.comp hu)
      exact continuous_finsetSum _ fun i _ ↦ (((continuous_apply j).comp (continuous_apply _)).comp
        (StableFrames.continuous_matrix.comp hu)).smul
          ((continuous_apply i).comp (σ.str : Framing _).continuous_vec)
    isAdmissible := fun p ↦ isAdmissible_slicedVectors
      ((σ.str : Framing _).linearIndependent p) ((σ.str : Framing _).span_eq p) (u p.1.2) } :
      TangentField (slicedType n) σ.family.total)⟩

/-- Sliced values commute with reindexing. -/
theorem slicedFamily_reindex {k k' : Fin n → ℕ}
    (u : C(Canon.TopologicalSimplex b.len, StableFrames n))
    (σ : StructuredFamily (framingStructure n) m k b) (φ : Fin m → Option (Fin m'))
    (h : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (slicedFamily u σ).reindex φ h f =
      slicedFamily (u.comp (Canon.TopologicalSimplex.map f)) (σ.reindex φ h f) :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- The framed families with the last basis vector as direction. -/
def standardSliced (n : ℕ) :
    Functor.uncurry.obj (continuousBord n) ⟶ Opens.fieldBord (slicedType n) where
  app d :=
    { app := fun L ↦ ↾fun σ ↦ slicedFamily (a := L.unop) (ContinuousMap.const _ default)
        (σ : StructuredFamily (framingStructure n) _ (fun i ↦ (d.2.unop i).len) L.unop)
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        (slicedFamily_reindex (b := L.unop) (ContinuousMap.const _ default)
          (σ : StructuredFamily (framingStructure n) _ (fun i ↦ (d.2.unop i).len) L.unop)
          some (fun _ ↦ OrderHom.id) f.unop).symm }
  naturality d d' f := by
    ext L σ
    refine (congrArg (fun τ ↦ slicedFamily (a := L.unop) (ContinuousMap.const _ default)
      (τ : StructuredFamily (framingStructure n) _ (fun i ↦ (d'.2.unop i).len) L.unop))
        (CobordismLow.Opens.gammaSpace_map_apply f σ)).trans ?_
    exact (slicedFamily_reindex (b := L.unop) (ContinuousMap.const _ default)
      (σ : StructuredFamily (framingStructure n) _ (fun i ↦ (d.2.unop i).len) L.unop) _ _
      (𝟙 L.unop)).symm.trans (CobordismLow.Opens.fieldBord_map_apply f _).symm

/-- **Stabilisation**: the products with the interval framed by the last direction. -/
def stabilisation (n : ℕ) : forgetLast n ⋙ Functor.uncurry.obj (continuousBord n) ⟶
    Functor.uncurry.obj (continuousBord (n + 1)) :=
  Functor.whiskerLeft (forgetLast n) (standardSliced n) ≫ suspension

/-- Stabilisation takes the point to the point. -/
theorem stabilisation_continuousPoint (n : ℕ) :
    ((stabilisation n).app (objectIndex (n + 1))).app (op ⦋0⦌) (continuousPoint n) =
      continuousPoint (n + 1) :=
  (congrArg (((suspension (n := n)).app (objectIndex (n + 1))).app (op ⦋0⦌))
    (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl :
      ((standardSliced n).app (objectIndex n)).app (op ⦋0⦌) (continuousPoint n) =
        slicedPoint default)).trans suspension_app_slicedPoint

/-- The orthogonal group in the next one, as a continuous homomorphism. -/
def borderMap (n : ℕ) :
    Matrix.orthogonalGroup (Fin n) ℝ →ₜ* Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  ContinuousMonoidHom.mk borderHom <| by
    have h : Continuous fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦
        frameMatrix (g • (default : StableFrames n)) :=
      frameMatrix.continuous.comp (continuous_id.smul continuous_const)
    exact h.congr fun g ↦ Subtype.ext (Matrix.mul_one _)

end FusionFieldTheory.Rotation
