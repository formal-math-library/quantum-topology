/-
The identity of a manifold as a bundle of the trivial group.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Bundles of the trivial group

The one-point group is a Lie group of dimension zero.  The identity of a manifold is a smooth
principal bundle of this group, and the zero form is its connection.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.TrivialGroup

/-- The charts of the one-point group. -/
@[instance_reducible]
def charts : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Unit := ChartedSpace.ofDiscreteTopology

attribute [local instance] charts

/-- The one-point group is a Lie group. -/
theorem lieGroup : LieGroup (𝓡 0) ∞ Unit :=
  have := IsManifold.of_discreteTopology (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) ∞ (M := Unit)
  { contMDiff_mul := contMDiff_of_subsingleton
    contMDiff_inv := contMDiff_of_subsingleton }

attribute [local instance] lieGroup

variable (M : Type) [TopologicalSpace M]

/-- The action of the trivial group. -/
@[instance_reducible]
def trivialAction : MulAction Unitᵐᵒᵖ M where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The trivial action is continuous. -/
theorem continuousSMul_trivialAction : @ContinuousSMul Unitᵐᵒᵖ M (trivialAction M).toSMul _ _ :=
  @ContinuousSMul.mk _ _ (trivialAction M).toSMul _ _ continuous_snd

/-- A space times the trivial group as a trivialisation of its identity. -/
def trivialization : Trivialization Unit (id : M → M) where
  toOpenPartialHomeomorph := (Homeomorph.prodUnique M Unit).symm.toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := Set.univ_prod_univ.symm
  proj_toFun _ _ := rfl

/-- The identity of a space as a principal bundle of the trivial group. -/
abbrev bundle : PrincipalBundle.{0} Unit M where
  E := M
  mulAction := trivialAction M
  continuousSMul := continuousSMul_trivialAction M
  proj := id
  proj_smul _ _ := rfl
  exists_trivialization _ := ⟨trivialization M, trivial, fun _ _ _ => rfl⟩

variable {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- This bundle is smooth. -/
theorem isSmooth : (bundle M).IsSmooth IM (𝓡 0) IM where
  contMDiff_proj := contMDiff_id
  exists_trivialization _ := ⟨trivialization M, trivial, fun _ _ _ => rfl,
    (contMDiff_id.prodMk (contMDiff_const (c := ()))).contMDiffOn, contMDiff_fst.contMDiffOn⟩
  contMDiff_smul := contMDiff_fst

/-- The zero form is its connection. -/
theorem isConnection : (bundle M).IsConnection (𝓡 0) IM (isSmooth M IM) 0 where
  contMDiff := contMDiff_of_subsingleton
  equivariant _ _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  vertical _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

end ChernSimons.TrivialGroup
