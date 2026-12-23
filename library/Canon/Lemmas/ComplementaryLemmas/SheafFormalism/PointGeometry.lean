import Canon.Lemmas.ComplementaryLemmas.BoundedCoherent.Field
import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.Basic
import Canon.Lemmas.Quasicategory.NerveCube

/-!
# The derived geometry of a point

A point with a symmetric monoidal triangulated category of sheaves.  All fibre products are points.
For the point `Spec k` the sheaves are the complexes of vector spaces over `k`.
-/

universe u v₂ u₂

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial AlgebraicGeometry SSet

namespace ComplementaryLemmas

section Triangulated

variable (T : Type u₂) [Category.{v₂} T] [MonoidalCategory T] [SymmetricCategory T]
  [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [(isBoundedPseudoCoherent.{v₂} T).IsTriangulated]

/-- The nerve of the point has one simplex in each degree. -/
theorem nervePUnit_simplex_eq {n : ℕ} (x y : (nerve PUnit.{u + 1}) _⦋n⦌) : x = y :=
  ComposableArrows.ext (fun _ => rfl) fun _ _ => Subsingleton.elim _ _

/-- All cubes in the nerve of the point are cartesian. -/
theorem isCartesianCube_nervePUnit {k : ℕ} (q : cube.{u} k ⟶ nerve PUnit.{u + 1}) :
    IsCartesianCube q :=
  (NerveCube.isCartesianCube_iff q).2 ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩

/-- The derived geometry of a point with the sheaves `T`. -/
def pointGeometry : DerivedGeometry.{u, u, v₂, u₂} PUnit.{u + 1} where
  DSch := nerve PUnit.{u + 1}
  quasicategory := inferInstance
  incl := 𝟙 _
  trunc := 𝟙 _
  adj := Bicategory.Adjunction.id _
  isIso_unit := ⟨(Bicategory.rightUnitor _).hom, (Bicategory.rightUnitor _).inv_hom_id,
    (Bicategory.rightUnitor _).hom_inv_id⟩
  fiberSquare _ _ := SSet.const (nerveEquiv.symm PUnit.unit)
  isCartesian_fiberSquare _ _ := isCartesianCube_nervePUnit _
  fiberSquare_zero _ _ := nervePUnit_simplex_eq _ _
  fiberSquare_one _ _ := nervePUnit_simplex_eq _ _
  tripleCube _ := SSet.const (nerveEquiv.symm PUnit.unit)
  tripleCube_face _ _ := nerve_hom_ext_of_vertices fun _ => nervePUnit_simplex_eq _ _
  isCartesian_tripleCube _ := isCartesianCube_nervePUnit _
  qcoh := constantFormalism _ T
  preadditive _ := inferInstanceAs (Preadditive T)
  hasZeroObject _ := inferInstanceAs (HasZeroObject T)
  hasShift _ := inferInstanceAs (HasShift T ℤ)
  shiftAdditive _ n := inferInstanceAs (shiftFunctor T n).Additive
  pretriangulated _ := inferInstanceAs (Pretriangulated T)
  isTriangulated _ := inferInstanceAs (isBoundedPseudoCoherent.{v₂} T).IsTriangulated

end Triangulated

section Field

attribute [local instance] TensorComplexes.derivedMonoidal TensorComplexes.derivedSymmetric

variable (k : Type u) [Field k] [HasDerivedCategory.{u} (ModuleCat.{u} k)]

/-- The point `Spec k`. -/
abbrev pointOfField : DerivedGeometry.{0, 0, u, u + 1} PUnit.{1} :=
  pointGeometry (DerivedCategory (ModuleCat.{u} k))

/-- The coherent complexes on `Spec k` are those with bounded and finite-dimensional cohomology. -/
theorem isCoh_pointOfField (Z : (pointOfField k).Ho) :
    (pointOfField k).isCoh Z = DerivedCategory.noetherianHomology k :=
  isBoundedPseudoCoherent_eq_noetherianHomology

end Field

end ComplementaryLemmas
