import Canon.Algebra.Category.LieAlgCat.Basic
import Canon.AlgebraicGeometry.Group.Affine.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Lie.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Semisimple


universe u

open CategoryTheory TensorProduct AlgebraicGeometry.FunctorOfPoints

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k] {K : Type u} [Field K]

local notation "K̄" => CommAlgCat.of K (AlgebraicClosure K)

structure SmoothConnectedNormalSubgroup (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] where
  group : CommAlgCat.{u} K ⥤ GrpCat.{u}
  [corep : (group ⋙ forget GrpCat).IsCorepresentable]
  ι : group ⟶ G
  isClosedEmbedding : IsClosedEmbedding ι
  isSmooth : IsSmooth group
  isConnected : IsConnected group
  normal : ∀ R, (ι.app R).hom.range.Normal

attribute [instance] SmoothConnectedNormalSubgroup.corep

variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]

def IsDerivedSubgroup {H : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(H ⋙ forget GrpCat).IsCorepresentable]
    (ι : H ⟶ G) : Prop :=
  IsClosedEmbedding ι ∧ IsSmooth H ∧
    (ι.app K̄).hom.range = commutator (G.obj K̄)

def IsLinearAlgebraicGroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : Prop :=
  ∃ _ : (G ⋙ forget GrpCat).IsCorepresentable, IsLinear G

variable (k) in
abbrev LinearAlgebraicGroupCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsLinearAlgebraicGroup (k := k))

def lieAlgebra (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : Subgroup (G.obj (.of k (DualNumber k))) :=
  (G.map (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k))).hom.ker

instance instSMulLieAlgebra (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : SMul k (lieAlgebra G) where
  smul c x :=
    ⟨(G.map (CommAlgCat.ofHom (TrivSqZeroExt.map (c • LinearMap.id (M := k))))).hom x.1, by
    have h : CommAlgCat.ofHom (TrivSqZeroExt.map (c • LinearMap.id (R := k) (M := k))) ≫
        CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k) =
          CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k) :=
      CommAlgCat.hom_ext (AlgHom.ext fun _ => TrivSqZeroExt.fst_map _ _)
    have hx := congrArg (fun f => (G.map f).hom x.1) h
    simp only [Functor.map_comp, GrpCat.comp_apply] at hx
    exact MonoidHom.mem_ker.mpr (hx.trans x.2)⟩

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {V : Type u} [AddCommGroup V] [Module k V]

def Representation.lieAlgebraToEnd (ρ : Representation G V) (x : lieAlgebra G) : Module.End k V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ (TrivSqZeroExt.sndHom k k).rTensor V ∘ₗ
    (Units.val (α := Module.End (DualNumber k) (DualNumber k ⊗[k] V))
      ((ρ.app (.of k (DualNumber k))).hom x)).restrictScalars k ∘ₗ
    TensorProduct.mk k (DualNumber k) V 1

def Representation.IsAdHocLieBracket [Module.Free k V] [Module.Finite k V]
    [(G ⋙ forget GrpCat).IsCorepresentable]
    [(Module.generalLinearGroupFunctor k V ⋙ forget GrpCat).IsCorepresentable]
    (ρ : Representation G V) (b : lieAlgebra G → lieAlgebra G → lieAlgebra G) : Prop :=
  ρ.IsFaithful ∧ ∀ x y, ρ.lieAlgebraToEnd (b x y) = ⁅ρ.lieAlgebraToEnd x, ρ.lieAlgebraToEnd y⁆

end AlgebraicGeometry.AffineGroupScheme
