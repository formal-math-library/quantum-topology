/-
The one-object bicategory of finite-dimensional vector spaces is a finite presemisimple
2-category of dimension 1.
-/
import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.Lemmas.Bicategory.Presemisimple.Unfold
import Canon.Lemmas.Bicategory.Presemisimple.VectDeloop
import Canon.Lemmas.CategoryTheory.Bicategory.DeloopVect
import Canon.Lemmas.CategoryTheory.Bicategory.SquaredNorm

/-!
# The presemisimple 2-category of finite-dimensional vector spaces

For a field `k`, the one-object bicategory `B(Vec_k)` of finite-dimensional `k`-vector spaces is
the standard example of a finite presemisimple 2-category.  Its object is simple, its simple
1-morphisms are the lines, each of squared norm `1`, and so its category of 1-morphisms and the
bicategory itself have dimension `1`.

## Main results

* `CategoryTheory.MonoidalSingleObj.isPresemisimple_fgModuleCat`,
  `CategoryTheory.MonoidalSingleObj.isFinitePresemisimple_fgModuleCat`: `B(Vec_k)` is
  presemisimple and finite.
* `CategoryTheory.MonoidalSingleObj.squaredNorm_fgModuleCat`,
  `CategoryTheory.MonoidalSingleObj.homDim_fgModuleCat`,
  `CategoryTheory.MonoidalSingleObj.dim_fgModuleCat`: the squared norm of a line, the dimension of
  the category of 1-morphisms and the dimension of `B(Vec_k)` are `1`.
-/

universe u

namespace CategoryTheory.MonoidalSingleObj

open MonoidalCategory Limits

attribute [local instance] preadditiveHom linearHom DeloopVect.locallyLinear

variable (k : Type u) [Field k]

/-- The one-object bicategory of finite-dimensional vector spaces is presemisimple. -/
theorem isPresemisimple_fgModuleCat :
    Bicategory.Presemisimple k (MonoidalSingleObj (FGModuleCat.{u} k)) :=
  haveI := FinSemisimpleLinCat.isFiniteSemisimpleCategory_fgModuleCat k
  haveI := isLocallyAdditive (FGModuleCat.{u} k)
  Bicategory.Presemisimple.mk_of_isLocallySemisimple (isLocallySemisimple (FGModuleCat.{u} k))
    (fun f => isLeftAdjoint_fgModuleCat k f) (fun f => isRightAdjoint_fgModuleCat k f)
    (fun X => Bicategory.exists_isDirectSum_of_isSimple (isSimple_fgModuleCat k X))
    fun _ => simple_unit_fgModuleCat k

/-- The one-object bicategory of finite-dimensional vector spaces is a finite presemisimple
2-category: it has one object. -/
theorem isFinitePresemisimple_fgModuleCat :
    Bicategory.IsFinitePresemisimple k (MonoidalSingleObj (FGModuleCat.{u} k)) :=
  haveI := subsingleton (FGModuleCat.{u} k)
  { presemisimple := isPresemisimple_fgModuleCat k
    isFiniteSemisimple := DeloopVect.isFiniteSemisimple_hom k
    finite_equivalenceClasses := Finite.of_surjective _ Quot.mk_surjective }

/-- The squared norm of a simple finite-dimensional vector space, as a 1-morphism of the
one-object bicategory, is `1`. -/
theorem squaredNorm_fgModuleCat (V : FGModuleCat.{u} k) [Simple V] :
    Bicategory.squaredNorm (C := MonoidalSingleObj (FGModuleCat.{u} k)) k
      (A := MonoidalSingleObj.star _) (B := MonoidalSingleObj.star _) V = 1 := by
  obtain ⟨e⟩ : Nonempty (V ≅ 𝟙_ (FGModuleCat.{u} k)) :=
    FinSemisimpleLinCat.nonempty_iso_fgModuleCat_self k V
  have h := Bicategory.squaredNorm_eq_of_iso (C := MonoidalSingleObj (FGModuleCat.{u} k)) k
    (whiskerLeft_smul (FGModuleCat.{u} k) k) (smul_whiskerRight (FGModuleCat.{u} k) k)
    (A := MonoidalSingleObj.star _) (B := MonoidalSingleObj.star _) e.symm
    (exists_eq_smul_id_unit_fgModuleCat k)
  rw [h]
  exact Bicategory.squaredNorm_id (C := MonoidalSingleObj (FGModuleCat.{u} k)) k
    (whiskerLeft_smul (FGModuleCat.{u} k) k) (smul_whiskerRight (FGModuleCat.{u} k) k)
    (MonoidalSingleObj.star _) (id_unit_fgModuleCat_ne_zero k)
    (exists_eq_smul_id_unit_fgModuleCat k)

/-- The category of 1-morphisms of the one-object bicategory of finite-dimensional vector spaces
has dimension `1`: its simple objects are the lines, all isomorphic, of squared norm `1`. -/
theorem homDim_fgModuleCat (X Y : MonoidalSingleObj (FGModuleCat.{u} k)) :
    Bicategory.homDim k X Y = 1 := by
  have := simple_unit_fgModuleCat k
  rw [Bicategory.homDim_eq_sum (C := MonoidalSingleObj (FGModuleCat.{u} k)) k
    (whiskerLeft_smul (FGModuleCat.{u} k) k) (smul_whiskerRight (FGModuleCat.{u} k) k)
    (A := X) (B := Y) (ι := Unit) (fun _ => 𝟙_ (FGModuleCat.{u} k))
    (fun _ => simple_unit_fgModuleCat k) (fun _ _ _ => rfl)
    (fun g hg => ⟨(), FinSemisimpleLinCat.nonempty_iso_fgModuleCat_self k g⟩)
    (fun _ => exists_eq_smul_id_unit_fgModuleCat k)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  exact squaredNorm_fgModuleCat k (𝟙_ (FGModuleCat.{u} k))

/-- The one-object bicategory of finite-dimensional vector spaces has dimension `1`. -/
theorem dim_fgModuleCat : Bicategory.dim (MonoidalSingleObj (FGModuleCat.{u} k)) k = 1 := by
  have := subsingleton (FGModuleCat.{u} k)
  rw [Bicategory.dim_eq_inv_homDim_of_subsingleton k (MonoidalSingleObj.star _)
    (isSimple_fgModuleCat k _), homDim_fgModuleCat, inv_one]

end CategoryTheory.MonoidalSingleObj
