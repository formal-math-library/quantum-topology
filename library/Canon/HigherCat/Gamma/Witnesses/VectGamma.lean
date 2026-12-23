import Canon.HigherCat.Gamma.Witnesses.GammaNerve
import Canon.Lemmas.HigherCat.TensorFamilySegal
import Canon.Lemmas.HigherCat.UnitEndomorphisms
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Vector spaces as a symmetric monoidal complete Segal space

The symmetric monoidal category of vector spaces over a field `K` under the tensor product, in
the form that the definitions of this library take: a functor `HigherCat.vectGamma K` from
Segal's category `Γ` to 1-uple simplicial spaces. Its value at `⟨m⟩` is the classification
diagram of the category of `m`-tuples of vector spaces with all their tensor products
(`HigherCat.TensorFamily`), and a map of pointed sets acts by tensoring the spaces of each
fibre. It is a symmetric monoidal 1-fold Segal space, its objects are the vector spaces, and
two objects are equivalent exactly when the spaces are linearly equivalent.

The finite-dimensional vector spaces form a second such functor `HigherCat.fdVectGamma K` with
an inclusion into the first.

## Main definitions

* `HigherCat.vectGamma K`, `HigherCat.fdVectGamma K`, `HigherCat.fdVectIncl K`.
* `HigherCat.vectGamma.object K V`: the object given by a vector space `V`.
* `HigherCat.vectGamma.space K x`: the vector space underlying an object.

## Main statements

* `HigherCat.isSymmetricMonoidal_vectGamma`, `HigherCat.isSymmetricMonoidal_fdVectGamma`.
* `HigherCat.isEquivalentObj_vectGamma_object_iff`: the objects of two vector spaces are
  equivalent exactly when the spaces are linearly equivalent.
* `HigherCat.exists_isEquivalentObj_vectGamma_object`: every object is equivalent to the
  object of a vector space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable (K : Type u) [Field K]

/-- The vector spaces over a field form a symmetric monoidal 1-fold Segal space: the category
of `m`-tuples of vector spaces with their tensor products is equivalent to the `m`-fold power
of the category of vector spaces. -/
theorem isSymmetricMonoidal_vectGamma : IsSymmetricMonoidal (vectGamma K) :=
  isSymmetricMonoidal_gammaNerve _ fun m => TensorFamily.isEquivalence_segalFunctor K m

/-- The functor from Segal's category to categories of the finite-dimensional vector spaces
over `K` under the tensor product. -/
def fdTensorFamilyGamma : SegalGamma ⥤ Cat.{u, u + 1} where
  obj m := Cat.of (TensorFamily.finiteDimensional K (m : ℕ)).FullSubcategory
  map φ := (TensorFamily.fdPush K φ.hom.toFun φ.hom.map_point).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of the finite-dimensional vector spaces into all vector spaces, as a natural
transformation of functors from Segal's category to categories. -/
def fdTensorFamilyIncl : fdTensorFamilyGamma K ⟶ tensorFamilyGamma K where
  app m := (TensorFamily.finiteDimensional K (m : ℕ)).ι.toCatHom
  naturality _ _ _ := rfl

/-- The symmetric monoidal category of finite-dimensional vector spaces over `K`, as a functor
from Segal's category to 1-uple simplicial spaces. -/
def fdVectGamma : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 1 :=
  gammaNerve (fdTensorFamilyGamma K)

/-- The inclusion of the finite-dimensional vector spaces into all vector spaces, a symmetric
monoidal functor: a natural transformation of functors from Segal's category. -/
def fdVectIncl : fdVectGamma K ⟶ vectGamma K :=
  Functor.whiskerRight (fdTensorFamilyIncl K)
    (isoNerveFunctor ⋙ NUpleSimplicialSpace.ofSimplicial)

/-- The finite-dimensional vector spaces over a field form a symmetric monoidal 1-fold Segal
space. -/
theorem isSymmetricMonoidal_fdVectGamma : IsSymmetricMonoidal (fdVectGamma K) :=
  isSymmetricMonoidal_gammaNerve _ fun m => TensorFamily.isEquivalence_fdSegalFunctor K m

/-- The object of the symmetric monoidal category of vector spaces given by a vector space
`V`: the `1`-tuple realising `V` as the span of the variables of a polynomial algebra. -/
noncomputable def vectGamma.object (V : ModuleCat.{u} K) : ((vectGamma K).obj (1 : ℕ)).Obj :=
  isoNervePoint (TensorFamily.free K fun _ : Fin 1 => V)

/-- The `1`-tuple of vector spaces underlying an object of the symmetric monoidal category of
vector spaces. -/
def vectGamma.tuple (x : ((vectGamma K).obj (1 : ℕ)).Obj) : TensorFamily K 1 :=
  isoNerveObj (C := TensorFamily K 1) x

/-- Every object of the symmetric monoidal category of vector spaces is the point of its
underlying `1`-tuple. -/
theorem vectGamma.isoNervePoint_tuple (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    isoNervePoint (vectGamma.tuple K x) = x :=
  isoNervePoint_isoNerveObj (C := TensorFamily K 1) x

/-- The vector space underlying an object of the symmetric monoidal category of vector spaces:
the only factor of its `1`-tuple, a subspace of the ambient algebra. -/
def vectGamma.space (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    Submodule K (vectGamma.tuple K x).R :=
  (vectGamma.tuple K x).V {1}

/-- The vector space underlying the object given by `V` is linearly equivalent to `V`. -/
noncomputable def vectGamma.spaceObjectEquiv (V : ModuleCat.{u} K) :
    vectGamma.space K (vectGamma.object K V) ≃ₗ[K] V :=
  TensorFamily.freeEquiv K (fun _ : Fin 1 => V) 0

/-- Two objects of the symmetric monoidal category of vector spaces are equivalent exactly when
their underlying vector spaces are linearly equivalent. -/
theorem isEquivalentObj_vectGamma_iff (x y : ((vectGamma K).obj (1 : ℕ)).Obj) :
    IsEquivalentObj ((vectGamma K).obj (1 : ℕ)) x y ↔
      Nonempty (vectGamma.space K x ≃ₗ[K] vectGamma.space K y) := by
  have h := isEquivalentObj_isoNervePoint_iff (vectGamma.tuple K x) (vectGamma.tuple K y)
  rw [vectGamma.isoNervePoint_tuple, vectGamma.isoNervePoint_tuple] at h
  refine h.trans ⟨fun ⟨i⟩ => ⟨TensorFamily.appEquiv i {1}⟩, fun ⟨e⟩ => ?_⟩
  obtain ⟨i, -⟩ := TensorFamily.exists_iso_app_atoms (X := vectGamma.tuple K x)
    (Y := vectGamma.tuple K y) (fun _ => {1}) TensorFamily.singleton_one_eq fun _ => e
  exact ⟨i⟩

/-- The objects given by two vector spaces are equivalent exactly when the spaces are linearly
equivalent. -/
theorem isEquivalentObj_vectGamma_object_iff (V W : ModuleCat.{u} K) :
    IsEquivalentObj ((vectGamma K).obj (1 : ℕ)) (vectGamma.object K V) (vectGamma.object K W) ↔
      Nonempty (V ≃ₗ[K] W) := by
  rw [isEquivalentObj_vectGamma_iff]
  exact ⟨fun ⟨e⟩ => ⟨(vectGamma.spaceObjectEquiv K V).symm.trans
      (e.trans (vectGamma.spaceObjectEquiv K W))⟩,
    fun ⟨e⟩ => ⟨(vectGamma.spaceObjectEquiv K V).trans
      (e.trans (vectGamma.spaceObjectEquiv K W).symm)⟩⟩

/-- Every object of the symmetric monoidal category of vector spaces is equivalent to the
object given by a vector space, namely by its underlying vector space. -/
theorem exists_isEquivalentObj_vectGamma_object (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    ∃ V : ModuleCat.{u} K, IsEquivalentObj ((vectGamma K).obj (1 : ℕ)) (vectGamma.object K V) x :=
  ⟨ModuleCat.of K (vectGamma.space K x), (isEquivalentObj_vectGamma_iff K _ _).2
    ⟨vectGamma.spaceObjectEquiv K (ModuleCat.of K (vectGamma.space K x))⟩⟩

end HigherCat
