/-
Finite-dimensional vector spaces form a finite abelian category.
-/
import Canon.Lemmas.CategoryTheory.PolynomialUnitAction
import Canon.Lemmas.CategoryTheory.SemisimpleFGModuleCat

/-!
# Finite-dimensional vector spaces form a finite abelian category

The category of finite-dimensional vector spaces over a field `k` is finite abelian in the sense
of `CategoryTheory.IsFiniteAbelian`: morphism spaces are finite-dimensional and every object has
finite length (`PolyUnit.isLocallyFiniteAbelian_fgModuleCat`), every object is projective, and
the line is the only simple object up to isomorphism (`FGModuleCat.nonempty_iso_self_of_simple`).

## Main results

* `FGModuleCat.projective`: every finite-dimensional vector space is a projective object.
* `FGModuleCat.isFiniteAbelian`: finite-dimensional vector spaces form a finite abelian category.
-/

namespace FGModuleCat

open CategoryTheory Limits

variable (k : Type) [Field k]

/-- Every finite-dimensional vector space is a projective object: a linear map into the target
of a surjective linear map lifts along it. -/
theorem projective (V : FGModuleCat.{0} k) : Projective V where
  factors {E X} f e _ := by
    have he : Function.Surjective e.hom.hom :=
      (ModuleCat.epi_iff_surjective ((forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k)).map e)).1
        inferInstance
    obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom he
    exact ⟨FGModuleCat.ofHom g, by ext x; exact LinearMap.congr_fun hg x⟩

/-- The finite-dimensional vector spaces over a field form a finite abelian category. -/
theorem isFiniteAbelian : IsFiniteAbelian k (FGModuleCat.{0} k) where
  finiteDimensional_hom _ _ := inferInstance
  isFiniteLengthObject := (PolyUnit.isLocallyFiniteAbelian_fgModuleCat k).isFiniteLengthObject
  enoughProjectives := ⟨fun V => ⟨{ p := V, projective := projective k V, f := 𝟙 V }⟩⟩
  exists_finset_simple := by
    classical
    exact ⟨{FGModuleCat.of k k}, fun V _ =>
      ⟨_, Finset.mem_singleton_self _, nonempty_iso_self_of_simple V⟩⟩

end FGModuleCat
