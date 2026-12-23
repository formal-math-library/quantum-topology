import Canon.Lemmas.ComplementaryLemmas.Torsor.Space
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# A functor that is locally a point and has no point

For an algebra `A` over `k` let `E` have one point over the algebras that receive a map from `A`
and none over the others.  If `A` is faithfully flat over `k`, the trivial group acts simply
transitively on the points of `E` after the base change to `A`; if moreover `A` has no map to `k`,
then `E` has no point over `k`, and its points do not glue along faithfully flat maps.  For real
algebras and `A = ℂ` this is a functor that is locally a point and is not a point.

## Main definitions

* `ComplementaryLemmas.Torsor.pointAfter A`: the functor `E`.

## Main results

* `ComplementaryLemmas.Torsor.pointAfter_locallyTrivial`: it is locally a point.
* `ComplementaryLemmas.Torsor.not_glues_pointAfter`: its points do not glue.
* `ComplementaryLemmas.Torsor.isEmpty_pointAfter_complex`: it has no real point for `A = ℂ`.
-/

universe u

open CategoryTheory AlgebraicGeometry.Prestack Opposite

namespace ComplementaryLemmas.Torsor

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The functor with one point over the algebras that receive a map from `A`, and none over the
others. -/
def pointAfter : CommAlgCat.{u} k ⥤ Type u where
  obj R := {_u : PUnit.{u + 1} // Nonempty (A ⟶ R)}
  map φ := TypeCat.ofHom fun p ↦ ⟨p.1, p.2.map (· ≫ φ)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (R : CommAlgCat.{u} k) : Subsingleton ((pointAfter A).obj R) :=
  inferInstanceAs (Subsingleton {_u : PUnit.{u + 1} // Nonempty (A ⟶ R)})

/-- The map to the point `Spec k`. -/
def pointAfterProj : pointAfter A ⟶ coyoneda.obj (op (CommAlgCat.of k k)) where
  app R := TypeCat.ofHom fun _ ↦ CommAlgCat.ofHom (Algebra.ofId k R)
  naturality R S φ := by
    ext p
    exact CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] S) _ _)

variable [Module.FaithfullyFlat k A]

/-- Above every point of the base there is exactly one point after the base change to `A`. -/
theorem pointAfter_locallyTrivial (R : CommAlgCat.{u} k) :
    ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S), φ.hom.toRingHom.FaithfullyFlat ∧
      ∀ (T : CommAlgCat.{u} k) (_ : S ⟶ T), Nonempty (Unique ((pointAfter A).obj T)) := by
  let S := CommAlgCat.of k (TensorProduct k R A)
  let i : R →ₐ[k] TensorProduct k R A := Algebra.TensorProduct.includeLeft
  refine ⟨S, CommAlgCat.ofHom i, ?_, fun T ψ ↦ ⟨⟨⟨⟨⟨⟩, ⟨?_⟩⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩⟩
  · exact (RingHom.faithfullyFlat_algebraMap_iff (R := R)
      (S := TensorProduct k R A)).2 inferInstance
  · exact CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[k] TensorProduct k R A) ≫ ψ

/-- The points do not glue if `A` has no map to `k`. -/
theorem not_glues_pointAfter (hA : IsEmpty (A →ₐ[k] k)) : ¬ Glues (pointAfterProj A) := fun h ↦ by
  have hφ : (Algebra.ofId k A).toRingHom.FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
  obtain ⟨e, -, -⟩ := h (R := CommAlgCat.of k k) (S := A) (CommAlgCat.ofHom (Algebra.ofId k A)) hφ
    (𝟙 _) ⟨⟨⟩, ⟨𝟙 A⟩⟩ (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] A) _ _))
    fun T a b _ ↦ Subsingleton.elim _ _
  exact hA.false e.2.some.hom

/-- There is no point over the real numbers for `A = ℂ`, and the points do not glue. -/
theorem isEmpty_pointAfter_complex :
    IsEmpty ((pointAfter (CommAlgCat.of ℝ ℂ)).obj (CommAlgCat.of ℝ ℝ)) ∧
      ¬ Glues (pointAfterProj (CommAlgCat.of ℝ ℂ)) := by
  have h : IsEmpty (ℂ →ₐ[ℝ] ℝ) := ⟨fun f ↦ by
    have h := congrArg f Complex.I_mul_I
    rw [map_mul, map_neg, map_one] at h
    nlinarith [mul_self_nonneg (f Complex.I)]⟩
  have : Module.FaithfullyFlat ℝ (CommAlgCat.of ℝ ℂ) := inferInstanceAs (Module.FaithfullyFlat ℝ ℂ)
  exact ⟨⟨fun e ↦ h.false e.2.some.hom⟩, not_glues_pointAfter _ h⟩

end ComplementaryLemmas.Torsor
