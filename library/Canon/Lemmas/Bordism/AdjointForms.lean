import Canon.Bordism.TQFT
import Canon.Lemmas.Bordism.Dagger
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Star.Basic

/-!
# Forms for which reversed bordisms give adjoints

Let a family of forms be given on the modules of a field theory, for which the map of a bordism with
the opposite orientation is the adjoint of the map of the bordism.  Then the isomorphisms of
orientation-preserving diffeomorphisms preserve the forms, and if the unit vector of the empty manifold
has norm one, the reverse of a bordism out of the empty manifold is the pairing with its vector.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Manifold ContDiff

universe u

namespace BordismB

namespace TQFT

variable {m : ℕ} {A : Type u} [CommRing A] [StarRing A]

/-- If reversed bordisms give adjoints for a family of forms on the modules of a theory, then the
forms are preserved by the isomorphisms of orientation-preserving diffeomorphisms: the reverse
of the bordism of a diffeomorphism is the bordism of the inverse diffeomorphism. -/
theorem form_map_ofDiffeo_of_map_reverse (Z : TQFT m (ModuleCat.{u} A))
    (h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[A] Z.obj S →ₗ[A] A)
    (hrev : ∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T) (x : Z.obj S) (y : Z.obj T),
      h T ((Z.map W).hom x) y = h S x ((Z.map (Hom.reverse W : T ⟶ S)).hom y))
    {S T : ClosedOrientedManifold m} (f : S.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T.carrier)
    (hf : S.orientation.Preserves T.orientation f) (x y : Z.obj S) :
    h T ((Z.map (Hom.ofDiffeo f hf : S ⟶ T)).hom x) ((Z.map (Hom.ofDiffeo f hf : S ⟶ T)).hom y) =
      h S x y := by
  rw [hrev]
  have h₁ : (Hom.reverse (Hom.ofDiffeo f hf : S ⟶ T) : T ⟶ S) =
      (ClosedOrientedManifold.isoOfDiffeo f hf).inv :=
    Hom.reverse_isoOfDiffeo_hom f hf
  have h₂ : Z.map (Hom.ofDiffeo f hf : S ⟶ T) ≫
      Z.map (Hom.reverse (Hom.ofDiffeo f hf : S ⟶ T) : T ⟶ S) = 𝟙 (Z.obj S) := by
    rw [h₁, ← Z.map_comp]
    exact (congrArg Z.map (ClosedOrientedManifold.isoOfDiffeo f hf).hom_inv_id).trans
      (Z.map_id S)
  have h₃ := congrArg (fun φ : Z.obj S ⟶ Z.obj S => φ.hom y) h₂
  exact congrArg (h S x) h₃

/-- If reversed bordisms give adjoints for a family of forms on the modules of a theory, and the
unit vector of the empty manifold has norm one, then the reverse of a bordism out of the empty
manifold is the pairing with the vector of the bordism. -/
theorem map_reverse_vector_of_map_reverse (Z : TQFT m (ModuleCat.{u} A))
    (h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[A] Z.obj S →ₗ[A] A)
    (hunit : h (𝟙_ (ClosedOrientedManifold m)) ((ε Z.toFunctor).hom (1 : A))
      ((ε Z.toFunctor).hom (1 : A)) = 1)
    (hrev : ∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T) (x : Z.obj S) (y : Z.obj T),
      h T ((Z.map W).hom x) y = h S x ((Z.map (Hom.reverse W : T ⟶ S)).hom y))
    {S : ClosedOrientedManifold m} (W : 𝟙_ (ClosedOrientedManifold m) ⟶ S) (y : Z.obj S) :
    (Z.map (Hom.reverse W : S ⟶ 𝟙_ (ClosedOrientedManifold m))).hom y =
      (ε Z.toFunctor).hom (h S ((Z.map W).hom ((ε Z.toFunctor).hom (1 : A))) y) := by
  set z := (Z.map (Hom.reverse W : S ⟶ 𝟙_ (ClosedOrientedManifold m))).hom y with hz
  have hc : z = (ε Z.toFunctor).hom ((η Z.toFunctor).hom z) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Functor.Monoidal.η_ε Z.toFunctor)) z).symm
  have hu : z = ((η Z.toFunctor).hom z : A) • (ε Z.toFunctor).hom (1 : A) := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact hc
  rw [hrev, ← hz]
  conv_rhs => rw [hu]
  rw [map_smul, hunit, smul_eq_mul, mul_one]
  exact hc

end TQFT

end BordismB
