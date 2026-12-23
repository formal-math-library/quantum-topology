/-
Unitarity of a field theory from its adjoints.
-/
import Canon.Bordism.UnitaryTQFT
import Canon.Lemmas.Bordism.UnitaryUnit

/-!
# Unitary theories from adjoints

The axioms of a unitary field theory are not independent.  If the forms on its modules are hermitian
and non-degenerate, reversal of bordisms is adjunction for them, and the unit vector of the empty
manifold has norm one, then the theory is unitary: the bordism of a diffeomorphism is inverse to its
reverse, so diffeomorphisms preserve the forms, and a functional on the module of a closed manifold
that comes from a reversed bordism is the pairing with the vector of the bordism.

## Main results

* `BordismB.TQFT.IsUnitary.of_map_reverse`
* `BordismB.TQFT.isUnitary_iff_map_reverse`: the two directions together
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Manifold ContDiff

universe u

namespace BordismB.TQFT

variable {m : ℕ} {A : Type u} [CommRing A] {Z : TQFT m (ModuleCat.{u} A)}

/-- Every vector of the empty manifold is a multiple of the unit vector. -/
theorem smul_unit_eq (z : Z.obj (𝟙_ (ClosedOrientedManifold m))) :
    ((η Z.toFunctor).hom z : A) • (ε Z.toFunctor).hom (1 : A) = z := by
  rw [← map_smul, smul_eq_mul, mul_one]
  exact congrArg (fun φ => φ.hom z) (Functor.Monoidal.η_ε Z.toFunctor)

/-- The map of a diffeomorphism is undone by the map of the reversed bordism. -/
theorem map_reverse_map_ofDiffeo {S T : ClosedOrientedManifold m}
    (f : S.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T.carrier) (hf : S.orientation.Preserves T.orientation f)
    (y : Z.obj S) :
    (Z.map (Hom.reverse (Hom.ofDiffeo f hf : S ⟶ T) : T ⟶ S)).hom
      ((Z.map (Hom.ofDiffeo f hf : S ⟶ T)).hom y) = y := by
  have e := Iso.map_hom_inv_id (ClosedOrientedManifold.isoOfDiffeo f hf) Z.toFunctor
  rw [← Hom.reverse_isoOfDiffeo_hom f hf] at e
  exact congrArg (fun φ => φ.hom y) e

/-- **Unitarity from adjoints.**  A theory is unitary for non-degenerate hermitian forms when the
bordisms with the opposite orientation give the adjoint maps and the unit vector of the empty
manifold has norm one. -/
theorem IsUnitary.of_map_reverse [StarRing A]
    {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[A] Z.obj S →ₗ[A] A}
    (symm : ∀ S x y, h S y x = star (h S x y)) (bijective : ∀ S, Function.Bijective (h S))
    (unit : h (𝟙_ _) ((ε Z.toFunctor).hom (1 : A)) ((ε Z.toFunctor).hom (1 : A)) = 1)
    (map_reverse : ∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T) (x : Z.obj S) (y : Z.obj T),
      h T ((Z.map W).hom x) y = h S x ((Z.map (Hom.reverse W : T ⟶ S)).hom y)) :
    Z.IsUnitary h where
  symm := symm
  bijective := bijective
  map_ofDiffeo f hf x y := by rw [map_reverse, map_reverse_map_ofDiffeo]
  map_reverse_vector W y := by
    rw [map_reverse, ← smul_unit_eq ((Z.map (Hom.reverse W)).hom y), map_smul, unit, smul_eq_mul,
      mul_one, ← map_smul, smul_eq_mul, mul_one]
  map_reverse := map_reverse

/-- **Unitarity is adjunction.**  A theory is unitary for the forms `h` exactly if these are
hermitian and non-degenerate, the unit vector of the empty manifold has norm one, and the bordism
with the opposite orientation always gives the adjoint map. -/
theorem isUnitary_iff_map_reverse [StarRing A]
    {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[A] Z.obj S →ₗ[A] A} :
    Z.IsUnitary h ↔ (∀ S x y, h S y x = star (h S x y)) ∧ (∀ S, Function.Bijective (h S)) ∧
      h (𝟙_ _) ((ε Z.toFunctor).hom (1 : A)) ((ε Z.toFunctor).hom (1 : A)) = 1 ∧
      ∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T) (x : Z.obj S) (y : Z.obj T),
        h T ((Z.map W).hom x) y = h S x ((Z.map (Hom.reverse W : T ⟶ S)).hom y) :=
  ⟨fun hZ => ⟨hZ.symm, hZ.bijective, by rw [hZ.form_unit, star_one, one_mul], hZ.map_reverse⟩,
    fun ⟨symm, bijective, unit, map_reverse⟩ => .of_map_reverse symm bijective unit map_reverse⟩

end BordismB.TQFT
