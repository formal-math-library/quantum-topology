import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Along
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Codifferentials of immersions

## Main results

* `ComplementaryLemmas.codifferential_bijective`: the codifferentials of open immersions are bijective.
* `ComplementaryLemmas.codifferential_surjective`: those of closed immersions are surjective.
* `ComplementaryLemmas.RationalPoint.exists_comp_eq`: rational points of open subschemes.
-/

universe u

open CategoryTheory IsLocalRing AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas

namespace DifferentialFiber

variable {k A B : Type*} [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A] [CommRing B]
  [IsLocalRing B] [Algebra k B]

/-- A surjection of local rings induces a surjection of the fibres of differentials. -/
theorem map_surjective (φ : A →ₐ[k] B) [IsLocalHom φ.toRingHom] (hφ : Function.Surjective φ) :
    Function.Surjective (map φ) := by
  refine DifferentialFiber.induction (fun a b => ?_) ⟨0, map_zero _⟩ ?_
  · obtain ⟨a, rfl⟩ := hφ a
    obtain ⟨b, rfl⟩ := hφ b
    exact ⟨_, map_mk_smul_D φ a b⟩
  · rintro _ _ ⟨ξ, rfl⟩ ⟨η, rfl⟩
    exact ⟨ξ + η, map_add _ _ _⟩

/-- An isomorphism of local rings induces a bijection of the fibres of differentials. -/
theorem map_bijective (φ : A →ₐ[k] B) [IsLocalHom φ.toRingHom] (hφ : Function.Bijective φ) :
    Function.Bijective (map φ) := by
  refine ⟨?_, map_surjective φ hφ.2⟩
  let e := AlgEquiv.ofBijective φ hφ
  let ψ : B →ₐ[k] A := e.symm
  have h (a : A) : ψ (φ a) = a := e.symm_apply_apply a
  have : IsLocalHom ψ.toRingHom := ⟨fun b hb => e.apply_symm_apply b ▸ hb.map φ⟩
  refine Function.LeftInverse.injective (g := map ψ) (DifferentialFiber.induction (fun a b => ?_)
    (by rw [map_zero, map_zero]) fun ξ η hξ hη => by rw [map_add, map_add, hξ, hη])
  rw [map_mk_smul_D, map_mk_smul_D, h, h]

end DifferentialFiber

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

attribute [local instance] stalkAlgebra

/-- A rational point that lies in an open subscheme is a rational point of it. -/
theorem RationalPoint.exists_comp_eq (f : X ⟶ Y) [IsOpenImmersion f.left] {y : RationalPoint Y}
    (hy : y.image ∈ Set.range f.left) : ∃ x : RationalPoint X, x ≫ f = y := by
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have h : Set.range y.left ⊆ Set.range f.left := by
    rintro _ ⟨t, rfl⟩
    exact Subsingleton.elim (closedPoint k) t ▸ hy
  exact ⟨Over.homMk (IsOpenImmersion.lift f.left y.left h) ((congrArg (_ ≫ ·) (Over.w f).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (IsOpenImmersion.lift_fac _ _ h)).trans
      (Over.w y)))), Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ h)⟩

/-- The codifferentials of an open immersion are bijective. -/
theorem codifferential_bijective (f : X ⟶ Y) [IsOpenImmersion f.left] (x : RationalPoint X) :
    Function.Bijective (codifferential f x) := by
  let φ : Y.left.presheaf.stalk (RationalPoint.image (x ≫ f)) →ₐ[k] _ := stalkAlgHom f x.image
  have : IsLocalHom φ.toRingHom := inferInstanceAs (IsLocalHom (f.left.stalkMap x.image).hom)
  exact DifferentialFiber.map_bijective φ
    (ConcreteCategory.bijective_of_isIso (f.left.stalkMap x.image))

/-- The codifferentials of a closed immersion are surjective. -/
theorem codifferential_surjective (f : X ⟶ Y) [IsClosedImmersion f.left] (x : RationalPoint X) :
    Function.Surjective (codifferential f x) := by
  let φ : Y.left.presheaf.stalk (RationalPoint.image (x ≫ f)) →ₐ[k] _ := stalkAlgHom f x.image
  have : IsLocalHom φ.toRingHom := inferInstanceAs (IsLocalHom (f.left.stalkMap x.image).hom)
  exact DifferentialFiber.map_surjective φ (f.left.stalkMap_surjective x.image)

end ComplementaryLemmas
