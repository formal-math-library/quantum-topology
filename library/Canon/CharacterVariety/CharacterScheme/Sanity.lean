import Canon.CharacterVariety.CharacterScheme
import Canon.CharacterVariety.CharRing.Sanity
import Canon.CharacterVariety.RepRing.Sanity
import Canon.Lemmas.AlgebraicGeometry.SpecOver
import Canon.Lemmas.CharacterVariety.CharRingFunctorial
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Skein.CharacterVariety.Scheme
import Canon.Skein.CharacterVariety.Universal.Sanity
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Tests for the `SL₂(ℂ)`-character scheme of a group

The scheme is affine and its ring of global functions is the universal character ring, as a
`ℂ`-algebra; isomorphic groups have isomorphic character schemes.  Values: a point for the
trivial group; the affine line for the infinite cyclic group, and so for the fundamental group of
the complement of the great circle of the 3-sphere; the affine three-space for the free group on
two generators (Fricke and Vogt).  The `ℂ`-points, the sections of the structure morphism, are in
bijection with the characters of the representations in `SL₂(ℂ)`, a point going to the values of
the trace functions at it.  The underlying scheme is the scheme `Skein.sl2CharacterScheme`, built
from another presentation of the universal representation ring.
-/

namespace CharacterVariety.CharacterSchemeSanity

open AlgebraicGeometry CategoryTheory

/-- The character scheme is an affine scheme. -/
theorem isAffine_left (Γ : Type) [Group Γ] : IsAffine (characterScheme Γ).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (CharRing ℂ Γ))))

/-- The coordinate ring: the ring of functions on the whole character scheme is the universal
character ring, and under this identification the functions pulled back from `Spec ℂ` are the
constants, so the identification is one of `ℂ`-algebras. -/
theorem exists_iso_global_sections (Γ : Type) [Group Γ] :
    ∃ e : Γ((characterScheme Γ).left, ⊤) ≅ CommRingCat.of (CharRing ℂ Γ),
      (characterScheme Γ).hom.appTop ≫ e.hom =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
          CommRingCat.ofHom (algebraMap ℂ (CharRing ℂ Γ)) :=
  ⟨Scheme.ΓSpecIso _, Scheme.ΓSpecIso_naturality _⟩

/-- Isomorphic groups have isomorphic character schemes. -/
theorem nonempty_iso_of_mulEquiv {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') :
    Nonempty (characterScheme Γ ≅ characterScheme Γ') :=
  ⟨SpecOver.isoOfAlgEquiv (CharRing.mapEquiv ℂ e)⟩

/-- The character scheme of the trivial group is a point: its structure morphism to `Spec ℂ`
is an isomorphism. -/
theorem isIso_hom_unit : IsIso (characterScheme Unit).hom := by
  have hbij : Function.Bijective (algebraMap ℂ (CharRing ℂ Unit)) := by
    obtain ⟨hi, hs⟩ := RepRing.Sanity.bijective_algebraMap_unit ℂ
    refine ⟨fun a b h => hi (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨c, hc⟩ := hs x.1
    exact ⟨c, Subtype.ext hc⟩
  have h1 : IsIso (CommRingCat.ofHom (algebraMap ℂ (CharRing ℂ Unit))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap ℂ (CharRing ℂ Unit)))))

/-- The character scheme of the infinite cyclic group is the affine line over `ℂ`, with
coordinate the trace of a generator. -/
theorem nonempty_iso_affineLine :
    Nonempty (characterScheme (Multiplicative ℤ) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))) :=
  ⟨SpecOver.isoOfAlgEquiv (CharRing.equivPolynomial ℂ)⟩

/-- A connected 3-manifold: for the complement of the great circle of the 3-sphere, an open
solid torus, the character scheme of the fundamental group is the affine line over `ℂ`. -/
theorem nonempty_iso_affineLine_greatCircle (x : Knot.SphereTube.greatCircle.complement) :
    Nonempty (characterScheme (FundamentalGroup Knot.SphereTube.greatCircle.complement x) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))) := by
  obtain ⟨i⟩ := nonempty_iso_of_mulEquiv (Knot.SphereTube.groupEquiv x)
  obtain ⟨j⟩ := nonempty_iso_affineLine
  exact ⟨i ≪≫ j⟩

/-- The character scheme of the free group on two generators `a`, `b` is the affine three-space
over `ℂ`, with coordinates the traces of `a`, `b` and `a b` (Fricke and Vogt). -/
theorem nonempty_iso_affineSpace_freeGroup_two :
    Nonempty (characterScheme (FreeGroup (Fin 2)) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 3) ℂ))))) :=
  ⟨SpecOver.isoOfAlgEquiv (CharRing.frickeEquiv ℂ)⟩

/-- The `ℂ`-points of the character scheme, the sections of its structure morphism, are in
bijection with the characters of the representations of the group in `SL₂(ℂ)`. -/
theorem nonempty_equiv_sections_characterSet (Γ : Type) [Group Γ] :
    Nonempty ((Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ characterScheme Γ) ≃ characterSet Γ) :=
  ⟨SpecOver.sectionEquiv.trans
    ((Equiv.Set.univ _).symm.trans (CharRing.Sanity.bijOn_algHom_characterSet Γ).equiv)⟩

/-- The `ℂ`-points of the character scheme are the characters.  A section `s` of the structure
morphism gives the homomorphism of `ℂ`-algebras `SpecOver.sectionEquiv s` from the universal
character ring to `ℂ`, the value at the point `s` of the functions on the scheme; sending `s` to
the function `γ ↦ (value of the trace of γ at s)` is a bijection from the sections onto the set
of the characters of the representations of the group in `SL₂(ℂ)`. -/
theorem bijOn_sections_characterSet (Γ : Type) [Group Γ] :
    Set.BijOn
      (fun (s : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ characterScheme Γ) (γ : Γ) =>
        SpecOver.sectionEquiv s (CharRing.tr ℂ Γ γ))
      Set.univ (characterSet Γ) :=
  (CharRing.Sanity.bijOn_algHom_characterSet Γ).comp
    SpecOver.sectionEquiv.bijective.bijOn_univ

end CharacterVariety.CharacterSchemeSanity
