import Canon.CharacterVariety.Variety
import Canon.CharacterVariety.CharacterScheme
import Canon.CharacterVariety.Character.Sanity
import Canon.CharacterVariety.CharRing.Sanity
import Canon.CharacterVariety.InvariantRing.Sanity
import Canon.Lemmas.AlgebraicGeometry.SpecOver
import Canon.Lemmas.CharacterVariety.Cyclic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Properties

/-!
# Tests for the `SL₂(ℂ)`-character variety of a group

The variety is an affine scheme, it is reduced, and its ring of global functions is the ring of
invariant regular functions, as a `ℂ`-algebra; for a finitely generated group it is of finite
type over `ℂ`.  Values: a point for the trivial group; the affine line for the infinite cyclic
group; the cubic surface `x² + y² + z² - x y z - 4 = 0` for the free abelian group of rank two;
the affine three-space for the free group on two generators.  The `ℂ`-points, the sections of
the structure morphism, are in bijection with the characters of the representations in
`SL₂(ℂ)`.  The character variety is a closed subscheme of the character scheme of the group.
-/

namespace CharacterVariety.Sl2CharacterVarietySanity

open AlgebraicGeometry CategoryTheory

/-- The character variety is an affine scheme. -/
theorem isAffine_left (π : Type) [Group π] : IsAffine (sl2CharacterVariety π).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (invariantRing π))))

/-- The coordinate ring: the ring of functions on the whole character variety is the ring of
invariant regular functions on the representations, and under this identification the functions
pulled back from `Spec ℂ` are the constants. -/
theorem exists_iso_global_sections (π : Type) [Group π] :
    ∃ e : Γ((sl2CharacterVariety π).left, ⊤) ≅ CommRingCat.of (invariantRing π),
      (sl2CharacterVariety π).hom.appTop ≫ e.hom =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
          CommRingCat.ofHom (algebraMap ℂ (invariantRing π)) :=
  ⟨Scheme.ΓSpecIso _, Scheme.ΓSpecIso_naturality _⟩

/-- The character variety is reduced. -/
theorem isReduced_left (π : Type) [Group π] : IsReduced (sl2CharacterVariety π).left := by
  have : _root_.IsReduced (CommRingCat.of (invariantRing π)) := isReduced_invariantRing
  exact inferInstanceAs (IsReduced (Spec (CommRingCat.of (invariantRing π))))

/-- For a finitely generated group the character variety is of finite type over `ℂ`. -/
theorem locallyOfFiniteType_hom {π : Type} [Group π] {n : ℕ} (a : Fin n → π)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    LocallyOfFiniteType (sl2CharacterVariety π).hom := by
  have h : Algebra.FiniteType ℂ (invariantRing π) := invariantRing_finiteType_of_closure a ha
  show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ (invariantRing π))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (RingHom.finiteType_algebraMap).2 h

/-- The character variety of the trivial group is a point: its structure morphism to `Spec ℂ`
is an isomorphism. -/
theorem isIso_hom_unit : IsIso (sl2CharacterVariety Unit).hom := by
  have hbij : Function.Bijective (algebraMap ℂ (invariantRing Unit)) := by
    refine ⟨fun a b h => ?_, fun f => ⟨f.1 1, Subtype.ext (funext fun ρ => ?_)⟩⟩
    · exact congrFun (congrArg Subtype.val h) 1
    · have hρ : ρ = 1 := MonoidHom.ext fun x => by
        rw [Subsingleton.elim x 1, map_one, map_one]
      rw [hρ]
      rfl
  have h1 : IsIso (CommRingCat.ofHom (algebraMap ℂ (invariantRing Unit))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  exact inferInstanceAs
    (IsIso (Spec.map (CommRingCat.ofHom (algebraMap ℂ (invariantRing Unit)))))

/-- The character variety of the infinite cyclic group is the affine line over `ℂ`, with
coordinate the trace of the image of a generator. -/
theorem nonempty_iso_affineLine :
    Nonempty (sl2CharacterVariety (Multiplicative ℤ) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))) :=
  ⟨SpecOver.isoOfAlgEquiv
    (Cyclic.polyEquiv.trans characterCoordinateRingEquivInvariantRing).symm⟩

/-- The character variety of the free abelian group of rank two, the group of a torus, is the
cubic surface `x² + y² + z² - x y z - 4 = 0` in the affine three-space over `ℂ`. -/
theorem nonempty_iso_cubic_surface :
    Nonempty (sl2CharacterVariety (Multiplicative ℤ × Multiplicative ℤ) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ
        (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span
          {(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 -
            MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 - 4 :
              MvPolynomial (Fin 3) ℂ)}))))) := by
  obtain ⟨e, -⟩ := exists_algEquiv_quotient_cubic_invariantRing_torus
  exact ⟨SpecOver.isoOfAlgEquiv e.symm⟩

/-- The character variety of the free group on two generators `a`, `b` is the affine
three-space over `ℂ`, with coordinates the traces of the images of `a`, `b` and `a b`. -/
theorem nonempty_iso_affineSpace_freeGroup_two :
    Nonempty (sl2CharacterVariety (FreeGroup (Fin 2)) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 3) ℂ))))) := by
  obtain ⟨e, -⟩ := exists_algEquiv_mvPolynomial_characterCoordinateRing_freeGroup_two
  exact ⟨SpecOver.isoOfAlgEquiv (e.trans characterCoordinateRingEquivInvariantRing).symm⟩

/-- The `ℂ`-points of the character variety, the sections of its structure morphism, are in
bijection with the characters of the representations of the group in `SL₂(ℂ)`. -/
theorem nonempty_equiv_sections_characterSet (π : Type) [Group π] :
    Nonempty ((Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ sl2CharacterVariety π) ≃
      characterSet π) := by
  -- a point of the ring of invariants gives a point of the universal character ring
  let Φ : (invariantRing π →ₐ[ℂ] ℂ) → (CharRing ℂ π →ₐ[ℂ] ℂ) :=
    fun φ => φ.comp (charRingToInvariantRing π)
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun φ ψ h => ?_, fun ψ => ?_⟩
    · exact (AlgHom.cancel_right (charRingToInvariantRing_surjective (G := π))).1 h
    · obtain ⟨hmaps, hinj, hsurj⟩ := CharRing.Sanity.bijOn_algHom_characterSet π
      obtain ⟨ρ, hρ⟩ := hmaps (Set.mem_univ ψ)
      refine ⟨(Pi.evalAlgHom ℂ _ ρ).comp (invariantRing π).val, ?_⟩
      refine hinj (Set.mem_univ _) (Set.mem_univ _) (funext fun γ => ?_)
      have h1 : character ρ γ = ψ (CharRing.tr ℂ π γ) := congrFun hρ γ
      show (charRingToInvariantRing π (CharRing.tr ℂ π γ) :
        (π →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ = ψ (CharRing.tr ℂ π γ)
      rw [← h1, charRingToInvariantRing_apply]
      exact CharRing.Sanity.liftHom_tr_eq_character π ρ γ
  exact ⟨SpecOver.sectionEquiv.trans ((Equiv.ofBijective Φ hΦ).trans
    ((Equiv.Set.univ _).symm.trans (CharRing.Sanity.bijOn_algHom_characterSet π).equiv))⟩

/-- The character variety is a closed subscheme of the character scheme: evaluation at the
representations in `SL₂(ℂ)` gives a closed immersion over `ℂ` into the character scheme. -/
theorem exists_isClosedImmersion_characterScheme (π : Type) [Group π] :
    ∃ f : sl2CharacterVariety π ⟶ characterScheme π, IsClosedImmersion f.left :=
  ⟨SpecOver.homOfAlgHom (charRingToInvariantRing π),
    IsClosedImmersion.spec_of_surjective _ (charRingToInvariantRing_surjective (G := π))⟩

end CharacterVariety.Sl2CharacterVarietySanity
