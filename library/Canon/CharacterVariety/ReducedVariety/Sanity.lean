import Canon.CharacterVariety.ReducedVariety
import Canon.CharacterVariety.CharacterScheme
import Canon.CharacterVariety.Variety.Sanity
import Canon.CharacterVariety.CharRing.Sanity
import Canon.Lemmas.AlgebraicGeometry.SpecOver
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.RingTheory.QuotientNilradicalHom
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Properties

/-!
# Tests for the character variety as the reduced scheme under the character scheme

The variety is an affine scheme, it is reduced, and its ring of global functions is the
universal character ring divided by its nilradical; it is a closed subscheme of the character
scheme, and every morphism over `ℂ` from the spectrum of a reduced algebra to the character
scheme factors through it in exactly one way.  Every representation in `SL₂(ℂ)` defines a point
over `ℂ`; two representations define the same point exactly when they have the same character,
every point over `ℂ` arises so, and the points over `ℂ` are in bijection with the characters.
For a finitely generated group the variety is the spectrum of the ring of invariant regular
functions on the representations.  Values: a point for the trivial group, the affine line for
the infinite cyclic group, the affine three-space for the free group on two generators.
-/

namespace CharacterVariety.ReducedCharacterVarietySanity

open AlgebraicGeometry CategoryTheory

/-- The character variety is an affine scheme. -/
theorem isAffine_left (Γ : Type) [Group Γ] : IsAffine (reducedCharacterVariety Γ).left :=
  inferInstanceAs
    (IsAffine (Spec (CommRingCat.of (CharRing ℂ Γ ⧸ nilradical (CharRing ℂ Γ)))))

/-- The coordinate ring: the ring of functions on the whole character variety is the universal
character ring divided by its nilradical, and under this identification the functions pulled
back from `Spec ℂ` are the constants. -/
theorem exists_iso_global_sections (Γ : Type) [Group Γ] :
    ∃ e : Γ((reducedCharacterVariety Γ).left, ⊤) ≅
        CommRingCat.of (CharRing ℂ Γ ⧸ nilradical (CharRing ℂ Γ)),
      (reducedCharacterVariety Γ).hom.appTop ≫ e.hom =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
          CommRingCat.ofHom (algebraMap ℂ (CharRing ℂ Γ ⧸ nilradical (CharRing ℂ Γ))) :=
  ⟨Scheme.ΓSpecIso _, Scheme.ΓSpecIso_naturality _⟩

/-- The character variety is reduced. -/
theorem isReduced_left (Γ : Type) [Group Γ] : IsReduced (reducedCharacterVariety Γ).left := by
  have h : _root_.IsReduced (CharRing ℂ Γ ⧸ nilradical (CharRing ℂ Γ)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have : _root_.IsReduced (CommRingCat.of (CharRing ℂ Γ ⧸ nilradical (CharRing ℂ Γ))) := h
  exact inferInstanceAs
    (IsReduced (Spec (CommRingCat.of (CharRing ℂ Γ ⧸ nilradical (CharRing ℂ Γ)))))

/-- The inclusion of the character variety in the character scheme, a morphism over `ℂ`. -/
noncomputable def toCharacterScheme (Γ : Type) [Group Γ] :
    reducedCharacterVariety Γ ⟶ characterScheme Γ :=
  SpecOver.homOfAlgHom (Ideal.Quotient.mkₐ ℂ (nilradical (CharRing ℂ Γ)))

/-- The character variety is a closed subscheme of the character scheme. -/
theorem isClosedImmersion_toCharacterScheme (Γ : Type) [Group Γ] :
    IsClosedImmersion (toCharacterScheme Γ).left :=
  IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ _)

/-- The character variety underlies the character scheme: every morphism over `ℂ` from the
spectrum of a reduced `ℂ`-algebra `B` to the character scheme factors in exactly one way
through the character variety. -/
theorem existsUnique_comp_toCharacterScheme (Γ : Type) [Group Γ] (B : Type) [CommRing B]
    [Algebra ℂ B] [_root_.IsReduced B]
    (f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) ⟶ characterScheme Γ) :
    ∃! g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) ⟶
        reducedCharacterVariety Γ, g ≫ toCharacterScheme Γ = f := by
  obtain ⟨ψ, rfl⟩ := SpecOver.homEquiv.symm.surjective f
  refine ⟨SpecOver.homEquiv.symm ((Ideal.quotientNilradicalAlgHomEquiv ℂ _ B).symm ψ), ?_, ?_⟩
  · show SpecOver.homOfAlgHom _ ≫ SpecOver.homOfAlgHom _ = SpecOver.homOfAlgHom ψ
    rw [← SpecOver.homOfAlgHom_comp]
    exact congrArg SpecOver.homOfAlgHom
      ((Ideal.quotientNilradicalAlgHomEquiv ℂ _ B).apply_symm_apply ψ)
  · intro g hg
    obtain ⟨φ, rfl⟩ := SpecOver.homEquiv.symm.surjective g
    congr 1
    rw [Equiv.eq_symm_apply]
    have h1 : SpecOver.homOfAlgHom (φ.comp (Ideal.Quotient.mkₐ ℂ (nilradical (CharRing ℂ Γ)))) =
        SpecOver.homOfAlgHom ψ := by
      rw [SpecOver.homOfAlgHom_comp]
      exact hg
    exact SpecOver.homEquiv.symm.injective h1

/-! ### Points and characters -/

/-- The points over `ℂ` of the character variety, the sections of its structure morphism,
correspond to the homomorphisms of `ℂ`-algebras from the universal character ring to `ℂ`. -/
noncomputable def sectionEquivAlgHom (Γ : Type) [Group Γ] :
    (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ reducedCharacterVariety Γ) ≃
      (CharRing ℂ Γ →ₐ[ℂ] ℂ) :=
  (SpecOver.sectionEquiv (A := CharRing ℂ Γ ⧸ nilradical (CharRing ℂ Γ))).trans
    (Ideal.quotientNilradicalAlgHomEquiv ℂ (CharRing ℂ Γ) ℂ)

/-- The point over `ℂ` of the character variety defined by a representation in `SL₂(ℂ)`: the
section of the structure morphism given by evaluating the classes of the elements of the
universal character ring at the representation. -/
noncomputable def pointOfRep {Γ : Type} [Group Γ]
    (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ reducedCharacterVariety Γ :=
  (sectionEquivAlgHom Γ).symm ((RepRing.liftHom ρ).comp (CharRing ℂ Γ).val)

/-- Two representations define the same point of the character variety precisely when their
traces agree. -/
theorem pointOfRep_eq_iff {Γ : Type} [Group Γ]
    (ρ ρ' : Γ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    pointOfRep ρ = pointOfRep ρ' ↔ character ρ = character ρ' := by
  obtain ⟨-, hinj, -⟩ := CharRing.Sanity.bijOn_algHom_characterSet Γ
  rw [pointOfRep, pointOfRep, Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    funext γ
    have h1 := congrArg (fun φ : CharRing ℂ Γ →ₐ[ℂ] ℂ => φ (CharRing.tr ℂ Γ γ)) h
    exact (CharRing.Sanity.liftHom_tr_eq_character Γ ρ γ).symm.trans
      (h1.trans (CharRing.Sanity.liftHom_tr_eq_character Γ ρ' γ))
  · intro h
    refine hinj (Set.mem_univ _) (Set.mem_univ _) (funext fun γ => ?_)
    exact (CharRing.Sanity.liftHom_tr_eq_character Γ ρ γ).trans
      ((congrFun h γ).trans (CharRing.Sanity.liftHom_tr_eq_character Γ ρ' γ).symm)

/-- Every point over `ℂ` of the character variety is the point of a representation. -/
theorem pointOfRep_surjective (Γ : Type) [Group Γ] :
    Function.Surjective (pointOfRep (Γ := Γ)) := by
  intro s
  obtain ⟨hmaps, hinj, -⟩ := CharRing.Sanity.bijOn_algHom_characterSet Γ
  obtain ⟨ρ, hρ⟩ := hmaps (Set.mem_univ (sectionEquivAlgHom Γ s))
  refine ⟨ρ, ?_⟩
  rw [pointOfRep, Equiv.symm_apply_eq]
  refine hinj (Set.mem_univ _) (Set.mem_univ _) (funext fun γ => ?_)
  exact (CharRing.Sanity.liftHom_tr_eq_character Γ ρ γ).trans (congrFun hρ γ)

/-- The points over `ℂ` of the character variety are identified with the characters of the
representations in `SL₂(ℂ)`: there is a bijection sending the point of `ρ` to the character
of `ρ`. -/
theorem exists_equiv_sections_characterSet (Γ : Type) [Group Γ] :
    ∃ e : (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ reducedCharacterVariety Γ) ≃ characterSet Γ,
      ∀ ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) ℂ, e (pointOfRep ρ) = characterMapB ρ := by
  refine ⟨(sectionEquivAlgHom Γ).trans
    ((Equiv.Set.univ _).symm.trans (CharRing.Sanity.bijOn_algHom_characterSet Γ).equiv),
    fun ρ => Subtype.ext (funext fun γ => ?_)⟩
  rw [pointOfRep, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact CharRing.Sanity.liftHom_tr_eq_character Γ ρ γ

/-! ### Finitely generated groups and values -/

/-- For a finitely generated group the character variety is the spectrum of the ring of
conjugation-invariant regular functions on the representations in `SL₂(ℂ)`. -/
theorem nonempty_iso_sl2CharacterVariety (Γ : Type) [Group Γ] [Group.FG Γ] :
    Nonempty (reducedCharacterVariety Γ ≅ sl2CharacterVariety Γ) :=
  ⟨SpecOver.isoOfAlgEquiv charRingQuotientNilradicalEquiv⟩

/-- The character variety of the trivial group is a point: its structure morphism to `Spec ℂ`
is an isomorphism. -/
theorem isIso_hom_unit : IsIso (reducedCharacterVariety Unit).hom := by
  obtain ⟨i⟩ := nonempty_iso_sl2CharacterVariety Unit
  have h := Sl2CharacterVarietySanity.isIso_hom_unit
  have h1 : IsIso i.hom.left := (Over.forget _).map_isIso i.hom
  rw [← Over.w i.hom]
  exact IsIso.comp_isIso

/-- The character variety of the infinite cyclic group is the affine line over `ℂ`. -/
theorem nonempty_iso_affineLine :
    Nonempty (reducedCharacterVariety (Multiplicative ℤ) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))) := by
  obtain ⟨i⟩ := nonempty_iso_sl2CharacterVariety (Multiplicative ℤ)
  obtain ⟨j⟩ := Sl2CharacterVarietySanity.nonempty_iso_affineLine
  exact ⟨i ≪≫ j⟩

/-- The character variety of the free group on two generators is the affine three-space over
`ℂ`. -/
theorem nonempty_iso_affineSpace_freeGroup_two :
    Nonempty (reducedCharacterVariety (FreeGroup (Fin 2)) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 3) ℂ))))) := by
  obtain ⟨i⟩ := nonempty_iso_sl2CharacterVariety (FreeGroup (Fin 2))
  obtain ⟨j⟩ := Sl2CharacterVarietySanity.nonempty_iso_affineSpace_freeGroup_two
  exact ⟨i ≪≫ j⟩

end CharacterVariety.ReducedCharacterVarietySanity
