import Canon.CharacterVariety.SchemeRestriction
import Canon.CharacterVariety.PeripheralIdeal.Sanity
import Canon.CharacterVariety.CharRing.Sanity
import Canon.Lemmas.AlgebraicGeometry.SpecOverPoints
import Canon.Lemmas.CharacterVariety.CharRingRestriction

/-!
# Tests for the restriction map of character schemes

The restriction map of the identity is the identity and the restriction map of a composite is
the composite in the opposite order, so an isomorphism of groups gives an isomorphism and a
homomorphism with a retraction gives a map with a section.  Its homomorphism of coordinate rings
carries the trace of `γ` to the trace of `i γ`.  Every representation in `SL₂(ℂ)` defines a
point over `ℂ` of the character scheme, every point arises so, two representations define the
same point exactly when they have the same character, and the restriction map sends the point
of `ρ` to the point of `ρ ∘ i`.  It does not change when `i` is followed by an inner
automorphism, as happens when the path to the base point is changed.  The kernel of its
homomorphism of coordinate rings is the ideal `peripheralIdeal i`.  For the unknot, whose
group is infinite cyclic with trivial longitude, the restriction map to the character scheme of
the torus is not an isomorphism; the same holds for every peripheral pair of the great circle
of the 3-sphere and for every peripheral pair of the trefoil knot, where the homomorphism from
the group of the torus is injective, and for the trefoil knot the homomorphism of coordinate
rings sends the trace of the longitude minus `2` to a nonzero element.
-/

namespace CharacterVariety.CharacterSchemeRestrictionSanity

open AlgebraicGeometry CategoryTheory Matrix
open peripheralIdeal (restrictionHom)

/-- The restriction map of the identity is the identity. -/
theorem characterScheme_map_id (G : Type) [Group G] :
    characterScheme.map (MonoidHom.id G) = 𝟙 (characterScheme G) := by
  rw [characterScheme.map, PeripheralIdealSanity.restrictionHom_id]
  exact SpecOver.homOfAlgHom_id

/-- The restriction map of a composite is the composite of the restriction maps, in the
opposite order. -/
theorem characterScheme_map_comp {P G H : Type} [Group P] [Group G] [Group H]
    (j : G →* H) (i : P →* G) :
    characterScheme.map (j.comp i) =
      characterScheme.map j ≫ characterScheme.map i := by
  rw [characterScheme.map, PeripheralIdealSanity.restrictionHom_comp]
  exact SpecOver.homOfAlgHom_comp _ _

/-- An isomorphism of groups gives an isomorphism of character schemes. -/
theorem isIso_characterScheme_map_of_mulEquiv {P G : Type} [Group P] [Group G]
    (e : P ≃* G) : IsIso (characterScheme.map e.toMonoidHom) := by
  refine ⟨characterScheme.map e.symm.toMonoidHom, ?_, ?_⟩
  · rw [← characterScheme_map_comp]
    have h : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id G :=
      MonoidHom.ext fun x => e.apply_symm_apply x
    rw [h, characterScheme_map_id]
  · rw [← characterScheme_map_comp]
    have h : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id P :=
      MonoidHom.ext fun x => e.symm_apply_apply x
    rw [h, characterScheme_map_id]

/-- For a homomorphism with a retraction, the restriction map has a section. -/
theorem characterScheme_map_comp_of_comp_eq_id {P G : Type} [Group P] [Group G]
    (i : P →* G) (p : G →* P) (h : p.comp i = MonoidHom.id P) :
    characterScheme.map p ≫ characterScheme.map i = 𝟙 (characterScheme P) := by
  rw [← characterScheme_map_comp, h, characterScheme_map_id]

/-- The homomorphism of coordinate rings of the restriction map carries the trace of `γ` to the
trace of `i γ`. -/
theorem algHomOfHom_characterScheme_map_tr {P G : Type} [Group P] [Group G]
    (i : P →* G) (γ : P) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G) (B := CharRing ℂ P)
        (characterScheme.map i) (CharRing.tr ℂ P γ) = CharRing.tr ℂ G (i γ) := by
  rw [characterScheme.map, SpecOver.algHomOfHom_homOfAlgHom]
  exact PeripheralIdealSanity.restrictionHom_tr i γ

/-! ### The points over `ℂ` -/

/-- The points over `ℂ` of the character scheme, which are the sections of its structure
morphism, are the homomorphisms of `ℂ`-algebras from the universal character ring to `ℂ`. -/
noncomputable def sectionEquivAlgHom (Γ : Type) [Group Γ] :
    (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ characterScheme Γ) ≃ (CharRing ℂ Γ →ₐ[ℂ] ℂ) :=
  SpecOver.sectionEquiv (A := CharRing ℂ Γ)

/-- The point over `ℂ` of the character scheme defined by a representation in `SL₂(ℂ)`: the
section of the structure morphism given by evaluating the elements of the universal character
ring at the representation. -/
noncomputable def pointOfRep {Γ : Type} [Group Γ] (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) :
    Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ characterScheme Γ :=
  (sectionEquivAlgHom Γ).symm ((RepRing.liftHom ρ).comp (CharRing ℂ Γ).val)

/-- Two representations define the same point of the character scheme exactly when they have
the same character. -/
theorem pointOfRep_eq_iff {Γ : Type} [Group Γ] (ρ ρ' : Γ →* SpecialLinearGroup (Fin 2) ℂ) :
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

/-- Every point over `ℂ` of the character scheme is the point of a representation. -/
theorem pointOfRep_surjective (Γ : Type) [Group Γ] :
    Function.Surjective (pointOfRep (Γ := Γ)) := by
  intro s
  obtain ⟨hmaps, hinj, -⟩ := CharRing.Sanity.bijOn_algHom_characterSet Γ
  obtain ⟨ρ, hρ⟩ := hmaps (Set.mem_univ (sectionEquivAlgHom Γ s))
  refine ⟨ρ, ?_⟩
  rw [pointOfRep, Equiv.symm_apply_eq]
  refine hinj (Set.mem_univ _) (Set.mem_univ _) (funext fun γ => ?_)
  exact (CharRing.Sanity.liftHom_tr_eq_character Γ ρ γ).trans (congrFun hρ γ)

/-- The restriction map on the points: the point of a representation `ρ` of `G` goes to the
point of its restriction `ρ ∘ i`. -/
theorem pointOfRep_comp_characterScheme_map {P G : Type} [Group P] [Group G]
    (i : P →* G) (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) :
    pointOfRep ρ ≫ characterScheme.map i = pointOfRep (ρ.comp i) := by
  exact (SpecOver.sectionEquiv_symm_comp_homOfAlgHom _ _).trans
    (congrArg (sectionEquivAlgHom P).symm
      (AlgHom.ext fun t => PeripheralIdealSanity.liftHom_restrictionHom i ρ t))

/-! ### Independence of the base point and the unknot -/

/-- The restriction map does not change when the homomorphism is followed by an inner
automorphism of `G`, as when the path joining the base points is changed. -/
theorem characterScheme_map_conj_comp {P G : Type} [Group P] [Group G] (i : P →* G)
    (g : G) :
    characterScheme.map ((MulAut.conj g).toMonoidHom.comp i) =
      characterScheme.map i := by
  rw [characterScheme.map, characterScheme.map]
  congr 1
  refine (PeripheralIdealSanity.eq_restrictionHom_of_tr i _ fun γ => ?_)
  rw [PeripheralIdealSanity.restrictionHom_tr]
  exact CharRing.Sanity.tr_conj ℂ (i γ) g

/-- The unknot: its group is infinite cyclic and the longitude is trivial in it, so the
homomorphism from the group of the boundary torus is the first projection of `ℤ × ℤ`.  The
restriction map to the character scheme of the torus is not an isomorphism. -/
theorem not_isIso_characterScheme_map_fst :
    ¬ IsIso (characterScheme.map (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))) := by
  intro h
  have hb := SpecOver.bijective_of_isIso_homOfAlgHom
    (restrictionHom (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))) h
  exact PeripheralIdealSanity.peripheralIdeal_fst_ne_bot
    ((RingHom.injective_iff_ker_eq_bot _).1 hb.1)

/-! ### The kernel of the homomorphism of coordinate rings and two knots -/

/-- The kernel of the homomorphism of coordinate rings of the restriction map is the ideal
`peripheralIdeal i`. -/
theorem ker_algHomOfHom_characterScheme_map {P G : Type} [Group P] [Group G]
    (i : P →* G) :
    RingHom.ker (SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ G) (B := CharRing ℂ P)
      (characterScheme.map i)) = peripheralIdeal i := by
  rw [characterScheme.map, SpecOver.algHomOfHom_homOfAlgHom]
  rfl

/-- The restriction map is not an isomorphism when the ideal `peripheralIdeal i` is not
zero. -/
theorem not_isIso_characterScheme_map_of_peripheralIdeal_ne_bot {P G : Type} [Group P]
    [Group G] (i : P →* G) (hi : peripheralIdeal i ≠ ⊥) :
    ¬ IsIso (characterScheme.map i) := by
  intro h
  have hb := SpecOver.bijective_of_isIso_homOfAlgHom (restrictionHom i) h
  exact hi ((RingHom.injective_iff_ker_eq_bot _).1 hb.1)

/-- The unknot as a knot of the 3-sphere: for every peripheral pair `(μ, ℓ)` of the great
circle, the restriction map from the character scheme of the knot group to that of the group
`ℤ × ℤ` of the boundary torus, along the homomorphism sending the two generators to `μ` and
`ℓ`, is not an isomorphism. -/
theorem not_isIso_characterScheme_map_of_isPeripheralPair_greatCircle
    {x₀ : Knot.SphereTube.greatCircle.complement}
    {μ ℓ : FundamentalGroup Knot.SphereTube.greatCircle.complement x₀}
    (h : Knot.IsPeripheralPair Knot.SphereTube.greatCircle μ ℓ) :
    ¬ IsIso (characterScheme.map
      ((zpowersHom (FundamentalGroup Knot.SphereTube.greatCircle.complement x₀) μ).noncommCoprod
        (zpowersHom (FundamentalGroup Knot.SphereTube.greatCircle.complement x₀) ℓ)
        fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n))) := by
  refine not_isIso_characterScheme_map_of_peripheralIdeal_ne_bot _ fun hbot => ?_
  have h1 := PeripheralIdealSanity.tr_longitude_sub_two_mem_of_isPeripheralPair_greatCircle h
  rw [hbot] at h1
  exact PeripheralIdealSanity.tr_longitude_sub_two_ne_zero h1

section Trefoil

open Knot Knot.TorusKnotTube

/-- The trefoil knot `T(2, 3)`: for every peripheral pair `(μ, ℓ)`, the restriction map from
the character scheme of the knot group to that of the group `ℤ × ℤ` of the boundary torus,
along the injective homomorphism sending the two generators to `μ` and `ℓ`, is not an
isomorphism. -/
theorem not_isIso_characterScheme_map_of_isPeripheralPair_trefoil
    {x₀ : (torusKnot 2 3 (by decide)).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 _).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 _) μ ℓ) :
    ¬ IsIso (characterScheme.map
      ((zpowersHom (FundamentalGroup (torusKnot 2 3 _).complement x₀) μ).noncommCoprod
        (zpowersHom (FundamentalGroup (torusKnot 2 3 _).complement x₀) ℓ)
        fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n))) :=
  not_isIso_characterScheme_map_of_peripheralIdeal_ne_bot _
    (PeripheralIdealSanity.peripheralIdeal_ne_bot_of_isPeripheralPair_trefoil h)

/-- The trefoil knot `T(2, 3)`, against the unknot: for every peripheral pair `(μ, ℓ)`, the
homomorphism of coordinate rings of the restriction map sends the trace of the longitude minus
`2` to a nonzero element of the coordinate ring of the character scheme of the knot group. -/
theorem algHomOfHom_characterScheme_map_tr_longitude_sub_two_ne_zero_trefoil
    {x₀ : (torusKnot 2 3 (by decide)).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 _).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 _) μ ℓ) :
    SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup (torusKnot 2 3 _).complement x₀))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ))
        (characterScheme.map
          ((zpowersHom (FundamentalGroup (torusKnot 2 3 _).complement x₀) μ).noncommCoprod
            (zpowersHom (FundamentalGroup (torusKnot 2 3 _).complement x₀) ℓ)
            fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n)))
        (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2) ≠
      0 := by
  intro h0
  refine PeripheralIdealSanity.tr_longitude_sub_two_notMem_of_isPeripheralPair_trefoil h ?_
  rw [← ker_algHomOfHom_characterScheme_map]
  exact h0

/-- The trefoil knot has a peripheral pair at every base point of its complement
(`Knot.exists_isPeripheralPair`), so the two statements above are not empty: for some peripheral
pair the restriction map of character schemes is not an isomorphism. -/
theorem exists_isPeripheralPair_not_isIso_characterScheme_map_trefoil
    (x₀ : (torusKnot 2 3 (by decide)).complement) :
    ∃ (μ ℓ : FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀)
      (h : IsPeripheralPair (torusKnot 2 3 (by decide)) μ ℓ),
      ¬ IsIso (characterScheme.map
        ((zpowersHom (FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀)
          μ).noncommCoprod
          (zpowersHom (FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀) ℓ)
          fun m n => h.commute.zpow_zpow (Multiplicative.toAdd m) (Multiplicative.toAdd n))) := by
  obtain ⟨μ, ℓ, h⟩ := Knot.exists_isPeripheralPair (torusKnot 2 3 (by decide)) x₀
  exact ⟨μ, ℓ, h, not_isIso_characterScheme_map_of_isPeripheralPair_trefoil h⟩

end Trefoil

end CharacterVariety.CharacterSchemeRestrictionSanity
