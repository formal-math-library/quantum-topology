import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject.ExistsUnique
import Canon.Models.RepZModTwoRat

namespace DistinguishedObjectUniquenessSanity

open CategoryTheory MonoidalCategory Canon.Models.RepZModTwoRat

/-- EGNO, Tensor categories, pdf p. 23, after Definition 1.6.6: projective covers, checked at
the non-semisimple model `Rep_𝔽₂(ℤ/2)`: the free cover `coverπ : 𝔽₂ × 𝔽₂ → 1`,
`(a, b) ↦ a + b`, is a projective cover of the unit, and the source of every projective cover
of the unit is isomorphic to `𝔽₂ × 𝔽₂` over the unit. A reading of ⸢projective cover⸣ as any
epimorphism from a projective object would fail the second clause (`cover (cover trivTwo)`, of
dimension four, also maps onto the unit). -/
theorem isUniversalProjectiveCover_coverπ_two :
    IsUniversalProjectiveCover (coverπ trivTwo) ∧
      ∀ (P : FDRep (ZMod 2) G2) (p : P ⟶ 𝟙_ (FDRep (ZMod 2) G2)), IsUniversalProjectiveCover p →
        ∃ e : P ≅ cover trivTwo, e.hom ≫ coverπ trivTwo = p := by
  have hcover : IsUniversalProjectiveCover (coverπ trivTwo) := by
    refine ⟨projective_cover _, epi_coverπ _, fun {Q} g hQ hg => ?_⟩
    have := epi_coverπ trivTwo
    let h : Q ⟶ cover trivTwo := Projective.factorThru g (coverπ _)
    have hh : h ≫ coverπ _ = g := Projective.factorThru_comp _ _
    refine ⟨h, epi_of_surjective h ?_, hh⟩
    obtain ⟨x, hx⟩ := surjective_of_epi g (1 : ZMod 2)
    have hq : (h.hom.hom.hom x).1 + (h.hom.hom.hom x).2 = (1 : ZMod 2) := by
      rw [← hx, ← hh]
      rfl
    have hgen : h.hom.hom.hom (Q.ρ gen x) = ((h.hom.hom.hom x).2, (h.hom.hom.hom x).1) := by
      rw [hom_apply_rho]
      exact cover_rho_gen _ _
    intro t
    obtain ⟨t1, t2⟩ := t
    generalize hp : h.hom.hom.hom x = p at hq hgen
    obtain ⟨q1, q2⟩ := p
    refine ⟨((t1 : ZMod 2) * q1 + (t2 : ZMod 2) * q2) • x +
      ((t1 : ZMod 2) * q2 + (t2 : ZMod 2) * q1) • Q.ρ gen x, ?_⟩
    rw [map_add, map_smul, map_smul, hgen, hp]
    have key : ∀ a b c d : ZMod 2, c + d = 1 →
        (a * c + b * d) * c + (a * d + b * c) * d = a ∧
          (a * c + b * d) * d + (a * d + b * c) * c = b := by
      decide
    refine Prod.ext ?_ ?_
    · exact (key t1 t2 q1 q2 hq).1
    · exact (key t1 t2 q1 q2 hq).2
  refine ⟨hcover, fun P p hp => ?_⟩
  have : FiniteDimensional (ZMod 2) (P ⟶ P) := isFiniteAbelian_two.finiteDimensional_hom P P
  exact hp.nonempty_iso (ZMod 2) hcover

/-- The value at the non-semisimple model `Rep_𝔽₂(ℤ/2)`, by the uniqueness theorem: its unit, the
trivial line, is simple, and an object is
the distinguished invertible object exactly when it is isomorphic to the unit (`Rep_𝔽₂(ℤ/2)` is
unimodular, EGNO Definition 6.5.7, although its unit is not projective, so EGNO Remark 6.5.9 does
not apply). The unit is distinguished through the cover `𝔽₂ × 𝔽₂ → 1` and its diagonal socle
line `c ↦ (c, c)`: every simple subobject of `𝔽₂ × 𝔽₂` is a trivial line, swap-fixed, on the
diagonal. A reading of EGNO's definition under which several non-isomorphic objects qualify
fails here. -/
theorem simple_unit_and_isDistinguishedInvertibleObject_iff_two :
    Simple (𝟙_ (FDRep (ZMod 2) G2)) ∧ ∀ X : FDRep (ZMod 2) G2,
      IsDistinguishedInvertibleObject X ↔ Nonempty (X ≅ 𝟙_ (FDRep (ZMod 2) G2)) := by
  have hsimple : Simple trivTwo := ⟨fun {Y} f _ => by
    constructor
    · intro hiso h0
      subst h0
      have h1 : (𝟙 trivTwo : trivTwo ⟶ trivTwo) = 0 := by
        rw [← IsIso.inv_hom_id (0 : Y ⟶ trivTwo), Limits.comp_zero]
      have := congrArg (fun φ : trivTwo ⟶ trivTwo => φ.hom.hom.hom (1 : ZMod 2)) h1
      simp only [Action.id_hom, ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id,
        LinearMap.id_coe, id_eq, Action.zero_hom, ObjectProperty.zero_hom, ModuleCat.hom_zero,
        LinearMap.zero_apply] at this
      exact one_ne_zero this
    · intro hf
      obtain ⟨y, hy⟩ : ∃ y, f.hom.hom.hom y ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hf (by ext y; simpa using hcon y)
      refine isIso_of_bijective f
        ⟨injective_of_mono f, fun t => ⟨(t / f.hom.hom.hom y) • y, ?_⟩⟩
      rw [map_smul]
      exact div_mul_cancel₀ t hy⟩
  let i : trivTwo ⟶ cover trivTwo :=
    homOfLinear (LinearMap.prod LinearMap.id LinearMap.id)
      (linearMap_ext_of_gen (X := trivTwo) (Y := cover trivTwo) _ fun c =>
        (cover_rho_gen trivTwo (c, c)).symm)
  have hi : Mono i := mono_of_injective _ fun a b hab => by
    have h := congrArg Prod.fst hab
    exact h
  have hsoc : ∀ (S : FDRep (ZMod 2) G2) (j : S ⟶ cover trivTwo), Simple S →
      ∃ f : S ⟶ trivTwo, f ≫ i = j := by
    intro S j hS
    obtain ⟨e⟩ := nonempty_iso_trivTwo_of_simple S
    have hfix : ∀ s, S.ρ gen s = s := fun s => by
      apply injective_of_mono e.hom
      rw [hom_apply_rho]
      rfl
    have hsw : ∀ s, (j.hom.hom.hom s).2 = (j.hom.hom.hom s).1 := fun s => by
      have h := hom_apply_rho j gen s
      rw [hfix] at h
      erw [cover_rho_gen] at h
      exact (congrArg Prod.fst h).symm
    refine ⟨homOfLinear (LinearMap.fst _ _ _ ∘ₗ j.hom.hom.hom)
      (linearMap_ext_of_gen _ fun s => ?_), ?_⟩
    · change (j.hom.hom.hom (S.ρ gen s)).1 = (j.hom.hom.hom s).1
      rw [hfix]
    · ext s
      refine Prod.ext ?_ ?_
      · rfl
      · change (j.hom.hom.hom s).1 = (j.hom.hom.hom s).2
        exact (hsw s).symm
  have hunit : IsDistinguishedInvertibleObject (𝟙_ (FDRep (ZMod 2) G2)) :=
    ⟨cover trivTwo, coverπ trivTwo, isUniversalProjectiveCover_coverπ_two.1, trivTwo,
      exactPairingUnit, i, hsimple, hi, fun S j hS _ => hsoc S j hS⟩
  have : IsFiniteTensorCategory (ZMod 2) (FDRep (ZMod 2) G2) :=
    { toIsFiniteAbelian := isFiniteAbelian_two
      nonempty_hasLeftDual := nonempty_hasLeftDual
      nonempty_hasRightDual := nonempty_hasRightDual }
  exact ⟨hsimple, fun X =>
    (hunit.iff_nonempty_iso (ZMod 2) X).trans ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩⟩

/-- The value at the non-semisimple model, as a statement on each object: an object of
`Rep_𝔽₂(ℤ/2)` is the distinguished invertible object exactly when it is isomorphic to the unit. -/
theorem isDistinguishedInvertibleObject_iff_two (X : FDRep (ZMod 2) G2) :
    IsDistinguishedInvertibleObject X ↔ Nonempty (X ≅ 𝟙_ (FDRep (ZMod 2) G2)) :=
  simple_unit_and_isDistinguishedInvertibleObject_iff_two.2 X

/-- Non-example at `Rep_𝔽₂(ℤ/2)`: the regular representation `𝔽₂ × 𝔽₂`, the projective cover of
the unit, is not the distinguished invertible object (its socle is the unit, not itself; it is
not isomorphic to the unit, having dimension two). -/
theorem not_isDistinguishedInvertibleObject_cover_two :
    ¬ IsDistinguishedInvertibleObject (cover trivTwo) := by
  rw [isDistinguishedInvertibleObject_iff_two]
  rintro ⟨e⟩
  have h1 : Module.finrank (ZMod 2) (cover trivTwo).V.obj = 2 := by
    change Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2
    simp
  have h2 : Module.finrank (ZMod 2) (𝟙_ (FDRep (ZMod 2) G2)).V.obj = 1 := by
    change Module.finrank (ZMod 2) (ZMod 2) = 1
    simp
  have h3 : Module.finrank (ZMod 2) (cover trivTwo).V.obj =
      Module.finrank (ZMod 2) (𝟙_ (FDRep (ZMod 2) G2)).V.obj :=
    LinearEquiv.finrank_eq (FDRep.isoToLinearEquiv e)
  omega

/-- The uniqueness theorem at the semisimple model `Rep_ℚ(ℤ/2)`: the trivial representation is
the distinguished invertible object (EGNO Remark 6.5.9), so every distinguished invertible
object is isomorphic to it. -/
theorem nonempty_iso_triv_of_isDistinguishedInvertibleObject (X : FDRep ℚ G2)
    (hX : IsDistinguishedInvertibleObject X) : Nonempty (X ≅ triv) := by
  have : Simple (𝟙_ (FDRep ℚ G2)) := simple_of (Representation.trivial ℚ G2 ℚ)
  have : Projective (𝟙_ (FDRep ℚ G2)) := projective _
  have htriv : IsDistinguishedInvertibleObject triv :=
    (isDistinguishedInvertibleObject_iff_of_projective_unit triv).2 ⟨Iso.refl _⟩
  have : IsFiniteTensorCategory ℚ (FDRep ℚ G2) :=
    { toIsFiniteAbelian := isFiniteAbelian
      nonempty_hasLeftDual := nonempty_hasLeftDual
      nonempty_hasRightDual := nonempty_hasRightDual }
  exact hX.nonempty_iso ℚ htriv

/-- Invariance under isomorphism at `Rep_ℚ(ℤ/2)`: `sign ⊗ sign`, an object other than the unit
but isomorphic to it, is the distinguished invertible object; `sign` itself is not (the earlier
non-example), so the predicate separates `sign` from `sign ⊗ sign`. -/
theorem isDistinguishedInvertibleObject_sign_tensor_sign :
    IsDistinguishedInvertibleObject (sign ⊗ sign) ∧ ¬ IsDistinguishedInvertibleObject sign := by
  have : Simple (𝟙_ (FDRep ℚ G2)) := simple_of (Representation.trivial ℚ G2 ℚ)
  have : Projective (𝟙_ (FDRep ℚ G2)) := projective _
  have hunit : IsDistinguishedInvertibleObject (𝟙_ (FDRep ℚ G2)) :=
    (isDistinguishedInvertibleObject_iff_of_projective_unit _).2 ⟨Iso.refl _⟩
  refine ⟨hunit.of_iso signTensorSignIso.symm, fun h => not_nonempty_iso_sign_unit ?_⟩
  exact (isDistinguishedInvertibleObject_iff_of_projective_unit sign).1 h

/-- Existence at the non-semisimple model `Rep_𝔽₂(ℤ/2)` (simple unit, not projective), by EGNO's
construction: some object is the distinguished invertible object, and (by the uniqueness
theorem) it is isomorphic to the unit: `Rep_𝔽₂(ℤ/2)` is unimodular. -/
theorem exists_isDistinguishedInvertibleObject_two :
    ∃ X : FDRep (ZMod 2) G2, IsDistinguishedInvertibleObject X ∧
      Nonempty (X ≅ 𝟙_ (FDRep (ZMod 2) G2)) := by
  have : Simple (𝟙_ (FDRep (ZMod 2) G2)) :=
    simple_unit_and_isDistinguishedInvertibleObject_iff_two.1
  have : IsFiniteTensorCategory (ZMod 2) (FDRep (ZMod 2) G2) :=
    { toIsFiniteAbelian := isFiniteAbelian_two
      nonempty_hasLeftDual := nonempty_hasLeftDual
      nonempty_hasRightDual := nonempty_hasRightDual }
  obtain ⟨X, hX⟩ := exists_isDistinguishedInvertibleObject (ZMod 2) (C := FDRep (ZMod 2) G2)
  exact ⟨X, hX, (isDistinguishedInvertibleObject_iff_two X).1 hX⟩

/-- EGNO Definition 1.8.6 (iii) (pdf p. 26), on projective covers, at `Rep_𝔽₂(ℤ/2)`: the
simple trivial representation has a projective cover, and the source of any such is the regular
representation `𝔽₂ × 𝔽₂` up to isomorphism, not the simple object itself. -/
theorem exists_isUniversalProjectiveCover_trivTwo :
    ∃ (P : FDRep (ZMod 2) G2) (p : P ⟶ trivTwo), IsUniversalProjectiveCover p ∧
      Nonempty (P ≅ cover trivTwo) := by
  have : Simple trivTwo := simple_unit_and_isDistinguishedInvertibleObject_iff_two.1
  have := isFiniteAbelian_two
  obtain ⟨P, p, hp⟩ := exists_isUniversalProjectiveCover_of_simple (ZMod 2) trivTwo
  obtain ⟨e, -⟩ := isUniversalProjectiveCover_coverπ_two.2 P p hp
  exact ⟨P, p, hp, ⟨e⟩⟩

/-- EGNO Proposition 6.1.3 at `Rep_𝔽₂(ℤ/2)`, on projective and injective objects (pdf p. 137):
the regular representation `𝔽₂ × 𝔽₂`, projective, is injective; the unit, not projective, is
not injective: a retraction `s` of the diagonal `c ↦ (c, c)` would be invariant under the swap,
so `s (1, 1) = s (1, 0) + s (0, 1) = 2 s (1, 0) = 0`, not `1`. A reading under which the unit
would be injective fails here. -/
theorem injective_cover_and_not_injective_trivTwo :
    Injective (cover trivTwo) ∧ ¬ Injective trivTwo := by
  have : IsFiniteTensorCategory (ZMod 2) (FDRep (ZMod 2) G2) :=
    { toIsFiniteAbelian := isFiniteAbelian_two
      nonempty_hasLeftDual := nonempty_hasLeftDual
      nonempty_hasRightDual := nonempty_hasRightDual }
  have := projective_cover trivTwo
  refine ⟨IsFiniteTensorCategory.injective_of_projective (ZMod 2) _, fun hI => ?_⟩
  let i : trivTwo ⟶ cover trivTwo :=
    homOfLinear (LinearMap.prod LinearMap.id LinearMap.id)
      (linearMap_ext_of_gen (X := trivTwo) (Y := cover trivTwo) _ fun c =>
        (cover_rho_gen trivTwo (c, c)).symm)
  have hi : Mono i := mono_of_injective _ fun a b hab => congrArg Prod.fst hab
  let s : cover trivTwo ⟶ trivTwo := Injective.factorThru (𝟙 trivTwo) i
  have hs : i ≫ s = 𝟙 trivTwo := Injective.comp_factorThru _ _
  have h1 : s.hom.hom.hom ((1 : ZMod 2), (1 : ZMod 2)) = 1 :=
    congrArg (fun φ : trivTwo ⟶ trivTwo => φ.hom.hom.hom (1 : ZMod 2)) hs
  have hsw : s.hom.hom.hom ((0 : ZMod 2), (1 : ZMod 2)) = s.hom.hom.hom (1, 0) := by
    have h := hom_apply_rho s gen ((1 : ZMod 2), (0 : ZMod 2))
    erw [cover_rho_gen] at h
    exact h
  have hsum : s.hom.hom.hom ((1 : ZMod 2), (1 : ZMod 2)) =
      s.hom.hom.hom (1, 0) + s.hom.hom.hom (0, 1) :=
    map_add s.hom.hom.hom (show (cover trivTwo).V.obj from ((1 : ZMod 2), (0 : ZMod 2)))
      (show (cover trivTwo).V.obj from ((0 : ZMod 2), (1 : ZMod 2)))
  rw [hsum, hsw, add_self_eq_zero_two] at h1
  exact zero_ne_one h1

/-- The endomorphisms of a projective cover of a simple object are invertible or nilpotent, at
the cover `𝔽₂ × 𝔽₂ → 1` of `Rep_𝔽₂(ℤ/2)`: the equivariant endomorphism `(a, b) ↦ (a + b, a + b)`
is not invertible (it sends `(1, 1)` to `0`), so it is nilpotent. A reading of the projective
cover as a decomposable object (`𝔽₂ × 𝔽₂` as two lines) would allow an idempotent projection
here, neither invertible nor nilpotent; the swap action forbids it. -/
theorem exists_not_isUnit_isNilpotent_end_cover_two :
    ∃ N : End (cover trivTwo), ¬ IsUnit N ∧ IsNilpotent N := by
  have : Simple trivTwo := simple_unit_and_isDistinguishedInvertibleObject_iff_two.1
  have := isFiniteAbelian_two
  let l : (cover trivTwo).V.obj →ₗ[ZMod 2] (cover trivTwo).V.obj :=
    LinearMap.prod (LinearMap.fst _ _ _ + LinearMap.snd _ _ _)
      (LinearMap.fst _ _ _ + LinearMap.snd _ _ _)
  let N : End (cover trivTwo) := homOfLinear l (linearMap_ext_of_gen _ fun p => by
    erw [cover_rho_gen, cover_rho_gen]
    exact Prod.ext (add_comm _ _) (add_comm _ _))
  have hnu : ¬ IsUnit N := fun hu => by
    have : IsIso N := (isUnit_iff_isIso N).1 hu
    have h := injective_of_mono N
      (show N.hom.hom.hom (((1 : ZMod 2), (1 : ZMod 2)) : (cover trivTwo).V.obj) =
        N.hom.hom.hom (((0 : ZMod 2), (0 : ZMod 2)) : (cover trivTwo).V.obj) from
        Prod.ext (by decide) (by decide))
    exact absurd (congrArg Prod.fst h) (by decide)
  exact ⟨N, hnu,
    (isUniversalProjectiveCover_coverπ_two.1.isUnit_or_isNilpotent (ZMod 2) N).resolve_left hnu⟩

end DistinguishedObjectUniquenessSanity
