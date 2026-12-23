import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject
import Canon.Models.RepZModTwoRat

namespace DistinguishedObjectSanity

open CategoryTheory MonoidalCategory Canon.Models.RepZModTwoRat

/-- EGNO Remark 6.5.9 at the model: `Rep_ℚ(ℤ/2)` is unimodular, i.e. an object of it is the
distinguished invertible object exactly when it is isomorphic to the unit (EGNO Definition 6.5.7,
`X_ρ = 1`; Remark 6.5.9, pdf p. 145, applied here through a simple projective unit). The unit is
simple (the trivial line `ℚ`) and projective (Maschke's averaging over the group of order two). -/
theorem isDistinguishedInvertibleObject_iff (X : FDRep ℚ G2) :
    IsDistinguishedInvertibleObject X ↔ Nonempty (X ≅ 𝟙_ (FDRep ℚ G2)) :=
  haveI : Simple (𝟙_ (FDRep ℚ G2)) := simple_of (Representation.trivial ℚ G2 ℚ)
  haveI : Projective (𝟙_ (FDRep ℚ G2)) := projective _
  isDistinguishedInvertibleObject_iff_of_projective_unit X

/-- The value at the model: the trivial representation, the unit of `Rep_ℚ(ℤ/2)`, is the
distinguished invertible object (its own projective cover, its own socle, its own dual). -/
theorem isDistinguishedInvertibleObject_triv : IsDistinguishedInvertibleObject triv :=
  (isDistinguishedInvertibleObject_iff triv).2 ⟨Iso.refl _⟩

/-- Non-example: the sign representation of `Rep_ℚ(ℤ/2)` is not the distinguished invertible
object, although it is simple and invertible (`sign ⊗ sign ≅ 1`): its dual is not the socle of
the projective cover of the unit. -/
theorem not_isDistinguishedInvertibleObject_sign : ¬ IsDistinguishedInvertibleObject sign :=
  fun h => not_nonempty_iso_sign_unit ((isDistinguishedInvertibleObject_iff sign).1 h)

/-- The sign representation is simple and invertible. A reading of the definition that asks only
for these properties would accept it, but `not_isDistinguishedInvertibleObject_sign` shows that
the definition does not. -/
theorem sign_simple_invertible :
    Simple sign ∧ Nonempty (sign ⊗ sign ≅ 𝟙_ (FDRep ℚ G2)) ∧
      ¬ IsDistinguishedInvertibleObject sign :=
  ⟨simple_of _, ⟨signTensorSignIso⟩, not_isDistinguishedInvertibleObject_sign⟩

/-- The value at the non-semisimple model `Rep_𝔽₂(ℤ/2)`: the unit is the distinguished invertible
object (`Rep_𝔽₂(ℤ/2)` is unimodular, EGNO Definition 6.5.7), witnessed by its projective cover
`coverπ : 𝔽₂ × 𝔽₂ → 1`, `(a, b) ↦ a + b`, and the diagonal socle line `c ↦ (c, c)`, and not by
the unit itself, which is not projective. The cover is universal: a lift `h : Q ⟶ 𝔽₂ × 𝔽₂` of an
epimorphism `g : Q ⟶ 1` sends a preimage `x` of `1` to `(1, 0)` or `(0, 1)` and `gen • x` to the
other, so it is onto. Every simple subobject of `𝔽₂ × 𝔽₂` is a trivial line, so its image is
swap-fixed and lies on the diagonal. -/
theorem isDistinguishedInvertibleObject_unit_two :
    IsDistinguishedInvertibleObject (𝟙_ (FDRep (ZMod 2) G2)) ∧
      ¬ Projective (𝟙_ (FDRep (ZMod 2) G2)) := by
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
  exact ⟨⟨cover trivTwo, coverπ trivTwo, hcover, trivTwo, exactPairingUnit, i, hsimple, hi,
    fun S j hS _ => hsoc S j hS⟩, not_projective_unit_two⟩

end DistinguishedObjectSanity
