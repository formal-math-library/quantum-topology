import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Presentable

/-!
# Filtered colimits of fibrant complexes

For one regular cardinal `κ` the domains and codomains of the generating trivial cofibrations
are `κ`-presentable, so `κ`-filtered colimits of K-injective complexes of injectives are again
such; the complexes also form a `κ`-locally presentable category.
-/

open CategoryTheory Category Limits MorphismProperty

universe w v u

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- Complexes in a Grothendieck abelian category are `κ`-locally presentable for arbitrarily
large `κ` for which all ends of the generating trivial cofibrations are `κ`-presentable. -/
lemma exists_cardinal_generating (lo : Cardinal.{w}) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), lo ≤ κ ∧
      IsCardinalLocallyPresentable (CochainComplex C ℤ) κ ∧
      ∀ ⦃A B : CochainComplex C ℤ⦄ (i : A ⟶ B), generatingTrivialCofibrations.{w} C i →
        IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ := by
  obtain ⟨κ₀, _, h₀⟩ := IsLocallyPresentable.exists_cardinal.{w} (CochainComplex C ℤ)
  let e := (equivShrink.{w} (GeneratingIndex.{w} C)).symm
  choose κA hA hA' using fun i ↦ IsGrothendieckAbelian.exists_isCardinalPresentable.{w}
    (CochainComplex C ℤ) ((e i).2.1 : CochainComplex C ℤ)
  choose κB hB hB' using fun i ↦ IsGrothendieckAbelian.exists_isCardinalPresentable.{w}
    (CochainComplex C ℤ) (cokernel (e i).1.arrow)
  let μ : Cardinal.{w} := lo + κ₀ + (iSup κA + iSup κB)
  let κ := Order.succ (max Cardinal.aleph0 μ)
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_left _ _)⟩
  have hμ : μ ≤ κ := (le_max_right _ _).trans (Order.le_succ _)
  refine ⟨κ, inferInstance, le_trans (le_self_add.trans le_self_add) hμ,
    IsCardinalLocallyPresentable.of_le (CochainComplex C ℤ) (κ := κ₀)
      (le_trans (le_add_self.trans le_self_add) hμ), ?_⟩
  rintro _ _ _ ⟨j⟩
  obtain ⟨i, rfl⟩ := e.surjective j
  have := hA i; have := hA' i; have := hB i; have := hB' i
  exact ⟨isCardinalPresentable_of_le _ (κ := κA i)
      ((le_ciSup Cardinal.bddAbove_of_small i).trans
        ((le_self_add.trans le_add_self).trans hμ)),
    isCardinalPresentable_of_le _ (κ := κB i)
      ((le_ciSup Cardinal.bddAbove_of_small i).trans
        ((le_add_self.trans le_add_self).trans hμ))⟩

variable {C}

/-- A `κ`-filtered colimit of fibrant complexes is fibrant. -/
lemma isKInjective_of_isColimit {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (hκ : ∀ ⦃A B : CochainComplex C ℤ⦄ (i : A ⟶ B), generatingTrivialCofibrations.{w} C i →
      IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ)
    {J : Type w} [SmallCategory J] [IsCardinalFiltered J κ] {F : J ⥤ CochainComplex C ℤ}
    (hF : ∀ j, (F.obj j).IsKInjective ∧ ∀ n, Injective ((F.obj j).X n))
    {c : Cocone F} (hc : IsColimit c) :
    c.pt.IsKInjective ∧ ∀ n, Injective (c.pt.X n) := by
  open ZeroObject in
  refine (rlp_zero_iff_isKInjective _).1 ?_
  rw [← generatingTrivialCofibrations_rlp]
  intro A B i hi
  obtain ⟨hA, -⟩ := hκ i hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨j, y, hy⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc t
  have := (rlp_zero_iff_isKInjective _).2 (hF j) i (generatingTrivialCofibrations_le C i hi)
  open ZeroObject in
  have sq' : CommSq y i (0 : F.obj j ⟶ 0) (0 : B ⟶ 0) := ⟨by simp⟩
  exact ⟨⟨{ l := sq'.lift ≫ c.ι.app j
            fac_left := by rw [← assoc, sq'.fac_left, hy]
            fac_right := (isZero_zero _).eq_of_tgt _ _ }⟩⟩

end CochainComplex
