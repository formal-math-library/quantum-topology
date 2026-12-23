/-
Triples from an equivalence with pairs of an algebra and an action.
-/
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.CoreHomotopy
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CentreComma
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CommaInvariance

/-!
# Triples as the core of pairs with an action

Let actions restrict to modules, a right fibration over the pairs of a module and an algebra up
to the ∞-groupoid of modules, and let a section choose the final action on each module.  An
∞-category equivalent to the pairs of an object and an action with algebra part the value of a
functor `g` has then as core the comma object of `g` and the algebra part of the final action, in
any ∞-category equivalent to that of algebra parts (Lurie, *Higher algebra*, 4.7.1.41).

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_toUnit`: natural equivalence over a point.
* `FieldTheoryResults.DefectTriple.exists_isEquivalence_triples`: the comparison with triples.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {M An Ad Ad₁ A₁ Act X Y : SSet.{u}}

/-- Naturally equivalent maps to an ∞-category are naturally equivalent over the point. -/
theorem areNaturallyEquivalentOver_toUnit [Quasicategory Y] {F G : X ⟶ Y}
    (h : AreNaturallyEquivalent F G) : AreNaturallyEquivalentOver (toUnit Y) F G := by
  have : InnerFibration (toUnit Y) :=
    (quasicategory_iff_of_isTerminal (toUnit Y) isTerminalTensorUnit).1 inferInstance
  obtain ⟨H, h₀, h₁, hH⟩ := h
  exact areNaturallyEquivalentOver_iff.2 ⟨H, h₀, h₁, toUnit_unique _ _, hH⟩

/-- An equivalence of ∞-categories is one of their cores. -/
theorem isEquivalence_coreMap {F : X ⟶ Y} (h : IsEquivalence F) : IsEquivalence (coreMap F) := by
  have := h.1
  have := h.2.1
  have := kanComplex_core_of_innerHorns X
  have := kanComplex_core_of_innerHorns Y
  obtain ⟨ψ, H, K, h₀, h₁, k₀, k₁⟩ := h.exists_homotopy_inverse_coreMap
  exact (isEquivalence_iff_isWeakEquivalence _).2
    (HigherCat.isWeakEquivalence_of_homotopyInverse _ ψ
      (HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk H h₀ h₁)).symm
      (HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk K k₀ k₁)).symm)

/-- **An ∞-category of pairs with actions has the triples as its core.** -/
theorem exists_isEquivalence_triples [Quasicategory An] [Quasicategory Ad]
    {fd : Act ⟶ Ad} {rA : Act ⟶ A₁} {E : Ad₁ ⟶ A₁} (hE : IsEquivalence E)
    (hR : InfinityCat.IsRightFibration (CartesianMonoidalCategory.lift
      (pullback.snd fd (core Ad).ι) (pullback.fst fd (core Ad).ι ≫ rA)))
    (σ : (core Ad : SSet.{u}) ⟶ pullback fd (core Ad).ι) (hσ : σ ≫ pullback.snd _ _ = 𝟙 _)
    (hfin : ∀ x, IsFinalOver (pullback.snd fd (core Ad).ι) (σ.app _ x))
    (g : An ⟶ Ad₁) {rn : M ⟶ An} {rd : M ⟶ Ad} (Φ₀ : M ⟶ pullback rA (g ≫ E))
    (hΦ₀ : IsEquivalence Φ₀) (hn : AreNaturallyEquivalent (Φ₀ ≫ pullback.snd _ _) rn)
    (hd : AreNaturallyEquivalent (Φ₀ ≫ pullback.fst _ _ ≫ fd) rd) :
    ∃ HC : (core Ad : SSet.{u}) ⟶ (core Ad₁ : SSet.{u}),
      AreNaturallyEquivalent (σ ≫ pullback.fst _ _ ≫ rA) (HC ≫ (core Ad₁).ι ≫ E) ∧
      ∃ Φ : (core M : SSet.{u}) ⟶ comma ((core An).ι ≫ g) (HC ≫ (core Ad₁).ι),
        IsEquivalence Φ ∧
          AreNaturallyEquivalentOver (toUnit An)
            (Φ ≫ comma.toProd _ _ ≫ fst _ _ ≫ (core An).ι) ((core M).ι ≫ rn) ∧
          AreNaturallyEquivalentOver (toUnit Ad)
            (Φ ≫ comma.toProd _ _ ≫ snd _ _ ≫ (core Ad).ι) ((core M).ι ≫ rd) := by
  obtain ⟨_, _, I, hEI, hIE⟩ := hE
  have : KanComplex (core An : SSet.{u}) := kanComplex_core_of_innerHorns _
  have : KanComplex (core Ad : SSet.{u}) := kanComplex_core_of_innerHorns _
  let K : SSet.{u} := core Ad
  let P := pullback fd (core Ad).ι
  let π : P ⟶ K := pullback.snd _ _
  let r : P ⟶ A₁ := pullback.fst _ _ ≫ rA
  let b : K ⟶ A₁ := σ ≫ r
  obtain ⟨_, Φ₁, hΦ₁, hΦ₁p⟩ :=
    exists_isEquivalence_pullback_comma hσ hfin hR ((core An).ι ≫ g ≫ E)
  have : Quasicategory Ad₁ := ‹_›
  obtain ⟨HC, hHC⟩ : ∃ HC : K ⟶ (core Ad₁ : SSet.{u}), HC ≫ (core Ad₁).ι = b ≫ I :=
    ⟨Subcomplex.lift _ (range_le_core_of_kanComplex (b ≫ I)), Subcomplex.lift_ι _ _⟩
  have hI : IsEquivalence I := ⟨‹_›, ‹_›, E, hIE.symm, hEI.symm⟩
  obtain ⟨Φ₂, hΦ₂, hΦ₂p⟩ := exists_isEquivalence_comma_postcomp hI ((core An).ι ≫ g ≫ E) b
  obtain ⟨Φ₃, hΦ₃, hΦ₃p⟩ := exists_isEquivalence_comma_legs
    (p := ((core An).ι ≫ g ≫ E) ≫ I) (p' := (core An).ι ≫ g) (q := b ≫ I)
    (q' := HC ≫ (core Ad₁).ι)
    (by simpa only [Category.assoc, Category.comp_id] using
      (hEI.comp_left ((core An).ι ≫ g)).symm)
    (hHC ▸ areNaturallyEquivalent_refl _)
  -- the core of the pairs
  let Y₀ := pullback r ((core An).ι ≫ g ≫ E)
  let j : Y₀ ⟶ pullback rA (g ≫ E) := pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _)
    (pullback.snd _ _ ≫ (core An).ι) (by simpa only [Category.assoc] using pullback.condition)
  let j' : Y₀ ⟶ (core (pullback rA (g ≫ E)) : SSet.{u}) :=
    Subcomplex.lift j (range_le_core_of_kanComplex j)
  let u₁ : (core (pullback rA (g ≫ E)) : SSet.{u}) ⟶ P :=
    pullback.lift ((core _).ι ≫ pullback.fst _ _) (coreMap (pullback.fst _ _ ≫ fd))
      (by rw [coreMap_ι, Category.assoc])
  let u : (core (pullback rA (g ≫ E)) : SSet.{u}) ⟶ Y₀ :=
    pullback.lift u₁ (coreMap (pullback.snd _ _)) (by
      simp only [u₁, r, pullback.lift_fst_assoc, Category.assoc]
      rw [reassoc_of% coreMap_ι, pullback.condition])
  have hu₁a : u₁ ≫ pullback.fst _ _ = (core _).ι ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  have hu₁b : u₁ ≫ pullback.snd fd (core Ad).ι = coreMap (pullback.fst _ _ ≫ fd) := pullback.lift_snd _ _ _
  have hua : u ≫ pullback.fst _ _ = u₁ := pullback.lift_fst _ _ _
  have hub : u ≫ pullback.snd _ _ = coreMap (pullback.snd _ _) := pullback.lift_snd _ _ _
  have hja : j ≫ pullback.fst _ _ = pullback.fst r _ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  have hjb : j ≫ pullback.snd _ _ = pullback.snd r _ ≫ (core An).ι := pullback.lift_snd _ _ _
  have hj' : j' ≫ (core _).ι = j := Subcomplex.lift_ι _ _
  have huj : u ≫ j = (core _).ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, hja, reassoc_of% hua, hu₁a]
    · rw [Category.assoc, hjb, reassoc_of% hub, coreMap_ι]
  have : IsIso u := ⟨j', by
    rw [← cancel_mono (core _).ι, Category.assoc, hj', huj, Category.id_comp], by
    apply pullback.hom_ext
    · rw [Category.assoc, hua, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, hu₁a, reassoc_of% hj', hja]
      · refine (cancel_mono (core Ad).ι).1 ?_
        rw [Category.assoc, Category.assoc, reassoc_of% hu₁b, coreMap_ι, reassoc_of% hj',
          reassoc_of% hja, pullback.condition]
        exact (Category.assoc _ _ _).symm
    · rw [← cancel_mono (core An).ι, Category.id_comp, Category.assoc, Category.assoc,
        reassoc_of% hub, coreMap_ι, reassoc_of% hj', hjb]⟩
  have := hΦ₀.2.1
  have := kanComplex_core_of_innerHorns (pullback rA (g ≫ E))
  let Φ := coreMap Φ₀ ≫ u ≫ Φ₁ ≫ Φ₂ ≫ Φ₃
  have hΦp : Φ ≫ comma.toProd _ _ = CartesianMonoidalCategory.lift
      (coreMap (Φ₀ ≫ pullback.snd _ _)) (coreMap (Φ₀ ≫ pullback.fst _ _ ≫ fd)) := by
    simp only [Φ, Category.assoc, hΦ₃p, hΦ₂p]
    erw [hΦ₁p]
    simp only [comp_lift, coreMap_comp]
    exact congrArg₂ CartesianMonoidalCategory.lift (congrArg (_ ≫ ·) hub)
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.snd fd (core Ad).ι) hua).trans (hu₁b.trans (coreMap_comp _ _)))))
  refine ⟨HC, ?_, Φ, (isEquivalence_coreMap hΦ₀).comp ((isEquivalence_of_isIso u).comp
    (hΦ₁.comp (hΦ₂.comp hΦ₃))), ?_, ?_⟩
  · have h := (hIE.comp_left b).symm
    simp only [Category.comp_id] at h
    rw [← Category.assoc HC, hHC, Category.assoc]
    exact h
  · rw [reassoc_of% hΦp, lift_fst_assoc, coreMap_ι]
    exact areNaturallyEquivalentOver_toUnit (hn.comp_left _)
  · rw [reassoc_of% hΦp, lift_snd_assoc, coreMap_ι]
    exact areNaturallyEquivalentOver_toUnit (hd.comp_left _)

end FieldTheoryResults.DefectTriple

end
