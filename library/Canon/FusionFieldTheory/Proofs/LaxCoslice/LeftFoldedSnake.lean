import Canon.FusionFieldTheory.Proofs.LaxCoslice.Final
import Canon.FusionFieldTheory.Proofs.LaxCoslice.FoldedSnake
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LabelMonoidal
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LeftSnake

/-!
# A left counit pairing has a folded snake

Left counits and evaluations of objects are kept by strong arrows, so a pairing which is both is
carried to the first two of three objects whose last is the first again, where it has a cup with
invertible zigzag.

## Main results

* `FusionFieldTheory.UnderUnits.hasFoldedSnake_of_isLeftCounit`
-/

universe u

open CategoryTheory HigherCat
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')
  {P P' : BicatCoslice (U twoLabel)}

/-- The images of an invertible 1-morphism along maps of labels are invertible. -/
theorem isInvertible_obj_labelHom {l l' : SegalGamma} (g : l ⟶ l') {x y : LabelBicat hC l}
    {a b : LabelBicat hC l'} (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b)
    {f : x ⟶ y} (hf : IsInvertible f) : IsInvertible ((labelHom hC g hx hy).obj f) := by
  subst hx hy
  exact BicatCoslice.isInvertible_map (labelMap hC g) hf

/-- Left counits are kept by strong arrows. -/
theorem IsLeftCounit.strong_comp {e : (push hU gammaFold).obj P ⟶ base oneLabel}
    (he : IsLeftCounit hU P e) {r : P' ⟶ P} (hr : BicatCoslice.IsStrong r) :
    IsLeftCounit hU P' ((push hU gammaFold).map r ≫ e) := by
  intro d' hd'
  obtain ⟨d, hd⟩ := exists_isInclusion hU P
  have hr₁ := hr.map (labelMap hC fstLabel) (hU fstLabel)
  have key : (push hU inlLabel).map ((push hU fstLabel).map r) ≫ d = d' ≫ r := by
    refine (bijective_pushPair hU (isWeakEquivalence_lift_segalMorphism hC) _ _).1
      (Prod.ext ?_ ?_)
    · simp only [Functor.map_comp]
      rw [hd.1, hd'.1, push_map_push hU inlLabel_fst ((push hU fstLabel).map r), push_map_id]
      simp
    · refine BicatCoslice.tight_eq_of_isInvertible (isInvertible_hom_snd_inl hU _) ?_ ?_
      · simp only [Functor.map_comp]
        exact ((hr₁.map _ _).map _ _).isTight.comp hd.2
      · simp only [Functor.map_comp]
        exact hd'.2.comp (hr.map _ _).isTight
  have := hr₁.isIso_arrow
  have h : BicatCoslice.IsFinal (_ ≫ eqToHom _ ≫ _ ≫ e) :=
    BicatCoslice.IsFinal.iso_comp (he d hd) ((push hU fstLabel).map r)
  have key' := congrArg (push hU gammaFold).map key
  simp only [Functor.map_comp, push_map_push hU inlLabel_fold, push_map_id] at key'
  convert @h using 1
  simp only [← reassoc_of% key']
  simp

/-- Evaluations of objects are kept by strong arrows. -/
theorem isEvaluation_strong_comp {e : (push hU gammaFold).obj P ⟶ base oneLabel}
    (hev : ∀ (ev : ((push hU gammaFold).obj P).obj ⟶ U oneLabel) (a),
      e = BicatCoslice.homMk (Y := base oneLabel) ev a → IsEvaluation (pairObj hU P).swap ev)
    {r : P' ⟶ P} (hr : BicatCoslice.IsStrong r)
    (ev : ((push hU gammaFold).obj P').obj ⟶ U oneLabel) (a)
    (h : (push hU gammaFold).map r ≫ e = BicatCoslice.homMk (Y := base oneLabel) ev a) :
    IsEvaluation (pairObj hU P').swap ev := by
  obtain ⟨r', ⟨g, b, rfl, hg, -⟩, -, hr'⟩ := hr.exists_inv
  obtain ⟨b', hb', -⟩ := exists_push_restrict hU gammaFold g b
  have he : e = (push hU gammaFold).map (BicatCoslice.homMk g b) ≫
      BicatCoslice.homMk (Y := base oneLabel) ev a := by
    rw [← h, ← Category.assoc, ← Functor.map_comp, hr', CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [hb', BicatCoslice.homMk_comp] at he
  let w := pairObj hU P
  let w' := pairObj hU P'
  let f₁ := (labelHom hC fstLabel w.fst_eq w'.fst_eq).obj g
  let f₂ := (labelHom hC sndLabel w.snd_eq w'.snd_eq).obj g
  exact (hev _ _ he).of_iso w'.swap (fy := f₂) (fx := f₁) (j := 𝟙 (U oneLabel))
    (isInvertible_obj_labelHom _ _ _ hg) (isInvertible_obj_labelHom _ _ _ hg)
    (isInvertible_id _)
    (Bicategory.whiskerRightIso
        (((TensorObj.pairIso w w').app g).symm ≪≫ (TensorObj.swapIso w w').app (f₁, f₂)) ev ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.rightUnitor ev).symm)

variable (P) in
/-- Over three labels there is an object whose first two are those of a given one and whose last
is the first of these again, up to strong arrows. -/
theorem exists_triple : ∃ (T : BicatCoslice (U threeLabel))
    (r : (push hU headPair).obj T ⟶ P)
    (r₃ : (push hU lastLabel).obj T ⟶ (push hU fstLabel).obj P),
    BicatCoslice.IsStrong r ∧ BicatCoslice.IsStrong r₃ := by
  have e₁ : initLabels 2 = headPair := SegalGamma.hom_ext (by decide)
  have e₂ : SegalGamma.segalMorphism (2 + 1) (Fin.last 2) = lastLabel :=
    SegalGamma.hom_ext (by decide)
  have h := isWeakEquivalence_lift_initLabels hC 2
  rw [e₁, e₂] at h
  exact exists_obj_components hU h P ((push hU fstLabel).obj P)

/-- **A left counit pairing which is an evaluation has a folded snake.** -/
theorem hasFoldedSnake_of_isLeftCounit
    (ε : (push hU gammaFold).obj P ⟶ base oneLabel) (he : IsLeftCounit hU P ε)
    (hev : ∀ (ev : ((push hU gammaFold).obj P).obj ⟶ U oneLabel) (a),
      ε = BicatCoslice.homMk (Y := base oneLabel) ev a → IsEvaluation (pairObj hU P).swap ev) :
    HasFoldedSnake hU P ε := by
  obtain ⟨T, r, r₃, hr, hr₃⟩ := exists_triple hU P
  obtain ⟨q, hq, -, -⟩ := hr₃.exists_inv
  obtain ⟨A, B, t, ht, hA, hB₂, hB₁, hiso⟩ := exists_snake_arrows hU T _
    ((hr.map (labelMap hC fstLabel) (hU fstLabel)).comp hq) _ (he.strong_comp hU hr)
    (isEvaluation_strong_comp hU hev hr)
  have := hr.isIso_arrow
  have := ht.isIso_arrow
  have := hr₃.isIso_arrow
  obtain ⟨u, hu⟩ := BicatCoslice.exists_strong_of_isInvertible
    (isInvertible_hom_snd_inl hU (firstObj hU T))
    (Y := base oneLabel) (isInvertible_id _)
  have := hu.isIso_arrow
  refine ⟨T, _, lastBeside hU T, A, B, asIso r, asIso t, ⟨asIso r₃⟩, ⟨asIso u⟩, ?_, ?_, hiso,
    hB₁.trans ?_⟩
  · rw [hA]; infer_instance
  · rw [hB₂]; infer_instance
  · simp only [asIso_hom, Category.assoc]

end UnderUnits

end FusionFieldTheory
