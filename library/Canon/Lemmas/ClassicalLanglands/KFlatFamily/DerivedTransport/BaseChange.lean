import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift

/-!
# Localisations at vertical morphisms and base change

A category over a base with strongly coCartesian lifts, localised over the base at a class of
vertical morphisms that transport keeps, is pulled back along a functor to the base.  The pullback
is the localisation of the pulled back category.

## Main results

* `MainEquivalence.DerivedTransport.isLocalizationAt_baseChange`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.RelativeLocalization CobordismGeneral.Localisation

noncomputable section

namespace MainEquivalence.DerivedTransport

/-- A natural equivalence over the base gives one of maps to a base change. -/
theorem areNaturallyEquivalent_of_isPullback {A A' X X' S S' : SSet.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback t p' p g) {F G : A ⟶ X}
    (h : AreNaturallyEquivalentOver p F G) {i : A' ⟶ A} {F' G' : A' ⟶ X'}
    (hF : F' ≫ t = i ≫ F) (hG : G' ≫ t = i ≫ G) (hFG : G' ≫ p' = F' ≫ p') :
    AreNaturallyEquivalent F' G' := by
  obtain ⟨_, H, h₀, h₁, hH, hk⟩ := h
  have w : (i ▷ Δ[1] ≫ H) ≫ p = (fst _ _ ≫ F' ≫ p') ≫ g := by
    rw [Category.assoc, hH, whiskerRight_fst_assoc, ← reassoc_of% hF, sq.w, Category.assoc,
      Category.assoc]
  refine ⟨sq.lift _ _ w, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, fun a => ?_⟩
  · rw [Category.assoc, sq.lift_fst, ι₀_comp_assoc, h₀, hF]
  · rw [Category.assoc, sq.lift_snd, ι₀_fst_assoc]
  · rw [Category.assoc, sq.lift_fst, ι₁_comp_assoc, h₁, hG]
  · rw [Category.assoc, sq.lift_snd, ι₁_fst_assoc, hFG]
  · obtain ⟨e, he, hi⟩ := hk (i.app _ a)
    refine isInvertibleEdge_of_isPullback sq _ (isInvertibleEdge_of_edge_eq ?_
      (hi.map (fibre p _).ι)) (s := (F' ≫ p').app _ a) ?_
    · refine he.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _))
      rw [Category.assoc, sq.lift_fst, lift_whiskerRight_assoc, const_comp]
    · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc, sq.lift_snd]
      exact component_fst_comp (F' ≫ p') a

variable {D I J : Type (u + 1)} [Category.{u} D] [Category.{u} I] [Category.{u} J] {p : D ⥤ I}
  {W : MorphismProperty D} {E E' : SSet.{u + 1}} [Quasicategory E] {L : nerve D ⟶ E}
  {q : E ⟶ nerve I}

/-- **The base change of a localisation at vertical morphisms is a localisation.** -/
theorem isLocalizationAt_baseChange (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    (hW : IsStableVertical p W) (hLq : L ≫ q = nerveMap p)
    (hL : IsLocalizationAt (nerveEdges W) L) (a : J ⥤ I) {π : E' ⟶ E} {q' : E' ⟶ nerve J}
    (sq : IsPullback π q' q (nerveMap a)) {L' : nerve (strictPullback p a).FullSubcategory ⟶ E'}
    (hπ : L' ≫ π = nerveMap ((strictPullback p a).ι ⋙ Comma.fst p a) ≫ L)
    (hq' : L' ≫ q' = nerveMap ((strictPullback p a).ι ⋙ Comma.snd p a)) :
    IsLocalizationAt (nerveEdges (strictClass a W)) L' := by
  obtain ⟨E₀, L₀, q₀, hE₀, hq₀, hL₀q, hL₀, -, -, hbc⟩ :=
    exists_localization_over_large_baseChange hp hW (𝟙 (nerve I))
  rw [Category.comp_id] at hL₀q
  have hq : IsCoCartesianFibration q := (exists_fibre_localization hp hW hLq hL).1
  obtain ⟨T, hT, hTq, hover⟩ := exists_equivalence_over_of_isLocalizationAt hq hL₀ hL
    (hL₀q.trans hLq.symm)
  have := hq₀.1
  have := hq.1
  have sq₀ : IsPullback (pullback.fst q₀ (nerveMap a)) (pullback.snd q₀ (nerveMap a)) q₀
      (nerveMap a) := IsPullback.of_hasPullback _ _
  let x : nerve (strictPullback p a).FullSubcategory ⟶ nerve D :=
    nerveMap ((strictPullback p a).ι ⋙ Comma.fst p a)
  let y : nerve (strictPullback p a).FullSubcategory ⟶ nerve J :=
    nerveMap ((strictPullback p a).ι ⋙ Comma.snd p a)
  have hxy : x ≫ nerveMap p = y ≫ nerveMap a := congrArg nerveMap (strictPullback_fst p a)
  let L₀' := sq₀.lift (x ≫ L₀) y (by rw [Category.assoc, hL₀q, hxy])
  have hloc : IsLocalizationAt (nerveEdges (strictClass a W)) L₀' :=
    hbc a _ _ (by rw [Category.comp_id]; exact sq₀) L₀' (sq₀.lift_fst _ _ _) (sq₀.lift_snd _ _ _)
  let T' := sq.lift (pullback.fst q₀ (nerveMap a) ≫ T) (pullback.snd q₀ (nerveMap a))
    (by rw [Category.assoc, hTq, sq₀.w])
  have hT' : IsEquivalence T' := (hT.isEquivalenceOver hq₀ hq hTq).isEquivalence_baseChange sq₀ sq
    (sq.lift_fst _ _ _) (sq.lift_snd _ _ _)
  have : InnerFibration q' := Straightening.innerFibration_of_isPullback sq inferInstance
  have : Quasicategory E' := quasicategory_of_innerFibration q'
  have key := areNaturallyEquivalent_of_isPullback sq hover (i := x) (F' := L₀' ≫ T') (G' := L')
    (by rw [Category.assoc, sq.lift_fst, sq₀.lift_fst_assoc, Category.assoc]) hπ
    (by rw [hq', Category.assoc, sq.lift_snd, sq₀.lift_snd])
  exact isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence hloc hT')
    (natEquiv_of_areNaturallyEquivalent key)

end MainEquivalence.DerivedTransport
