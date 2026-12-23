/-
Comma objects of equivalent diagrams of quasicategories.
-/
import Canon.Lemmas.ComplementaryLemmas.CommaObject.Functoriality
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CommaGroupoid

/-!
# Equivalent diagrams have equivalent comma objects

The base change of an isofibration depends on the isofibration and on the map along which it is
taken up to equivalence only. The comma object of a diagram `E ⟶ B ⟵ F` is the base change of the
arrows of `B`, which are isofibred over the pairs of their ends. So an equivalence of diagrams of
quasicategories gives an equivalence of comma objects.

## Main results

* `ComplementaryLemmas.isEquivalence_of_isPullback`: equivalent isofibrations have equivalent base changes.
* `ComplementaryLemmas.CommaObject.isEquivalence_map`: equivalent diagrams have equivalent comma objects.
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Limits InfinityCat

namespace ComplementaryLemmas

/-- **Equivalent base changes.** An equivalence between two isofibrations, over an equivalence of
their bases, gives an equivalence between their base changes along two maps that correspond to
each other under an equivalence of their sources. -/
theorem isEquivalence_of_isPullback {A A' K K' R R' P P' : SSet.{u}} {r : A ⟶ K} {r' : A' ⟶ K'}
    (hr : InfinityCat.IsIsofibration r) (hr' : InfinityCat.IsIsofibration r') {α : A ⟶ A'}
    {κ : K ⟶ K'} {ρ : R ⟶ R'} (hα : IsEquivalence α) (hκ : IsEquivalence κ) (hρ : IsEquivalence ρ)
    (w : α ≫ r' = r ≫ κ) {g : R ⟶ K} {g' : R' ⟶ K'} (w' : ρ ≫ g' = g ≫ κ) {a : P ⟶ A} {p : P ⟶ R}
    (sq : IsPullback a p r g) {a' : P' ⟶ A'} {p' : P' ⟶ R'} (sq' : IsPullback a' p' r' g')
    {u : P ⟶ P'} (hu : u ≫ a' = a ≫ α) (hu' : u ≫ p' = p ≫ ρ) : IsEquivalence u := by
  have := hκ.1
  have := hρ.1
  have s := IsPullback.of_hasPullback r' κ
  have hs : InfinityCat.IsIsofibration (pullback.snd r' κ) := hr'.of_isPullback s
  have hP : IsEquivalence (pullback.fst r' κ) :=
    LanglandsTheory.isEquivalence_of_isPullback_precomp
      (LanglandsTheory.isEquivalence_pullbackPrecomp hr' hκ (𝟙 K')) s (IsPullback.id_horiz r')
      (Category.comp_id κ).symm _ (Category.comp_id _) pullback.condition
  have ha : IsEquivalence (pullback.lift α r w) :=
    hP.of_comp_right (by rwa [pullback.lift_fst])
  have := hr.2.2.1
  have := hs.2.2.1
  have t := IsPullback.of_hasPullback (pullback.snd r' κ) g
  let u₁ : P ⟶ pullback (pullback.snd r' κ) g := pullback.lift (a ≫ pullback.lift α r w) p
    (by rw [Category.assoc, pullback.lift_snd, sq.w])
  have h₀ := ha.isEquivalenceOver_of_isIsofibration hr hs (pullback.lift_snd _ _ _)
  have h₁ : IsEquivalence u₁ :=
    h₀.isEquivalence_baseChange sq t (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  let u₂ : pullback (pullback.snd r' κ) g ⟶ P' :=
    sq'.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ ρ)
      (by rw [(t.paste_horiz s).w, Category.assoc, w'])
  have h₂ : IsEquivalence u₂ := LanglandsTheory.isEquivalence_of_isPullback_precomp
    (LanglandsTheory.isEquivalence_pullbackPrecomp hr' hρ g') (t.paste_horiz s) sq' w'.symm
    u₂ (sq'.lift_fst _ _ _) (sq'.lift_snd _ _ _)
  have e : u = u₁ ≫ u₂ := by
    refine sq'.hom_ext ?_ ?_
    · rw [Category.assoc, sq'.lift_fst, pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst,
        hu]
    · rw [Category.assoc, sq'.lift_snd, pullback.lift_snd_assoc, hu']
  rw [e]
  exact h₁.comp h₂

/-- **Equivalent diagrams of quasicategories have equivalent comma objects.** -/
theorem CommaObject.isEquivalence_map {E E' F F' B B' : SSet.{u}} {p : E ⟶ B} {q : F ⟶ B}
    {p' : E' ⟶ B'} {q' : F' ⟶ B'} {e : E ⟶ E'} {f : F ⟶ F'} {b : B ⟶ B'} (he : IsEquivalence e)
    (hf : IsEquivalence f) (hb : IsEquivalence b) (w : e ≫ p' = p ≫ b) (w' : f ≫ q' = q ≫ b) :
    IsEquivalence (Published2.CommaObject.map e f b w w') := by
  have := hb.1
  have := hb.2.1
  refine isEquivalence_of_isPullback (isIsofibration_arrowEnds B) (isIsofibration_arrowEnds B')
    (hb.ihom_map Δ[1]) (LanglandsTheory.isEquivalence_tensorHom hb hb)
    (LanglandsTheory.isEquivalence_tensorHom he hf) ?_ ?_
    (FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds p q)
    (FieldTheoryResults.DefectTriple.isPullback_comma_arrowEnds p' q') (map_toArrow _ _ _ _ _)
    (map_toProd _ _ _ _ _)
  · have h (i : Fin 2) : (ihom Δ[1]).map b ≫ arrowEnd B' i = arrowEnd B i ≫ b := by
      rw [arrowEnd, arrowEnd, Category.assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
        Category.id_comp, comp_lift_assoc, Category.comp_id, comp_const]
    ext1 <;> simp [h]
  · ext1 <;> simp [w, w']

end ComplementaryLemmas
