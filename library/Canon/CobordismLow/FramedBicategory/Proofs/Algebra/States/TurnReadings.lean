/-
The two readings of two linked saddles as splittings and merges between loops of words.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.CrossedSaddle
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.TurnContexts

/-!
# Two linked saddles between loops of words

A separate saddle of the right adjunction followed by a crossed one is, between loops of words, a
splitting, a pasting, the inserted twists, a pasting and a merge. The two orders of two linked
saddles commute, so two such composites differ by pastings at both ends.

## Main results

* `CobordismLow.FreeFramed.exists_readings`: the equality of the two composites.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free

universe v u in
/-- Two composites read through isomorphisms, one after the other. -/
theorem glue_eq {C : Type u} [Category.{v} C] {a b c a' b' p a₂ q' p' c' : C} {A : a ⟶ b}
    {B : b ⟶ c} {i₁ : a ≅ a'} {j₁ : b ≅ b'} {s : a' ⟶ b'} (e₁ : A ≫ j₁.hom = i₁.hom ≫ s)
    {i₂ : b ≅ a₂} {j₂ : c ≅ c'} {x : a₂ ⟶ q'} {M : q' ≅ p'} {y : p' ⟶ c'}
    (e₂ : B ≫ j₂.hom = i₂.hom ≫ x ≫ M.hom ≫ y) {o o' q : C} (O : a' ≅ o) (T : b' ≅ p)
    (T' : p' ≅ q) (O' : c' ≅ o') :
    (A ≫ B) ≫ (j₂ ≪≫ O').hom = (i₁ ≪≫ O).hom ≫ (O.inv ≫ s ≫ T.hom) ≫
      (T.symm ≪≫ j₁.symm ≪≫ i₂).hom ≫ x ≫ (M ≪≫ T').hom ≫ T'.inv ≫ y ≫ O'.hom := by
  have e₁' : A = i₁.hom ≫ s ≫ j₁.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact e₁
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, e₁',
    reassoc_of% e₂]

/-- The saddle of the right adjunction from one loop to two. -/
abbrev splitBetween (w v : List Bool) : wordLoop (w ++ v) ⟶ wordLoop w ≫ wordLoop (true :: v) :=
  (oneLoop w v).inv ≫ wordState w ◁ (rightAdjunction.unit ▷ wordEv v) ≫
    (twoLoops (x := true) universalData.stateTwistRight w v).hom

/-- The saddle of the left adjunction from two loops to one. -/
abbrev mergeBetween (w v : List Bool) : wordLoop w ≫ wordLoop (false :: v) ⟶ wordLoop (w ++ v) :=
  (twoLoops (x := false) universalData.stateTwistLeft w v).inv ≫
    wordState w ◁ (leftAdjunction.counit ▷ wordEv v) ≫ (oneLoop w v).hom

/-- A splitting, a pasting, two twists inserted, a pasting and a merge. -/
abbrev readingPath (w v w' v' : List Bool)
    (π : wordLoop w ≫ wordLoop (true :: v) ≅ wordLoop w' ≫ wordLoop v')
    (σ : wordLoop w' ≫ wordLoop (false :: true :: v') ≅
      wordLoop w' ≫ wordLoop (false :: true :: v')) :
    wordLoop (w ++ v) ⟶ wordLoop (w' ++ true :: v') :=
  splitBetween w v ≫ π.hom ≫ wordLoop w' ◁ loopCell (strandInsert v') ≫ σ.hom ≫
    mergeBetween w' (true :: v')

/-- A separate saddle followed by a crossed one is, up to pastings, a path of readings. -/
theorem exists_readingPath {a b c : (unit : presentation.Free) ⟶ unit} {A : a ⟶ b} {B : b ⟶ c}
    {w v w' v' : List Bool}
    (hA : IsConjugate cusps A (wordState w ◁ (rightAdjunction.unit ▷ wordEv v)))
    (hB : IsConjugate cusps B (inContext pairPt doubleCoevHom
      (crossedWith (IntPowers.word rightTwist leftTwist v')
        (IntPowers.word rightTwist leftTwist w')) rightAdjunction.unit)) :
    ∃ π σ, IsPastingIso cusps π ∧ IsPastingIso cusps σ ∧
      IsConjugate cusps (A ≫ B) (readingPath w v w' v' π σ) := by
  obtain ⟨M, hM, hc⟩ := exists_crossed_unit w' v'
  obtain ⟨i₁, j₁, hi₁, hj₁, e₁⟩ := hA
  obtain ⟨i₂, j₂, hi₂, hj₂, e₂⟩ := hB.trans hc
  have hl := isPastingIso_twoLoops (x := false) isPastingIso_stateTwistLeft w' (true :: v')
  have hr := isPastingIso_twoLoops (x := true) isPastingIso_stateTwistRight w v
  refine ⟨(twoLoops (x := true) universalData.stateTwistRight w v).symm ≪≫ j₁.symm ≪≫ i₂,
    M ≪≫ twoLoops (x := false) universalData.stateTwistLeft w' (true :: v'),
    hr.symm.trans (hj₁.symm.trans hi₂), hM.trans hl,
    i₁ ≪≫ oneLoop w v, j₂ ≪≫ oneLoop w' (true :: v'), hi₁.trans (isPastingIso_oneLoop w v),
    hj₂.trans (isPastingIso_oneLoop w' (true :: v')), ?_⟩
  exact glue_eq e₁ e₂ (oneLoop w v) _ _ (oneLoop w' (true :: v'))

/-- A crossed closing of composed words is that of the concatenation. -/
theorem isConjugate_crossed_append (w v : List Bool) (y : posPt ⟶ posPt) {m n : pairPt ⟶ pairPt}
    (η : m ⟶ n) :
    IsConjugate cusps (inContext pairPt doubleCoevHom
        (crossedWith (IntPowers.word rightTwist leftTwist w ≫
          IntPowers.word rightTwist leftTwist v) y) η)
      (inContext pairPt doubleCoevHom
        (crossedWith (IntPowers.word rightTwist leftTwist (w ++ v)) y) η) :=
  (IsConjugate.congr_whiskerRight _ (((((isPastingIso_wordAppend w v).whiskerLeft _).whiskerLeft
    (tensorHom (𝟙 pairPt) y)).tensor (.refl (𝟙 negPt))).whiskerRight evHom |>.whiskerLeft
      _)).whiskerLeft _

/-- A state of composed words is that of the concatenation. -/
theorem isConjugate_state_append (w v : List Bool) {m n : pairPt ⟶ unit} (η : m ⟶ n) :
    IsConjugate cusps ((coevHom ≫ tensorHom (IntPowers.word rightTwist leftTwist w ≫
        IntPowers.word rightTwist leftTwist v) (𝟙 negPt)) ◁ η)
      (wordState (w ++ v) ◁ η) :=
  IsConjugate.congr_whiskerLeft
    (((isPastingIso_wordAppend w v).tensor (.refl (𝟙 negPt))).whiskerLeft coevHom) _

/-- An evaluation twisted by composed words is that by the concatenation. -/
theorem isConjugate_ev_append (w v : List Bool) {m n : pairPt ⟶ pairPt} (η : m ⟶ n) :
    IsConjugate cusps (η ▷ (tensorHom (IntPowers.word rightTwist leftTwist w ≫
        IntPowers.word rightTwist leftTwist v) (𝟙 negPt) ≫ evHom))
      (η ▷ wordEv (w ++ v)) :=
  IsConjugate.congr_whiskerRight _
    (((isPastingIso_wordAppend w v).tensor (.refl (𝟙 negPt))).whiskerRight evHom)

/-- Below first: a splitting and a merge of loops of words. -/
theorem exists_lowerReading (h g f : List Bool) :
    ∃ π σ, IsPastingIso cusps π ∧ IsPastingIso cusps σ ∧ IsConjugate cusps
      (lowerCell (IntPowers.word rightTwist leftTwist h) (IntPowers.word rightTwist leftTwist g)
          (IntPowers.word rightTwist leftTwist f) rightAdjunction.unit (𝟙 pairPt) ≫
        upperCell (IntPowers.word rightTwist leftTwist h) (IntPowers.word rightTwist leftTwist g)
          (IntPowers.word rightTwist leftTwist f) (evHom ≫ evRightHom) rightAdjunction.unit)
      (readingPath (h ++ g) f (true :: f) (g ++ h) π σ) :=
  exists_readingPath ((isConjugate_lowerCell _ _ _ _).trans (isConjugate_state_append h g _))
    ((isConjugate_upperCell_saddle _ _ _ _).trans (isConjugate_crossed_append g h _ _))

/-- Above first: a splitting and a merge of loops of words. -/
theorem exists_upperReading (h g f : List Bool) :
    ∃ π σ, IsPastingIso cusps π ∧ IsPastingIso cusps σ ∧ IsConjugate cusps
      (upperCell (IntPowers.word rightTwist leftTwist h) (IntPowers.word rightTwist leftTwist g)
          (IntPowers.word rightTwist leftTwist f) (𝟙 pairPt) rightAdjunction.unit ≫
        lowerCell (IntPowers.word rightTwist leftTwist h) (IntPowers.word rightTwist leftTwist g)
          (IntPowers.word rightTwist leftTwist f) rightAdjunction.unit (evHom ≫ evRightHom))
      (readingPath h (g ++ f) h (f ++ true :: g) π σ) :=
  exists_readingPath ((isConjugate_upperCell _ _ _ _).trans
      ((isConjugate_ev_append g f _).whiskerLeft _))
    ((isConjugate_lowerCell_saddle _ _ _ _).trans (isConjugate_crossed_append f (true :: g) _ _))

/-- The two orders of two linked saddles, as paths of readings with pastings at both ends. -/
theorem exists_readings (h g f : List Bool) :
    ∃ π σ π' σ', IsPastingIso cusps π ∧ IsPastingIso cusps σ ∧ IsPastingIso cusps π' ∧
      IsPastingIso cusps σ' ∧ IsConjugate cusps
        (readingPath (h ++ g) f (true :: f) (g ++ h) π σ)
        (readingPath h (g ++ f) h (f ++ true :: g) π' σ') := by
  obtain ⟨π, σ, hπ, hσ, h₁⟩ := exists_lowerReading h g f
  obtain ⟨π', σ', hπ', hσ', h₂⟩ := exists_upperReading h g f
  refine ⟨π, σ, π', σ', hπ, hσ, hπ', hσ', ?_⟩
  rw [lowerCell_upperCell] at h₁
  exact h₁.symm.trans h₂

end CobordismLow.FreeFramed
