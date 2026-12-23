/-
The values of paths of readings in charts of circles.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.RigidPastings
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.TurnReadings
import Canon.Lemmas.CobordismLow.SlidAtoms

/-!
# The value of a reading

After the disc of the circle of degree zero, a splitting between loops of words is the pair. So a
splitting, a pasting, two twists inserted and a merge are the pair, the value of the pasting and a
merge of circles.

## Main results

* `CobordismLow.FreeFramed.readingPath_value`: the value of a path of readings.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free

/-- The circle of a loop is its chart and an equality of degrees. -/
theorem loopCircle_hom (w : List Bool) {n : ℤ} (h : IntPowers.degree w = n) :
    (loopCircle w h).hom =
      (circleChart universalData.stateTwistLeft
        (twistPowers.chart twistChartRight twistChartLeft w)).hom ≫
      eqToHom (congrArg (fun q ↦ universalData.circlePowers.circle universalData.adjLeft (q + 1))
        h) := by
  subst h
  rw [loopCircle, eqToIso_refl, Iso.trans_refl, eqToHom_refl, Category.comp_id]

/-- Inserted twists are invisible on the circle of a loop. -/
theorem loopCell_strandInsert_loopCircle (v : List Bool) {m : ℤ} (h : IntPowers.degree v = m)
    (h' : IntPowers.degree (false :: true :: v) = m) :
    loopCell (strandInsert v) ≫ (loopCircle (false :: true :: v) h').hom =
      (loopCircle v h).hom := by
  rw [loopCircle_hom, loopCircle_hom]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (loopCell_strandInsert universalData.stateTwistLeft v)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))

/-- A splitting in the circles of the loops. -/
theorem splitBetween_loopCircle (w v : List Bool) {n m s : ℤ} (hw : IntPowers.degree w = n)
    (hv : IntPowers.degree (true :: v) = m) (hs : IntPowers.degree (w ++ v) = s)
    (hk : n + 1 + (m + 1) = 2) (h : s + 1 + (n + 1) = n + 1) :
    splitBetween w v ≫ (loopCircle w hw).hom ▷ _ ≫ _ ◁ (loopCircle (true :: v) hv).hom =
      (loopCircle (w ++ v) hs).hom ≫ (ρ_ _).inv ≫
        _ ◁ universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight hk ≫
        (α_ _ _ _).inv ≫ universalData.circlePowers.mul universalData.adjLeft h ▷ _ := by
  subst hw hv hs
  simp only [loopCircle, eqToIso_refl, Iso.trans_refl]
  exact split_words_eq w v hk h

/-- A merge in the circles of the loops. -/
theorem mergeBetween_loopCircle (w v : List Bool) {n m s : ℤ} (hw : IntPowers.degree w = n)
    (hv : IntPowers.degree (false :: v) = m) (hs : IntPowers.degree (w ++ v) = s)
    (h : n + 1 + (m + 1) = s + 1) :
    mergeBetween w v ≫ (loopCircle (w ++ v) hs).hom =
      ((loopCircle w hw).hom ▷ _ ≫ _ ◁ (loopCircle (false :: v) hv).hom) ≫
        universalData.circlePowers.mul universalData.adjLeft h := by
  subst hw hv hs
  simp only [loopCircle, eqToIso_refl, Iso.trans_refl]
  exact merge_words_eq universalData.stateTwistLeft w v h

universe v' u' in
/-- A path of five cells read through isomorphisms at the middle and the end. -/
theorem path_value {C : Type u'} [Category.{v'} C] {a b b' q c z x y : C} {S : a ⟶ b}
    {P : b ⟶ b'} {I : b' ⟶ q} {σ : q ⟶ q} {Mg : q ⟶ c} {T : c ⟶ z} {Cb : b ⟶ x} {Cb' : b' ⟶ y}
    {r : x ⟶ y} {μ : y ⟶ z} (hσ : σ = 𝟙 q) (hm : I ≫ Mg ≫ T = Cb' ≫ μ)
    (hr : P ≫ Cb' = Cb ≫ r) : (S ≫ P ≫ I ≫ σ ≫ Mg) ≫ T = (S ≫ Cb) ≫ r ≫ μ := by
  simp only [hσ, Category.id_comp, Category.assoc]
  rw [hm, reassoc_of% hr]

/-- A splitting, a pasting with value `r`, two twists inserted and a merge, after the disc, are
the pair, `r` and a merge of circles. -/
theorem readingPath_value {w v w' v' : List Bool}
    (π : wordLoop w ≫ wordLoop (true :: v) ≅ wordLoop w' ≫ wordLoop v')
    (σ : wordLoop w' ≫ wordLoop (false :: true :: v') ≅
      wordLoop w' ≫ wordLoop (false :: true :: v'))
    {n m n' m' : ℤ} (hw : IntPowers.degree w = n) (hv : IntPowers.degree (true :: v) = m)
    (hw' : IntPowers.degree w' = n') (hv' : IntPowers.degree v' = m')
    (hs : IntPowers.degree (w ++ v) = -1) (ht : IntPowers.degree (w' ++ true :: v') = 1)
    (h : n + 1 + (m + 1) = 2) (h' : n' + 1 + (m' + 1) = 2) (hσ : σ.hom = 𝟙 _)
    {r : universalData.circlePowers.circle universalData.adjLeft (n + 1) ≫
        universalData.circlePowers.circle universalData.adjLeft (m + 1) ⟶
      universalData.circlePowers.circle universalData.adjLeft (n' + 1) ≫
        universalData.circlePowers.circle universalData.adjLeft (m' + 1)}
    (hr : π.hom ≫ (loopCircle w' hw').hom ▷ _ ≫ _ ◁ (loopCircle v' hv').hom =
      ((loopCircle w hw).hom ▷ _ ≫ _ ◁ (loopCircle (true :: v) hv).hom) ≫ r) :
    universalData.circlePowers.one universalData.adjLeft ≫ (loopCircle (w ++ v) hs).inv ≫
        readingPath w v w' v' π σ ≫ (loopCircle (w' ++ true :: v') ht).hom =
      universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight h ≫ r ≫
        universalData.circlePowers.mul universalData.adjLeft h' := by
  have hu : IntPowers.degree (false :: true :: v') = m' := by
    rw [← hv']
    exact IntPowers.degree_removePair false [] v'
  have hm : wordLoop w' ◁ loopCell (strandInsert v') ≫ mergeBetween w' (true :: v') ≫
      (loopCircle (w' ++ true :: v') ht).hom =
      ((loopCircle w' hw').hom ▷ _ ≫ _ ◁ (loopCircle v' hv').hom) ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show n' + 1 + (m' + 1) = 1 + 1 by omega) := by
    rw [mergeBetween_loopCircle w' (true :: v') hw' hu ht (by omega),
      ← loopCell_strandInsert_loopCircle v' hv' hu]
    simp only [Category.assoc, Bicategory.whiskerLeft_comp, whisker_exchange_assoc]
  have hsp := splitBetween_loopCircle w v hw hv hs h (by omega)
  calc _ = universalData.circlePowers.one universalData.adjLeft ≫ (loopCircle (w ++ v) hs).inv ≫
        (splitBetween w v ≫ (loopCircle w hw).hom ▷ _ ≫ _ ◁ (loopCircle (true :: v) hv).hom) ≫
          r ≫ universalData.circlePowers.mul universalData.adjLeft
            (show n' + 1 + (m' + 1) = 1 + 1 by omega) :=
        congrArg (fun t ↦ universalData.circlePowers.one universalData.adjLeft ≫
          (loopCircle (w ++ v) hs).inv ≫ t) (path_value hσ hm hr)
    _ = _ := by
        rw [hsp, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc]
        exact congrArg (· ≫ _) (universalData.circlePowers.one_splitting universalData.adjLeft
          universalData.adjRight universalData.circlePowersRight h)

end CobordismLow.FreeFramed
