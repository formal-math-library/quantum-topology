/-
The exchange of the loops of a handle in the free fully dual pair.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.FullRotation
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.HandleExchange
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ReadingValue
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.TurnWords

/-!
# The exchange of the loops of a handle

The two orders of two linked saddles, read between loops of words without periods, are a pair, a
rotation of the first circle, an exchange and a merge, and a pair, a rotation of the second circle
and a merge. Their ends are circles of degrees zero and two, on which rotations are identities. So
if coloured pastings act on plain circles by shuffles, the loops of a handle are exchanged.

## Main results

* `CobordismLow.FreeFramed.turn_universalData`: the law of handles in the free pair.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.ClassCategory Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad
  Canon.SymmetricMonoidalPresentation Canon.SymmetricMonoidalPresentation.Free

universe v u in
/-- Composites which differ by comparisons compatible with charts of their ends agree in charts. -/
theorem conj_ends {C : Type u} [Category.{v} C] {o A A' B B' Z W : C} {P : A ⟶ B} {Q : A' ⟶ B'}
    {i : A ⟶ A'} {j : B ⟶ B'} (e : P ≫ j = i ≫ Q) {c : A ≅ Z} {c' : A' ≅ Z}
    (hi : i ≫ c'.hom = c.hom)
    {d : B ⟶ W} {d' : B' ⟶ W} (hj : j ≫ d' = d) (x : o ⟶ Z) :
    x ≫ c.inv ≫ P ≫ d = x ≫ c'.inv ≫ Q ≫ d' := by
  rw [← hj, reassoc_of% e, ← Category.assoc c.inv]
  congr 2
  rw [Iso.inv_comp_eq, ← hi, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (hC : ∀ (ι : Type) [Fintype ι] (kind : ι → Bool)
  (g : Sentence (ColouredElbow ι) .unit .unit), IsCoevFree g → (sentenceColours g).Nodup →
    ∀ (k : ℕ) (θ : (colouredCusps ι).Paragraph
      (.comp g (powSentence plainCircle k)) (.comp g (powSentence plainCircle k))),
      ∃ σ : endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) k ≅
          endoPow ((colourModel kind universalData).evalHom (plainCircle (ι := ι))) k,
        IsShuffle _ σ ∧ HEq ((colourModel kind universalData).eval₂ θ)
          ((colourModel kind universalData).evalHom g ◁ σ.hom))

include hC in
/-- A pasting from the loop of a word of degree one or minus one to a rotation is the identity of
the circle. -/
theorem loopCircle_of_pasting {u u' : List Bool} (a b : List Bool) (hu : u = a ++ b)
    (hu' : u' = b ++ a) (hap : IsAperiodic u) {η : wordLoop u ⟶ wordLoop u'}
    (hη : IsPastingOf cusps η) {n : ℤ} (h : IntPowers.degree u = n)
    (h' : IntPowers.degree u' = n) (hn : n + 1 - 1 ∣ 1) :
    η ≫ (loopCircle u' h').hom = (loopCircle u h).hom := by
  subst hu hu'
  rw [rotate_of_pasting hC a b hap hη h h',
    universalData.rotate_eq_of_dvd (rotate_universalData_full hC) (l := 0)
      (dvd_trans hn (one_dvd _)), SlidPowers.rotate_zero]
  exact Category.comp_id _

/-- The words read in the two readings of linked saddles are without periods. -/
theorem readings_isAperiodic {h g f : List Bool}
    (hH : ∀ X : List Bool, X.count true ≤ g.count true + f.count true + 3 → IsAperiodic (h ++ X))
    (hF : ∀ X : List Bool, X.count true ≤ g.count true + 2 → IsAperiodic (f ++ X)) :
    IsAperiodic (h ++ g) ∧ IsAperiodic (false :: true :: (g ++ h)) ∧
      IsAperiodic (true :: (g ++ f)) ∧ IsAperiodic (false :: true :: (f ++ true :: g)) ∧
      IsAperiodic h ∧ IsAperiodic ((h ++ g) ++ f) ∧
      IsAperiodic ((true :: f) ++ true :: (g ++ h)) := by
  have pair₁ : IsAperiodic (h ++ g) := hH g (by omega)
  have gh : IsAperiodic (false :: true :: (g ++ h)) := by
    refine (hH (false :: true :: g) ?_).isRotated List.isRotated_append
    simp; omega
  have pair₂ : IsAperiodic (true :: (g ++ f)) := by
    refine (hF (true :: g) ?_).isRotated List.isRotated_append
    simp
  have fg : IsAperiodic (false :: true :: (f ++ true :: g)) := by
    have e := hF (true :: (g ++ [false, true])) (by simp [List.count_append])
    rw [show f ++ true :: (g ++ [false, true]) = (f ++ true :: g) ++ [false, true] by simp] at e
    exact e.isRotated List.isRotated_append
  have hh : IsAperiodic h := by simpa using hH [] (by simp)
  have bottom : IsAperiodic ((h ++ g) ++ f) := by
    rw [List.append_assoc]
    exact hH (g ++ f) (by simp)
  have top : IsAperiodic ((true :: f) ++ true :: (g ++ h)) := by
    have e := hH ((true :: f) ++ true :: g) (by simp [List.count_append]; omega)
    rw [show (true :: f) ++ true :: (g ++ h) = ((true :: f) ++ true :: g) ++ h by simp]
    exact e.isRotated List.isRotated_append
  exact ⟨pair₁, gh, pair₂, fg, hh, bottom, top⟩

include hC in
/-- The lower reading rotates the first circle and exchanges the two. -/
theorem lowerReading_rotate {a b : ℤ} {h g f : List Bool} (pair₁ : IsAperiodic (h ++ g))
    (hR : IsAperiodic (true :: f)) (hne : (h ++ g).length ≠ (true :: f).length)
    (dg : IntPowers.degree g = a - b)
    {u u' : List Bool} (hu : u = [] ++ true :: f) (hu' : u' = true :: f ++ [])
    {η : wordLoop (h ++ g) ≫ wordLoop u ⟶ wordLoop u' ≫ wordLoop (g ++ h)}
    (hη : IsPastingOf cusps η) (d₁ : IntPowers.degree (h ++ g) = a)
    (d₃ : IntPowers.degree (g ++ h) = a) (k : IntPowers.degree u = -a)
    (k' : IntPowers.degree u' = -a) :
    η ≫ (loopCircle u' k').hom ▷ _ ≫ _ ◁ (loopCircle (g ++ h) d₃).hom =
        ((loopCircle (h ++ g) d₁).hom ▷ _ ≫ _ ◁ (loopCircle u k).hom) ≫
          universalData.circlePowers.rotate universalData.adjLeft (a - b) (a + 1) ▷ _ ≫
            (endUnitBraiding (universalData.circlePowers.circle universalData.adjLeft (a + 1))
              (universalData.circlePowers.circle universalData.adjLeft (-a + 1))).hom := by
  subst hu hu'
  rw [rotate_swap_of_pasting hC h g [] (true :: f) pair₁ hR hne hη d₁ d₃ k k',
    universalData.rotate_eq_of_dvd (rotate_universalData_full hC)
      (k := IntPowers.degree (true :: f)) (l := 0) ⟨1, by rw [List.append_nil] at k'; omega⟩,
    SlidPowers.rotate_zero, Bicategory.whiskerLeft_id, Category.id_comp, dg]

include hC in
/-- The upper reading rotates the second circle. -/
theorem upperReading_rotate {a b : ℤ} {h g f : List Bool} (hh : IsAperiodic h)
    (pair₂ : IsAperiodic (true :: (g ++ f))) (hne : h.length ≠ (true :: (g ++ f)).length)
    (df : IntPowers.degree f = -1 - a)
    {u u' : List Bool} (hu : u = h ++ []) (hu' : u' = [] ++ h)
    {η : wordLoop u ≫ wordLoop (true :: (g ++ f)) ⟶ wordLoop u' ≫ wordLoop (f ++ true :: g)}
    (hη : IsPastingOf cusps η) (d₄ : IntPowers.degree (true :: (g ++ f)) = -b)
    (d₅ : IntPowers.degree (f ++ true :: g) = -b) (k : IntPowers.degree u = b)
    (k' : IntPowers.degree u' = b) :
    η ≫ (loopCircle u' k').hom ▷ _ ≫ _ ◁ (loopCircle (f ++ true :: g) d₅).hom =
        ((loopCircle u k).hom ▷ _ ≫ _ ◁ (loopCircle (true :: (g ++ f)) d₄).hom) ≫
          universalData.circlePowers.circle universalData.adjLeft (b + 1) ◁
            universalData.circlePowers.rotate universalData.adjLeft (-1 - a) (-b + 1) := by
  subst u u'
  rw [rotate_pair_of_pasting hC h [] (true :: g) f (by simpa using hh) pair₂ (by simpa using hne)
      hη k k' d₄ d₅,
    show IntPowers.degree ([] : List Bool) = 0 from rfl,
    SlidPowers.rotate_zero, Bicategory.id_whiskerRight, Category.id_comp, df]
  rfl

include hC in
/-- A pair, a rotation of the first circle, an exchange and a merge agree with a pair, a rotation
of the second circle and a merge: the two readings of two linked saddles. -/
theorem exists_handle_readings (a b : ℤ) :
    ∃ k l : ℤ, a ∣ k + b ∧ b ∣ l + a + 1 ∧
      universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight (show a + 1 + (1 - a) = 2 by ring) ≫
        universalData.circlePowers.rotate universalData.adjLeft k (a + 1) ▷
          universalData.circlePowers.circle universalData.adjLeft (1 - a) ≫
        (endUnitBraiding (universalData.circlePowers.circle universalData.adjLeft (a + 1))
          (universalData.circlePowers.circle universalData.adjLeft (1 - a))).hom ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show 1 - a + (a + 1) = 2 by ring) =
      universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight (show b + 1 + (1 - b) = 2 by ring) ≫
        universalData.circlePowers.circle universalData.adjLeft (b + 1) ◁
          universalData.circlePowers.rotate universalData.adjLeft l (1 - b) ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show b + 1 + (1 - b) = 2 by ring) := by
  obtain ⟨h, g, f, dh, dg, df, hlen, hH, hF, hR⟩ := exists_turnWords a b
  refine ⟨a - b, -1 - a, ⟨1, by ring⟩, ⟨0, by ring⟩, ?_⟩
  obtain ⟨π, σ, π', σ', hπ, hσ, hπ', hσ', i, j, hi, hj, e⟩ := exists_readings h g f
  have deg : ∀ x : List Bool, IntPowers.degree (true :: x) = 1 + IntPowers.degree x ∧
      IntPowers.degree (false :: x) = -1 + IntPowers.degree x := fun _ ↦ ⟨rfl, rfl⟩
  obtain ⟨pair₁, gh, pair₂, fg, hh, bottom, top⟩ := readings_isAperiodic hH hF
  have d₁ : IntPowers.degree (h ++ g) = a := by rw [IntPowers.degree_append]; omega
  have d₂ : IntPowers.degree (true :: f) = -a := by rw [(deg f).1]; omega
  have d₃ : IntPowers.degree (g ++ h) = a := by rw [IntPowers.degree_append]; omega
  have d₄ : IntPowers.degree (true :: (g ++ f)) = -b := by
    rw [(deg _).1, IntPowers.degree_append]; omega
  have d₅ : IntPowers.degree (f ++ true :: g) = -b := by
    rw [IntPowers.degree_append, (deg g).1]; omega
  have s₁ : IntPowers.degree ((h ++ g) ++ f) = -1 := by
    simp only [IntPowers.degree_append]; omega
  have s₂ : IntPowers.degree (h ++ (g ++ f)) = -1 := by
    simp only [IntPowers.degree_append]; omega
  have t₁ : IntPowers.degree ((true :: f) ++ true :: (g ++ h)) = 1 := by
    rw [IntPowers.degree_append, (deg f).1, (deg (g ++ h)).1]; omega
  have t₂ : IntPowers.degree (h ++ true :: (f ++ true :: g)) = 1 := by
    rw [IntPowers.degree_append, (deg (f ++ true :: g)).1]; omega
  have hσ₁ : σ.hom = 𝟙 _ := eq_id_of_pasting_pair hC hR gh (by simp; omega) hσ.hom
  have hσ₂ : σ'.hom = 𝟙 _ := eq_id_of_pasting_pair hC hh fg (by simp; omega) hσ'.hom
  have v₁ := readingPath_value π σ d₁ d₂ d₂ d₃ s₁ t₁
    (show a + 1 + (-a + 1) = 2 by ring) (show -a + 1 + (a + 1) = 2 by ring) hσ₁
    (lowerReading_rotate hC pair₁ hR (by simp; omega) dg rfl (List.append_nil _).symm hπ.hom
      d₁ d₃ d₂ d₂)
  have v₂ := readingPath_value π' σ' dh d₄ dh d₅ s₂ t₂
    (show b + 1 + (-b + 1) = 2 by ring) (show b + 1 + (-b + 1) = 2 by ring) hσ₂
    (upperReading_rotate hC hh pair₂ (by simp; omega) df (List.append_nil h).symm rfl hπ'.hom
      d₄ d₅ dh dh)
  have ends := conj_ends e
    (loopCircle_of_pasting hC _ [] (List.append_nil _).symm
      (List.append_assoc h g f).symm bottom hi.hom s₁ s₂ ⟨-1, by ring⟩)
    (loopCircle_of_pasting hC (true :: (f ++ true :: g)) h (by simp) rfl top hj.hom t₁ t₂
      ⟨1, by ring⟩)
    (universalData.circlePowers.one universalData.adjLeft)
  have key := (v₁.symm.trans ends).trans v₂
  have reindex : ∀ (q q' : ℤ), -a + 1 = q → -b + 1 = q' →
      ∀ (h₁ : a + 1 + q = 2) (h₁' : q + (a + 1) = 2) (h₂ : b + 1 + q' = 2),
      universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight h₁ ≫
        universalData.circlePowers.rotate universalData.adjLeft (a - b) (a + 1) ▷
          universalData.circlePowers.circle universalData.adjLeft q ≫
        (endUnitBraiding (universalData.circlePowers.circle universalData.adjLeft (a + 1))
          (universalData.circlePowers.circle universalData.adjLeft q)).hom ≫
        universalData.circlePowers.mul universalData.adjLeft h₁' =
      universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight h₂ ≫
        universalData.circlePowers.circle universalData.adjLeft (b + 1) ◁
          universalData.circlePowers.rotate universalData.adjLeft (-1 - a) q' ≫
        universalData.circlePowers.mul universalData.adjLeft h₂ := by
    intro q q' hq hq' h₁ h₁' h₂
    subst hq hq'
    simpa only [Category.assoc] using key
  exact reindex _ _ (by ring) (by ring) _ _ _

include hC in
/-- The exchange of the loops of a handle in the free pair. -/
theorem turn_universalData (a b : ℤ) :
    universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight (show a + 1 + (1 - a) = 2 by ring) ≫
        universalData.circlePowers.rotate universalData.adjLeft (b + 1) (a + 1) ▷
          universalData.circlePowers.circle universalData.adjLeft (1 - a) ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show a + 1 + (1 - a) = 2 by ring) =
      universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight (show b + 1 + (1 - b) = 2 by ring) ≫
        universalData.circlePowers.rotate universalData.adjLeft (-a + 1) (b + 1) ▷
          universalData.circlePowers.circle universalData.adjLeft (1 - b) ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show b + 1 + (1 - b) = 2 by ring) :=
  universalData.turn_of_readings (rotate_universalData_full hC) (exists_handle_readings hC) a b

end CobordismLow.FreeFramed
