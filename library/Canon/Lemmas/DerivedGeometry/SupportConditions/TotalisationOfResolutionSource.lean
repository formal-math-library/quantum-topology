import Canon.Lemmas.CategoryTheory.Triangulated.ResolutionTowerMap
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteTotalisationColimit
import Canon.Lemmas.DerivedGeometry.SupportConditions.TotalisationOfResolution

/-!
# Totalisation towers of resolutions as the source varies

A map of resolutions gives a map of totalisation towers of maps into a fixed object, which on
cochains is precomposition with the maps of the terms.

## Main results

* `DerivedGeometry.SupportConditions.TotalisationTower.exists_hom_ofResolution`
-/

universe w v v' u u'

noncomputable section

open CategoryTheory Limits Pretriangulated

namespace DerivedGeometry.SupportConditions.TotalisationTower

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasZeroObject S] [HasShift S ℤ]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  {J : Type w} {E : J → Type u'} [∀ j, Category.{v'} (E j)] [∀ j, Preadditive (E j)]
  [∀ j, HasZeroObject (E j)] [∀ j, HasShift (E j) ℤ]
  [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive] [∀ j, Pretriangulated (E j)]
  {G : ∀ j, S ⥤ E j} [∀ j, (G j).CommShift ℤ] [∀ j, (G j).IsTriangulated]
  {x x' : S} {P P' : ℕ → S} {d : ∀ n, P (n + 1) ⟶ P n} {d' : ∀ n, P' (n + 1) ⟶ P' n}
  {e : P 0 ⟶ x} {e' : P' 0 ⟶ x'}
  (R : ResolutionTower G P x d e) (R' : ResolutionTower G P' x' d' e') (F : S)

/-- **A map of resolutions gives a map of totalisation towers.** -/
theorem exists_hom_ofResolution
    (hzero : ∀ n (k : ℤ) (M : S) (f : (P n)⟦k⟧ ⟶ M), (∀ j, (G j).map f = 0) → f = 0)
    (hlift : ∀ n (k : ℤ) {A B : S} (f : A ⟶ B), IsSplitEpiOnValues G f →
      ∀ b : (P n)⟦k⟧ ⟶ B, ∃ a, a ≫ f = b)
    (g : x ⟶ x') (φ : ∀ n, P n ⟶ P' n) (hd : ∀ n, d n ≫ φ n = φ (n + 1) ≫ d' n)
    (he : e ≫ g = φ 0 ≫ e') :
    ∃ Φ : Hom (ofResolution R' F) (ofResolution R F), ∀ (s : ℕ) (i j : ℤ) (h : j + (s : ℤ) = i) f,
      Φ.onC s i (termCochain R' s i j h f) = termCochain R s i j h (φ s ≫ f) := by
  obtain ⟨t, hm, hp, hq, -⟩ := R.exists_map R' hzero hlift g φ hd he
  refine ⟨{
    onC := fun s i => Preadditive.leftComp _ ((φ s)⟦(s : ℤ)⟧' ⟦(1 : ℤ)⟧' )
    onT := fun s i => Preadditive.leftComp _ (t s)
    r_onT := fun s i (y : R'.U (s + 1) ⟶ F⟦i + 1⟧) => ?_
    a_onC := fun s i (c : (P' s)⟦(s : ℤ)⟧⟦(1 : ℤ)⟧ ⟶ F⟦i + 1⟧) => ?_
    δ_onT := fun s i (y : R'.U s ⟶ F⟦i + 1⟧) => ?_ }, fun s i j h f => ?_⟩
  · change R.m s ≫ t (s + 1) ≫ y = t s ≫ R'.m s ≫ y
    rw [← Category.assoc, hm, Category.assoc]
  · change R.p s ≫ _ ≫ c = t s ≫ R'.p s ≫ c
    rw [← Category.assoc, ← hp, Category.assoc]
  · change R.q s ≫ (t s ≫ y)⟦(1 : ℤ)⟧' ≫ _ = _ ≫ R'.q s ≫ y⟦(1 : ℤ)⟧' ≫ _
    rw [Functor.map_comp, Category.assoc, reassoc_of% hq s]
  · change (φ s)⟦(s : ℤ)⟧' ⟦(1 : ℤ)⟧' ≫ (f⟦(s : ℤ)⟧' ≫ _)⟦(1 : ℤ)⟧' ≫ _ =
      ((φ s ≫ f)⟦(s : ℤ)⟧' ≫ _)⟦(1 : ℤ)⟧' ≫ _
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]

end DerivedGeometry.SupportConditions.TotalisationTower

end
