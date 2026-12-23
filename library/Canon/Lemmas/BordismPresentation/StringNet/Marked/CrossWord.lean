import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerThread
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# A letter that crosses a word

A letter whose object has a half-braiding crosses every word. The crossing is natural and turns
concatenations into composites. For a pair of letters and a value the second letter of the pair
crosses the first letters of the value.

## Main definitions and results

* `BordismPresentation.StringNets.crossWord`: a letter crosses a word.
* `BordismPresentation.StringNets.crossWord_append`: the hexagon.
* `BordismPresentation.StringNets.crossLegs`: a letter of a pair crosses the first letters of a
  value.
* `BordismPresentation.StringNets.crossLegs_append`: crossing more letters.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C} {l : ι}
  (c : HalfBraiding (o l))

/-- A letter crosses a word by a half-braiding. -/
noncomputable def crossWord (R : List ι) : listObj o (l :: R) ⟶ listObj o (R ++ [l]) :=
  (c.β (listObj o R)).hom ≫ listObj o R ◁ (ρ_ (o l)).inv ≫ (appIso o R [l]).inv

/-- Morphisms of words pass the crossing. -/
theorem inWord_comp_crossWord {R R' : List ι} (f : listObj o R ⟶ listObj o R')
    (h : l :: R = [l] ++ (R ++ [])) (h' : l :: R' = [l] ++ (R' ++ []))
    (k : R ++ [l] = [] ++ (R ++ [l])) (k' : R' ++ [l] = [] ++ (R' ++ [l])) :
    inWord (o := o) [l] [] h h' f ≫ crossWord c R' = crossWord c R ≫ inWord [] [l] k k' f := by
  have e : inWord (o := o) [l] [] h h' f = o l ◁ f := by
    rw [show inWord (o := o) [l] [] h h' f = onRight [l] f by
      simp [inWord, onLeft_nil, onRight_comp, onRight_castIso]]
    simp [onRight]
  have e' : inWord (o := o) [] [l] k k' f = onLeft f [l] := by
    simp [inWord, onRight_nil]
  rw [e, e', crossWord, crossWord, HalfBraiding.naturality_assoc, onLeft]
  simp

/-- **The hexagon**: crossing a concatenation is crossing the two words. -/
theorem crossWord_append (R R' : List ι) {L M : List ι}
    (h : L = [] ++ ((l :: R) ++ R')) (h' : M = [] ++ ((R ++ [l]) ++ R'))
    (k : M = R ++ ((l :: R') ++ []))
    (k' : (R ++ R') ++ [l] = R ++ ((R' ++ [l]) ++ []))
    (e : L = l :: (R ++ R')) :
    inWord [] R' h h' (crossWord c R) ≫ inWord R [] k k' (crossWord c R') =
      (castIso o e).hom ≫ crossWord c (R ++ R') := by
  subst h
  have e₁ : inWord (o := o) [] R' rfl h' (crossWord c R) =
      onLeft (crossWord c R) R' ≫ (castIso o h'.symm).hom := by
    simp [inWord, onRight_nil]
  have e₂ : inWord (o := o) R [] k k' (crossWord c R') =
      (castIso o (k.trans (by simp))).hom ≫ onRight R (crossWord c R') ≫
        (castIso o (List.append_assoc R R' [l]).symm).hom := by
    simp [inWord, onLeft_nil, onRight_comp, onRight_castIso]
  have hβ : (c.β (listObj o (R ++ R'))).hom = o l ◁ (appIso o R R').hom ≫
      (c.β (listObj o R ⊗ listObj o R')).hom ≫ (appIso o R R').inv ▷ o l := by
    rw [HalfBraiding.naturality_assoc]
    simp
  have h₂ : (appIso o [l] R').inv = (ρ_ (o l)).hom ▷ listObj o R' := by
    rw [appIso_cons_inv, appIso_nil_inv]
    exact triangle _ _
  have h₃ := appIso_inv_assoc (o := o) R [l] R'
  have h₄ : (appIso o R R').inv ▷ listObj o [l] ≫ (appIso o (R ++ R') [l]).inv =
      (α_ _ _ _).hom ≫ listObj o R ◁ (appIso o R' [l]).inv ≫ (appIso o R (R' ++ [l])).inv ≫
        (castIso o (List.append_assoc R R' [l]).symm).hom := by
    rw [← reassoc_of% (appIso_inv_assoc (o := o) R R' [l])]
    simp
  have c₁ : (listObj o R ⊗ listObj o R') ◁ (ρ_ (o l)).inv ≫
      (α_ (listObj o R) (listObj o R') (listObj o [l])).hom =
        (α_ _ _ _).hom ≫ listObj o R ◁ listObj o R' ◁ (ρ_ (o l)).inv := by
    change _ ≫ (α_ (listObj o R) (listObj o R') (o l ⊗ 𝟙_ C)).hom = _
    monoidal
  have c₂ : (listObj o R ◁ (ρ_ (o l)).inv) ▷ listObj o R' ≫
      (α_ (listObj o R) (listObj o [l]) (listObj o R')).hom ≫
        listObj o R ◁ (ρ_ (o l)).hom ▷ listObj o R' = (α_ _ _ _).hom := by
    change _ ≫ (α_ (listObj o R) (o l ⊗ 𝟙_ C) (listObj o R')).hom ≫ _ = _
    monoidal
  have hR : crossWord c (R ++ R') = o l ◁ (appIso o R R').hom ≫ (α_ _ _ _).inv ≫
      (c.β (listObj o R)).hom ▷ listObj o R' ≫ (α_ _ _ _).hom ≫
        listObj o R ◁ crossWord c R' ≫ (appIso o R (R' ++ [l])).inv ≫
          (castIso o (List.append_assoc R R' [l]).symm).hom := by
    rw [crossWord, hβ, HalfBraiding.monoidal]
    simp only [Category.assoc, crossWord, MonoidalCategory.whiskerLeft_comp]
    rw [← whisker_exchange_assoc]
    erw [h₄, reassoc_of% c₁]
    rw [Iso.inv_hom_id_assoc]
  have hL : onLeft (crossWord c R) R' ≫ (castIso o (List.append_assoc R [l] R')).hom =
      o l ◁ (appIso o R R').hom ≫ (α_ _ _ _).inv ≫
      (c.β (listObj o R)).hom ▷ listObj o R' ≫ (α_ _ _ _).hom ≫ (appIso o R (l :: R')).inv := by
    rw [crossWord, onLeft]
    simp only [Category.assoc, comp_whiskerRight]
    erw [h₃]
    rw [h₂, appIso_cons_hom, Category.assoc]
    erw [reassoc_of% c₂]
    rfl
  rw [e₁, e₂, Category.assoc, castIso_hom_trans_assoc, reassoc_of% hL, hR, onRight]
  simp

/-- Crossing one letter. -/
theorem inWord_crossWord_singleton (x a : ι) (W : List ι) {L M : List ι}
    (h : L = [x] ++ ([l, a] ++ W)) (h' : M = [x] ++ ([a, l] ++ W)) (e : L = x :: l :: a :: W)
    (e' : x :: a :: l :: W = M) :
    inWord [x] W h h' (crossWord c [a]) = (castIso o e).hom ≫
      o x ◁ ((α_ _ _ _).inv ≫ (c.β (o a)).hom ▷ listObj o W ≫ (α_ _ _ _).hom) ≫
        (castIso o e').hom := by
  subst e e'
  have hβ : (c.β (o a ⊗ 𝟙_ C)).hom =
      o l ◁ (ρ_ (o a)).hom ≫ (c.β (o a)).hom ≫ (ρ_ (o a)).inv ▷ o l := by
    rw [HalfBraiding.naturality_assoc]
    simp
  have hc : crossWord c [a] = o l ◁ (ρ_ (o a)).hom ≫ (c.β (o a)).hom ≫
      o a ◁ (ρ_ (o l)).inv := by
    change (c.β (o a ⊗ 𝟙_ C)).hom ≫ (o a ⊗ 𝟙_ C) ◁ (ρ_ (o l)).inv ≫ (α_ _ _ _).hom ≫
      o a ◁ (λ_ _).hom = _
    rw [hβ]
    monoidal
  rw [hc]
  simp only [inWord, onLeft, onRight, castIso_refl, Iso.refl_hom, Category.id_comp,
    Category.comp_id, List.cons_append, List.nil_append, appIso_cons_hom, appIso_nil_hom,
    appIso_cons_inv, appIso_nil_inv]
  monoidal

variable {x : ι} (t : listObj o [] ⟶ listObj o [x, l])

/-- The letter `l` of a pair, on the left of a value at first, crosses its first letters. -/
noncomputable def crossLegs (R L : List ι) (a : listObj o [] ⟶ listObj o (R ++ L)) :
    listObj o [] ⟶ listObj o (x :: (R ++ (l :: L))) :=
  t ≫ inWord (X := []) (L' := x :: l :: (R ++ L)) [x, l] [] rfl (by simp) a ≫
    inWord [x] L (by simp) (by simp) (crossWord c R)

/-- A morphism on the letters that are not crossed. -/
theorem crossLegs_comp_right {R L L' : List ι} (a : listObj o [] ⟶ listObj o (R ++ L))
    (g : listObj o L ⟶ listObj o L') (h : R ++ L = R ++ (L ++ [])) (h' : R ++ L' = R ++ (L' ++ []))
    (k : x :: (R ++ (l :: L)) = (x :: (R ++ [l])) ++ (L ++ []))
    (k' : x :: (R ++ (l :: L')) = (x :: (R ++ [l])) ++ (L' ++ [])) :
    crossLegs c t R L' (a ≫ inWord R [] h h' g) = crossLegs c t R L a ≫ inWord _ [] k k' g := by
  unfold crossLegs
  simp only [inWord_of_comp, inWord_nest, Category.assoc]
  rw [inWord_swap' (U := [x]) (W := [] ++ []) (W₂ := L') (X := l :: R) (Y := R ++ [l]) []
    (by simp) (by simp)]
  refine congrArg (t ≫ ·) (eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)))) <;>
      simp

/-- A morphism on the letters that are crossed. -/
theorem crossLegs_comp_left {R R' L : List ι} (a : listObj o [] ⟶ listObj o (R ++ L))
    (f : listObj o R ⟶ listObj o R') (h : R ++ L = [] ++ (R ++ L)) (h' : R' ++ L = [] ++ (R' ++ L))
    (k : x :: (R ++ (l :: L)) = [x] ++ (R ++ (l :: L)))
    (k' : x :: (R' ++ (l :: L)) = [x] ++ (R' ++ (l :: L))) :
    crossLegs c t R' L (a ≫ inWord [] L h h' f) =
      crossLegs c t R L a ≫ inWord _ (l :: L) k k' f := by
  have key := congrArg (inWord (L := x :: l :: (R ++ L)) (L' := x :: (R' ++ (l :: L))) [x] L
    (by simp) (by simp)) (inWord_comp_crossWord c f (by simp) (by simp) rfl rfl)
  unfold crossLegs
  simp only [inWord_of_comp, inWord_nest, Category.assoc] at key ⊢
  refine congrArg (t ≫ ·) ((eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)))).trans
      ((congrArg (inWord [x, l] [] rfl (by simp) a ≫ ·) key).trans (eq_of_heq
        (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
          (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)))))) <;> simp

/-- **Crossing more letters**: a value put between the letters that are crossed and the others,
with its first letters crossed too. -/
theorem crossLegs_append {R R' L L' : List ι} (z : listObj o [] ⟶ listObj o (R ++ L))
    (b : listObj o [] ⟶ listObj o (R' ++ L')) (h : R ++ L = R ++ ([] ++ L))
    (h' : (R ++ R') ++ (L' ++ L) = R ++ ((R' ++ L') ++ L)) (k : [l] = [l] ++ ([] ++ []))
    (k' : l :: R' ++ L' = [l] ++ ((R' ++ L') ++ [])) (m : l :: R' ++ L' = [] ++ ((l :: R') ++ L'))
    (m' : R' ++ (l :: L') = [] ++ ((R' ++ [l]) ++ L'))
    (e : x :: (R ++ (l :: L)) = (x :: R) ++ ([l] ++ L))
    (e' : x :: ((R ++ R') ++ (l :: (L' ++ L))) = (x :: R) ++ ((R' ++ (l :: L')) ++ L)) :
    crossLegs c t (R ++ R') (L' ++ L) (z ≫ inWord R L h h' b) =
      crossLegs c t R L z ≫ inWord (x :: R) L e e'
        (inWord [l] [] k k' b ≫ inWord [] L' m m' (crossWord c R')) := by
  have key := congrArg (inWord (L := x :: l :: ((R ++ R') ++ (L' ++ L)))
    (L' := x :: ((R ++ R') ++ (l :: (L' ++ L)))) [x] (L' ++ L) (by simp) (by simp))
    ((crossWord_append c R R' (L := l :: (R ++ R')) (M := R ++ (l :: R')) rfl (by simp) (by simp)
      (by simp) rfl).trans (Category.id_comp _))
  unfold crossLegs
  rw [← key]
  simp only [inWord_of_comp, inWord_nest, Category.assoc]
  rw [inWord_swap'_assoc (U := [x] ++ []) (W := L ++ []) (W₂ := R' ++ (L' ++ L)) (X := l :: R)
    (Y := R ++ [l]) [] (by simp) (by simp)]
  refine congrArg (t ≫ ·) (eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))))) <;> simp

/-- The crossing as a morphism on the letter that crosses. -/
theorem crossLegs_eq {R L : List ι} (a : listObj o [] ⟶ listObj o (R ++ L))
    (k : [l] = [l] ++ ([] ++ [])) (k' : l :: R ++ L = [l] ++ ((R ++ L) ++ []))
    (m : l :: R ++ L = [] ++ ((l :: R) ++ L)) (m' : R ++ (l :: L) = [] ++ ((R ++ [l]) ++ L))
    (e : [x, l] = [x] ++ ([l] ++ [])) (e' : x :: (R ++ (l :: L)) = [x] ++ ((R ++ (l :: L)) ++ [])) :
    crossLegs c t R L a = t ≫ inWord [x] [] e e'
      (inWord [l] [] k k' a ≫ inWord [] L m m' (crossWord c R)) := by
  unfold crossLegs
  simp only [inWord_of_comp, inWord_nest]
  refine congrArg (t ≫ ·) (eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))) <;> simp

section Linear

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Semiring k] [Linear k C]
  [MonoidalLinear k C]

/-- The crossing of a linear combination of sums. -/
theorem crossLegs_sum_smul (R L : List ι) {J : Type*} [Fintype J] {K : J → Type*}
    [∀ j, Fintype (K j)] (r : J → k) (a : ∀ j, K j → (listObj o [] ⟶ listObj o (R ++ L))) :
    crossLegs c t R L (∑ j, r j • ∑ i, a j i) = ∑ j, r j • ∑ i, crossLegs c t R L (a j i) := by
  let T : (listObj o [] ⟶ listObj o (R ++ L)) →ₗ[k]
      (listObj o [] ⟶ listObj o (x :: (R ++ (l :: L)))) :=
    { toFun := crossLegs c t R L
      map_add' := fun a b => by
        rw [crossLegs, inWord_add, Preadditive.add_comp, Preadditive.comp_add]
        rfl
      map_smul' := fun r a => by
        rw [crossLegs, inWord_smul, Linear.smul_comp, Linear.comp_smul]
        rfl }
  exact (map_sum T _ _).trans (Finset.sum_congr rfl fun j _ => by rw [map_smul, map_sum]; rfl)

end Linear

end BordismPresentation.StringNets
