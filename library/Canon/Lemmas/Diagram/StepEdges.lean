/-
Maps between words that differ in one step.
-/
import Canon.Lemmas.Diagram.StepGeneration
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Maps between words that differ in one step

A natural map between the functors of two words that differ in their first step lifts to all words
that continue them.  If it keeps the shift and commutes with the dots over that step, the lifted
map commutes with every dot, and what it kills or reaches on a longer word is what it kills or
reaches at the image of the object.  The image of a map of objects in the values of a word kills
only what a sum of two dots kills if this sum factors behind the map, and reaches all that it
reaches if the sum factors in front of it.

## Main definitions

* `Diagram.StepFunctors.liftMap`

## Main results

* `Diagram.StepFunctors.liftNat_dotEnd`
* `Diagram.StepFunctors.ker_map_le_ker_dotEnd_add`,
  `Diagram.StepFunctors.range_dotEnd_add_le_range_map`
* `Diagram.StepFunctors.ker_liftNat_le`, `Diagram.StepFunctors.range_le_range_liftNat`
-/

open CategoryTheory

namespace Diagram.StepFunctors

universe w v v' u

variable {L : Type*} {K : Type w} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {next : L → ℕ → ℕ} {F : StepFunctors.{w, v, v'} K C next} {s s' : L} {B : List L} {k : ℕ}
  {e : F.along (s :: B) k ⟶ F.along (s' :: B) k}

/-- **A lifted map commutes with every dot.** -/
theorem liftNat_dotEnd
    (habove : ∀ t a, t ≤ B.length → ∀ Y, e.app Y ≫ (F.dotAt (s' :: B) k (t, a)).app Y =
      (F.dotAt (s :: B) k (t, a)).app Y ≫ e.app Y)
    (hshift : ∀ Y, e.app ((F.shift k).obj Y) ≫ (F.alongShift (s' :: B) k).hom.app Y =
      (F.alongShift (s :: B) k).hom.app Y ≫ e.app Y)
    (A : List L) (n : ℕ) (hA : lastRow next A n = k) (X : C n) {t : ℕ} (a : ℕ)
    (ht : t ≤ (A ++ s :: B).length) (v : (F.along (A ++ s :: B) n).obj X) :
    ((F.liftNat e A n hA).app X).hom (F.dotEnd (A ++ s :: B) X (t, a) v) =
      F.dotEnd (A ++ s' :: B) X (t, a) (((F.liftNat e A n hA).app X).hom v) := by
  suffices h : (F.liftNat e A n hA).app X ≫ (F.dotAt (A ++ s' :: B) n (t, a)).app X =
      (F.dotAt (A ++ s :: B) n (t, a)).app X ≫ (F.liftNat e A n hA).app X from
    (congrArg (fun g : (F.along (A ++ s :: B) n).obj X ⟶ (F.along (A ++ s' :: B) n).obj X =>
      g.hom v) h).symm
  rcases Nat.lt_or_ge t (B.length + 1) with h | h
  · exact F.liftNat_above (M := [s]) (M' := [s']) e habove A n hA X t a (by omega)
  · obtain ⟨u, rfl⟩ : ∃ u, t = B.length + 1 + u := ⟨t - (B.length + 1), by omega⟩
    exact F.liftNat_below e hshift A n hA X u a (by simp at ht; omega)

section Factor

variable (B : List L) {m : ℕ} [Preadditive (C m)] [(F.along B m).Additive] {X X' : C m}
  {η : X ⟶ X'} {a a' : ℕ}

/-- **A map of objects kills in the values only what a sum of dots that factors behind it
kills.** -/
theorem ker_map_le_ker_dotEnd_add {g : X' ⟶ (F.shift m).obj X}
    (h : (F.dot m a).app X + (F.dot m a').app X = η ≫ g) :
    LinearMap.ker ((F.along B m).map η).hom ≤
      LinearMap.ker (F.dotEnd B X (B.length, a) + F.dotEnd B X (B.length, a')) := by
  have hsum : F.dotEnd B X (B.length, a) + F.dotEnd B X (B.length, a') =
      ((F.along B m).map η ≫ (F.along B m).map g ≫ (F.alongShift B m).hom.app X).hom := by
    simp only [dotEnd, dotAt_bottom]
    rw [← ModuleCat.hom_add, ← Preadditive.add_comp, ← Functor.map_add, h, Functor.map_comp,
      Category.assoc]
  rw [hsum, ModuleCat.hom_comp]
  exact LinearMap.ker_le_ker_comp _ _

/-- **A map of objects reaches in the values all that a sum of dots that factors in front of it
reaches.** -/
theorem range_dotEnd_add_le_range_map {g : X' ⟶ (F.shift m).obj X}
    (h : (F.dot m a).app X' + (F.dot m a').app X' = g ≫ (F.shift m).map η) :
    LinearMap.range (F.dotEnd B X' (B.length, a) + F.dotEnd B X' (B.length, a')) ≤
      LinearMap.range ((F.along B m).map η).hom := by
  have hsum : F.dotEnd B X' (B.length, a) + F.dotEnd B X' (B.length, a') =
      (((F.along B m).map g ≫ (F.alongShift B m).hom.app X) ≫ (F.along B m).map η).hom := by
    simp only [dotEnd, dotAt_bottom]
    rw [← ModuleCat.hom_add, ← Preadditive.add_comp, ← Functor.map_add, h, Functor.map_comp,
      Category.assoc, Category.assoc]
    exact congrArg ModuleCat.Hom.hom (congrArg (fun t => (F.along B m).map g ≫ t)
      ((F.alongShift B m).hom.naturality η))
  rw [hsum, ModuleCat.hom_comp]
  exact LinearMap.range_comp_le_range _ _

end Factor

/-- **What a lifted map kills.** -/
theorem ker_liftNat_le {p q : ℕ × ℕ} (hp : p.1 ≤ B.length + 1) (hq : q.1 ≤ B.length + 1)
    {Good : ∀ n, C n → Prop}
    (hG : ∀ r n Y, Good n Y → Good (next r n) ((F.step r n).obj Y))
    (h : ∀ Y, Good k Y → LinearMap.ker (e.app Y).hom ≤
      LinearMap.ker (F.dotEnd (s :: B) Y p + F.dotEnd (s :: B) Y q)) :
    ∀ (A : List L) (n : ℕ) (hA : lastRow next A n = k) (X : C n), Good n X →
      LinearMap.ker ((F.liftNat e A n hA).app X).hom ≤
        LinearMap.ker (F.dotEnd (A ++ s :: B) X p + F.dotEnd (A ++ s :: B) X q)
  | [], n, hA, X, hX => by
    obtain rfl : n = k := hA
    exact h X hX
  | r :: A, n, hA, X, hX => by
    obtain ⟨t, a⟩ := p
    obtain ⟨t', a'⟩ := q
    simp only [List.cons_append]
    rw [dotEnd_cons r _ X (by simp at hp ⊢; omega), dotEnd_cons r _ X (by simp at hq ⊢; omega)]
    exact ker_liftNat_le hp hq hG h A _ hA _ (hG _ _ _ hX)

/-- **What a lifted map reaches.** -/
theorem range_le_range_liftNat {p q : ℕ × ℕ} (hp : p.1 ≤ B.length + 1) (hq : q.1 ≤ B.length + 1)
    {Good : ∀ n, C n → Prop}
    (hG : ∀ r n Y, Good n Y → Good (next r n) ((F.step r n).obj Y))
    (h : ∀ Y, Good k Y → LinearMap.range (F.dotEnd (s' :: B) Y p + F.dotEnd (s' :: B) Y q) ≤
      LinearMap.range (e.app Y).hom) :
    ∀ (A : List L) (n : ℕ) (hA : lastRow next A n = k) (X : C n), Good n X →
      LinearMap.range (F.dotEnd (A ++ s' :: B) X p + F.dotEnd (A ++ s' :: B) X q) ≤
        LinearMap.range ((F.liftNat e A n hA).app X).hom
  | [], n, hA, X, hX => by
    obtain rfl : n = k := hA
    exact h X hX
  | r :: A, n, hA, X, hX => by
    obtain ⟨t, a⟩ := p
    obtain ⟨t', a'⟩ := q
    simp only [List.cons_append]
    rw [dotEnd_cons r _ X (by simp at hp ⊢; omega), dotEnd_cons r _ X (by simp at hq ⊢; omega)]
    exact range_le_range_liftNat hp hq hG h A _ hA _ (hG _ _ _ hX)

/-- The lifted map between two given words. -/
def liftMap (e : F.along (s :: B) k ⟶ F.along (s' :: B) k) (A : List L) {n : ℕ} {W W' : List L}
    (hW : W = A ++ s :: B) (hW' : W' = A ++ s' :: B) (hA : lastRow next A n = k) (X : C n) :
    (F.along W n).obj X →ₗ[K] (F.along W' n).obj X :=
  (eqToHom (congrArg (fun W => (F.along W n).obj X) hW) ≫ (F.liftNat e A n hA).app X ≫
    eqToHom (congrArg (fun W => (F.along W n).obj X) hW').symm).hom

theorem liftMap_self (e : F.along (s :: B) k ⟶ F.along (s' :: B) k) (A : List L) {n : ℕ}
    (hA : lastRow next A n = k) (X : C n) :
    liftMap e A rfl rfl hA X = ((F.liftNat e A n hA).app X).hom := by
  simp [liftMap]

end Diagram.StepFunctors
