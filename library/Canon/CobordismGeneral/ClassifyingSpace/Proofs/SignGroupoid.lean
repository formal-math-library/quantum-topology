import Canon.CobordismGeneral.ClassifyingSpace.Proofs.PairSum
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Tactic.Abel

/-!
# The sign Picard groupoid as a functor on Segal's category

The groupoid of words in coloured letters, in which two words are joined when they have the same
parities of numbers of letters and the morphisms between them are then tuples of signs, one for
each colour.  A map of colours recolours the letters and adds to the summed signs the parity of
the pairs of letters that get the same new colour and stand in the wrong order of the old ones.
This makes it a functor on Segal's category; over one colour it is the Picard groupoid with two
components, two signs as automorphisms and sign `1` for the symmetry of the letter with itself.

## Main definitions

* `CobordismGeneral.SignWord m`: the groupoid at `⟨m⟩`.
* `CobordismGeneral.signGammaCat`: the functor on Segal's category.

## Main results

* `CobordismGeneral.SignWord.isEquivalence_segal`: its Segal maps are equivalences.
-/

open CategoryTheory HigherCat

namespace CobordismGeneral

/-- The words in letters of `m` colours. -/
@[ext]
structure SignWord (m : ℕ) where
  /-- The colours of the letters, in their order. -/
  letters : List (Fin m)

namespace SignWord

variable {m k l : ℕ}

/-- The morphisms between two words: a sign for each colour, between words of equal parities. -/
@[ext]
structure Hom (w w' : SignWord m) where
  /-- The sign of each colour. -/
  sign : Fin m → ZMod 2
  /-- The parities of the numbers of letters agree. -/
  parity : parityVec w.letters = parityVec w'.letters

instance : Groupoid (SignWord m) where
  Hom := Hom
  id _ := ⟨0, rfl⟩
  comp e e' := ⟨e.sign + e'.sign, e.parity.trans e'.parity⟩
  id_comp e := Hom.ext (zero_add e.sign)
  comp_id e := Hom.ext (add_zero e.sign)
  assoc e e' e'' := Hom.ext (add_assoc e.sign e'.sign e''.sign)
  inv e := ⟨e.sign, e.parity.symm⟩
  inv_comp e := Hom.ext (funext fun c => CharTwo.add_self_eq_zero (e.sign c))
  comp_inv e := Hom.ext (funext fun c => CharTwo.add_self_eq_zero (e.sign c))

/-- Morphisms are determined by their signs. -/
theorem hom_ext {w w' : SignWord m} {e e' : w ⟶ w'} (h : Hom.sign e = Hom.sign e') : e = e' :=
  Hom.ext h

/-- The signs of a composite add. -/
theorem sign_comp {w w' w'' : SignWord m} (e : w ⟶ w') (e' : w' ⟶ w'') :
    Hom.sign (e ≫ e') = Hom.sign e + Hom.sign e' :=
  rfl

/-- The identity has all signs `0`. -/
theorem sign_id (w : SignWord m) : Hom.sign (𝟙 w) = 0 := rfl

section Recolour

variable (f : Fin (m + 1) → Fin (k + 1))

/-- The new colour of an old one under a map of pointed sets, none at the base point. -/
def colour (c : Fin m) : Option (Fin k) := Fin.cases none some (f c.succ)

/-- The recoloured word. -/
def recolour (w : SignWord m) : SignWord k := ⟨w.letters.filterMap (colour f)⟩

/-- The parities of a recoloured word. -/
theorem parityVec_recolour (w : SignWord m) :
    parityVec (w.recolour f).letters = gammaPush f (parityVec w.letters) := by
  funext d
  have h : ∀ v : List (Fin m), parityVec (v.filterMap (colour f)) d =
      (v.map fun c => if f c.succ = d.succ then 1 else 0).sum := by
    intro v
    induction v with
    | nil => rfl
    | cons c v ih =>
      obtain h | ⟨e, h⟩ := Fin.eq_zero_or_eq_succ (f c.succ)
      · simp [colour, h, (Fin.succ_ne_zero d).symm, ← ih]
      · simp [colour, h, parityVec_cons, Pi.single_apply, ← ih, eq_comm (a := d)]
  refine (h w.letters).trans ?_
  rw [sum_map_eq_sum_parityVec_mul]
  simp [gammaPush]

/-- The pairs of colours with the same new colour in the wrong order. -/
def inversion (d : Fin k) (a b : Fin m) : ZMod 2 :=
  if f a.succ = d.succ ∧ f b.succ = d.succ ∧ b < a then 1 else 0

/-- The parity of the pairs of letters of a word that get the same new colour and stand in the
wrong order of their old colours, for each new colour. -/
def inversions (w : SignWord m) (d : Fin k) : ZMod 2 := pairSum (inversion f d) w.letters

end Recolour

/-- Recolouring along the identity keeps the word. -/
theorem recolour_id (w : SignWord m) : w.recolour id = w := by
  ext1
  have : colour (id : Fin (m + 1) → Fin (m + 1)) = some := by
    funext c
    simp [colour]
  simp [recolour, this]

/-- Recolouring in two steps. -/
theorem recolour_comp (f : Fin (m + 1) → Fin (k + 1)) (g : Fin (k + 1) → Fin (l + 1))
    (hg : g 0 = 0) (w : SignWord m) : (w.recolour f).recolour g = w.recolour (g ∘ f) := by
  ext1
  simp only [recolour, List.filterMap_filterMap]
  congr 1
  funext c
  obtain h | ⟨e, h⟩ := Fin.eq_zero_or_eq_succ (f c.succ) <;> simp [colour, h, hg]

/-- No pair is inverted by the identity. -/
theorem inversions_id (w : SignWord m) : w.inversions id = 0 := by
  funext d
  exact pairSum_eq_zero fun a _ b _ => if_neg fun h => by
    obtain rfl := Fin.succ_inj.1 (h.1.trans h.2.1.symm)
    exact lt_irrefl _ h.2.2

/-- The change of inversions from the two steps to the composite depends only on the parities. -/
theorem inversions_comp_congr (f : Fin (m + 1) → Fin (k + 1)) (g : Fin (k + 1) → Fin (l + 1))
    (hg : g 0 = 0) {w w' : SignWord m} (h : parityVec w.letters = parityVec w'.letters)
    (t : Fin l) :
    w.inversions (g ∘ f) t + (w.recolour f).inversions g t + gammaPush g (w.inversions f) t =
      w'.inversions (g ∘ f) t + (w'.recolour f).inversions g t +
        gammaPush g (w'.inversions f) t := by
  set R : Fin m → Fin m → ZMod 2 := inversion (g ∘ f) t + pullPair (colour f) (inversion g t) +
    ∑ d, if g d.succ = t.succ then inversion f d else 0 with hR
  have hv : ∀ v : SignWord m, v.inversions (g ∘ f) t + (v.recolour f).inversions g t +
      gammaPush g (v.inversions f) t = pairSum R v.letters := by
    intro v
    rw [hR, pairSum_add, pairSum_add, pairSum_sum]
    refine congrArg₂ (· + ·) (congrArg _ (pairSum_filterMap _ _ _)) ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs
    · rfl
    · exact (pairSum_eq_zero fun _ _ _ _ => rfl).symm
  have hval : ∀ a b : Fin m, R a b =
      if g (f a.succ) = t.succ ∧ g (f b.succ) = t.succ ∧ f a.succ ≠ f b.succ then
        (if b < a then 1 else 0) + (if f b.succ < f a.succ then 1 else 0) else 0 := by
    intro a b
    have hsum : (∑ d, if g d.succ = t.succ then inversion f d else 0) a b =
        if g (f a.succ) = t.succ ∧ f a.succ = f b.succ ∧ b < a then 1 else 0 := by
      simp only [Fintype.sum_apply]
      obtain ha | ⟨e, ha⟩ := Fin.eq_zero_or_eq_succ (f a.succ)
      · rw [if_neg fun h => (Fin.succ_ne_zero t).symm (by simpa [ha, hg] using h.1)]
        refine Finset.sum_eq_zero fun d _ => ?_
        split_ifs
        · exact if_neg fun h => (Fin.succ_ne_zero d) (h.1.symm.trans ha)
        · rfl
      · rw [Finset.sum_eq_single e]
        · by_cases hb : f b.succ = e.succ <;> by_cases hgt : g e.succ = t.succ <;>
            simp [inversion, ha, hb, hgt, eq_comm (a := e.succ)]
        · intro d _ hd
          split_ifs
          · exact if_neg fun h => hd (Fin.succ_inj.1 (ha.symm.trans h.1)).symm
          · rfl
        · simp
    have hpull : pullPair (colour f) (inversion g t) a b =
        if g (f a.succ) = t.succ ∧ g (f b.succ) = t.succ ∧ f b.succ < f a.succ then 1 else 0 := by
      obtain ha | ⟨e, ha⟩ := Fin.eq_zero_or_eq_succ (f a.succ) <;>
        obtain hb | ⟨e', hb⟩ := Fin.eq_zero_or_eq_succ (f b.succ) <;>
        simp [pullPair, colour, inversion, ha, hb, hg, (Fin.succ_ne_zero t).symm]
    show inversion (g ∘ f) t a b + pullPair (colour f) (inversion g t) a b + _ = _
    rw [hsum, hpull]
    by_cases hga : g (f a.succ) = t.succ
    swap
    · simp [inversion, hga]
    by_cases hgb : g (f b.succ) = t.succ
    · by_cases hab : f a.succ = f b.succ <;>
        simp [inversion, hga, hgb, hab, CharTwo.add_self_eq_zero]
    · have hab : f a.succ ≠ f b.succ := fun h => hgb (h ▸ hga)
      simp [inversion, hga, hgb, hab]
  rw [hv, hv]
  refine pairSum_congr_parityVec (fun a b => ?_) (fun a => by simp [hval]) h
  simp only [hval, ne_comm (a := f b.succ)]
  by_cases hab : f a.succ = f b.succ
  · simp [hab]
  have hne : a ≠ b := fun h => hab (congrArg (fun c => f (Fin.succ c)) h)
  rcases lt_or_gt_of_ne hne with h1 | h1 <;> rcases lt_or_gt_of_ne hab with h2 | h2 <;>
    simp [h1, h1.not_gt, h2, h2.not_gt, and_left_comm (a := g (f b.succ) = t.succ),
      CharTwo.add_self_eq_zero]

/-- Recolouring on morphisms: the summed signs, corrected by the inversions of both words. -/
def pushHom (f : Fin (m + 1) → Fin (k + 1)) {w w' : SignWord m} (e : w ⟶ w') :
    w.recolour f ⟶ w'.recolour f :=
  { sign := gammaPush f (Hom.sign e) + (w.inversions f + w'.inversions f)
    parity := by rw [parityVec_recolour, parityVec_recolour, e.parity] }

/-- The recolouring functor of a map of pointed sets. -/
def push (f : Fin (m + 1) → Fin (k + 1)) : SignWord m ⥤ SignWord k where
  obj := recolour f
  map := pushHom f
  map_id w := hom_ext <| by
    funext d
    simp [pushHom, gammaPush, sign_id, CharTwo.add_self_eq_zero]
  map_comp {w w' w''} e e' := hom_ext <| by
    funext d
    simp only [pushHom, sign_comp, Pi.add_apply]
    rw [show gammaPush f (Hom.sign e + Hom.sign e') = gammaPush f (Hom.sign e) +
      gammaPush f (Hom.sign e') from funext fun _ => by
        simp [gammaPush, ← Finset.sum_add_distrib, ite_add_ite]]
    simp only [Pi.add_apply]
    rw [← add_zero (gammaPush f e.sign d + gammaPush f e'.sign d +
        (w.inversions f d + w''.inversions f d)),
      ← CharTwo.add_self_eq_zero (w'.inversions f d)]
    abel

/-- Transporting a morphism along equalities of words keeps its signs. -/
theorem sign_conj {u v u' v' : SignWord m} (h : u = u') (h' : v' = v) (e : u' ⟶ v') :
    Hom.sign (eqToHom h ≫ e ≫ eqToHom h') = Hom.sign e := by
  subst h h'
  simp

/-- Recolouring along the identity is the identity functor. -/
theorem push_id : push (id : Fin (m + 1) → Fin (m + 1)) = 𝟭 (SignWord m) :=
  CategoryTheory.Functor.ext recolour_id fun w w' e => hom_ext <| by
    refine Eq.trans ?_ (sign_conj _ _ _).symm
    simp [push, pushHom, gammaPush_id, inversions_id]

/-- Recolouring in two steps is recolouring along the composite. -/
theorem push_comp (f : Fin (m + 1) → Fin (k + 1)) (g : Fin (k + 1) → Fin (l + 1))
    (hg : g 0 = 0) : push (g ∘ f) = push f ⋙ push g :=
  CategoryTheory.Functor.ext (fun w => (recolour_comp f g hg w).symm) fun w w' e => hom_ext <| by
    funext t
    have h := CharTwo.add_eq_zero.2 (inversions_comp_congr f g hg e.parity t)
    refine Eq.trans ?_ (congrFun (sign_conj _ _ _).symm t)
    simp only [push, pushHom, Functor.comp_map, Pi.add_apply]
    rw [← gammaPush_comp f g hg, show gammaPush g (gammaPush f (Hom.sign e) +
      (w.inversions f + w'.inversions f)) = gammaPush g (gammaPush f (Hom.sign e)) +
        (gammaPush g (w.inversions f) + gammaPush g (w'.inversions f)) from funext fun _ => by
          simp [gammaPush, ← Finset.sum_add_distrib, ite_add_ite]]
    simp only [Pi.add_apply]
    refine CharTwo.add_eq_zero.1 (Eq.trans ?_ h)
    generalize gammaPush g (gammaPush f (Hom.sign e)) t = A
    have hA := CharTwo.add_self_eq_zero A
    rw [← add_zero (_ + _ + _ + (_ + _ + _)), ← hA]
    simp only [recolour]
    abel

end SignWord

/-- The sign Picard groupoid as a functor on Segal's category. -/
def signGammaCat : SegalGamma ⥤ Cat.{0, 0} where
  obj m := Cat.of (SignWord m)
  map f := (SignWord.push f.hom.toFun).toCatHom
  map_id _ := congrArg Functor.toCatHom SignWord.push_id
  map_comp f g :=
    congrArg Functor.toCatHom (SignWord.push_comp f.hom.toFun g.hom.toFun g.hom.map_point)

namespace SignWord

/-- The map to one colour that keeps the colour `β`. -/
theorem segalMorphism_succ (m : ℕ) (β c : Fin m) :
    (SegalGamma.segalMorphism m β).hom.toFun c.succ = 1 ↔ c = β := by
  show (if (c.succ : ℕ) = β.succ.val then (1 : Fin 2) else 0) = 1 ↔ _
  by_cases h : c = β <;> simp [h, Fin.val_inj]

/-- The Segal functor of the sign groupoids. -/
abbrev segal (m : ℕ) : SignWord m ⥤ (Fin m → SignWord 1) :=
  Functor.pi' fun β : Fin m => push (SegalGamma.segalMorphism m β).hom.toFun

/-- A word under a Segal morphism has no inversion. -/
theorem inversions_segalMorphism (m : ℕ) (β : Fin m) (w : SignWord m) :
    w.inversions (SegalGamma.segalMorphism m β).hom.toFun = 0 := by
  funext d
  obtain rfl := Fin.fin_one_eq_zero d
  exact pairSum_eq_zero fun a _ b _ => if_neg fun h => by
    obtain rfl := (segalMorphism_succ m β a).1 h.1
    obtain rfl := (segalMorphism_succ m a b).1 h.2.1
    exact lt_irrefl _ h.2.2

/-- Under a Segal morphism the sign of the colour is kept. -/
theorem sign_push_segalMorphism (m : ℕ) (β : Fin m) {w w' : SignWord m} (e : w ⟶ w') :
    Hom.sign ((push (SegalGamma.segalMorphism m β).hom.toFun).map e) 0 = Hom.sign e β := by
  simp [push, pushHom, inversions_segalMorphism, gammaPush_segalMorphism]

/-- The parity of a colour is that of the word under its Segal morphism. -/
theorem parityVec_segalMorphism (m : ℕ) (β : Fin m) (w : SignWord m) :
    parityVec (w.recolour (SegalGamma.segalMorphism m β).hom.toFun).letters 0 =
      parityVec w.letters β := by
  simp [parityVec_recolour, gammaPush_segalMorphism]

/-- The Segal functors of the sign groupoids are equivalences. -/
theorem isEquivalence_segal (m : ℕ) : (segal m).IsEquivalence where
  faithful := ⟨fun {w w'} e e' h => hom_ext <| funext fun β => by
    rw [← sign_push_segalMorphism m β e, ← sign_push_segalMorphism m β e']
    exact congrFun (congrArg Hom.sign (congrFun h β)) 0⟩
  full := ⟨fun {w w'} φ => by
    let e : w ⟶ w' :=
      { sign := fun β => Hom.sign (φ β) 0
        parity := funext fun β => by
          rw [← parityVec_segalMorphism m β w, ← parityVec_segalMorphism m β w']
          exact congrFun (Hom.parity (φ β)) 0 }
    refine ⟨e, funext fun β => hom_ext <| funext fun d => ?_⟩
    obtain rfl := Fin.fin_one_eq_zero d
    exact sign_push_segalMorphism m β e⟩
  essSurj := ⟨fun Y => by
    let w : SignWord m :=
      ⟨(List.finRange m).filter fun c => parityVec (Y c).letters 0 = 1⟩
    refine ⟨w, ⟨Pi.isoMk fun β => (Groupoid.isoEquivHom _ _).symm
      { sign := 0, parity := funext fun d => ?_ }⟩⟩
    obtain rfl := Fin.fin_one_eq_zero d
    refine (parityVec_segalMorphism m β w).trans ?_
    have hz : ∀ x : ZMod 2, (if x = 1 then 1 else 0) = x := by decide
    rw [parityVec, ← List.sum_toFinset _ ((List.nodup_finRange m).filter _)]
    simp [hz]⟩

end SignWord

end CobordismGeneral
