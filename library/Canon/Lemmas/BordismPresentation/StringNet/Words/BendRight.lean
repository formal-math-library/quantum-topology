import Canon.Lemmas.BordismPresentation.StringNet.Words.Glue

/-!
# Bending the last legs of a value

A value with the legs `B ++ Z` becomes a morphism from the opposite of `Z` to `B` when its last
legs are bent to the right.  Two values glued along a word then act one after the other, each on
its part of the word.

## Main definitions and results

* `LetterPairing.bendRight`, `LetterPairing.unbendRight`: bending the last legs and its inverse.
* `LetterPairing.bend_turn_eq_bendRight`: it is bending the first legs of the turned value.
* `LetterPairing.bendRight_glue_right`, `LetterPairing.bendRight_glue_left`: glued values.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι}

namespace LetterPairing

variable (P : LetterPairing o flip)

/-- A value with the legs `B ++ Z` as a morphism from the opposite `A` of `Z` to `B`. -/
def bendRight (B Z : List ι) {A L : List ι} (hA : A = revFlip flip Z) (h : L = B ++ Z)
    (c : listObj o [] ⟶ listObj o L) : listObj o A ⟶ listObj o B :=
  inWord (L' := L ++ A) [] A (by simp) (by simp) c ≫
    inWord B [] (by simp [h, hA]) (by simp) (P.cap Z)

/-- Bending along equal words. -/
theorem bendRight_congr {B B' Z Z' A A' L : List ι} (eB : B = B') (eZ : Z = Z') (eA : A = A')
    (hA : A = revFlip flip Z) (h : L = B ++ Z) (hA' : A' = revFlip flip Z') (h' : L = B' ++ Z')
    (c : listObj o [] ⟶ listObj o L) :
    P.bendRight B Z hA h c =
      (castIso o eA).hom ≫ P.bendRight B' Z' hA' h' c ≫ (castIso o eB.symm).hom := by
  subst eB eZ eA
  simp

/-- Bending the last legs is natural in the other legs. -/
theorem bendRight_comp {B B' Z A L L' U W W' Y Y' : List ι} (hA : A = revFlip flip Z)
    (h : L = B ++ Z) (h' : L' = B' ++ Z) (k : L = U ++ (Y ++ W')) (k' : L' = U ++ (Y' ++ W'))
    (eW : W' = W ++ Z) (l : B = U ++ (Y ++ W)) (l' : B' = U ++ (Y' ++ W))
    (c : listObj o [] ⟶ listObj o L) (g : listObj o Y ⟶ listObj o Y') :
    P.bendRight B' Z hA h' (c ≫ inWord U W' k k' g) =
      P.bendRight B Z hA h c ≫ inWord U W l l' g := by
  simp only [bendRight, inWord_of_comp, inWord_nest, Category.assoc]
  rw [inWord_swap (U := [] ++ U) (W := []) W (by simp [l']) (by simp [eW, hA])]
  congr 1
  refine inWord_comp_congr (o := o) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;> simp [l]

/-- Bending two words in turn: the last one first, then the one before it. -/
theorem bendRight_append {B Y Z A A' L : List ι} (hA : A = revFlip flip (Y ++ Z))
    (h : L = B ++ (Y ++ Z)) (hA' : A' = revFlip flip Z) (h' : L = (B ++ Y) ++ Z)
    (k : A = [] ++ (A' ++ revFlip flip Y)) (k' : B = B ++ ([] ++ []))
    (c : listObj o [] ⟶ listObj o L) :
    P.bendRight B (Y ++ Z) hA h c =
      inWord (L' := B ++ ((Y ++ revFlip flip Y) ++ [])) [] (revFlip flip Y) k (by simp)
          (P.bendRight (B ++ Y) Z hA' h' c) ≫
        inWord B [] rfl k' (P.cap Y) := by
  simp only [bendRight, P.cap_append Y Z (by simp) (by simp), inWord_of_comp, inWord_nest,
    Category.assoc]
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))) <;>
      simp [k, hA']

/-- The value of a morphism from the opposite of `Z` to `B`: parallel strands followed by it. -/
def unbendRight {A B : List ι} (Z : List ι) {L : List ι} (hA : A = revFlip flip Z) (h : L = B ++ Z)
    (f : listObj o A ⟶ listObj o B) : listObj o [] ⟶ listObj o L :=
  P.cup Z ≫ inWord [] Z (by simp [hA]) h f

/-- Bending the last legs undoes unbending them. -/
theorem bendRight_unbendRight {A B Z L : List ι} (hA : A = revFlip flip Z) (h : L = B ++ Z)
    (f : listObj o A ⟶ listObj o B) :
    P.bendRight B Z hA h (P.unbendRight Z hA h f) = f := by
  subst hA
  rw [unbendRight, P.bendRight_comp (B := revFlip flip Z) rfl rfl h (by simp) h (W := [])
    (by simp) (by simp) (by simp), bendRight, P.zag_word Z _ _ _ _, Category.id_comp, inWord_whole]
  simp

/-- Unbending the last legs undoes bending them. -/
theorem unbendRight_bendRight {A B Z L : List ι} (hA : A = revFlip flip Z) (h : L = B ++ Z)
    (c : listObj o [] ⟶ listObj o L) : P.unbendRight Z hA h (P.bendRight B Z hA h c) = c := by
  subst hA
  simp only [unbendRight, bendRight, inWord_of_comp, inWord_nest]
  have e := (inWord_exchange_values (L := L ++ revFlip flip Z ++ Z) (by simp) (by simp) (by simp)
    (by simp) c (P.cup Z)).symm
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans ?_
  rw [Category.assoc, inWord_lift B [] (P.zig_word Z (L := Z ++ ((revFlip flip Z ++ Z) ++ []))
      (by simp) rfl (by simp) (by simp)) (by simp [h]) (by simp) (by simp) (by simp), castIso_refl,
    Iso.refl_hom, Category.comp_id]

/-- A value turned and bent from the left is the value bent from the right. -/
theorem bend_turn_eq_bendRight (hP : P.IsCyclic) {X X' V L L' : List ι} (hX : X' = revFlip flip X)
    (h : L = V ++ X') (h' : L' = X' ++ V) (k : L' = revFlip flip X ++ V)
    (hA : X = revFlip flip X') (c : listObj o [] ⟶ listObj o L) :
    P.bend X k (P.turn V X' h h' c) = P.bendRight V X' hA h c := by
  subst hX
  rw [← P.bend_turn k h (by simp) (by simp) (by simp [h, P.revFlip_revFlip']) (by simp), hP]
  refine inWord_comp_congr (o := o) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;> simp

/-- Two values glued along a word on the right of the first: bent, the first acts and then the
second. -/
theorem bendRight_glue_right {B X T D t t' E X' A A₁ A₂ L₁ L₂ M N : List ι}
    (h₁ : L₁ = B ++ (X ++ T)) (h₂ : L₂ = E ++ X') (hE : E = D ++ t) (k : M = B ++ (E ++ T))
    (hX : X = revFlip flip X') (hA : A = revFlip flip (t ++ T)) (hM : M = (B ++ D) ++ (t ++ T))
    (hA₁ : A₁ = revFlip flip T) (h₁' : L₁ = (B ++ X) ++ T) (hA₂ : A₂ = revFlip flip (t ++ X'))
    (h₂' : L₂ = D ++ (t ++ X')) (ht : t' = revFlip flip t) (l : A = [] ++ (A₁ ++ t'))
    (l' : N = [] ++ ((B ++ X) ++ t')) (m : N = B ++ (A₂ ++ [])) (m' : B ++ D = B ++ (D ++ []))
    (c₁ : listObj o [] ⟶ listObj o L₁) (c₂ : listObj o [] ⟶ listObj o L₂) :
    P.bendRight (B ++ D) (t ++ T) hA hM
        (c₁ ≫ inWord B T h₁ k (P.bendRight E X' hX h₂ c₂)) =
      inWord [] t' l l' (P.bendRight (B ++ X) T hA₁ h₁' c₁) ≫
        inWord B [] m m' (P.bendRight D (t ++ X') hA₂ h₂' c₂) := by
  subst ht hE
  rw [P.bendRight_append hA hM hA₁ (by simp [hM]) (by simp [l]) (by simp),
    P.bendRight_append hA₂ h₂' hX (by simp [h₂]) (by simp [hA₂, hX]) (by simp),
    P.bendRight_comp (W := []) hA₁ h₁' (by simp [k]) h₁ k (by simp) (by simp) (by simp)]
  simp only [inWord_of_comp, inWord_nest, Category.assoc]
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))) <;>
      simp [l']

/-- Two values glued along a word on the left of the second: bent, the second acts and then the
first. -/
theorem bendRight_glue_left {B X T T' D t X' A A₁ A₂ L₁ L₂ M N : List ι}
    (h₁ : L₁ = B ++ (X ++ T)) (h₂ : L₂ = revFlip flip X ++ (D ++ t)) (k : M = B ++ ((D ++ t) ++ T))
    (hA : A = revFlip flip (t ++ T)) (hM : M = (B ++ D) ++ (t ++ T))
    (hA₁ : A₁ = revFlip flip (X ++ T)) (hA₂ : A₂ = revFlip flip t) (hX : X' = revFlip flip X)
    (h₂' : L₂ = (X' ++ D) ++ t) (hT : T' = revFlip flip T) (l : A = T' ++ (A₂ ++ []))
    (l' : N = T' ++ ((X' ++ D) ++ [])) (m : N = [] ++ (A₁ ++ D)) (m' : B ++ D = [] ++ (B ++ D))
    (c₁ : listObj o [] ⟶ listObj o L₁) (c₂ : listObj o [] ⟶ listObj o L₂) :
    P.bendRight (B ++ D) (t ++ T) hA hM (c₁ ≫ inWord B T h₁ k (P.bend X h₂ c₂)) =
      inWord T' [] l l' (P.bendRight (X' ++ D) t hA₂ h₂' c₂) ≫
        inWord [] D m m' (P.bendRight B (X ++ T) hA₁ h₁ c₁) := by
  subst hA₂ hX hT
  rw [P.bendRight_append hA hM (A' := revFlip flip T) rfl (by simp [hM]) (by simp [l]) (by simp),
    P.bendRight_append hA₁ h₁ (A' := revFlip flip T) rfl (by simp [h₁]) (by simp [hA₁]) (by simp),
    P.bendRight_comp (W := []) rfl (B := B ++ X) (by simp [h₁]) (by simp [k]) h₁ k (by simp)
      (by simp) (by simp)]
  generalize P.bendRight (B ++ X) T _ _ c₁ = d
  simp only [bendRight, bend, inWord_of_comp, inWord_nest, Category.assoc]
  rw [inWord_swap (g := P.cap t) (f := P.cap X) (M := D) (eU := by simp) (eW := by simp),
    inWord_swap'_assoc (g := P.cap t) (f := d) (M := revFlip flip X ++ D) (eU := by simp)
      (eW := by simp),
    inWord_swap'_assoc (g := c₂) (f := d) (M := []) (eU := by simp) (eW := by simp [h₂])]
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)))) <;> simp [l, h₂]

/-- Bending parallel strands gives the identity. -/
theorem bendRight_cup {A Z L : List ι} (hA : A = revFlip flip Z) (h : L = A ++ Z)
    (k : revFlip flip Z ++ Z = L) :
    P.bendRight A Z hA h (P.cup Z ≫ (castIso o k).hom) = 𝟙 _ := by
  subst hA k
  rw [castIso_refl, Iso.refl_hom, Category.comp_id]
  exact P.zag_word Z _ _ _ _

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- Bending the last legs is additive. -/
theorem bendRight_add (B Z : List ι) {A L : List ι} (hA : A = revFlip flip Z) (h : L = B ++ Z)
    (c c' : listObj o [] ⟶ listObj o L) :
    P.bendRight B Z hA h (c + c') = P.bendRight B Z hA h c + P.bendRight B Z hA h c' := by
  rw [bendRight, bendRight, bendRight, inWord_add, Preadditive.add_comp]

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Bending the last legs is homogeneous. -/
theorem bendRight_smul (B Z : List ι) {A L : List ι} (hA : A = revFlip flip Z) (h : L = B ++ Z)
    (x : k) (c : listObj o [] ⟶ listObj o L) :
    P.bendRight B Z hA h (x • c) = x • P.bendRight B Z hA h c := by
  rw [bendRight, bendRight, inWord_smul, Linear.smul_comp]

end Linear

end LetterPairing

end BordismPresentation.StringNets
