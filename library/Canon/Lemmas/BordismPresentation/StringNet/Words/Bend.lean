import Canon.Lemmas.BordismPresentation.StringNet.Words.Cups

/-!
# Bending and rotating values on words

With the nested cups and caps of a letter pairing a value with the legs `revFlip X ++ V` becomes a
morphism from the word `X` to the word `V`, and a value is rotated by bending its first legs.
Gluing two values along a word is following one by the bent other.

## Main results

* `LetterPairing.bend_comp`, `LetterPairing.bend_cup`, `LetterPairing.unbend_bend`.
* `LetterPairing.bend_append`: bending a concatenation is bending in two steps.
* `LetterPairing.turn_comp`, `LetterPairing.turn_append`: rotation is natural and composes.
* `LetterPairing.bend_turn`: bending from the other side of a rotated value.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι}

namespace LetterPairing

variable (P : LetterPairing o flip)

/-- A value with the legs `revFlip X ++ V` as a morphism from `X` to `V`. -/
def bend (X : List ι) {V L : List ι} (h : L = revFlip flip X ++ V)
    (b : listObj o [] ⟶ listObj o L) : listObj o X ⟶ listObj o V :=
  inWord (L' := X ++ (L ++ [])) X [] (by simp) rfl b ≫
    inWord [] V (by simp [h]) (by simp) (P.cap X)

/-- The value of a morphism between two words: parallel strands followed by it. -/
def unbend {X V : List ι} (f : listObj o X ⟶ listObj o V) :
    listObj o [] ⟶ listObj o (revFlip flip X ++ V) :=
  P.cup X ≫ inWord (revFlip flip X) [] (by simp) (by simp) f

/-- The first legs of a value carried round to the end. -/
def turn (U V : List ι) {L L' : List ι} (h : L = U ++ V) (h' : L' = V ++ U)
    (a : listObj o [] ⟶ listObj o L) : listObj o [] ⟶ listObj o L' :=
  P.cup U ≫ inWord [] U (by simp) h'
    (P.bend (revFlip flip U) (h.trans (by rw [P.revFlip_revFlip'])) a)

/-- Bending along an equal word. -/
theorem bend_congr {X X' V L : List ι} (e : X = X') (h : L = revFlip flip X ++ V)
    (h' : L = revFlip flip X' ++ V) (b : listObj o [] ⟶ listObj o L) :
    P.bend X h b = (castIso o e).hom ≫ P.bend X' h' b := by
  subst e
  simp

/-- Bending a transported value. -/
theorem bend_castIso {X V L L' : List ι} (e : L = L') (h : L' = revFlip flip X ++ V)
    (b : listObj o [] ⟶ listObj o L) :
    P.bend X h (b ≫ (castIso o e).hom) = P.bend X (e.trans h) b := by
  subst e
  simp

/-- Bending onto an equal word. -/
theorem bend_target {X V V' L : List ι} (e : V = V') {b : listObj o [] ⟶ listObj o L}
    (h : L = revFlip flip X ++ V) (h' : L = revFlip flip X ++ V') :
    P.bend X h b = P.bend X h' b ≫ (castIso o e.symm).hom := by
  subst e
  simp

/-- Bending is natural in the legs that are not bent. -/
theorem bend_comp {X V V' L L' A Y Y' U W : List ι} (h : L = revFlip flip X ++ V)
    (h' : L' = revFlip flip X ++ V') (eA : A = revFlip flip X ++ U) (k : L = A ++ (Y ++ W))
    (k' : L' = A ++ (Y' ++ W)) (l : V = U ++ (Y ++ W)) (l' : V' = U ++ (Y' ++ W))
    (b : listObj o [] ⟶ listObj o L) (g : listObj o Y ⟶ listObj o Y') :
    P.bend X h' (b ≫ inWord A W k k' g) = P.bend X h b ≫ inWord U W l l' g := by
  simp only [bend, inWord_of_comp, inWord_nest, Category.assoc]
  rw [inWord_swap' (U := []) (W := W ++ []) U (by simp [eA]) (by simp [l'])]
  congr 1
  refine inWord_comp_congr (o := o) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;> simp [l]

/-- Bending parallel strands gives the identity. -/
theorem bend_cup (X : List ι) (h : revFlip flip X ++ X = revFlip flip X ++ X) :
    P.bend X h (P.cup X) = 𝟙 _ :=
  P.zig_word X _ _ _ _

/-- Bending parallel strands along an equal word. -/
theorem bend_cup' {X X' : List ι} (e : X' = X)
    (h : revFlip flip X ++ X = revFlip flip X' ++ X) :
    P.bend X' h (P.cup X) = (castIso o e).hom := by
  subst e
  simp [bend_cup]

/-- Bending undoes unbending. -/
theorem bend_unbend {X V : List ι} (h : revFlip flip X ++ V = revFlip flip X ++ V)
    (f : listObj o X ⟶ listObj o V) : P.bend X h (P.unbend f) = f := by
  rw [unbend, P.bend_comp rfl h (U := []) (A := revFlip flip X) (by simp) _ _ (by simp) (by simp),
    bend_cup]
  simp [inWord_whole]

/-- Unbending undoes bending. -/
theorem unbend_bend {X V L : List ι} (h : L = revFlip flip X ++ V)
    (b : listObj o [] ⟶ listObj o L) : P.unbend (P.bend X h b) = b ≫ (castIso o h).hom := by
  subst h
  simp only [unbend, bend, inWord_of_comp, inWord_nest, castIso_refl, Iso.refl_hom,
    Category.comp_id]
  rw [inWord_swap_values_assoc (eU := by simp) (eW := by simp),
    inWord_lift [] V (P.zag_word X (L := [] ++ ((revFlip flip X ++ X) ++ revFlip flip X))
      (by simp) rfl (by simp) (by simp)) (by simp) (by simp) (by simp) (by simp), castIso_refl,
    Iso.refl_hom, Category.comp_id]

/-- Bending a concatenation: the second word first, then the first. -/
theorem bend_append {X Y V L : List ι} (h : L = revFlip flip (X ++ Y) ++ V)
    (hY : L = revFlip flip Y ++ (revFlip flip X ++ V))
    (k : X ++ Y = X ++ (Y ++ [])) (l : V = [] ++ ([] ++ V))
    (m : X ++ (revFlip flip X ++ V) = [] ++ ((X ++ revFlip flip X) ++ V))
    (m' : X ++ (revFlip flip X ++ V) = X ++ ((revFlip flip X ++ V) ++ []))
    (b : listObj o [] ⟶ listObj o L) :
    P.bend (X ++ Y) h b = inWord X [] k m' (P.bend Y hY b) ≫ inWord [] V m l (P.cap X) := by
  simp only [bend, P.cap_append X Y (by simp) (by simp), inWord_of_comp, inWord_nest,
    Category.assoc]
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))) <;> simp

/-- Bending no legs changes nothing. -/
theorem bend_nil {V L : List ι} (h : L = revFlip flip [] ++ V) (b : listObj o [] ⟶ listObj o L) :
    P.bend [] h b = b ≫ (castIso o h).hom := by
  obtain rfl : L = V := h
  change inWord (L' := [] ++ (L ++ [])) [] [] rfl rfl b ≫
    inWord (X := []) (Y := []) [] L (by simp) (by simp) (𝟙 _) = b ≫ 𝟙 _
  rw [inWord_id, inWord_whole]
  simp

/-- Rotation is natural in the legs that stay. -/
theorem turn_comp {U V V' L L' M M' A B Y Y' T W : List ι} (h : L = U ++ V) (h' : L' = V ++ U)
    (e : M = U ++ V') (e' : M' = V' ++ U) (k : L = A ++ (Y ++ W)) (k' : M = A ++ (Y' ++ W))
    (eA : A = U ++ T) (l : L' = T ++ (Y ++ B)) (l' : M' = T ++ (Y' ++ B)) (eB : B = W ++ U)
    (lV : V = T ++ (Y ++ W)) (lV' : V' = T ++ (Y' ++ W))
    (a : listObj o [] ⟶ listObj o L) (g : listObj o Y ⟶ listObj o Y') :
    P.turn U V' e e' (a ≫ inWord A W k k' g) = P.turn U V h h' a ≫ inWord T B l l' g := by
  subst eB
  unfold turn
  rw [P.bend_comp (X := revFlip flip U) _ _ (U := T) (A := A) (by rw [eA, P.revFlip_revFlip'])
      k k' lV lV', inWord_of_comp, inWord_nest, Category.assoc]
  congr 1
  refine inWord_comp_congr (o := o) _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _ _ _ <;> simp [h']

/-- Rotating no legs changes nothing. -/
theorem turn_nil (V : List ι) {L L' : List ι} (h : L = [] ++ V) (h' : L' = V ++ [])
    (a : listObj o [] ⟶ listObj o L) :
    P.turn [] V h h' a = a ≫ (castIso o (show L = L' by simp [h, h'])).hom := by
  have e' : L = V := h
  subst e'
  have e : ∀ hb : L = revFlip flip (revFlip flip []) ++ L,
      P.bend (revFlip flip []) hb a = a ≫ (castIso o hb).hom := fun hb => P.bend_nil hb a
  unfold turn
  rw [e]
  erw [Category.id_comp, inWord_whole]
  simp

/-- A rotated value transported to an equal word. -/
theorem turn_castIso {U V L L' M : List ι} (h : L = U ++ V) (e : L' = M) (h' : L' = V ++ U)
    (h'' : M = V ++ U) (a : listObj o [] ⟶ listObj o L) :
    P.turn U V h h' a ≫ (castIso o e).hom = P.turn U V h h'' a := by
  subst e
  simp

/-- Bending a rotated value. -/
theorem bend_comp_left {X A U S W L : List ι} (c : listObj o [] ⟶ listObj o (A ++ U))
    (f : listObj o A ⟶ listObj o S) (eS : S = revFlip flip X ++ W) (k : A ++ U = [] ++ (A ++ U))
    (k' : L = [] ++ (S ++ U)) (h : L = revFlip flip X ++ (W ++ U)) (a : X = X ++ ([] ++ []))
    (b : X ++ A = X ++ (A ++ [])) (b' : X ++ S = X ++ (S ++ []))
    (c₁ : X ++ (A ++ U) = X ++ ((A ++ U) ++ [])) (d : X ++ S = [] ++ ((X ++ revFlip flip X) ++ W))
    (d' : W = [] ++ ([] ++ W)) (l : X ++ (A ++ U) = [] ++ ((X ++ A) ++ U))
    (l' : W ++ U = [] ++ (W ++ U)) :
    P.bend X h (c ≫ inWord [] U k k' f) = inWord X [] a c₁ c ≫
      inWord [] U l l' (inWord X [] b b' f ≫ inWord [] W d d' (P.cap X)) := by
  simp only [bend, inWord_of_comp, inWord_nest, Category.assoc]
  subst h eS
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))) <;> simp

/-- Rotating a concatenation is rotating the first word and then the second. -/
theorem turn_append {U V W L L' L'' : List ι} (h : L = U ++ (V ++ W)) (h' : L' = (V ++ W) ++ U)
    (k : L' = V ++ (W ++ U)) (k' : L'' = (W ++ U) ++ V) (g : L = (U ++ V) ++ W)
    (g' : L'' = W ++ (U ++ V)) (a : listObj o [] ⟶ listObj o L) :
    P.turn V (W ++ U) k k' (P.turn U (V ++ W) h h' a) = P.turn (U ++ V) W g g' a := by
  have eR : revFlip flip (U ++ V) = revFlip flip V ++ revFlip flip U := revFlip_append flip U V
  have eV : V ++ W = revFlip flip (revFlip flip V) ++ W := by rw [P.revFlip_revFlip']
  unfold turn
  rw [P.bend_comp_left (W := W) _ _ eV (by simp) _ _ (by simp) (by simp) (by simp) (by simp)
      (by simp [P.revFlip_revFlip']) (by simp) (by simp) (by simp),
    P.cup_append U V (by simp) (by simp [eR]),
    P.bend_congr eR _ (by rw [revFlip_append, P.revFlip_revFlip', P.revFlip_revFlip', g]),
    P.bend_append _ (by rw [P.revFlip_revFlip', P.revFlip_revFlip', g]; simp) (by simp) (by simp)
      (by simp) (by simp) _,
    P.bend_target eV (b := a) _ (by rw [P.revFlip_revFlip', P.revFlip_revFlip', g]; simp)]
  simp only [inWord_of_comp, inWord_nest, inWord_castIso, Category.assoc,
    castIso_comp_inWord_assoc, castIso_comp_inWord]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))) <;>
      simp [k', P.revFlip_revFlip']

/-- A rotated value bent from the other side is the value bent from the first side. -/
theorem bend_turn {X V L L' : List ι} (h : L = revFlip flip X ++ V)
    (h' : L' = V ++ revFlip flip X) (a₁ : X = [] ++ ([] ++ X))
    (a₂ : L' ++ X = [] ++ (L' ++ X))
    (b₁ : L' ++ X = V ++ ((revFlip flip X ++ revFlip flip (revFlip flip X)) ++ []))
    (b₂ : V = V ++ ([] ++ [])) (b : listObj o [] ⟶ listObj o L) :
    inWord [] X a₁ a₂ (P.turn (revFlip flip X) V h h' b) ≫
      inWord V [] b₁ b₂ (P.cap (revFlip flip X)) = P.bend X h b := by
  unfold turn
  rw [inWord_of_comp, inWord_nest, Category.assoc,
    inWord_swap _ _ [] (by simp) (by simp [P.revFlip_revFlip']),
    inWord_lift_assoc [] [] (P.zag_word (revFlip flip X)
      (L := [] ++ ((revFlip flip (revFlip flip X) ++ revFlip flip X) ++
        revFlip flip (revFlip flip X))) (by simp) rfl (by simp) (by simp))
      (by simp) (by simp [P.revFlip_revFlip']) (by simp) (by simp),
    castIso_comp_inWord,
    P.bend_congr (P.revFlip_revFlip' X) _ h]
  simp [inWord_whole]

end LetterPairing

end BordismPresentation.StringNets
