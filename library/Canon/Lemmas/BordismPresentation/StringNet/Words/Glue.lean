import Canon.Lemmas.BordismPresentation.StringNet.Words.Bend
import Canon.Lemmas.BordismPresentation.StringNet.Calculus

/-!
# The calculus of values of words of paired letters

When a full turn of every value is the identity, bending along words satisfies the laws of
`GlueCalculus`.

## Main definitions and results

* `LetterPairing.ops`: rotation, composition along a word and parallel strands.
* `LetterPairing.IsCyclic`: a full turn of every value is the identity.
* `LetterPairing.turn_comp_left`: rotation is natural in the legs that are carried round.
* `LetterPairing.calculus`: the laws.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι}

namespace LetterPairing

variable (P : LetterPairing o flip)

/-- Turning the legs back after turning them gives the value. -/
def IsCyclic : Prop :=
  ∀ (U V : List ι) {L L' : List ι} (h : L = U ++ V) (h' : L' = V ++ U)
    (a : listObj o [] ⟶ listObj o L), P.turn V U h' h (P.turn U V h h' a) = a

/-- The operations on values: rotation, composition along a word and parallel strands. -/
def ops : GlueOps.{w, v} ι where
  flip := flip
  Val L := listObj o [] ⟶ listObj o L
  rot U V a := P.turn U V rfl rfl a
  glue U X V a b := a ≫ inWord U [] (by simp) (by simp) (P.bend X rfl b)
  idv := P.cup

/-- A value for an equal word is the transported value. -/
theorem ops_cast {L L' : List ι} (h : L = L') (a : P.ops.Val L) :
    P.ops.cast h a = (show listObj o [] ⟶ listObj o L from a) ≫ (castIso o h).hom := by
  subst h
  exact (Category.comp_id _).symm

/-- Turning a transported value. -/
theorem turn_castIso_left {U V L L' M : List ι} (e : M = L) (h : L = U ++ V) (h' : L' = V ++ U)
    (a : listObj o [] ⟶ listObj o M) :
    P.turn U V h h' (a ≫ (castIso o e).hom) = P.turn U V (e.trans h) h' a := by
  subst e
  simp

variable {P}

/-- Rotation is natural in the legs that are carried round. -/
theorem turn_comp_left (hP : P.IsCyclic) {U U' V L M L' M' A B Y Y' S W : List ι}
    (h : L = U ++ V) (h' : L' = V ++ U) (e : M = U' ++ V) (e' : M' = V ++ U')
    (k : L = A ++ (Y ++ W)) (k' : M = A ++ (Y' ++ W)) (eW : W = S ++ V)
    (l : L' = B ++ (Y ++ S)) (l' : M' = B ++ (Y' ++ S)) (eB : B = V ++ A)
    (lU : U = A ++ (Y ++ S)) (lU' : U' = A ++ (Y' ++ S)) (a : listObj o [] ⟶ listObj o L)
    (g : listObj o Y ⟶ listObj o Y') :
    P.turn U' V e e' (a ≫ inWord A W k k' g) = P.turn U V h h' a ≫ inWord B S l l' g := by
  have key := P.turn_comp h' h e' e l l' eB k k' eW lU lU' (P.turn U V h h' a) g
  rw [hP U V h h' a] at key
  rw [← key, hP V U' e' e]

/-- A value glued along no legs is placed beside the other. -/
theorem bend_nil_inWord {V L U M : List ι} (h : L = revFlip flip [] ++ V) (k : U = U ++ ([] ++ []))
    (k' : M = U ++ (V ++ [])) (k'' : M = U ++ (L ++ [])) (b : listObj o [] ⟶ listObj o L) :
    inWord U [] k k' (P.bend [] h b) = inWord U [] k k'' b := by
  have e : L = V := h
  subst e
  rw [bend_nil]
  exact congrArg (inWord U [] k k') (Category.comp_id b)

variable (P)

/-- The composite along a word of a value and parallel strands is the value. -/
theorem glue_idv (U X : List ι) (a : listObj o [] ⟶ listObj o (U ++ X)) :
    P.ops.glue U X X a (P.ops.idv X) = a := by
  change a ≫ inWord U [] _ _ (P.bend X rfl (P.cup X)) = a
  rw [bend_cup, inWord_id_self, Category.comp_id]

variable {P}

/-- Parallel strands of a concatenation. -/
theorem idv_append (hP : P.IsCyclic) (X Y : List ι) {L L' : List ι}
    (h : revFlip flip Y ++ Y = revFlip flip Y ++ Y)
    (k : revFlip flip X ++ X = (revFlip flip X ++ X) ++ ([] ++ []))
    (k' : L = (revFlip flip X ++ X) ++ ((Y ++ revFlip flip Y) ++ []))
    (e : L = (revFlip flip X ++ (X ++ Y)) ++ revFlip flip Y)
    (e' : L' = revFlip flip Y ++ (revFlip flip X ++ (X ++ Y)))
    (c : L' = revFlip flip (X ++ Y) ++ (X ++ Y)) :
    P.cup (X ++ Y) = P.turn (revFlip flip X ++ (X ++ Y)) (revFlip flip Y) e e'
      (P.cup X ≫ inWord (revFlip flip X ++ X) [] k k'
        (P.turn (revFlip flip Y) Y h rfl (P.cup Y))) ≫ (castIso o c).hom := by
  rw [inWord_swap_values (eU := rfl) (eW := rfl),
    turn_comp_left hP (U := Y) (V := revFlip flip Y) (L' := revFlip flip Y ++ Y)
      (B := revFlip flip Y) (S := Y) rfl rfl e e' (by simp) (by simp [k']) rfl (by simp)
      (by simp [e']) (by simp) (by simp) (by simp),
    hP, P.cup_append X Y (by simp) (by simp), Category.assoc, inWord_comp_castIso]

/-- Parallel strands of one letter turned. -/
theorem idv_flip (l : ι) {L : List ι} (h : revFlip flip [l] ++ [l] = revFlip flip [l] ++ [l])
    (h' : L = [l] ++ revFlip flip [l]) (c : revFlip flip [flip l] ++ [flip l] = L) :
    P.turn (revFlip flip [l]) [l] h h' (P.cup [l]) = P.cup [flip l] ≫ (castIso o c).hom := by
  unfold turn
  rw [P.bend_cup' (P.revFlip_revFlip' [l]), inWord_castIso]
  congr 1

/-- Turning a composite along a word. -/
theorem glue_comm (U X V : List ι) {A A' M : List ι}
    (a : listObj o [] ⟶ listObj o (U ++ X)) (b : listObj o [] ⟶ listObj o (revFlip flip X ++ V))
    (hA : A = revFlip flip (revFlip flip X) ++ U) (hA' : A = X ++ U)
    (k : U ++ X = U ++ (X ++ [])) (k' : U ++ V = U ++ (V ++ []))
    (l : A' = V ++ (revFlip flip X ++ [])) (hA'' : A' = V ++ revFlip flip X)
    (l' : M = V ++ (U ++ [])) (hM : M = V ++ U) :
    P.turn U V rfl hM (a ≫ inWord U [] k k' (P.bend X rfl b)) =
      P.turn (revFlip flip X) V rfl hA'' b ≫
        inWord V [] l l' (P.bend (revFlip flip X) hA (P.turn U X rfl hA' a)) := by
  subst hA'' hM
  rw [P.turn_comp (L := U ++ X) (L' := A) (T := []) (B := U) rfl hA' rfl rfl k k' (by simp)
    (by simp [hA']) (by simp) (by simp) (by simp) (by simp)]
  conv_rhs => rw [bend, inWord_of_comp, inWord_nest, inWord_nest,
    inWord_swap_values_assoc (eU := by simp) (eW := by simp)]
  congr 1
  rw [← P.bend_turn (X := X) (V := V) rfl rfl (by simp) (by simp) (by simp [P.revFlip_revFlip'])
    (by simp) b, inWord_of_comp, inWord_nest, inWord_nest]
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp [hA']

/-- Three cells in a row. -/
theorem glue_assoc (hP : P.IsCyclic) (P₁ P₂ P₃ Q X Y : List ι) {L₂ L₃ L' M M' M₂ N N' : List ι}
    (a₁ : listObj o [] ⟶ listObj o (P₁ ++ X))
    (a₂ : listObj o [] ⟶ listObj o L₂) (hL₂ : L₂ = revFlip flip X ++ (P₂ ++ (Y ++ P₃)))
    (a₃ : listObj o [] ⟶ listObj o L₃) (hL₃ : L₃ = revFlip flip Y ++ Q)
    (k₁ : P₁ ++ X = P₁ ++ (X ++ []))
    (k₁' : L' = P₁ ++ ((P₂ ++ (Y ++ P₃)) ++ [])) (e₁ : L' = (P₁ ++ P₂ ++ Y) ++ P₃)
    (e₁' : M = P₃ ++ (P₁ ++ P₂ ++ Y)) (k₂ : M = (P₃ ++ P₁ ++ P₂) ++ (Y ++ []))
    (k₂' : M' = (P₃ ++ P₁ ++ P₂) ++ (Q ++ [])) (e₂ : M' = P₃ ++ (P₁ ++ P₂ ++ Q))
    (e₂' : N = (P₁ ++ P₂ ++ Q) ++ P₃)
    (f₁ : L₂ = (revFlip flip X ++ (P₂ ++ Y)) ++ P₃)
    (f₁' : M₂ = P₃ ++ (revFlip flip X ++ (P₂ ++ Y)))
    (g₂ : M₂ = (P₃ ++ revFlip flip X ++ P₂) ++ (Y ++ []))
    {M₂' : List ι} (g₂' : M₂' = (P₃ ++ revFlip flip X ++ P₂) ++ (Q ++ []))
    (f₂ : M₂' = P₃ ++ (revFlip flip X ++ (P₂ ++ Q)))
    (f₂' : N' = (revFlip flip X ++ (P₂ ++ Q)) ++ P₃)
    (hN' : N' = revFlip flip X ++ (P₂ ++ Q ++ P₃)) (kN : N = P₁ ++ ((P₂ ++ Q ++ P₃) ++ [])) :
    P.turn P₃ (P₁ ++ P₂ ++ Q) e₂ e₂'
        (P.turn (P₁ ++ P₂ ++ Y) P₃ e₁ e₁' (a₁ ≫ inWord P₁ [] k₁ k₁' (P.bend X hL₂ a₂)) ≫
          inWord (P₃ ++ P₁ ++ P₂) [] k₂ k₂' (P.bend Y hL₃ a₃)) =
      a₁ ≫ inWord P₁ [] k₁ kN (P.bend X hN'
        (P.turn P₃ (revFlip flip X ++ (P₂ ++ Q)) f₂ f₂'
          (P.turn (revFlip flip X ++ (P₂ ++ Y)) P₃ f₁ f₁' a₂ ≫
            inWord (P₃ ++ revFlip flip X ++ P₂) [] g₂ g₂' (P.bend Y hL₃ a₃)))) := by
  rw [P.turn_comp (V := P₁ ++ P₂ ++ Y) (L := M) (L' := L') (T := P₁ ++ P₂) (B := P₃) e₁' e₁ e₂
      e₂' k₂ k₂' (by simp) (by simp [e₁]) (by simp [e₂']) (by simp) (by simp) (by simp),
    hP,
    P.turn_comp (V := revFlip flip X ++ (P₂ ++ Y)) (L := M₂) (L' := L₂)
      (T := revFlip flip X ++ P₂) (B := P₃) f₁' f₁ f₂ f₂' g₂ g₂' (by simp) (by simp [hL₂])
      (by simp [f₂']) (by simp) (by simp) (by simp),
    hP,
    P.bend_comp hL₂ hN' (U := P₂) rfl (by simp [hL₂]) (by simp [f₂']) (by simp) (by simp),
    inWord_of_comp, inWord_nest, Category.assoc]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp [k₁']

/-- A value turned, glued at its new end and turned back is glued in the middle. -/
theorem glue_middle (hP : P.IsCyclic) {A A' J X Y L M M' N : List ι} (h₁ : L = A ++ J)
    (h₁' : M = J ++ A) {R : List ι} (k : M = R ++ (X ++ [])) (k' : M' = R ++ (Y ++ []))
    (h₂ : M' = J ++ A') (h₂' : N = A' ++ J) {S : List ι} (l : L = S ++ (X ++ J))
    (l' : N = S ++ (Y ++ J)) (eR : R = J ++ S) (eA : A = S ++ X) (eA' : A' = S ++ Y)
    (a : listObj o [] ⟶ listObj o L) (g : listObj o X ⟶ listObj o Y) :
    P.turn J A' h₂ h₂' (P.turn A J h₁ h₁' a ≫ inWord R [] k k' g) = a ≫ inWord S J l l' g := by
  rw [P.turn_comp (V := A) (L := M) (L' := L) (T := S) (B := J) h₁' h₁ h₂ h₂' k k' eR l l'
      (by simp) (by simp [eA]) (by simp [eA']), hP]

/-- Four cells round a crossing of two cuts. -/
theorem glue_exchange (hP : P.IsCyclic) (P₁ P₂ P₃ P₄ H₁ H₂ J₁ J₂ : List ι)
    {A₂ A₂' VA B₁ B₂ B₂' B₂'' VB VT VC T₂ VO : List ι}
    (a₁ : listObj o [] ⟶ listObj o (P₁ ++ (H₁ ++ J₁)))
    (a₂ : listObj o [] ⟶ listObj o A₂) (h₂ : A₂ = (P₂ ++ J₂) ++ revFlip flip H₁)
    (h₂' : A₂' = revFlip flip H₁ ++ (P₂ ++ J₂))
    (kA : P₁ ++ (H₁ ++ J₁) = P₁ ++ (H₁ ++ J₁)) (kA' : VA = P₁ ++ ((P₂ ++ J₂) ++ J₁))
    (b₁ : listObj o [] ⟶ listObj o B₁) (hB₁ : B₁ = revFlip flip J₁ ++ (H₂ ++ P₄))
    (b₂ : listObj o [] ⟶ listObj o B₂)
    (g₂ : B₂ = P₃ ++ (revFlip flip H₂ ++ revFlip flip J₂))
    (g₂' : B₂' = (revFlip flip H₂ ++ revFlip flip J₂) ++ P₃)
    (hB₂' : B₂' = revFlip flip H₂ ++ (revFlip flip J₂ ++ P₃))
    (kB' : VB = revFlip flip J₁ ++ ((revFlip flip J₂ ++ P₃) ++ P₄))
    (g₃ : B₂ = (P₃ ++ revFlip flip H₂) ++ revFlip flip J₂)
    (g₃' : B₂'' = revFlip flip J₂ ++ (P₃ ++ revFlip flip H₂))
    (lL : VA = (P₁ ++ P₂) ++ ((J₂ ++ J₁) ++ []))
    (lL' : T₂ = (P₁ ++ P₂) ++ ((P₃ ++ P₄) ++ []))
    (hVB : VB = revFlip flip (J₂ ++ J₁) ++ (P₃ ++ P₄))
    (kT : P₁ ++ (H₁ ++ J₁) = (P₁ ++ H₁) ++ (J₁ ++ []))
    (kT' : VT = (P₁ ++ H₁) ++ ((H₂ ++ P₄) ++ []))
    (kC : A₂' = (revFlip flip H₁ ++ P₂) ++ (J₂ ++ []))
    (kC' : VC = (revFlip flip H₁ ++ P₂) ++ ((P₃ ++ revFlip flip H₂) ++ []))
    (gC : VC = (revFlip flip H₁ ++ P₂ ++ P₃) ++ revFlip flip H₂)
    (gC' : VO = revFlip flip H₂ ++ (revFlip flip H₁ ++ P₂ ++ P₃))
    (hVO : VO = revFlip flip (H₁ ++ H₂) ++ (P₂ ++ P₃))
    (lR : VT = P₁ ++ ((H₁ ++ H₂) ++ P₄)) (lR' : T₂ = P₁ ++ ((P₂ ++ P₃) ++ P₄)) :
    a₁ ≫ inWord P₁ J₁ kA kA' (P.bend H₁ h₂' (P.turn (P₂ ++ J₂) (revFlip flip H₁) h₂ h₂' a₂)) ≫
        inWord (P₁ ++ P₂) [] lL lL' (P.bend (J₂ ++ J₁) hVB
          (b₁ ≫ inWord (revFlip flip J₁) P₄ hB₁ kB'
            (P.bend H₂ hB₂' (P.turn P₃ (revFlip flip H₂ ++ revFlip flip J₂) g₂ g₂' b₂)))) =
      a₁ ≫ inWord (P₁ ++ H₁) [] kT kT' (P.bend J₁ hB₁ b₁) ≫
        inWord P₁ P₄ lR lR' (P.bend (H₁ ++ H₂) hVO
          (P.turn (revFlip flip H₁ ++ P₂ ++ P₃) (revFlip flip H₂) gC gC'
            (P.turn (P₂ ++ J₂) (revFlip flip H₁) h₂ h₂' a₂ ≫
              inWord (revFlip flip H₁ ++ P₂) [] kC kC' (P.bend J₂ g₃'
                (P.turn (P₃ ++ revFlip flip H₂) (revFlip flip J₂) g₃ g₃' b₂))))) := by
  -- the bottom right cell, bent along `H₂`
  have eG : ∀ (hx : H₂ = [] ++ ([] ++ H₂)) (hy : B₂'' ++ H₂ = [] ++ (B₂'' ++ H₂))
      (hz : B₂'' ++ H₂ = (revFlip flip J₂ ++ P₃) ++
        ((revFlip flip H₂ ++ revFlip flip (revFlip flip H₂)) ++ []))
      (hw : revFlip flip J₂ ++ P₃ = (revFlip flip J₂ ++ P₃) ++ ([] ++ [])),
      P.bend H₂ hB₂' (P.turn P₃ (revFlip flip H₂ ++ revFlip flip J₂) g₂ g₂' b₂) =
        inWord [] H₂ hx hy (P.turn (P₃ ++ revFlip flip H₂) (revFlip flip J₂) g₃ g₃' b₂) ≫
          inWord (revFlip flip J₂ ++ P₃) [] hz hw (P.cap (revFlip flip H₂)) := by
    intro hx hy hz hw
    rw [← P.turn_append (U := P₃) (V := revFlip flip H₂) (W := revFlip flip J₂) g₂ g₂'
      (by simp [g₂']) (by simp [g₃']) g₃ g₃' b₂]
    exact (P.bend_turn hB₂' _ hx hy hz hw _).symm
  -- the bottom row, bent along `H₂`
  have eO : ∀ (hx : H₂ = [] ++ ([] ++ H₂)) (hy : VC ++ H₂ = [] ++ (VC ++ H₂))
      (hz : VC ++ H₂ = (revFlip flip H₁ ++ (P₂ ++ P₃)) ++
        ((revFlip flip H₂ ++ revFlip flip (revFlip flip H₂)) ++ []))
      (hw : revFlip flip H₁ ++ (P₂ ++ P₃) = (revFlip flip H₁ ++ (P₂ ++ P₃)) ++ ([] ++ []))
      (hq : VO = revFlip flip H₂ ++ (revFlip flip H₁ ++ (P₂ ++ P₃)))
      (v : listObj o [] ⟶ listObj o VC),
      P.bend H₂ hq (P.turn (revFlip flip H₁ ++ P₂ ++ P₃) (revFlip flip H₂) gC gC' v) =
        inWord [] H₂ hx hy v ≫
          inWord (revFlip flip H₁ ++ (P₂ ++ P₃)) [] hz hw (P.cap (revFlip flip H₂)) := by
    intro hx hy hz hw hq v
    have key := P.bend_turn hq (L' := VC) (by simp [gC]) hx hy hz hw
      (P.turn (revFlip flip H₁ ++ P₂ ++ P₃) (revFlip flip H₂) gC gC' v)
    have e : ∀ {V' : List ι} (eV : revFlip flip H₁ ++ P₂ ++ P₃ = V')
        (p : VO = revFlip flip H₂ ++ V') (q : VC = V' ++ revFlip flip H₂)
        (x : listObj o [] ⟶ listObj o VO),
        P.turn (revFlip flip H₂) V' p q x =
          P.turn (revFlip flip H₂) (revFlip flip H₁ ++ P₂ ++ P₃) gC' gC x := by
      intro V' eV p q x
      subst eV
      rfl
    rw [e (by simp), hP] at key
    exact key.symm
  rw [P.bend_append hVB (by simp [hVB]) (by simp) (by simp) (by simp) (by simp),
    P.bend_comp hB₁ _ (U := []) (A := revFlip flip J₁) (by simp) _ _ (by simp) (by simp),
    eG (by simp) (by simp) (by simp [g₃', P.revFlip_revFlip']) (by simp),
    P.bend_append hVO (by simp [hVO]) (by simp) (by simp) (by simp) (by simp),
    eO (by simp) (by simp) (by simp [gC, P.revFlip_revFlip']) (by simp)]
  simp only [inWord_of_comp, inWord_nest, Category.assoc]
  rw [inWord_swap_assoc (M := []) (eU := by simp) (eW := by simp)]
  simp only [bend, inWord_of_comp, inWord_nest, Category.assoc]
  rw [inWord_swap_assoc (M := P₂ ++ J₂) (f := P.cap H₁)
      (g := P.turn (P₃ ++ revFlip flip H₂) (revFlip flip J₂) g₃ g₃' b₂)
      (eU := by simp) (eW := by simp),
    inWord_swap_assoc (M := P₂ ++ J₂ ++ revFlip flip J₂ ++ P₃) (f := P.cap H₁)
      (g := P.cap (revFlip flip H₂)) (eU := by simp) (eW := by simp [g₃', P.revFlip_revFlip']),
    inWord_swap (M := P₂) (f := P.cap H₁) (g := P.cap J₂) (eU := by simp) (eW := by simp),
    inWord_swap'_assoc (M := P₃) (g := P.cap (revFlip flip H₂)) (f := P.cap J₂)
      (eU := by simp) (eW := by simp)]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
        (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
          (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))))))) <;>
    simp [g₃', h₂', lL', hB₁, kT', gC, P.revFlip_revFlip']

/-- Rotating a concatenation, with the transports written out. -/
theorem rot_append_cast (U V W : List ι) {e₁ e₂ e₃} (a : listObj o [] ⟶ listObj o (U ++ (V ++ W))) :
    P.turn V (W ++ U) rfl rfl
        (P.turn U (V ++ W) rfl rfl a ≫ (castIso o (e₁ : (V ++ W) ++ U = V ++ (W ++ U))).hom) =
      P.turn (U ++ V) W rfl rfl
          (a ≫ (castIso o (e₂ : U ++ (V ++ W) = (U ++ V) ++ W)).hom) ≫
        (castIso o (e₃ : W ++ (U ++ V) = (W ++ U) ++ V)).hom := by
  rw [turn_castIso_left, turn_castIso_left, turn_castIso _ _ _ _ (e₃.symm)]
  exact P.turn_append rfl rfl _ rfl _ _ a

/-- Parallel strands of a concatenation, with the transports written out. -/
theorem idv_append_cast (hP : P.IsCyclic) (X Y : List ι) {e₁ e₂ e₃ e₄ k k'} :
    P.cup (X ++ Y) =
      P.turn (revFlip flip X ++ (X ++ Y)) (revFlip flip Y) rfl rfl
        (((P.cup X ≫ (castIso o (e₁ : revFlip flip X ++ X = (revFlip flip X ++ X) ++ [])).hom) ≫
            inWord (revFlip flip X ++ X) [] k k' (P.bend [] rfl
              (P.turn (revFlip flip Y) Y rfl rfl (P.cup Y) ≫
                (castIso o (e₂ : Y ++ revFlip flip Y =
                  revFlip flip [] ++ (Y ++ revFlip flip Y))).hom))) ≫
          (castIso o (e₃ : (revFlip flip X ++ X) ++ (Y ++ revFlip flip Y) =
            (revFlip flip X ++ (X ++ Y)) ++ revFlip flip Y)).hom) ≫
      (castIso o (e₄ : revFlip flip Y ++ (revFlip flip X ++ (X ++ Y)) =
        revFlip flip (X ++ Y) ++ (X ++ Y))).hom := by
  simp only [bend_castIso, Category.assoc, castIso_comp_inWord, inWord_comp_castIso]
  rw [bend_nil_inWord _ _ _ (k'' := by simp)]
  exact idv_append hP X Y rfl _ _ rfl rfl _

/-- Turning a composite along a word, with the transports written out. -/
theorem glue_comm_cast (U X V : List ι) {e k k' l l'}
    (a : listObj o [] ⟶ listObj o (U ++ X)) (b : listObj o [] ⟶ listObj o (revFlip flip X ++ V)) :
    P.turn U V rfl rfl (a ≫ inWord U [] k k' (P.bend X rfl b)) =
      P.turn (revFlip flip X) V rfl rfl b ≫
        inWord V [] l l' (P.bend (revFlip flip X) rfl (P.turn U X rfl rfl a ≫
          (castIso o (e : X ++ U = revFlip flip (revFlip flip X) ++ U)).hom)) := by
  rw [turn_castIso _ _ _ _ e.symm, P.glue_comm U X V a b rfl _ k k' l rfl l' rfl]

/-- Three cells in a row, with the transports written out. -/
theorem glue_assoc_cast (hP : P.IsCyclic) (P₁ P₂ P₃ Q X Y : List ι)
    {e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ k₁ k₁' k₂ k₂' k₃ k₃' k₄ k₄'}
    (a₁ : listObj o [] ⟶ listObj o (P₁ ++ X))
    (a₂ : listObj o [] ⟶ listObj o (revFlip flip X ++ (P₂ ++ (Y ++ P₃))))
    (a₃ : listObj o [] ⟶ listObj o (revFlip flip Y ++ Q)) :
    P.turn P₃ (P₁ ++ P₂ ++ Q) rfl rfl
        (((P.turn (P₁ ++ P₂ ++ Y) P₃ rfl rfl
              ((a₁ ≫ inWord P₁ [] k₁ k₁' (P.bend X rfl a₂)) ≫
                (castIso o (e₁ : P₁ ++ (P₂ ++ (Y ++ P₃)) = (P₁ ++ P₂ ++ Y) ++ P₃)).hom) ≫
            (castIso o (e₂ : P₃ ++ (P₁ ++ P₂ ++ Y) = (P₃ ++ P₁ ++ P₂) ++ Y)).hom) ≫
          inWord (P₃ ++ P₁ ++ P₂) [] k₂ k₂' (P.bend Y rfl a₃)) ≫
          (castIso o (e₃ : (P₃ ++ P₁ ++ P₂) ++ Q = P₃ ++ (P₁ ++ P₂ ++ Q))).hom) ≫
        (castIso o (e₄ : (P₁ ++ P₂ ++ Q) ++ P₃ = P₁ ++ (P₂ ++ Q ++ P₃))).hom =
      a₁ ≫ inWord P₁ [] k₄ k₄' (P.bend X rfl
        (P.turn P₃ (revFlip flip X ++ (P₂ ++ Q)) rfl rfl
            (((P.turn (revFlip flip X ++ (P₂ ++ Y)) P₃ rfl rfl
                  (a₂ ≫ (castIso o (e₅ : revFlip flip X ++ (P₂ ++ (Y ++ P₃)) =
                    (revFlip flip X ++ (P₂ ++ Y)) ++ P₃)).hom) ≫
                (castIso o (e₆ : P₃ ++ (revFlip flip X ++ (P₂ ++ Y)) =
                  (P₃ ++ revFlip flip X ++ P₂) ++ Y)).hom) ≫
              inWord (P₃ ++ revFlip flip X ++ P₂) [] k₃ k₃' (P.bend Y rfl a₃)) ≫
              (castIso o (e₇ : (P₃ ++ revFlip flip X ++ P₂) ++ Q =
                P₃ ++ (revFlip flip X ++ (P₂ ++ Q)))).hom) ≫
          (castIso o (e₈ : (revFlip flip X ++ (P₂ ++ Q)) ++ P₃ =
            revFlip flip X ++ (P₂ ++ Q ++ P₃))).hom)) := by
  simp only [Category.assoc, turn_castIso_left, castIso_comp_inWord, inWord_comp_castIso,
    bend_castIso]
  rw [turn_castIso _ _ _ _ e₄.symm]
  exact glue_assoc hP P₁ P₂ P₃ Q X Y a₁ a₂ rfl a₃ rfl k₁ _ rfl rfl _ _ rfl _ _ rfl _ _ rfl rfl e₈ _

/-- Four cells round a crossing, with the transports written out. -/
theorem glue_exchange_cast (hP : P.IsCyclic) (P₁ P₂ P₃ P₄ H₁ H₂ J₁ J₂ : List ι)
    {f₁ : P₁ ++ (H₁ ++ J₁) = (P₁ ++ H₁) ++ J₁}
    {f₂ : J₁ ++ (P₁ ++ H₁) = (J₁ ++ P₁) ++ H₁}
    {f₃ : P₂ ++ (J₂ ++ revFlip flip H₁) = (P₂ ++ J₂) ++ revFlip flip H₁}
    {f₄ : revFlip flip H₁ ++ (P₂ ++ J₂) = revFlip flip H₁ ++ (P₂ ++ J₂)}
    {f₅ : (J₁ ++ P₁) ++ (P₂ ++ J₂) = J₁ ++ (P₁ ++ P₂ ++ J₂)}
    {f₆ : (P₁ ++ P₂ ++ J₂) ++ J₁ = (P₁ ++ P₂) ++ (J₂ ++ J₁)}
    {f₇ : revFlip flip J₁ ++ (H₂ ++ P₄) = (revFlip flip J₁ ++ H₂) ++ P₄}
    {f₈ : P₄ ++ (revFlip flip J₁ ++ H₂) = (P₄ ++ revFlip flip J₁) ++ H₂}
    {f₉ : (revFlip flip H₂ ++ revFlip flip J₂) ++ P₃ =
      revFlip flip H₂ ++ (revFlip flip J₂ ++ P₃)}
    {f₁₀ : (P₄ ++ revFlip flip J₁) ++ (revFlip flip J₂ ++ P₃) =
      P₄ ++ (revFlip flip J₁ ++ (revFlip flip J₂ ++ P₃))}
    {f₁₁ : (revFlip flip J₁ ++ (revFlip flip J₂ ++ P₃)) ++ P₄ =
      revFlip flip (J₂ ++ J₁) ++ (P₃ ++ P₄)}
    {d₁ : P₁ ++ (H₁ ++ J₁) = (P₁ ++ H₁) ++ J₁}
    {d₂ : (P₁ ++ H₁) ++ (H₂ ++ P₄) = (P₁ ++ H₁ ++ H₂) ++ P₄}
    {d₃ : P₄ ++ (P₁ ++ H₁ ++ H₂) = (P₄ ++ P₁) ++ (H₁ ++ H₂)}
    {d₄ : revFlip flip H₁ ++ (P₂ ++ J₂) = (revFlip flip H₁ ++ P₂) ++ J₂}
    {d₅ : P₃ ++ (revFlip flip H₂ ++ revFlip flip J₂) =
      (P₃ ++ revFlip flip H₂) ++ revFlip flip J₂}
    {d₆ : revFlip flip J₂ ++ (P₃ ++ revFlip flip H₂) =
      revFlip flip J₂ ++ (P₃ ++ revFlip flip H₂)}
    {d₇ : (revFlip flip H₁ ++ P₂) ++ (P₃ ++ revFlip flip H₂) =
      (revFlip flip H₁ ++ P₂ ++ P₃) ++ revFlip flip H₂}
    {d₈ : revFlip flip H₂ ++ (revFlip flip H₁ ++ P₂ ++ P₃) =
      revFlip flip (H₁ ++ H₂) ++ (P₂ ++ P₃)}
    {d₉ : (P₄ ++ P₁) ++ (P₂ ++ P₃) = P₄ ++ (P₁ ++ P₂ ++ P₃)}
    {d₁₀ : (P₁ ++ P₂ ++ P₃) ++ P₄ = (P₁ ++ P₂) ++ (P₃ ++ P₄)}
    {k₁ k₁' k₂ k₂' k₃ k₃' k₄ k₄' k₅ k₅' k₆ k₆'}
    (a₁ : listObj o [] ⟶ listObj o (P₁ ++ (H₁ ++ J₁)))
    (a₂ : listObj o [] ⟶ listObj o (P₂ ++ (J₂ ++ revFlip flip H₁)))
    (b₁ : listObj o [] ⟶ listObj o (revFlip flip J₁ ++ (H₂ ++ P₄)))
    (b₂ : listObj o [] ⟶ listObj o (P₃ ++ (revFlip flip H₂ ++ revFlip flip J₂))) :
    (P.turn J₁ (P₁ ++ P₂ ++ J₂) rfl rfl
          (((P.turn (P₁ ++ H₁) J₁ rfl rfl (a₁ ≫ (castIso o f₁).hom) ≫ (castIso o f₂).hom) ≫
              inWord (J₁ ++ P₁) [] k₁ k₁' (P.bend H₁ rfl
                (P.turn (P₂ ++ J₂) (revFlip flip H₁) rfl rfl (a₂ ≫ (castIso o f₃).hom) ≫
                  (castIso o f₄).hom))) ≫ (castIso o f₅).hom) ≫ (castIso o f₆).hom) ≫
        inWord (P₁ ++ P₂) [] k₂ k₂' (P.bend (J₂ ++ J₁) rfl
          (P.turn P₄ (revFlip flip J₁ ++ (revFlip flip J₂ ++ P₃)) rfl rfl
            (((P.turn (revFlip flip J₁ ++ H₂) P₄ rfl rfl (b₁ ≫ (castIso o f₇).hom) ≫
                  (castIso o f₈).hom) ≫
                inWord (P₄ ++ revFlip flip J₁) [] k₃ k₃' (P.bend H₂ rfl
                  (P.turn P₃ (revFlip flip H₂ ++ revFlip flip J₂) rfl rfl b₂ ≫
                    (castIso o f₉).hom))) ≫ (castIso o f₁₀).hom) ≫ (castIso o f₁₁).hom)) =
      P.turn P₄ (P₁ ++ P₂ ++ P₃) rfl rfl
          (((P.turn (P₁ ++ H₁ ++ H₂) P₄ rfl rfl
                (((a₁ ≫ (castIso o d₁).hom) ≫ inWord (P₁ ++ H₁) [] k₄ k₄' (P.bend J₁ rfl b₁)) ≫
                  (castIso o d₂).hom) ≫ (castIso o d₃).hom) ≫
              inWord (P₄ ++ P₁) [] k₅ k₅' (P.bend (H₁ ++ H₂) rfl
                (P.turn (revFlip flip H₁ ++ P₂ ++ P₃) (revFlip flip H₂) rfl rfl
                    (((P.turn (P₂ ++ J₂) (revFlip flip H₁) rfl rfl (a₂ ≫ (castIso o f₃).hom) ≫
                          (castIso o d₄).hom) ≫
                        inWord (revFlip flip H₁ ++ P₂) [] k₆ k₆' (P.bend J₂ rfl
                          (P.turn (P₃ ++ revFlip flip H₂) (revFlip flip J₂) rfl rfl
                              (b₂ ≫ (castIso o d₅).hom) ≫ (castIso o d₆).hom))) ≫
                      (castIso o d₇).hom) ≫ (castIso o d₈).hom))) ≫ (castIso o d₉).hom) ≫
        (castIso o d₁₀).hom := by
  simp only [Category.assoc, turn_castIso_left, castIso_comp_inWord, inWord_comp_castIso,
    bend_castIso]
  rw [turn_castIso _ _ d₁₀ _ (by simp),
    glue_middle hP (S := P₁) (l := by simp) (l' := by simp) (eR := rfl) (eA := rfl)
      (eA' := by simp),
    glue_middle hP (S := revFlip flip J₁) (l := by simp) (l' := by simp) (eR := rfl) (eA := rfl)
      (eA' := rfl),
    glue_middle hP (S := P₁) (l := by simp) (l' := by simp) (eR := rfl) (eA := by simp)
      (eA' := by simp)]
  simp only [Category.assoc]
  exact glue_exchange hP P₁ P₂ P₃ P₄ H₁ H₂ J₁ J₂ a₁ a₂ _ _ _ _ b₁ _ b₂ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

variable (P)

/-- The values of words of paired letters, a full turn being trivial, satisfy the laws of
`GlueCalculus`. -/
def calculus (hP : P.IsCyclic) : GlueCalculus.{w, v} ι where
  toGlueOps := P.ops
  flip_flip := P.flip_flip
  rot_rot U V a := hP U V rfl rfl a
  rot_nil U a := (P.turn_nil U rfl rfl a).trans (P.ops_cast _ _).symm
  rot_append U V W a := by
    simp only [ops_cast]
    exact rot_append_cast U V W a
  glue_idv U X a := P.glue_idv U X a
  idv_append X Y := by
    simp only [ops_cast]
    erw [ops_cast]
    exact idv_append_cast hP X Y
  idv_flip l := by
    erw [ops_cast]
    exact P.idv_flip l rfl rfl _
  glue_comm U X V a b := by
    simp only [ops_cast]
    exact glue_comm_cast U X V a b
  glue_assoc P₁ P₂ P₃ Q X Y a₁ a₂ a₃ := by
    simp only [ops_cast]
    exact glue_assoc_cast hP P₁ P₂ P₃ Q X Y a₁ a₂ a₃
  glue_exchange P₁ P₂ P₃ P₄ H₁ H₂ J₁ J₂ a₁ a₂ b₁ b₂ := by
    simp only [ops_cast]
    exact glue_exchange_cast hP P₁ P₂ P₃ P₄ H₁ H₂ J₁ J₂ a₁ a₂ b₁ b₂

end LetterPairing

end BordismPresentation.StringNets
