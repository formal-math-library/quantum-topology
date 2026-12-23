import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualClass
import Canon.Lemmas.BordismPresentation.StringNet.Normal.WindowAlgebra
import Canon.Lemmas.StringNet.EdgeMoveFlip
import Canon.Lemmas.StringNet.SpaceReorient

/-!
# Lines on the sides of the edges for another orientation

The colouring of the dual graph given by lines on the sides of the edges is made for an
orientation of the edges.  For another orientation the two lines of an edge that turns round change
places, and its value is turned; the colouring is the same one, read for the other orientation.

## Main results

* `BordismPresentation.StringNets.bend_turn_comp_toDual`: the turned value of an edge, bent from the
  other side, is the dual of the bent value.
* `BordismPresentation.StringNets.reorient_sidesClass`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine)

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The mate of the identity between a leg coloured by a dual and the leg that carries the colour
inwards. -/
theorem mate_dual (Z : C) :
    linePairing.mate (A := [((Zᘁ : C), true)]) (B := [(Z, false)]) (𝟙 ((Zᘁ : C) ⊗ 𝟙_ C)) =
      (ρ_ Z).hom ≫ (PivotalCategoryB.pivotalIso Z).hom ≫ (ρ_ ((Zᘁ : C)ᘁ : C)).inv := by
  have e : 𝟙 ((Zᘁ : C) ⊗ 𝟙_ C) = (ρ_ (Zᘁ : C)).hom ≫ 𝟙 (Zᘁ : C) ≫ (ρ_ (Zᘁ : C)).inv := by simp
  refine (congrArg (linePairing.mate (A := [((Zᘁ : C), true)]) (B := [(Z, false)])) e).trans ?_
  unfold LetterPairing.mate
  rw [cup_singleton, cap_singleton]
  refine (mate_letters (o := lineLetter) (a := ((Zᘁ : C), true)) (a' := ((Zᘁ : C), false))
    (b := (Z, false)) (b' := (Z, true)) (letterCoeval ((Zᘁ : C), true)) (𝟙 (Zᘁ : C))
    (letterEval (Z, false)) rfl rfl rfl rfl rfl rfl).trans ?_
  refine congrArg (fun z => (ρ_ Z).hom ≫ z ≫ (ρ_ ((Zᘁ : C)ᘁ : C)).inv) ?_
  change (λ_ Z).inv ≫ _root_.StringNet.pivotalCoevaluation (Zᘁ : C) ▷ Z ≫ (α_ _ _ _).hom ≫
    ((Zᘁ : C)ᘁ : C) ◁ (𝟙 (Zᘁ : C) ▷ Z ≫ ε_ Z (Zᘁ : C)) ≫ (ρ_ ((Zᘁ : C)ᘁ : C)).hom = _
  rw [id_whiskerRight, Category.id_comp]
  exact _root_.StringNet.bend_signedPairing_true Z

/-- The opposite of a leg that carries its colour inwards, as a dual. -/
theorem toDual_in (Z : C) : toDual [(Z, false)] =
    (ρ_ Z).hom ≫ (PivotalCategoryB.pivotalIso Z).hom ≫
      ((ρ_ (Zᘁ : C)).homᘁ : ((Zᘁ : C)ᘁ : C) ⟶ _) := by
  have e : (ρ_ ((Zᘁ : C) ⊗ 𝟙_ C)).hom = ((ρ_ ((Zᘁ : C) ⊗ 𝟙_ C)).hom ≫ (ρ_ (Zᘁ : C)).hom ≫
      (ρ_ (Zᘁ : C)).inv) ≫ 𝟙 ((Zᘁ : C) ⊗ 𝟙_ C) := by simp
  have h := (linePairing.mate_comp (A := [((Zᘁ : C) ⊗ 𝟙_ C, true)]) (B := [((Zᘁ : C), true)])
    (D := [(Z, false)]) ((ρ_ ((Zᘁ : C) ⊗ 𝟙_ C)).hom ≫ (ρ_ (Zᘁ : C)).hom ≫ (ρ_ (Zᘁ : C)).inv)
    (𝟙 ((Zᘁ : C) ⊗ 𝟙_ C))).trans (congrArg₂ (· ≫ ·) (mate_dual Z) (mate_out (ρ_ (Zᘁ : C)).hom))
  refine (congrArg (· ≫ (ρ_ ((lineObj [(Z, false)])ᘁ : C)).hom) ((congrArg
    (linePairing.mate (A := [((Zᘁ : C) ⊗ 𝟙_ C, true)]) (B := [(Z, false)])) e).trans h)).trans ?_
  change (((ρ_ Z).hom ≫ (PivotalCategoryB.pivotalIso Z).hom ≫ (ρ_ ((Zᘁ : C)ᘁ : C)).inv) ≫
    (ρ_ ((Zᘁ : C)ᘁ : C)).hom ≫ ((ρ_ (Zᘁ : C)).homᘁ) ≫ (ρ_ (((Zᘁ : C) ⊗ 𝟙_ C)ᘁ : C)).inv) ≫
      (ρ_ (((Zᘁ : C) ⊗ 𝟙_ C)ᘁ : C)).hom = _
  simp

/-- **The opposite of the opposite line as a dual.** -/
theorem toDual_opposite (T : List (C × Bool)) (h : T = oppositeLine (oppositeLine T)) :
    castLine h ≫ toDual (oppositeLine T) =
      (PivotalCategoryB.pivotalIso (lineObj T)).hom ≫ (toDual T)ᘁ := by
  have key : ∀ {A : C} {L L' : List (C × Bool)} (e : L = L') (x : A ⟶ lineObj L')
      (y : A ⟶ lineObj L), HEq x y → x = y ≫ castLine e := by
    intro A L L' e x y hxy
    subst e
    obtain rfl := eq_of_heq hxy
    simp [castLine]
  have h₁ : linePairing.mate (bundleDual T).inv = (bundle T).hom ≫ castLine h :=
    key (A := lineObj T ⊗ 𝟙_ C) h _ _
      (LetterPairing.mate_mate linePairing_isCyclic (A := [(lineObj T, true)]) (B := T)
        (bundle T).hom)
  have h₂ := mate_comp_toDual (T := [(lineObj T, false)]) (T' := oppositeLine T) (bundleDual T).inv
  rw [toDual_in] at h₂
  have h₃ : (toDual T)ᘁ = ((ρ_ ((lineObj T)ᘁ : C)).homᘁ) ≫ ((bundleDual T).inv)ᘁ :=
    comp_rightAdjointMate
  refine (cancel_epi (ρ_ (lineObj T)).hom).1 ?_
  rw [h₃]
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toDual (oppositeLine T)) h₁.symm).trans
    h₂)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- **The turned value of an edge, bent from the other side**, is the dual of the bent value. -/
theorem bend_turn_comp_toDual {T B : List (C × Bool)}
    (c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)) :
    linePairing.bend T rfl
        (linePairing.turn (oppositeLine B) (oppositeLine T) rfl rfl c) ≫ toDual B =
      (PivotalCategoryB.pivotalIso (lineObj T)).hom ≫ (linePairing.bend B rfl c ≫ toDual T)ᘁ := by
  have hT : T = oppositeLine (oppositeLine T) := (linePairing.revFlip_revFlip' T).symm
  have h₁ := LetterPairing.mate_bend linePairing_isCyclic (X := B) (V := oppositeLine T) rfl rfl
    (by rw [linePairing.revFlip_revFlip']) c
  have h₂ := mate_comp_toDual (T := oppositeLine T) (T' := B) (linePairing.bend B rfl c)
  rw [comp_rightAdjointMate, ← Category.assoc, ← toDual_opposite T hT, Category.assoc, ← h₂, h₁,
    linePairing.bend_congr hT rfl (by rw [← hT])]
  exact Category.assoc _ _ _

section Signs

variable {T B : List (C × Bool)}

/-- The value of an edge for another orientation of the edge: turned unless the two agree. -/
def turnedValue : ∀ (a : Bool) (_ : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)),
    𝟙_ C ⟶ lineObj (oppositeLine (cond a B T) ++ oppositeLine (cond a T B))
  | true, c => c
  | false, c => linePairing.turn (oppositeLine B) (oppositeLine T) rfl rfl c

/-- The line along a side of the given sign as the colour of the strand that crosses it. -/
def signMap (c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)) :
    ∀ b : Bool, lineObj (if b then T else B) ⟶ _root_.StringNet.signed b (lineObj T)
  | true => 𝟙 (lineObj T)
  | false => linePairing.bend B rfl c ≫ toDual T

/-- The colour of a strand for one orientation of its edge and for another. -/
def turnedStrand (c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)) :
    ∀ a : Bool, lineObj (cond a T B) ⟶ cond a (lineObj T) ((lineObj T)ᘁ : C)
  | true => 𝟙 (lineObj T)
  | false => linePairing.bend B rfl c ≫ toDual T

/-- The line along a side between the colours of its strand for two orientations. -/
def turnedSide (c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)) :
    ∀ b b' a : Bool, (b == b') = a → (lineObj (if b then T else B) ⟶
      _root_.StringNet.mixed b' (lineObj (cond a T B)) (cond a (lineObj T) ((lineObj T)ᘁ : C)))
  | true, true, true, _ => 𝟙 (lineObj T)
  | false, false, true, _ => linePairing.bend B rfl c ≫ toDual T
  | true, false, false, _ => (PivotalCategoryB.pivotalIso (lineObj T)).hom
  | false, true, false, _ => 𝟙 (lineObj B)
  | true, true, false, h => absurd h (by decide)
  | false, false, false, h => absurd h (by decide)
  | true, false, true, h => absurd h (by decide)
  | false, true, true, h => absurd h (by decide)

theorem turnedSide_toTarget (c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)) :
    ∀ (b b' a : Bool) (h : (b == b') = a),
      turnedSide c b b' a h ≫ _root_.StringNet.toTarget b' (turnedStrand c a) =
        signMap c b ≫ (_root_.StringNet.reverseLeg b b' a h (lineObj T)).hom
  | true, true, true, _ => rfl
  | false, false, true, _ => rfl
  | true, false, false, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | false, true, false, _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | true, true, false, h => absurd h (by decide)
  | false, false, false, h => absurd h (by decide)
  | true, false, true, h => absurd h (by decide)
  | false, true, true, h => absurd h (by decide)

theorem turnedSide_toSource (c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)) :
    ∀ (b b' a : Bool) (h : (b == b') = a)
      (e : (if b then T else B) = if b' then cond a T B else cond a B T),
      turnedSide c b b' a h ≫ _root_.StringNet.toSource b' (turnedStrand c a) =
        castLine e ≫ signMap (turnedValue a c) b'
  | true, true, true, _, _ => rfl
  | false, false, true, _, _ => by
    change (linePairing.bend B rfl c ≫ toDual T) ≫ (𝟙 (lineObj T))ᘁ = 𝟙 (lineObj B) ≫ _ ≫ _
    rw [rightAdjointMate_id, Category.comp_id, Category.id_comp]
    rfl
  | true, false, false, _, _ =>
    (bend_turn_comp_toDual c).symm.trans (Category.id_comp _).symm
  | false, true, false, _, _ => rfl
  | true, true, false, h, _ => absurd h (by decide)
  | false, false, false, h, _ => absurd h (by decide)
  | true, false, true, h, _ => absurd h (by decide)
  | false, true, true, h, _ => absurd h (by decide)

end Signs

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  (o o' : _root_.StringNet.Orientation M) (T B : E → List (C × Bool))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The line along a dart does not depend on the orientation. -/
theorem sideWord_turned : sideWord o' (fun e => cond (_root_.StringNet.agree M o o' e) (T e) (B e))
    (fun e => cond (_root_.StringNet.agree M o o' e) (B e) (T e)) = sideWord o T B := by
  funext d
  have h := _root_.StringNet.beq_eq_agree M o o' d
  simp only [sideWord]
  rw [← h]
  cases o.1 d <;> cases o'.1 d <;> rfl

variable {T B}

/-- The colour of the strand across a side by its sign. -/
theorem sideMap_eq_signMap
    (c : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (B e) ++ oppositeLine (T e))) (d : D) :
    sideMap o T B c d = signMap (c (M.edge d)) (o.1 d) := by
  have key : ∀ (b : Bool) (hb : o.1 d = b), sideMap o T B c d =
      castLine (show sideWord o T B d = if b then T (M.edge d) else B (M.edge d) by rw [← hb]) ≫
        signMap (c (M.edge d)) b ≫ eqToHom (by rw [← hb]) := by
    intro b hb
    cases b
    · simp only [sideMap, dif_neg (show ¬ o.1 d = true by simp [hb])]
      exact congrArg (castLine _ ≫ ·) (Category.assoc _ _ _).symm
    · simp only [sideMap, dif_pos hb]
      exact (((congrArg (castLine _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))).symm
  refine (key _ rfl).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (base : F → D)

/-- **The colouring given by lines on the sides of the edges, read for another orientation**: the
two lines of an edge that turns round change places, and its value is turned. -/
theorem reorient_sidesClass
    (c : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (B e) ++ oppositeLine (T e)))
    (φ : ∀ f, 𝟙_ C ⟶ lineObj ((_root_.StringNet.walk M (base f)).flatMap (sideWord o T B))) :
    _root_.StringNet.reorient k M o o' base (sidesClass o k base T B c φ) =
      sidesClass o' k base (fun e => cond (_root_.StringNet.agree M o o' e) (T e) (B e))
        (fun e => cond (_root_.StringNet.agree M o o' e) (B e) (T e))
        (fun e => turnedValue (_root_.StringNet.agree M o o' e) (c e))
        fun f => φ f ≫ castLine (by rw [sideWord_turned o o' T B]) := by
  set T' : E → List (C × Bool) := fun e => cond (_root_.StringNet.agree M o o' e) (T e) (B e)
    with hT'
  set B' : E → List (C × Bool) := fun e => cond (_root_.StringNet.agree M o o' e) (B e) (T e)
    with hB'
  have hs : sideWord o' T' B' = sideWord o T B := sideWord_turned o o' T B
  let m : ∀ d, lineObj (sideWord o T B d) ⟶
      _root_.StringNet.mixed (o'.1 d) (lineObj (T' (M.edge d)))
        (_root_.StringNet.reverseColour M o o' (fun e => lineObj (T e)) (M.edge d)) := fun d =>
    turnedSide (c (M.edge d)) (o.1 d) (o'.1 d) _ (_root_.StringNet.beq_eq_agree M o o' d)
  let g : ∀ e, lineObj (T' e) ⟶ _root_.StringNet.reverseColour M o o' (fun e => lineObj (T e)) e :=
    fun e => turnedStrand (c e) _
  have hslide := _root_.StringNet.mk_slide (k := k) (o := o') (base := base) g
    fun f => φ f ≫ blockMap (sideWord o T B) m (_root_.StringNet.walk M (base f))
  have hcomp : ∀ {P Q : D → C} (p : ∀ d, lineObj (sideWord o T B d) ⟶ P d) (q : ∀ d, P d ⟶ Q d)
      (l : List D), blockMap (sideWord o T B) p l ≫ listMap q l =
        blockMap (sideWord o T B) (fun d => p d ≫ q d) l := by
    intro P Q p q l
    have h := blockMap_naturality (sideWord o T B) p (fun d => p d ≫ q d)
      (fun x => 𝟙 (lineLetter x)) q (fun d => by rw [listMap_id, Category.id_comp]) l
    rw [listMap_id, Category.id_comp] at h
    exact h.symm
  rw [sidesClass, _root_.StringNet.reorient_mk]
  refine Eq.trans ?_ (hslide.symm.trans ?_)
  · refine congrArg (_root_.StringNet.mk k M o' base _) (funext fun f => ?_)
    rw [Category.assoc, Category.assoc, hcomp, hcomp]
    refine congrArg (fun p => φ f ≫ blockMap (sideWord o T B) p _) (funext fun d => ?_)
    rw [sideMap_eq_signMap]
    exact (turnedSide_toTarget (c (M.edge d)) _ _ _ _).symm
  · have hblock : ∀ {s' s : D → List (C × Bool)} (hs : s' = s) {P : D → C}
        (p : ∀ d, lineObj (s' d) ⟶ P d) (l : List D) (h : l.flatMap s = l.flatMap s'),
        castLine h ≫ blockMap s' p l =
          blockMap s (fun d => castLine (congrFun hs d).symm ≫ p d) l := by
      intro s' s hs P p l h
      subst hs
      simp [castLine]
    refine congrArg (_root_.StringNet.mk k M o' base _) (funext fun f => ?_)
    rw [Category.assoc, Category.assoc, hcomp, hblock hs]
    refine congrArg (fun p => φ f ≫ blockMap (sideWord o T B) p _) (funext fun d => ?_)
    rw [sideMap_eq_signMap]
    exact turnedSide_toSource (c (M.edge d)) _ _ _ _ _

end BordismPresentation.StringNets
