import Canon.Lemmas.BordismPresentation.StringNet.Normal.Sides
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Square
import Canon.Lemmas.BordismPresentation.StringNet.Normal.WindowFormula

/-!
# Morphisms on the blocks move to the edges

The relation of normal forms by morphisms on the sides, for lines given dart by dart, and the
readings of polygons with one or two changed blocks.

## Main results

* `BordismPresentation.StringNets.sidesValue_of_step`: the relation.
* `BordismPresentation.StringNets.face_one_eq`, `face_two_eq`: one and two changed blocks.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj opposite oppositeLine castLine)

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Composites do not see equalities of the lists. -/
theorem comp_heq {Z : C} {L L' M M' : List (C × Bool)} (eL : L = L') (eM : M = M')
    {x : Z ⟶ lineObj L} {x' : Z ⟶ lineObj L'} (hx : HEq x x')
    {g : lineObj L ⟶ lineObj M} {g' : lineObj L' ⟶ lineObj M'} (hg : HEq g g') :
    HEq (x ≫ g) (x' ≫ g') := by
  subst eL eM
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hg
  rfl

/-- Morphisms on blocks do not see equalities of the blocks. -/
theorem blockLift_heq {κ : Type*} {s s' t t' : κ → List (C × Bool)} (hs : s = s') (ht : t = t')
    {g : ∀ x, lineObj (s x) ⟶ lineObj (t x)} {g' : ∀ x, lineObj (s' x) ⟶ lineObj (t' x)}
    (hg : ∀ x, HEq (g x) (g' x)) (l : List κ) :
    HEq (blockLift (o := lineLetter) g l) (blockLift (o := lineLetter) g' l) := by
  subst hs ht
  obtain rfl : g = g' := funext fun x => eq_of_heq (hg x)
  rfl

variable [PivotalCategoryB C]

section Step

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : _root_.StringNet.Orientation M} {base : F → D} {U : F → C} {N : Type*}
  {cls : ∀ X : E → C, (∀ f, U f ⟶ _root_.StringNet.boundaryWord M o base X f) → N}

/-- **Morphisms on the blocks move to the edges**, for lines given dart by dart. -/
theorem sidesValue_of_step (hcls : SlidesAlong o base cls) {W W' : D → List (C × Bool)}
    {pos : E → D} (hpos : ∀ e, M.edge (pos e) = e ∧ o.1 (pos e) = true)
    (step : ∀ x, lineObj (W' x) ⟶ lineObj (W x))
    (c : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (W (M.flip (pos e))) ++ oppositeLine (W (pos e))))
    (c' : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (W' (M.flip (pos e))) ++ oppositeLine (W' (pos e))))
    (hc : ∀ e, c' e = (c e ≫ inWord (o := lineLetter) [] (oppositeLine (W (pos e)))
      (by simp [revFlip]) rfl (linePairing.mate (step (M.flip (pos e))))) ≫
        inWord (o := lineLetter) (oppositeLine (W' (M.flip (pos e)))) []
          (by simp [revFlip]) (by simp [revFlip]) (linePairing.mate (step (pos e))))
    (φ : ∀ f, U f ⟶ lineObj ((_root_.StringNet.walk M (base f)).flatMap
      (sideWord o (fun e => W (pos e)) fun e => W (M.flip (pos e)))))
    (φ' : ∀ f, U f ⟶ lineObj ((_root_.StringNet.walk M (base f)).flatMap
      (sideWord o (fun e => W' (pos e)) fun e => W' (M.flip (pos e)))))
    (ν : ∀ f, U f ⟶ lineObj ((_root_.StringNet.walk M (base f)).flatMap W'))
    (hν : ∀ f, HEq (φ' f) (ν f))
    (hφ : ∀ f, HEq (φ f) (ν f ≫ blockLift step (_root_.StringNet.walk M (base f)))) :
    sidesValue o cls (fun e => W (pos e)) (fun e => W (M.flip (pos e))) c φ =
      sidesValue o cls (fun e => W' (pos e)) (fun e => W' (M.flip (pos e))) c' φ' := by
  have hposd : ∀ d, o.1 d = true → pos (M.edge d) = d := fun d => positive_edge hpos
  have hflip : ∀ d, o.1 d = false → M.flip (pos (M.edge d)) = d := fun d hd => by
    have := hposd (M.flip d) (by rw [o.2, hd]; rfl)
    rw [show M.edge (M.flip d) = M.edge d from ((M.edge_eq_iff _ _).2 (.inr rfl)).symm] at this
    rw [this, M.flip_flip]
  have hword := sideWord_positive (C := C) hpos
  rw [← sidesValue_step hcls (fun e => step (pos e)) (fun e => step (M.flip (pos e))) c c' hc φ']
  congr 1
  funext f
  refine eq_of_heq ((hφ f).trans (comp_heq ?_ ?_ (hν f).symm ?_))
  · rw [hword]
  · rw [hword]
  refine blockLift_heq (hword W').symm (hword W).symm (fun d => ?_) _
  cases hd : o.1 d
  · rw [sideStep, dif_neg (by simp [hd])]
    have key : ∀ {x} (_ : x = d) {a : lineObj (W' x) ⟶ lineObj (W x)}, a = step x →
        ∀ {L L' : List (C × Bool)} (h : L = W' x) (h' : W x = L'),
          HEq (step d) (castLine h ≫ a ≫ castLine h') := by
      intro x hx a ha L L' h h'
      subst hx ha h h'
      simp [castLine]
    exact key (hflip d hd) rfl _ _
  · rw [sideStep, dif_pos hd]
    have key : ∀ {x} (_ : x = d) {a : lineObj (W' x) ⟶ lineObj (W x)}, a = step x →
        ∀ {L L' : List (C × Bool)} (h : L = W' x) (h' : W x = L'),
          HEq (step d) (castLine h ≫ a ≫ castLine h') := by
      intro x hx a ha L L' h h'
      subst hx ha h h'
      simp [castLine]
    exact key (hposd d hd) rfl _ _

end Step

variable {κ : Type*} {s t : κ → List (C × Bool)} (g : ∀ x, lineObj (s x) ⟶ lineObj (t x))
  {l₁ l₂ l₃ : List κ} {d d' : κ}

/-- **One changed block**: the frame with a strip at the bottom, turned. -/
theorem face_one_eq {P Q R : List (C × Bool)} (ν : 𝟙_ C ⟶ lineObj (s d ++ (R ++ (Q ++ P))))
    (hg : ∀ x ∈ l₁ ++ l₂, ∃ h : s x = t x, g x = (castIso lineLetter h).hom)
    (hP : P = l₁.flatMap s) (hQ : R ++ Q = l₂.flatMap s)
    {φ : 𝟙_ C ⟶ lineObj ((t d ++ (R ++ (Q ++ P))))} (hφ : φ = ν ≫ inWord (o := lineLetter) []
      (R ++ (Q ++ P)) rfl rfl (g d)) :
    HEq (linePairing.turn (t d ++ (R ++ Q)) P (by simp)
        (show P ++ (t d ++ (R ++ Q)) = P ++ (t d ++ (R ++ Q)) from rfl) φ)
      ((linePairing.turn (s d ++ (R ++ Q)) P (by simp) rfl ν ≫
        castLine (show P ++ (s d ++ (R ++ Q)) = (l₁ ++ d :: l₂).flatMap s by simp [hP, hQ])) ≫
        blockLift g (l₁ ++ d :: l₂)) := by
  subst hφ
  have e₁ : l₁.flatMap s = l₁.flatMap t :=
    List.flatMap_congr fun x hx => (hg x (List.mem_append_left _ hx)).1
  have e₂ : l₂.flatMap s = l₂.flatMap t :=
    List.flatMap_congr fun x hx => (hg x (List.mem_append_right _ hx)).1
  rw [blockLift_single g l₁ l₂ d (fun x hx => hg x (List.mem_append_left _ hx))
    (fun x hx => hg x (List.mem_append_right _ hx)) (by simp) (by simp [e₁, e₂])]
  have key := LetterPairing.turn_comp_left linePairing_isCyclic (P := linePairing (C := C))
    (U := s d ++ (R ++ Q)) (U' := t d ++ (R ++ Q)) (V := P) (A := []) (B := P) (S := R ++ Q)
    (W := R ++ (Q ++ P)) (L' := P ++ (s d ++ (R ++ Q))) (M' := P ++ (t d ++ (R ++ Q)))
    (L := s d ++ (R ++ (Q ++ P))) (M := t d ++ (R ++ (Q ++ P))) (by simp) rfl (by simp) rfl rfl rfl
    (by simp) rfl rfl (by simp) rfl rfl ν (g d)
  rw [key]
  refine comp_heq (by simp [hP, hQ]) (by simp [hP, hQ, e₁, e₂]) (comp_castLine_heq _ _).symm ?_
  refine inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _ <;> simp [hP, hQ, e₁, e₂]

/-- **Two changed blocks**: the frame with a strip at the bottom and one at the top, turned. -/
theorem face_two_eq {P Q R : List (C × Bool)}
    (ν : 𝟙_ C ⟶ lineObj (s d ++ (R ++ (s d' ++ (Q ++ P)))))
    (hg : ∀ x ∈ l₁ ++ (l₂ ++ l₃), ∃ h : s x = t x, g x = (castIso lineLetter h).hom)
    (hP : P = l₁.flatMap s) (hR : R = l₂.flatMap s) (hQ : Q = l₃.flatMap s)
    {φ : 𝟙_ C ⟶ lineObj ((t d ++ (R ++ (t d' ++ (Q ++ P)))))}
    (hφ : φ = (ν ≫ inWord (o := lineLetter) [] (R ++ (s d' ++ (Q ++ P))) rfl rfl (g d)) ≫
      inWord (o := lineLetter) (t d ++ R) (Q ++ P) (by simp) (by simp) (g d')) :
    HEq (linePairing.turn (t d ++ (R ++ (t d' ++ Q))) P (by simp) rfl φ)
      ((linePairing.turn (s d ++ (R ++ (s d' ++ Q))) P (by simp) rfl ν ≫
        castLine (show P ++ (s d ++ (R ++ (s d' ++ Q))) = (l₁ ++ d :: (l₂ ++ d' :: l₃)).flatMap s
          by simp [hP, hR, hQ])) ≫
        blockLift g (l₁ ++ d :: (l₂ ++ d' :: l₃))) := by
  subst hφ
  have e₁ : l₁.flatMap s = l₁.flatMap t :=
    List.flatMap_congr fun x hx => (hg x (List.mem_append_left _ hx)).1
  have e₂ : l₂.flatMap s = l₂.flatMap t :=
    List.flatMap_congr fun x hx => (hg x (List.mem_append_right _ (List.mem_append_left _ hx))).1
  have e₃ : l₃.flatMap s = l₃.flatMap t :=
    List.flatMap_congr fun x hx => (hg x (List.mem_append_right _ (List.mem_append_right _ hx))).1
  have key₁ := LetterPairing.turn_comp_left linePairing_isCyclic (P := linePairing (C := C))
    (U := s d ++ (R ++ (s d' ++ Q))) (U' := t d ++ (R ++ (s d' ++ Q))) (V := P) (A := []) (B := P)
    (S := R ++ (s d' ++ Q)) (W := R ++ (s d' ++ (Q ++ P)))
    (L' := P ++ (s d ++ (R ++ (s d' ++ Q)))) (M' := P ++ (t d ++ (R ++ (s d' ++ Q))))
    (L := s d ++ (R ++ (s d' ++ (Q ++ P)))) (M := t d ++ (R ++ (s d' ++ (Q ++ P))))
    (by simp) rfl (by simp) rfl rfl rfl (by simp) rfl rfl (by simp) rfl rfl ν (g d)
  have key₂ := LetterPairing.turn_comp_left linePairing_isCyclic (P := linePairing (C := C))
    (U := t d ++ (R ++ (s d' ++ Q))) (U' := t d ++ (R ++ (t d' ++ Q))) (V := P) (A := t d ++ R)
    (B := P ++ (t d ++ R)) (S := Q) (W := Q ++ P)
    (L' := P ++ (t d ++ (R ++ (s d' ++ Q)))) (M' := P ++ (t d ++ (R ++ (t d' ++ Q))))
    (L := t d ++ (R ++ (s d' ++ (Q ++ P)))) (M := t d ++ (R ++ (t d' ++ (Q ++ P))))
    (by simp) rfl (by simp) rfl (by simp) (by simp) rfl (by simp) (by simp) rfl (by simp) (by simp)
    (ν ≫ inWord (o := lineLetter) [] (R ++ (s d' ++ (Q ++ P))) rfl rfl (g d)) (g d')
  rw [key₂, key₁, Category.assoc]
  refine comp_heq (by simp [hP, hR, hQ]) (by simp [hP, hR, hQ, e₁, e₂, e₃])
    (comp_castLine_heq _ _).symm (HEq.trans ?_ (LetterPairing.blockLift_pair g hg
      (L := P ++ (s d ++ (R ++ (s d' ++ Q)))) (L' := P ++ (t d ++ (R ++ (s d' ++ Q))))
      (L'' := P ++ (t d ++ (R ++ (t d' ++ Q)))) (by simp [hP, hR, hQ]) (by simp [hP, hR, hQ])
      (by simp [hP, hR, hQ]) (by simp [hP, hR, hQ])).symm)
  refine inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;>
    simp [hP, hR, hQ]

end BordismPresentation.StringNets
