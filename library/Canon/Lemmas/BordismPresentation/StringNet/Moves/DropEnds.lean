import Canon.Lemmas.BordismPresentation.StringNet.Words.LinePairing
import Canon.Lemmas.BordismPresentation.StringNet.Words.Post

/-!
# Chosen letters of a line closed

Morphisms to the unit out of the letters act on a line wherever a choice says so, the other letters
staying.  Two choices one after the other make one, and a single letter closed is a morphism inside
the word.

## Main definitions and results

* `BordismPresentation.StringNets.keptLine`, `dropEnds`: the shorter line and the morphism to it.
* `BordismPresentation.StringNets.dropEnds_dropEnds`: two choices make one.
* `BordismPresentation.StringNets.dropEnds_single`: one letter closed.
* `BordismPresentation.StringNets.dropEnds_map_heq`: letters named in another way.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj castLine)

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {α : Type w} (g : α → C × Bool) (p : α → Bool)

/-- The letters of a line that are not chosen. -/
def keptLine : List α → List (C × Bool)
  | [] => []
  | x :: l => cond (p x) (keptLine l) (g x :: keptLine l)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem keptLine_eq (l : List α) : keptLine g p l = (l.filter fun x => !p x).map g := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [keptLine, h, ih]

/-- One more letter in front, closed or kept. -/
def dropCons : ∀ (b : Bool) (a : C × Bool) {L : List (C × Bool)} {A : C},
    (_root_.StringNet.signed a.2 a.1 ⟶ 𝟙_ C) → (A ⟶ lineObj L) →
      (_root_.StringNet.signed a.2 a.1 ⊗ A ⟶ lineObj (cond b L (a :: L)))
  | true, _, L, _, d, f => (d ⊗ₘ f) ≫ (λ_ (lineObj L)).hom
  | false, a, _, _, _, f => 𝟙 (_root_.StringNet.signed a.2 a.1) ⊗ₘ f

variable (δ : ∀ x, _root_.StringNet.signed (g x).2 (g x).1 ⟶ 𝟙_ C)

/-- The chosen letters closed. -/
def dropEnds : ∀ l : List α, lineObj (l.map g) ⟶ lineObj (keptLine g p l)
  | [] => 𝟙 _
  | x :: l => dropCons (p x) (g x) (δ x) (dropEnds l)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Composites of morphisms that are the same up to equalities of objects. -/
theorem comp_heq_comp {X X' Y Y' Z Z' : C} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (hf : HEq f f') {h : Y ⟶ Z} {h' : Y' ⟶ Z'} (hh : HEq h h') :
    HEq (f ≫ h) (f' ≫ h') := by
  subst hX hY hZ hf hh
  rfl

theorem dropCons_congr {b b' : Bool} (hb : b = b') (a : C × Bool) {L L' : List (C × Bool)} {A : C}
    (hL : L = L') (d : _root_.StringNet.signed a.2 a.1 ⟶ 𝟙_ C) {f : A ⟶ lineObj L}
    {f' : A ⟶ lineObj L'} (hf : HEq f f') : HEq (dropCons b a d f) (dropCons b' a d f') := by
  subst hb hL hf
  rfl

theorem dropCons_comp (a : C × Bool) {L M : List (C × Bool)} {A : C}
    (d : _root_.StringNet.signed a.2 a.1 ⟶ 𝟙_ C) (f : A ⟶ lineObj L) (f' : lineObj L ⟶ lineObj M) :
    dropCons true a d f ≫ f' = dropCons true a d (f ≫ f') := by
  show ((d ⊗ₘ f) ≫ (λ_ (lineObj L)).hom) ≫ f' = (d ⊗ₘ (f ≫ f')) ≫ (λ_ (lineObj M)).hom
  rw [Category.assoc, ← leftUnitor_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.comp_id]

theorem dropCons_false_comp (b : Bool) (a : C × Bool) {L L₂ M N : List (C × Bool)} {A : C}
    (d : _root_.StringNet.signed a.2 a.1 ⟶ 𝟙_ C) (f : A ⟶ lineObj L) (e : L = L₂) (e' : M = N)
    (h : a :: L = a :: L₂) (h' : cond b M (a :: M) = cond b N (a :: N))
    (F : lineObj L₂ ⟶ lineObj M) :
    dropCons false a d f ≫ castLine h ≫ dropCons b a d F ≫ castLine h' =
      dropCons b a d (f ≫ castLine e ≫ F ≫ castLine e') := by
  subst e e'
  cases b
  · simp [dropCons, castLine]
  · simp [dropCons, castLine]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- **Closing some letters and then others closes both.** -/
theorem dropEnds_dropEnds (q r : α → Bool) : ∀ (l : List α)
    (e : keptLine g q l = (l.filter fun x => !q x).map g)
    (e' : keptLine g r (l.filter fun x => !q x) = keptLine g (fun x => q x || r x) l),
    dropEnds g q δ l ≫ castLine e ≫ dropEnds g r δ (l.filter fun x => !q x) ≫ castLine e' =
      dropEnds g (fun x => q x || r x) δ l
  | [], e, e' => by
    simp [dropEnds, keptLine, castLine]
  | x :: l, e, e' => by
    have e₀ := keptLine_eq g q l
    have e₀' : keptLine g r (l.filter fun x => !q x) = keptLine g (fun x => q x || r x) l := by
      simp [keptLine_eq, List.filter_filter, Bool.and_comm]
    have ih := dropEnds_dropEnds q r l e₀ e₀'
    have hcast : ∀ {L L' M M' : List (C × Bool)} {F : lineObj L' ⟶ lineObj M} (h : L = L')
        (h' : M = M'), HEq (castLine h ≫ F ≫ castLine h') F := fun h h' => by
      subst h h'
      simp [castLine]
    refine eq_of_heq ?_
    cases hq : q x with
    | true =>
      have hf : (x :: l).filter (fun x => !q x) = l.filter fun x => !q x := by simp [hq]
      refine HEq.trans (comp_heq_comp (f' := dropCons true (g x) (δ x) (dropEnds g q δ l))
        (h' := castLine e₀ ≫ dropEnds g r δ (l.filter fun x => !q x) ≫ castLine e₀') rfl
        (by simp [hq]) (by simp [keptLine, hq]) (dropCons_congr hq _ rfl _ HEq.rfl) ?_) ?_
      · exact (hcast _ _).trans ((congr_arg_heq (dropEnds g r δ) hf).trans (hcast _ _).symm)
      · rw [dropCons_comp, ih]
        exact dropCons_congr (by simp [hq]) _ rfl _ HEq.rfl
    | false =>
      have hf : (x :: l).filter (fun x => !q x) = x :: l.filter fun x => !q x := by simp [hq]
      have h₁ : g x :: keptLine g q l = g x :: (l.filter fun x => !q x).map g := by rw [e₀]
      have h₂ : cond (r x) (keptLine g r (l.filter fun x => !q x))
          (g x :: keptLine g r (l.filter fun x => !q x)) =
          cond (r x) (keptLine g (fun x => q x || r x) l)
            (g x :: keptLine g (fun x => q x || r x) l) := by rw [e₀']
      refine HEq.trans (comp_heq_comp (f' := dropCons false (g x) (δ x) (dropEnds g q δ l))
        (h' := castLine h₁ ≫ dropCons (r x) (g x) (δ x)
          (dropEnds g r δ (l.filter fun x => !q x)) ≫ castLine h₂) rfl
        (by simp [hq]) (by simp [keptLine, hq]) (dropCons_congr hq _ rfl _ HEq.rfl) ?_) ?_
      · exact (hcast _ _).trans ((congr_arg_heq (dropEnds g r δ) hf).trans (hcast _ _).symm)
      · rw [dropCons_false_comp (r x) (g x) (δ x) _ e₀ e₀', ih]
        exact dropCons_congr (by simp [hq]) _ rfl _ HEq.rfl

/-- The closing depends only on the letters of the line and on the choices there. -/
theorem dropEnds_map_heq {β : Type*} (f : β → α) (g' : β → C × Bool) (p' : β → Bool)
    (δ' : ∀ y, _root_.StringNet.signed (g' y).2 (g' y).1 ⟶ 𝟙_ C) : ∀ (l : List β)
    (_ : ∀ y ∈ l, g (f y) = g' y ∧ p (f y) = p' y ∧ (p' y = true → HEq (δ (f y)) (δ' y))),
    HEq (dropEnds g p δ (l.map f)) (dropEnds g' p' δ' l)
  | [], _ => HEq.rfl
  | y :: l, h => by
    obtain ⟨hg, hp, hd⟩ := h y List.mem_cons_self
    have h' := fun z hz => h z (List.mem_cons_of_mem y hz)
    have ih := dropEnds_map_heq f g' p' δ' l h'
    have e₀ : (l.map f).map g = l.map g' := by
      rw [List.map_map]
      exact List.map_congr_left fun z hz => (h' z hz).1
    have e₁ : keptLine g p (l.map f) = keptLine g' p' l := by
      rw [keptLine_eq, keptLine_eq, List.filter_map, List.map_map,
        List.filter_congr (q := fun z => !p' z) fun z hz => by simp [(h' z hz).2.1]]
      exact List.map_congr_left fun z hz => (h' z (List.mem_of_mem_filter hz)).1
    show HEq (dropCons (p (f y)) (g (f y)) (δ (f y)) (dropEnds g p δ (l.map f)))
      (dropCons (p' y) (g' y) (δ' y) (dropEnds g' p' δ' l))
    have key : ∀ (b : Bool) {a a' : C × Bool} {L L' M M' : List (C × Bool)}
        (d : _root_.StringNet.signed a.2 a.1 ⟶ 𝟙_ C)
        (d' : _root_.StringNet.signed a'.2 a'.1 ⟶ 𝟙_ C) (F : lineObj L ⟶ lineObj M)
        (F' : lineObj L' ⟶ lineObj M'), a = a' → (b = true → HEq d d') → L = L' → M = M' →
          HEq F F' → HEq (dropCons b a d F) (dropCons b a' d' F') := by
      intro b a a' L L' M M' d d' F F' ha hd hL hM hF
      subst ha hL hM hF
      cases b
      · rfl
      · obtain rfl := eq_of_heq (hd rfl)
        rfl
    rw [hp]
    exact key _ _ _ _ _ hg hd e₀ e₁ ih

/-- Closing no letter. -/
theorem dropEnds_none : ∀ (l : List α) (_ : ∀ x ∈ l, p x = false) (e : l.map g = keptLine g p l),
    dropEnds g p δ l = castLine e
  | [], _, _ => rfl
  | x :: l, hp, e => by
    have hx := hp x List.mem_cons_self
    have e₀ : l.map g = keptLine g p l := by
      simpa [keptLine, hx] using e
    have key : ∀ {L M : List (C × Bool)} (h : L = M) (h' : g x :: L = g x :: M),
        dropCons false (g x) (δ x) (castLine h) = castLine h' := fun h h' => by
      subst h
      simp [dropCons, castLine]
    refine eq_of_heq (HEq.trans (dropCons_congr hx _ rfl _
      (heq_of_eq (dropEnds_none l (fun y hy => hp y (List.mem_cons_of_mem x hy)) e₀))) ?_)
    rw [key e₀ (congrArg (g x :: ·) e₀)]
    have hh : ∀ {L M M' : List (C × Bool)} (h : L = M) (h' : L = M'),
        HEq (castLine h) (castLine h') := fun h h' => by
      subst h h'
      rfl
    exact hh _ _

/-- One letter closed in front. -/
theorem dropCons_castLine (a : C × Bool) (d : _root_.StringNet.signed a.2 a.1 ⟶ 𝟙_ C)
    {L W : List (C × Bool)} (e : W = L) (h : a :: W = [] ++ ([a] ++ W))
    (h' : L = [] ++ ([] ++ W)) :
    dropCons true a d (castLine e) = inWord (o := lineLetter) [] W h h' ((ρ_ _).hom ≫ d) := by
  subst e
  simp [dropCons, castLine, inWord, onRight_nil, onLeft, tensorHom_def]

/-- A letter kept in front of a morphism inside a word. -/
theorem dropCons_inWord (b a : C × Bool) (d : _root_.StringNet.signed b.2 b.1 ⟶ 𝟙_ C)
    (φ : lineObj [a] ⟶ lineObj []) {L L₀ U W : List (C × Bool)} (k : L₀ = U ++ ([a] ++ W))
    (k' : L = U ++ ([] ++ W)) (h : b :: L₀ = (b :: U) ++ ([a] ++ W))
    (h' : b :: L = (b :: U) ++ ([] ++ W)) :
    dropCons false b d (inWord (o := lineLetter) U W k k' φ) =
      inWord (o := lineLetter) (b :: U) W h h' φ := by
  subst k k'
  simp [dropCons, inWord, onRight]

/-- **One letter closed is a morphism inside the word.** -/
theorem dropEnds_single {x : α} (hx : p x = true) : ∀ (A B : List α) (_ : ∀ y ∈ A, p y = false)
    (_ : ∀ y ∈ B, p y = false)
    (h : (A ++ x :: B).map g = A.map g ++ ([g x] ++ B.map g))
    (h' : keptLine g p (A ++ x :: B) = A.map g ++ ([] ++ B.map g)),
    dropEnds g p δ (A ++ x :: B) =
      inWord (o := lineLetter) (A.map g) (B.map g) h h' ((ρ_ _).hom ≫ δ x)
  | [], B, _, hB, h, h' => by
    have e₀ : B.map g = keptLine g p B := by
      rw [keptLine_eq, List.filter_eq_self.2 fun y hy => by simp [hB y hy]]
    refine eq_of_heq (HEq.trans (dropCons_congr hx _ rfl _
      (heq_of_eq (dropEnds_none g p δ B hB e₀))) ?_)
    rw [dropCons_castLine (g x) (δ x) e₀ rfl (by simp [e₀])]
    refine inWord_heq _ _ rfl ?_ rfl rfl _ _ _ _ _
    simp [keptLine, hx]
  | y :: A, B, hA, hB, h, h' => by
    have hy := hA y List.mem_cons_self
    have k : (A ++ x :: B).map g = A.map g ++ ([g x] ++ B.map g) := by simp
    have k' : keptLine g p (A ++ x :: B) = A.map g ++ ([] ++ B.map g) := by
      simpa [keptLine, hy] using h'
    refine eq_of_heq (HEq.trans (dropCons_congr hy _ rfl _ (heq_of_eq
      (dropEnds_single hx A B (fun z hz => hA z (List.mem_cons_of_mem y hz)) hB k k'))) ?_)
    rw [dropCons_inWord (g y) (g x) (δ y) _ k k' (by simp [k]) (by simp [k'])]
    refine inWord_heq _ _ rfl ?_ rfl rfl _ _ _ _ _
    simp [keptLine, hy]

end BordismPresentation.StringNets
