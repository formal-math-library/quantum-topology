import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationSum

/-!
# An endomorphism slid along a drawing

An endomorphism of the colours, put at one end of a line of a diagram, may be moved along
crossings and round extrema, a downward end taking the dual. So whether the composite with it has
a given value is a choice at every end that is carried along the diagram.

## Main definitions

* `Canon.SlicedTangle.lineInsert`
* `Canon.SlicedTangle.lineBits`, `Canon.SlicedTangle.slideChain`

## Main results

* `Canon.SlicedTangle.isChain_slideChain`
* `Canon.SlicedTangle.slideChain_eq_constChain`
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.SlicedTangle

open scoped Classical

universe v u w w' x

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ : Type w}
  {F : κ → C} (f : ∀ c, F c ⟶ F c)

/-- The endomorphism at the end number `i` of a line, the identity if there is no such end. -/
def lineInsert : ∀ s : List (TangleEnd κ), ℕ → (endsObject F s ⟶ endsObject F s)
  | [], _ => 𝟙 _
  | a :: s, 0 => endHom f f a ⊗ₘ 𝟙 (endsObject F s)
  | a :: s, i + 1 => 𝟙 (endObject F a) ⊗ₘ lineInsert s i

/-- An end of the left part. -/
lemma lineInsert_append_left : ∀ (s t : List (TangleEnd κ)) {i : ℕ}, i < s.length →
    lineInsert f (s ++ t) i ≫ (tensorListAppendIso _ s t).hom =
      (tensorListAppendIso _ s t).hom ≫ (lineInsert f s i ⊗ₘ 𝟙 (endsObject F t))
  | [], _, i, h => absurd h (by simp)
  | a :: s, t, 0, _ => associator_inv_square (p := 𝟙 (endsObject F (s ++ t))) (by simp)
  | a :: s, t, i + 1, h =>
    associator_inv_square (lineInsert_append_left s t (i := i) (by simpa using h))

/-- An end of the right part. -/
lemma lineInsert_append_right : ∀ (s t : List (TangleEnd κ)) (i : ℕ),
    lineInsert f (s ++ t) (s.length + i) ≫ (tensorListAppendIso _ s t).hom =
      (tensorListAppendIso _ s t).hom ≫ (𝟙 (endsObject F s) ⊗ₘ lineInsert f t i)
  | [], t, i => by simp
  | a :: s, t, i => by
    have h := associator_inv_square (a := 𝟙 (endObject F a)) (lineInsert_append_right s t i)
    rw [List.length_cons, show s.length + 1 + i = s.length + i + 1 by omega]
    rw [id_tensorHom_id] at h
    exact h

section Pad

variable (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
  (g : endsObject F s ⟶ endsObject F t)

/-- A padded morphism between morphisms that respect the three parts of the lines. -/
lemma padEnds_sandwich {U : endsObject F (l ++ (s ++ r)) ⟶ endsObject F (l ++ (s ++ r))}
    {V : endsObject F (l ++ (t ++ r)) ⟶ endsObject F (l ++ (t ++ r))}
    {U' : endsObject F (s ++ r) ⟶ endsObject F (s ++ r)}
    {V' : endsObject F (t ++ r) ⟶ endsObject F (t ++ r)}
    {a b : endsObject F l ⟶ endsObject F l} {q : endsObject F s ⟶ endsObject F s}
    {u : endsObject F t ⟶ endsObject F t} {c d : endsObject F r ⟶ endsObject F r}
    (hU : U ≫ (tensorListAppendIso _ l (s ++ r)).hom =
      (tensorListAppendIso _ l (s ++ r)).hom ≫ (a ⊗ₘ U'))
    (hV : V ≫ (tensorListAppendIso _ l (t ++ r)).hom =
      (tensorListAppendIso _ l (t ++ r)).hom ≫ (b ⊗ₘ V'))
    (hU' : U' ≫ (tensorListAppendIso _ s r).hom = (tensorListAppendIso _ s r).hom ≫ (q ⊗ₘ c))
    (hV' : V' ≫ (tensorListAppendIso _ t r).hom = (tensorListAppendIso _ t r).hom ≫ (u ⊗ₘ d)) :
    U ≫ padEnds F l r g ≫ V = (tensorListAppendIso _ l (s ++ r)).hom ≫
      ((a ≫ b) ⊗ₘ ((tensorListAppendIso _ s r).hom ≫ ((q ≫ g ≫ u) ⊗ₘ (c ≫ d)) ≫
        (tensorListAppendIso _ t r).inv)) ≫ (tensorListAppendIso _ l (t ++ r)).inv := by
  refine (whiskerLeft_sandwich _ _ _ _ hU hV _).trans ?_
  rw [whiskerRight_sandwich _ _ _ _ hU' hV']

omit [RightRigidCategory C] in
private lemma id_square {X Y Z : C} (e : X ≅ Y ⊗ Z) : 𝟙 X ≫ e.hom = e.hom ≫ (𝟙 Y ⊗ₘ 𝟙 Z) := by simp

/-- An end to the left commutes with a padded morphism. -/
lemma padEnds_lineInsert_left {i : ℕ} (hi : i < l.length) :
    padEnds F l r g ≫ lineInsert f (l ++ (t ++ r)) i =
      lineInsert f (l ++ (s ++ r)) i ≫ padEnds F l r g := by
  have h₁ := padEnds_sandwich l r g (id_square _) (lineInsert_append_left f l _ hi)
    (id_square _) (id_square _)
  have h₂ := padEnds_sandwich l r g (lineInsert_append_left f l _ hi) (id_square _)
    (id_square _) (id_square _)
  simp only [Category.id_comp, Category.comp_id] at h₁ h₂
  exact h₁.trans h₂.symm

/-- An end to the right commutes with a padded morphism. -/
lemma padEnds_lineInsert_right (i : ℕ) :
    padEnds F l r g ≫ lineInsert f (l ++ (t ++ r)) (l.length + (t.length + i)) =
      lineInsert f (l ++ (s ++ r)) (l.length + (s.length + i)) ≫ padEnds F l r g := by
  have h₁ := padEnds_sandwich l r g (id_square _) (lineInsert_append_right f l _ _)
    (id_square _) (lineInsert_append_right f t r i)
  have h₂ := padEnds_sandwich l r g (lineInsert_append_right f l _ _) (id_square _)
    (lineInsert_append_right f s r i) (id_square _)
  simp only [Category.id_comp, Category.comp_id] at h₁ h₂
  exact h₁.trans h₂.symm

/-- An end on the top of a padded morphism. -/
lemma padEnds_lineInsert_top {i : ℕ} (hi : i < t.length) :
    padEnds F l r g ≫ lineInsert f (l ++ (t ++ r)) (l.length + i) =
      padEnds F l r (g ≫ lineInsert f t i) := by
  have h₁ := padEnds_sandwich l r g (id_square _) (lineInsert_append_right f l _ _)
    (id_square _) (lineInsert_append_left f t r hi)
  simp only [Category.id_comp] at h₁
  refine h₁.trans ?_
  simp [padEnds, id_tensorHom, tensorHom_id]

/-- An end on the bottom of a padded morphism. -/
lemma lineInsert_padEnds_bottom {i : ℕ} (hi : i < s.length) :
    lineInsert f (l ++ (s ++ r)) (l.length + i) ≫ padEnds F l r g =
      padEnds F l r (lineInsert f s i ≫ g) := by
  have h₁ := padEnds_sandwich l r g (lineInsert_append_right f l _ _) (id_square _)
    (lineInsert_append_left f s r hi) (id_square _)
  simp only [Category.comp_id] at h₁
  refine h₁.trans ?_
  simp [padEnds, id_tensorHom, tensorHom_id]

end Pad

variable [BraidedCategory C] [RibbonCategory C]
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

omit [RibbonCategory C] in
lemma crossingMap_insert (a a' : TangleEnd κ) (o : Bool) :
    crossingMap F a a' o ≫ (endHom f f a' ⊗ₘ 𝟙 _) = (𝟙 _ ⊗ₘ endHom f f a') ≫ crossingMap F a a' o ∧
      crossingMap F a a' o ≫ (𝟙 _ ⊗ₘ endHom f f a) = (endHom f f a ⊗ₘ 𝟙 _) ≫ crossingMap F a a' o := by
  cases o
  · simp only [crossingMap]
    exact ⟨by rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
        BraidedCategory.braiding_naturality],
      by rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
        BraidedCategory.braiding_naturality]⟩
  · exact ⟨(BraidedCategory.braiding_naturality _ _).symm,
      (BraidedCategory.braiding_naturality _ _).symm⟩

lemma cupMap_insert : ∀ a : TangleEnd κ,
    cupMap F a ≫ (endHom f f a ⊗ₘ 𝟙 _) = cupMap F a ≫ (𝟙 _ ⊗ₘ endHom f f a.flip)
  | (c, true) => by
    have e₁ := coevaluation_tensorHom (f c) (𝟙 (F c))
    have e₂ := coevaluation_tensorHom (𝟙 (F c)) (f c)
    rw [rightAdjointMate_id] at e₁
    exact e₁.trans (by rw [Category.id_comp]; exact (e₂.trans (by rw [Category.comp_id])).symm)
  | (c, false) => by
    have e₁ := leftCoevaluation_tensorHom (𝟙 (F c)) (f c)
    have e₂ := leftCoevaluation_tensorHom (f c) (𝟙 (F c))
    rw [rightAdjointMate_id] at e₂
    exact e₁.trans (by rw [Category.comp_id]; exact (e₂.trans (by rw [Category.id_comp])).symm)

lemma insert_capMap : ∀ a : TangleEnd κ,
    (endHom f f a ⊗ₘ 𝟙 _) ≫ capMap F a = (𝟙 _ ⊗ₘ endHom f f a.flip) ≫ capMap F a
  | (c, true) => by
    have e₁ := tensorHom_leftEvaluation (f c) (𝟙 (F c))
    have e₂ := tensorHom_leftEvaluation (𝟙 (F c)) (f c)
    rw [rightAdjointMate_id] at e₁
    exact e₁.trans (by rw [Category.comp_id]; exact (e₂.trans (by rw [Category.id_comp])).symm)
  | (c, false) => by
    have e₁ := tensorHom_evaluation (𝟙 (F c)) (f c)
    have e₂ := tensorHom_evaluation (f c) (𝟙 (F c))
    rw [rightAdjointMate_id] at e₂
    exact e₁.trans (by rw [Category.id_comp]; exact (e₂.trans (by rw [Category.comp_id])).symm)

omit [BraidedCategory C] [RibbonCategory C] in
lemma lineInsert_pair (a b : TangleEnd κ) :
    lineInsert f [a, b] 0 =
      endHom f f a ⊗ₘ (𝟙 (endObject F b) ⊗ₘ 𝟙 (𝟙_ C)) := by
  rw [id_tensorHom_id]
  rfl

/-- The endomorphism changes places at a crossing and turns round an extremum. -/
lemma Generator.eval_insert : ∀ g : Generator κ Coupon,
    match g with
    | .crossing a a' o =>
        (Generator.crossing a a' o).eval F G ≫ lineInsert f [a', a] 0 =
            lineInsert f [a, a'] 1 ≫ (Generator.crossing a a' o).eval F G ∧
          (Generator.crossing a a' o).eval F G ≫ lineInsert f [a', a] 1 =
            lineInsert f [a, a'] 0 ≫ (Generator.crossing a a' o).eval F G
    | .cup a => (Generator.cup a).eval F G ≫ lineInsert f [a, a.flip] 0 =
        (Generator.cup a).eval F G ≫ lineInsert f [a, a.flip] 1
    | .cap a => lineInsert f [a, a.flip] 0 ≫ (Generator.cap a).eval F G =
        lineInsert f [a, a.flip] 1 ≫ (Generator.cap a).eval F G
    | .coupon _ => True
  | .crossing a a' o => by
    refine ⟨?_, ?_⟩
    · rw [lineInsert_pair]
      exact rightUnitor_square (crossingMap_insert f a a' o).1
    · rw [lineInsert_pair f a a']
      exact rightUnitor_square (crossingMap_insert f a a' o).2
  | .cup a => by
    show _ ≫ lineInsert f [a, a.flip] 0 = _
    rw [lineInsert_pair]
    exact (cup_square (cupMap_insert f a)).trans (cup_square rfl).symm
  | .cap a => by
    show lineInsert f [a, a.flip] 0 ≫ _ = _
    rw [lineInsert_pair]
    exact (cap_square (insert_capMap f a)).symm.trans (cap_square rfl)
  | .coupon _ => trivial

variable (δ : κ) {α : Type x} (x₀ : α)

/-- The choice at every end: whether the value there is `x₀`, at the label `δ`. -/
def lineBits : List (TangleEnd κ) → (ℕ → α) → List Bool
  | [], _ => []
  | a :: s, Φ => (if a.1 = δ then decide (Φ 0 = x₀) else true) :: lineBits s fun i => Φ (i + 1)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
lemma length_lineBits : ∀ (s : List (TangleEnd κ)) (Φ : ℕ → α),
    (lineBits δ x₀ s Φ).length = s.length
  | [], _ => rfl
  | _ :: s, _ => congrArg (· + 1) (length_lineBits s _)

lemma lineBits_append : ∀ (s t : List (TangleEnd κ)) (Φ : ℕ → α),
    lineBits δ x₀ (s ++ t) Φ = lineBits δ x₀ s Φ ++ lineBits δ x₀ t fun i => Φ (s.length + i)
  | [], t, Φ => by simp [lineBits]
  | a :: s, t, Φ => by
    simp [lineBits, lineBits_append s t, Nat.add_right_comm]

lemma lineBits_congr : ∀ (s : List (TangleEnd κ)) {Φ Ψ : ℕ → α},
    (∀ i < s.length, Φ i = Ψ i) → lineBits δ x₀ s Φ = lineBits δ x₀ s Ψ
  | [], _, _, _ => rfl
  | a :: s, Φ, Ψ, h => by
    simp only [lineBits, h 0 (by simp)]
    rw [lineBits_congr s fun i hi => h (i + 1) (by simpa using hi)]

lemma lineBits_mem : ∀ (s : List (TangleEnd κ)) (Φ : ℕ → α),
    lineBits δ x₀ s Φ ∈ ColourSplit.patterns δ s
  | [], _ => by simp [lineBits, ColourSplit.patterns]
  | a :: s, Φ => Finset.mem_image.2 ⟨(if a.1 = δ then decide (Φ 0 = x₀) else true,
      lineBits δ x₀ s fun i => Φ (i + 1)), Finset.mem_product.2
      ⟨by by_cases h : a.1 = δ <;> simp [ColourSplit.bits, h, em], lineBits_mem s _⟩, rfl⟩

/-- The ends where a constant choice is made. -/
lemma decide_eq_of_lineBits_eq {b : Bool} : ∀ {s : List (TangleEnd κ)} {Φ : ℕ → α},
    lineBits δ x₀ s Φ = ColourSplit.constPattern δ b s →
      ∀ i (hi : i < s.length), s[i].1 = δ → decide (Φ i = x₀) = b
  | a :: s, Φ, h, 0, _, ha => by
    simp only [lineBits, ColourSplit.constPattern, List.map_cons, List.cons.injEq] at h
    rw [if_pos (show a.1 = δ from ha), if_pos (show a.1 = δ from ha)] at h
    exact h.1
  | a :: s, Φ, h, i + 1, hi, ha => by
    simp only [lineBits, ColourSplit.constPattern, List.map_cons, List.cons.injEq] at h
    exact decide_eq_of_lineBits_eq h.2 i (by simpa using hi) (by simpa using ha)

variable {s t : List (TangleEnd κ)}

/-- The value with the endomorphism at the ends of the line at the bottom of a word. -/
def bottomValues (w : List (Slice κ Coupon)) (h : IsPath s w t)
    (Λ : (endsObject F s ⟶ endsObject F t) → α) (i : ℕ) : α :=
  Λ (lineInsert f s i ≫ evalPath F G w h)

/-- The choices on the lines above the slices of a word. -/
def slideChain : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon)), IsPath s w t →
    ((endsObject F s ⟶ endsObject F t) → α) → List (List Bool)
  | _, _, [], _, _ => []
  | _, _, x :: w, h, Λ =>
    let Λ' := fun g => Λ (eqToHom (congrArg (endsObject F) h.1.symm) ≫ x.eval F G ≫ g)
    lineBits δ x₀ x.tgt (bottomValues f G w h.2 Λ') :: slideChain w h.2 Λ'

lemma slideChain_mem : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon))
    (h : IsPath s w t) (Λ : (endsObject F s ⟶ endsObject F t) → α),
    slideChain f G δ x₀ w h Λ ∈ ColourSplit.chains δ w
  | _, _, [], _, _ => by simp [slideChain, ColourSplit.chains]
  | _, _, x :: w, h, Λ => Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2
      ⟨lineBits_mem δ x₀ _ _, slideChain_mem w h.2 _⟩, rfl⟩

/-- The choice above a slice is carried from the choice below it. -/
lemma isStep_lineBits (x : Slice κ Coupon) {t : List (TangleEnd κ)}
    (g : endsObject F x.tgt ⟶ endsObject F t) (Λ : (endsObject F x.src ⟶ endsObject F t) → α) :
    ColourSplit.IsStep x (lineBits δ x₀ x.src fun i => Λ (lineInsert f x.src i ≫ x.eval F G ≫ g))
      (lineBits δ x₀ x.tgt fun i => Λ (x.eval F G ≫ lineInsert f x.tgt i ≫ g)) := by
  obtain ⟨l, γ, r⟩ := x
  set Φ : ℕ → α := fun i => Λ (lineInsert f _ i ≫ Slice.eval F G ⟨l, γ, r⟩ ≫ g)
  set Ψ : ℕ → α := fun i => Λ (Slice.eval F G ⟨l, γ, r⟩ ≫ lineInsert f _ i ≫ g)
  refine ⟨lineBits δ x₀ l Φ, lineBits δ x₀ γ.src fun i => Φ (l.length + i),
    lineBits δ x₀ γ.tgt fun i => Ψ (l.length + i),
    lineBits δ x₀ r fun i => Φ (l.length + (γ.src.length + i)), ?_, ?_, length_lineBits δ x₀ _ _,
    length_lineBits δ x₀ _ _, length_lineBits δ x₀ _ _, ?_⟩
  · show lineBits δ x₀ (l ++ (γ.src ++ r)) Φ = _
    rw [lineBits_append, lineBits_append]
  · show lineBits δ x₀ (l ++ (γ.tgt ++ r)) Ψ = _
    rw [lineBits_append, lineBits_append]
    refine congrArg₂ (· ++ ·) (lineBits_congr δ x₀ _ fun i hi => ?_)
      (congrArg (_ ++ ·) (lineBits_congr δ x₀ _ fun i _ => ?_))
    · exact congrArg Λ (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g)
        (padEnds_lineInsert_left f l r (γ.eval F G) hi))).trans (Category.assoc _ _ _))
    · exact congrArg Λ (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g)
        (padEnds_lineInsert_right f l r (γ.eval F G) i))).trans (Category.assoc _ _ _))
  have hg := Generator.eval_insert f G γ
  have top : ∀ j, j < γ.tgt.length →
      Ψ (l.length + j) = Λ (padEnds F l r (γ.eval F G ≫ lineInsert f γ.tgt j) ≫ g) := fun j hj =>
    congrArg Λ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g)
      (padEnds_lineInsert_top f l r (γ.eval F G) hj)))
  have bot : ∀ j, j < γ.src.length →
      Φ (l.length + j) = Λ (padEnds F l r (lineInsert f γ.src j ≫ γ.eval F G) ≫ g) := fun j hj =>
    congrArg Λ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g)
      (lineInsert_padEnds_bottom f l r (γ.eval F G) hj)))
  cases γ with
  | crossing a a' o =>
    have e₀ : Ψ (l.length + 0) = Φ (l.length + 1) := by
      rw [top 0 (by simp [Generator.tgt]), bot 1 (by simp [Generator.src])]
      exact congrArg (fun h => Λ (padEnds F l r h ≫ g)) hg.1
    have e₁ : Ψ (l.length + 1) = Φ (l.length + 0) := by
      rw [top 1 (by simp [Generator.tgt]), bot 0 (by simp [Generator.src])]
      exact congrArg (fun h => Λ (padEnds F l r h ≫ g)) hg.2
    exact ⟨_, _, rfl, by simp only [Generator.tgt, lineBits, e₀, e₁]⟩
  | cup a =>
    have e : Ψ (l.length + 0) = Ψ (l.length + 1) := by
      rw [top 0 (by simp [Generator.tgt]), top 1 (by simp [Generator.tgt])]
      exact congrArg (fun h => Λ (padEnds F l r h ≫ g)) hg
    exact ⟨_, by
      simp only [Generator.tgt, lineBits, e, show (a.flip).1 = a.1 from rfl]
      rfl⟩
  | cap a =>
    have e : Φ (l.length + 0) = Φ (l.length + 1) := by
      rw [bot 0 (by simp [Generator.src]), bot 1 (by simp [Generator.src])]
      exact congrArg (fun h => Λ (padEnds F l r h ≫ g)) hg
    exact ⟨_, by
      simp only [Generator.src, lineBits, e, show (a.flip).1 = a.1 from rfl]
      rfl⟩
  | coupon _ => trivial

/-- **Sliding.** The choices on the lines of a word are carried from the choice on its bottom. -/
theorem isChain_slideChain : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ Coupon))
    (h : IsPath s w t) (Λ : (endsObject F s ⟶ endsObject F t) → α),
    ColourSplit.IsChain (lineBits δ x₀ s (bottomValues f G w h Λ)) w
      (slideChain f G δ x₀ w h Λ)
  | _, _, [], _, _ => trivial
  | _, _, x :: w, h, Λ => by
    obtain ⟨rfl, h'⟩ := h
    refine ⟨?_, isChain_slideChain w h' _⟩
    have e := isStep_lineBits f G δ x₀ x (evalPath F G w h') Λ
    convert e using 3 <;> simp [bottomValues, evalPath]

/-- Where the choices are constant, so are the values at all ends of the label above a slice. -/
theorem slideChain_eq_constChain {b : Bool} : ∀ {s t u : List (TangleEnd κ)}
    {w p q : List (Slice κ Coupon)} (h : IsPath s w t)
    (Λ : (endsObject F s ⟶ endsObject F t) → α),
    slideChain f G δ x₀ w h Λ = ColourSplit.constChain δ b w →
      w = p ++ q → p ≠ [] → ∀ (hp : IsPath s p u) (hq : IsPath u q t) (i : ℕ) (hi : i < u.length),
        u[i].1 = δ →
          decide (Λ (evalPath F G p hp ≫ lineInsert f u i ≫ evalPath F G q hq) = x₀) = b
  | _, _, _, _, [], _, _, _, _, _, hne, _, _, _, _, _ => absurd rfl hne
  | s, t, u, _, x :: p, q, h, Λ, e, rfl, _, hp, hq, i, hi, hδ => by
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨-, hp'⟩ := hp
    simp only [List.cons_append, slideChain, ColourSplit.constChain, List.map_cons,
      List.cons.injEq] at e
    rcases p with _ | ⟨y, p⟩
    · obtain rfl : x.tgt = u := hp'
      have := decide_eq_of_lineBits_eq δ x₀ e.1 i hi hδ
      simpa [bottomValues, evalPath] using this
    · have := slideChain_eq_constChain (p := y :: p) (q := q) (u := u) h' _ e.2 rfl (by simp)
        hp' hq i hi hδ
      simpa [evalPath] using this

end Canon.SlicedTangle

end
