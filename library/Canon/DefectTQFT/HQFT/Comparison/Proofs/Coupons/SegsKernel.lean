/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.CellDegrees

/-!
# The weights of a level of coupons on cells

A coupon between two sides from the bottom to the top acts on the cells between them; given the
matrices of these actions, a level of coupons carries the cells of its bottom row to those of its
top row with the products of their entries as coefficients.

## Main definitions

* `FieldTheoryResults.CouponRows.cellLists`: the lists of cells of a given length.
* `FieldTheoryResults.CouponRows.IsSegMatrix`: the matrices of the coupons of a level, at sides after them
  of given degrees.
* `FieldTheoryResults.CouponRows.SegsAdmissible`: the sides after the coupons of a level have such degrees.
* `FieldTheoryResults.CouponRows.segsKernel`: the products of their entries.

## Main results

* `FieldTheoryResults.CouponRows.sum_cellLists_add`: a sum over the cells of two parts.
* `FieldTheoryResults.CouponRows.cellsVector_segsMap`: the action of a level.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.SurgeryHQFT
open DefectTQFT DefectTQFT.SurgeryHQFT

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

section Lists

variable {J I₀ : Type*} [Fintype J] [Fintype I₀]

variable (J I₀) in
open scoped Classical in
/-- The lists of cells of length `a`. -/
def cellLists : ℕ → Finset (List (Cell J I₀))
  | 0 => {[]}
  | a + 1 => (Finset.univ ×ˢ cellLists a).image fun p => p.1 :: p.2

theorem length_of_mem_cellLists : ∀ {a : ℕ} {l : List (Cell J I₀)},
    l ∈ cellLists J I₀ a → l.length = a
  | 0, l, h => by
    simp only [cellLists, Finset.mem_singleton] at h
    simp [h]
  | a + 1, l, h => by
    classical
    simp only [cellLists, Finset.mem_image, Finset.mem_product] at h
    obtain ⟨p, hp, rfl⟩ := h
    simp [length_of_mem_cellLists hp.2]

/-- Every list of cells has its length. -/
theorem mem_cellLists_of_length : ∀ {a : ℕ} {l : List (Cell J I₀)},
    l.length = a → l ∈ cellLists J I₀ a
  | 0, l, h => by simp [cellLists, List.length_eq_zero_iff.1 h]
  | a + 1, [], h => by simp at h
  | a + 1, y :: l, h => by
    classical
    simp only [cellLists, Finset.mem_image, Finset.mem_product]
    exact ⟨(y, l), ⟨Finset.mem_univ y, mem_cellLists_of_length (Nat.succ.inj h)⟩, rfl⟩

theorem sum_cellLists_zero {M : Type*} [AddCommMonoid M] (F : List (Cell J I₀) → M) :
    ∑ l ∈ cellLists J I₀ 0, F l = F [] := by
  classical
  simp [cellLists]

theorem sum_cellLists_succ {M : Type*} [AddCommMonoid M] (a : ℕ)
    (F : List (Cell J I₀) → M) :
    ∑ l ∈ cellLists J I₀ (a + 1), F l = ∑ y, ∑ l ∈ cellLists J I₀ a, F (y :: l) := by
  classical
  rw [cellLists, Finset.sum_image (fun p _ q _ h => by
    obtain ⟨h₁, h₂⟩ := List.cons_eq_cons.1 h
    exact Prod.ext h₁ h₂), Finset.sum_product]

/-- **A sum over the cells of two parts.** -/
theorem sum_cellLists_add {M : Type*} [AddCommMonoid M] : ∀ (a b : ℕ)
    (F : List (Cell J I₀) → M), ∑ l ∈ cellLists J I₀ (a + b), F l =
      ∑ l₁ ∈ cellLists J I₀ a, ∑ l₂ ∈ cellLists J I₀ b, F (l₁ ++ l₂)
  | 0, b, F => by simp [sum_cellLists_zero]
  | a + 1, b, F => by
    rw [Nat.add_right_comm, sum_cellLists_succ, sum_cellLists_succ]
    exact Finset.sum_congr rfl fun y _ => sum_cellLists_add a b fun l => F (y :: l)

end Lists

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} [DecidableEq J]
  (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] {G : Type w}
  [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))
  {ι : Type} (hi lo : ι → J) {M : ℕ} (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)
  (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
    slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))

open scoped Classical in
/-- **The product of the entries of the coupons of a level** at the cells of its bottom row and
those of its top row from the side `v` on; the cells of a slit that passes stay. -/
def segsKernel (W : Fin M → J → J → List (Cell J I₀) → List (Cell J I₀) → k) :
    List (Fin M ⊕ (G × ι)) → J → List (Cell J I₀) → List (Cell J I₀) → k
  | [], _, l, l' => if l = [] ∧ l' = [] then 1 else 0
  | .inl c :: r, v, l, l' =>
    if endSide v (l'.take (inputs c).length) = endSide v (l.take (outputs c).length) then
      W c v (endSide v (l.take (outputs c).length)) (l.take (outputs c).length)
          (l'.take (inputs c).length) *
        segsKernel W r (endSide v (l.take (outputs c).length)) (l.drop (outputs c).length)
          (l'.drop (inputs c).length)
    else 0
  | .inr _ :: r, _, y :: l, y' :: l' => if y = y' then segsKernel W r y.side l l' else 0
  | .inr _ :: _, _, _, _ => 0

variable [Fintype J] [Fintype I₀]

/-- `W` is the matrix of every coupon `c` on the cells between two sides, the one after them of a
degree in `P c`. -/
def IsSegMatrix (P : Fin M → G → Prop)
    (W : Fin M → J → J → List (Cell J I₀) → List (Cell J I₀) → k) : Prop :=
  ∀ (c : Fin M) (v t' : J), P c (deg t') → ∀ l ∈ cellLists J I₀ (outputs c).length,
    segWeight k hi lo inputs outputs shift mc c v t'
        (cellsVector S S' D B B' hR hS (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) v l
          (endTo S t')) =
      ∑ l' ∈ cellLists J I₀ (inputs c).length, W c v t' l l' •
        cellsVector S S' D B B' hR hS (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) v l'
          (endTo S t')

omit [DecidableEq J] [Fintype J] [Fintype I₀] in
/-- The cells of a part of a row are linear in their end. -/
theorem cellsVector_sum_smul {α : Type*} (A : Finset α) (a : α → k) :
    ∀ (ts : List (G × J × J)) (v : J) (l : List (Cell J I₀)) {X : C} (e : α → ∀ j, S j ⟶ X),
    cellsVector S S' D B B' hR hS ts v l (fun j => ∑ i ∈ A, a i • e i j) =
      ∑ i ∈ A, a i • cellsVector S S' D B B' hR hS ts v l (e i)
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, _ => by simp [cellsVector]
  | _ :: _, _, [], _, _ => by simp [cellsVector]
  | t :: ts, v, y :: l, _, e => by
    simp only [cellsVector]
    rw [cellsVector_sum_smul A a ts]
    simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight]
    exact (Preadditive.comp_sum _ _ _).trans
      (Finset.sum_congr rfl fun _ _ => Linear.comp_smul _ _ _ _ _ _)

omit [DecidableEq J] [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype J] [Fintype I₀] in
/-- The cells of a row given as two parts. -/
theorem cellsVector_of_append (ts₁ ts₂ q : List (G × J × J)) (v : J) (l₁ l₂ l : List (Cell J I₀))
    (h : l₁.length = ts₁.length) (hl : l₁ ++ l₂ = l) (hq : ts₁ ++ ts₂ = q) {X : C}
    (e : ∀ j, S j ⟶ X) :
    cellsVector S S' D B B' hR hS ts₁ v l₁
        (fun b => cellsVector S S' D B B' hR hS ts₂ b l₂ e) ≫
      eqToHom ((slotsObj_append S S' _ _ X).trans (congrArg (fun q => slotsObj S S' R q X) hq)) =
      cellsVector S S' D B B' hR hS q v l e := by
  subst hl hq
  exact cellsVector_append S S' D B B' hR hS ts₁ ts₂ v l₁ l₂ h e

variable (deg) in
/-- The sides after the coupons of a level, whose end has the degree `g`, have degrees in `P`. -/
def SegsAdmissible (P : Fin M → G → Prop) : List (Fin M ⊕ (G × ι)) → G → Prop
  | [], _ => True
  | .inl c :: r, g =>
    P c (cellsDegree deg (dualRow hi lo (layerBottom outputs shift r)) g) ∧ SegsAdmissible P r g
  | .inr _ :: r, g => SegsAdmissible P r g

/-- **A level of coupons on cells**: the cells of the bottom row are carried to those of the top
row with the products of the entries of the coupons. -/
theorem cellsVector_segsMap [PivotalCategoryB C] (hL : Graded.IsLabelFamily k γ deg S)
    (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹) {P : Fin M → G → Prop}
    (W : Fin M → J → J → List (Cell J I₀) → List (Cell J I₀) → k)
    (hW : IsSegMatrix S S' D B B' hR hS hi lo inputs outputs shift mc P W) {g : G} {X : C}
    (e : ∀ j, S j ⟶ X) (he : ∀ j, deg j ≠ g → e j = 0) :
    ∀ (segs : List (Fin M ⊕ (G × ι))) (_ : SegsAdmissible deg hi lo outputs shift P segs g)
      (v : J), ∀ l ∈ cellLists J I₀ (layerBottom outputs shift segs).length,
      cellsVector S S' D B B' hR hS (dualRow hi lo (layerBottom outputs shift segs)) v l e ≫
          segsMap hi lo inputs outputs shift mc segs X =
        ∑ l' ∈ cellLists J I₀ (layerTop inputs shift segs).length,
          segsKernel inputs outputs W segs v l l' •
            cellsVector S S' D B B' hR hS (dualRow hi lo (layerTop inputs shift segs)) v l' e
  | [], _, v, l, hl => by
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (length_of_mem_cellLists hl)
    rw [show (layerTop inputs shift ([] : List (Fin M ⊕ (G × ι)))).length = 0 from rfl,
      sum_cellLists_zero, segsKernel, if_pos ⟨rfl, rfl⟩]
    exact (Category.comp_id _).trans (one_smul k _).symm
  | .inr a :: r, _, v, [], hl => absurd (length_of_mem_cellLists hl) (by simp [layerBottom])
  | .inr a :: r, hP, v, y :: l, hl => by
    classical
    have hlen : l ∈ cellLists J I₀ (layerBottom outputs shift r).length := by
      rw [show (layerBottom outputs shift (.inr a :: r)).length =
        (layerBottom outputs shift r).length + 1 from rfl, cellLists] at hl
      simp only [Finset.mem_image, Finset.mem_product] at hl
      obtain ⟨p, hp, he⟩ := hl
      obtain ⟨-, rfl⟩ := List.cons_eq_cons.1 he
      exact hp.2
    have ih := cellsVector_segsMap hL hinv W hW e he r hP y.side l hlen
    refine (comp_segsMap_pass hi lo inputs outputs shift mc a r v y.side
      (cellVector S S' D B B' hR hS (dualSlit hi lo a) v y) _).trans ?_
    refine (congrArg (_ ≫ · ▷ _) ih).trans ?_
    rw [show (layerTop inputs shift (.inr a :: r)).length =
      (layerTop inputs shift r).length + 1 from rfl, sum_cellLists_succ,
      Finset.sum_eq_single y (fun y' _ hy => Finset.sum_eq_zero fun l' _ => by
        rw [segsKernel, if_neg (Ne.symm hy)]
        exact zero_smul k _) (by simp),
      sum_whiskerRight]
    refine (Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun l' _ => ?_)
    rw [segsKernel, if_pos rfl, MonoidalLinear.smul_whiskerRight]
    exact Linear.comp_smul _ _ _ _ _ _
  | .inl c :: r, hP, v, l, hl => by
    classical
    set ts₁ := dualRow hi lo ((outputs c).map (moveLabel (shift c)))
    set ts₂ := dualRow hi lo ((inputs c).map (moveLabel (shift c)))
    have hlen : l.length = (outputs c).length + (layerBottom outputs shift r).length := by
      rw [length_of_mem_cellLists hl]
      simp [layerBottom]
    set l₁ := l.take (outputs c).length
    set l₂ := l.drop (outputs c).length
    set t' := endSide v l₁
    have h₁ : l₁.length = ts₁.length := by simp [l₁, ts₁, hlen]
    have h₂ : l₂ ∈ cellLists J I₀ (layerBottom outputs shift r).length := mem_cellLists_of_length
      (by simp [l₂, hlen])
    have ih := cellsVector_segsMap hL hinv W hW e he r hP.2 t' l₂ h₂
    have split₁ : cellsVector S S' D B B' hR hS (dualRow hi lo (layerBottom outputs shift
        (.inl c :: r))) v l e =
        cellsVector S S' D B B' hR hS ts₁ v l₁ (endTo S t') ≫
          endHom R S S' ts₁ (cellsVector S S' D B B' hR hS
            (dualRow hi lo (layerBottom outputs shift r)) t' l₂ e) ≫
          eqToHom ((slotsObj_append S S' _ _ X).trans
            (congrArg (fun q => slotsObj S S' R q X) (List.map_append ..).symm)) := by
      rw [reassoc_of% (cellsVector_endTo S S' D B B' hR hS ts₁ v t' l₁ (fun b =>
        cellsVector S S' D B B' hR hS (dualRow hi lo (layerBottom outputs shift r)) b l₂ e)),
        if_pos rfl]
      exact (cellsVector_of_append S S' D B B' hR hS ts₁ _ _ v l₁ l₂ l h₁
        (List.take_append_drop _ _) (List.map_append ..).symm e).symm
    have assoc₄ : ∀ {A A₁ A₂ A₃ A₄ : C} (f : A ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) (m : A₃ ⟶ A₄),
        (f ≫ g ≫ h) ≫ m = f ≫ g ≫ h ≫ m := by
      intros
      simp
    refine (congrArg (· ≫ _) split₁).trans ((assoc₄ _ _ _ _).trans
      ((comp_segsMap_cons (k := k) hi lo inputs outputs shift mc c r v t' _ _).trans ?_))
    rw [show (layerTop inputs shift (.inl c :: r)).length =
        (inputs c).length + (layerTop inputs shift r).length from by simp [layerTop],
      sum_cellLists_add]
    by_cases ht : deg t' = cellsDegree deg (dualRow hi lo (layerBottom outputs shift r)) g
    swap
    · -- the rest vanishes
      have h0 := cellsVector_eq_zero_of_degree S S' D B B' hR hS hL hinv e he _ t' l₂ ht
      rw [h0] at ih ⊢
      have z : ∀ {A B₁ B₂ B₃ : C} (f : A ⟶ B₁) (h : B₂ ⟶ B₃) (q : B₁ ⟶ B₂), q = 0 →
          f ≫ q ≫ h = 0 := by
        rintro _ _ _ _ f h q rfl
        simp
      refine (z _ _ _ (by simp [endHom])).trans (Finset.sum_eq_zero fun l₁' hl₁' => ?_).symm
      have hlen' := length_of_mem_cellLists hl₁'
      have h₁' : l₁'.length = ts₂.length := by simp [ts₂, hlen']
      simp only [segsKernel, List.take_left' hlen', List.drop_left' hlen']
      by_cases hc : endSide v l₁' = t'
      swap
      · exact Finset.sum_eq_zero fun l₂' _ => by rw [if_neg hc]; exact zero_smul k _
      have key : ∀ {α : Type _} (A : Finset α) (a : k) (K : α → k) {Y Y' : C} (F : α → (Y ⟶ Y')),
          ∑ x ∈ A, K x • F x = 0 → ∑ x ∈ A, (a * K x) • F x = 0 := by
        intro α A a K Y Y' F hF
        simp only [mul_smul, ← Finset.smul_sum, hF, smul_zero]
      refine (Finset.sum_congr rfl fun l₂' _ => congrArg (· • _) (if_pos hc)).trans (key _ _ _ _ ?_)
      refine (Finset.sum_congr rfl fun l₂' _ =>
        congrArg (segsKernel inputs outputs W r t' l₂ l₂' • ·)
        (cellsVector_of_append S S' D B B' hR hS ts₂ _ _ v l₁' l₂' _ h₁' rfl
          (List.map_append ..).symm e).symm).trans ?_
      have hz : ∑ l₂' ∈ cellLists J I₀ (layerTop inputs shift r).length,
          segsKernel inputs outputs W r t' l₂ l₂' •
            cellsVector S S' D B B' hR hS ts₂ v l₁' (fun b => cellsVector S S' D B B' hR hS
              (dualRow hi lo (layerTop inputs shift r)) b l₂' e) = 0 := by
        rw [← cellsVector_sum_smul, cellsVector_congr S S' D B B' hR hS ts₂ v l₁' _ (fun _ => 0)
          (by rw [hc, ← ih]; exact zero_comp), cellsVector_zero]
      have comp : ∀ {α : Type _} (A : Finset α) (K : α → k) {Y Y' Y'' : C} (F : α → (Y ⟶ Y'))
          (h : Y' ⟶ Y''), ∑ x ∈ A, K x • F x = 0 → ∑ x ∈ A, K x • (F x ≫ h) = 0 := by
        intro α A K Y Y' Y'' F h hF
        simp only [← Linear.smul_comp, ← Preadditive.sum_comp, hF, zero_comp]
      exact comp _ _ _ _ hz
    rw [hW c v t' (ht ▸ hP.1) l₁ (mem_cellLists_of_length (by simp [l₁, hlen])), ih,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun l₁' hl₁' => ?_
    have hlen' := length_of_mem_cellLists hl₁'
    have h₁' : l₁'.length = ts₂.length := by simp [ts₂, hlen']
    simp only [segsKernel, List.take_left' hlen', List.drop_left' hlen']
    have hend := cellsVector_endTo S S' D B B' hR hS ts₂ v t' l₁' (fun b =>
      ∑ l₂' ∈ cellLists J I₀ (layerTop inputs shift r).length,
        segsKernel inputs outputs W r t' l₂ l₂' •
          cellsVector S S' D B B' hR hS (dualRow hi lo (layerTop inputs shift r)) b l₂' e)
    refine (Linear.smul_comp _ _ _ _ _ _).trans ?_
    rw [reassoc_of% hend]
    by_cases hc : endSide v l₁' = t'
    · rw [if_pos hc, cellsVector_sum_smul, Preadditive.sum_comp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l₂' _ => ?_
      rw [if_pos hc, mul_smul, Linear.smul_comp]
      exact congrArg (_ • _ • ·) (cellsVector_of_append S S' D B B' hR hS ts₂ _ _ v l₁' l₂' _ h₁'
        rfl (List.map_append ..).symm e)
    · rw [if_neg hc, zero_comp]
      refine (smul_zero _).trans (Finset.sum_eq_zero fun l₂' _ => ?_).symm
      rw [if_neg hc]
      exact zero_smul k _

end FieldTheoryResults.CouponRows

end
