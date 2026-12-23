/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarWeights
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarTerms

/-!
# The sum over the middles of the collar of a coupon

With labels and states on the inner end, the sum over those of the other middles of the collar of a
segment, of the dimensions and the weights of the tetrahedra times a function of the cells on the
outer end, is the collar at the bottom after the collar at the top of that function, each with the
dimensions that a matrix on cells carries.

## Main definitions

* `FieldTheoryResults.CouponWeights.collarSum`: the sum over the middles away from the inner end.

## Main results

* `FieldTheoryResults.CouponWeights.collarSum_eq_collars`: it is the two collars.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat TensorNetwork
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows FieldTheoryResults.PinchCollar
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

universe u u₁ v₁ w'

noncomputable section

namespace FieldTheoryResults.CouponWeights

/-- A sum over assignments on an image is one over the families on the indices. -/
theorem assignSum_eq_sum_extend {W J M ι : Type*} [AddCommMonoid M] [Fintype ι] [DecidableEq ι]
    {col : W → Finset J} {E : Finset W} {e : ι → W} (he : Function.Injective e)
    (hE : ∀ p, p ∈ E ↔ ∃ i, e i = p) (b : W → J) (F : (W → J) → M) :
    assignSum col E b F =
      ∑ l ∈ Fintype.piFinset (fun i => col (e i)), F (Function.extend e l b) := by
  classical
  refine (assignSum_image (S := Finset.univ) he.injOn (by ext p; simp [hE]) (fun i => col (e i))
    (fun _ _ => rfl) (fun i => b (e i)) (H := fun l => F (Function.extend e l b))
    fun χ _ hχ => ?_).trans (by simp)
  refine congrArg F (funext fun x => ?_)
  by_cases h : ∃ i, e i = x
  · obtain ⟨i, rfl⟩ := h
    simp [he.extend_apply]
  · rw [Function.extend_apply' _ _ _ h]
    exact hχ x fun hx => h ((hE x).1 hx)

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) {G : Type w'} [Group G] [DecidableEq G]
  {J : Type*} [Fintype J] [DecidableEq J] (S : J → C) {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]

variable {tr S} (deg : J → G) (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c))
  (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (st : J → J → J → Finset I₀)
  {n : ℕ} (w : List (Fin (n - 1) × Bool)) (s : Segment n)

open scoped Classical in
/-- **The sum over the middles of the collar away from the inner end**, those on it fixed, of the
dimensions and weights times a function of the outer cells. -/
def collarSum (ρ : PathDegree (s.doublePattern w).Space G)
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k)
    (χ : (s.doublePattern w).Space → J) (σ : (s.doublePattern w).Space → I₀) : k :=
  let T := (s.doublePattern w).collarSystem id
  let E := T.edgeCentres.filter (· ∉ Set.range (s.doublePattern w).inner)
  let F := T.faceCentres.filter (· ∉ Set.range (s.doublePattern w).inner)
  assignSum (fun p => Finset.univ.filter fun j => deg j = colourDeg ρ T p) E χ fun κ =>
    (∏ p ∈ E, tr (S (κ p)) (𝟙 (S (κ p)))) * assignSum (stateSet T st κ) F σ fun τ =>
      let L := s.topLayer (κ ∘ s.edgePoint w) (τ ∘ s.facePoint w)
      W L.first (L.sides false (Fin.last s.size)) (L.list false) (L.list true) *
        ∏ t, cellWeight T (categoryLabelModel tr S B B' hB).gp
          (categoryLabelModel tr S B B' hB).gn t κ τ

omit [Group G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] in
/-- Extended labels on the inner end. -/
theorem extend_edgePoint_innerSide (χ : (s.doublePattern w).Space → J) (l : s.EdgeName → J)
    (d : s.Cell × Bool) (p : Fin 3) :
    Function.extend (s.edgePoint w) l χ (s.innerSide w d p) = χ (s.innerSide w d p) :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ =>
    s.edgePoint_notMem_inner w y (hy ▸ Set.mem_range_self _)

omit [Group G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] in
/-- The side at a half of a gap on the inner end. -/
theorem innerSide_gapHalf (e : Bool) (i : Fin (s.size + 1)) :
    s.innerSide w (s.halfCell (s.gapHalf (s.gapAt e i))) 1 = s.innerGap w e i := by
  have key : ∀ (h : s.Half), s.innerSide w (s.halfCell (s.gapHalf (s.gapSideOf h))) 1 =
      s.innerSide w (s.halfCell h) 1 := fun h => by
    rcases s.gapHalf_gapSideOf h with e | e
    · rw [e]
    · rw [← e]
      exact (s.innerSide_across w h.1 h.2.1 h.2.2).symm
  cases i using Fin.cases with
  | zero => exact key (⟨0, s.size_pos⟩, false, e)
  | succ j => exact key (j, true, e)

variable {deg B B' st}

variable {γ : Grading G C} (hS : ∀ j, γ.component (deg j) (S j))
  (hst : IsStateBases S B B' tr st) (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)
  (ρ : PathDegree (s.doublePattern w).Space G)
  (χ : (s.doublePattern w).Space → J) (σ : (s.doublePattern w).Space → I₀)

/-- Labels and states at the named middles of their degrees and among the states of their
labels. -/
def IsAdmissible (deg : J → G) (st : J → J → J → Finset I₀) (l : s.EdgeName → J)
    (r : s.FaceName → I₀) : Prop :=
  (∀ y, deg (l y) = colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w y)) ∧
    ∀ y, r y ∈ st (Function.extend (s.edgePoint w) l χ (s.faceSides w y).1)
      (Function.extend (s.edgePoint w) l χ (s.faceSides w y).2.1)
      (Function.extend (s.edgePoint w) l χ (s.faceSides w y).2.2)

omit [Group G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] in
/-- Values on the inner end with states at its middles give cells with states. -/
theorem isStateCell_innerCells (hσ : ∀ d, σ (s.innerMiddle w d) ∈
    st (χ (s.innerSide w d 0)) (χ (s.innerSide w d 1)) (χ (s.innerSide w d 2))) :
    ∀ e j, IsStateCell deg st (s.innerRow w deg χ e j)
      (χ (s.innerGap w e j.castSucc)) (s.innerCells w χ σ e j) := fun e j => by
    rw [s.innerGap_castSucc]
    refine ⟨rfl, hσ _, ?_, ?_, hσ _⟩
    · have := hσ ((j, .inl true), e)
      rwa [s.innerSide_glue w (d' := s.halfCell (j, true, e)) (p' := 0)
          (d := ((j, .inl true), e)) (p := 0) rfl,
        s.innerSide_glue w (d' := s.halfCell (j, false, e)) (p' := 0)
          (d := ((j, .inl true), e)) (p := 1) rfl] at this
    · have := hσ ((j, .inl false), e)
      rwa [s.innerSide_glue w (d' := s.halfCell (j, true, e)) (p' := 2)
          (d := ((j, .inl false), e)) (p := 1) rfl,
        s.innerSide_glue w (d' := s.halfCell (j, false, e)) (p' := 2)
          (d := ((j, .inl false), e)) (p := 2) rfl] at this

include hS hst

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype I₀] in
/-- **Layers of admissible names are layers of states, and conversely when no weight vanishes.** -/
theorem isAdmissible_iff (g h : G)
    (hzb : colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl false)) = g)
    (hzt : colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl true)) = h)
    (hχ : ∀ d p, deg (χ (s.innerSide w d p)) =
      colourDeg ρ ((s.doublePattern w).collarSystem id) (s.innerSide w d p))
    (hσ : ∀ d, σ (s.innerMiddle w d) ∈ st (χ (s.innerSide w d 0)) (χ (s.innerSide w d 1))
      (χ (s.innerSide w d 2)))
    (l : s.EdgeName → J) (r : s.FaceName → I₀) :
    IsAdmissible w s ρ χ deg st l r ↔
      (IsBottomState deg st g (s.innerFirst w χ) (χ (s.innerGap w false (Fin.last s.size)))
          (s.innerRow w deg χ) (l (.inl false)) (s.bottomLayer w χ σ l r) ∧
        IsTopState deg st g h (χ (s.innerGap w false (Fin.last s.size))) (s.innerRow w deg χ)
          (l (.inl true)) (s.bottomLayer w χ σ l r) (s.topLayer l r)) ∧
      (∀ e i, r (.inr (.inr (.inr (s.gapAt e i, false)))) ∈
        st (χ (s.innerGap w e i)) (l (.inr (.inr (s.gapAt e i, false)))) (l (.inl false))) ∧
      (∀ e i, r (.inr (.inr (.inr (s.gapAt e i, true)))) ∈
        st (l (.inl true)) (l (.inr (.inr (s.gapAt e i, true))))
          (l (.inr (.inr (s.gapAt e i, false))))) ∧
      ∀ j b e, r (.inr (.inr (.inl ((j, b, e), false)))) ∈
          st (χ (s.innerSide w (s.halfCell (j, b, e)) 2)) (l (.inr (.inl ((j, b, e), false))))
            (l (.inl false)) ∧
        r (.inr (.inr (.inl ((j, b, e), true)))) ∈
          st (l (.inl true)) (l (.inr (.inl ((j, b, e), true))))
            (χ (s.innerSide w (s.halfCell (j, b, e)) 0)) := by
  have dmem : ∀ {a b c : J} {i : I₀}, i ∈ st a b c → deg b = deg a * deg c := fun hi =>
    deg_eq_mul_of_mem S B B' hS hst hi
  have hk : ∀ y, Function.extend (s.edgePoint w) l χ (s.edgePoint w y) = l y :=
    fun y => (s.edgePoint_injective w).extend_apply _ _ _
  have hi := extend_edgePoint_innerSide w s χ l
  constructor
  · rintro ⟨hd, hr⟩
    have G₁ : ∀ e i, r (.inr (.inr (.inr (s.gapAt e i, false)))) ∈
        st (χ (s.innerGap w e i)) (l (.inr (.inr (s.gapAt e i, false)))) (l (.inl false)) := by
      intro e i
      have h' := hr (.inr (.inr (.inr (s.gapAt e i, false))))
      simp only [Segment.faceSides, hk, hi] at h'
      rwa [innerSide_gapHalf] at h'
    have G₂ : ∀ e i, r (.inr (.inr (.inr (s.gapAt e i, true)))) ∈
        st (l (.inl true)) (l (.inr (.inr (s.gapAt e i, true))))
          (l (.inr (.inr (s.gapAt e i, false)))) := by
      intro e i
      simpa only [Segment.faceSides, hk] using hr (.inr (.inr (.inr (s.gapAt e i, true))))
    have H : ∀ j b e, r (.inr (.inr (.inl ((j, b, e), false)))) ∈
          st (χ (s.innerSide w (s.halfCell (j, b, e)) 2)) (l (.inr (.inl ((j, b, e), false))))
            (l (.inl false)) ∧
        r (.inr (.inr (.inl ((j, b, e), true)))) ∈
          st (l (.inl true)) (l (.inr (.inl ((j, b, e), true))))
            (χ (s.innerSide w (s.halfCell (j, b, e)) 0)) := fun j b e =>
      ⟨by simpa only [Segment.faceSides, hk, hi] using hr (.inr (.inr (.inl ((j, b, e), false)))),
        by simpa only [Segment.faceSides, hk, hi] using hr (.inr (.inr (.inl ((j, b, e), true))))⟩
    have zb : deg (l (.inl false)) = g := (hd _).trans hzb
    have zt : deg (l (.inl true)) = h := (hd _).trans hzt
    refine ⟨⟨⟨zb, ?_, ?_, s.joins_bottomLayer w χ σ l r, ?_, fun e j => ?_⟩,
      zt, ?_, ?_, s.joins_topLayer l r, ?_, fun e j => ?_⟩, G₁, G₂, H⟩
    · exact dmem (G₁ true 0)
    · have := G₁ false 0
      rwa [s.innerGap_zero w false true, s.gapAt_end false true (by simp)] at this
    · rw [s.sides_bottomLayer, dmem (G₁ false _), zb]
    · rw [s.sides_bottomLayer]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact (dmem (H j true e).1).trans (congrArg (_ * ·) zb)
      all_goals simp only [Segment.bottomLayer, Segment.middleCells, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      · simpa only [Segment.faceSides, hk, hi, Segment.gapSideOf_eq_gapAt, cond_true,
          cond_false] using
          hr (.inl ((j, .inr false), e))
      · have := hσ ((j, .inl true), e)
        rwa [s.innerSide_glue w (d' := s.halfCell (j, true, e)) (p' := 0)
            (d := ((j, .inl true), e)) (p := 0) rfl,
          s.innerSide_glue w (d' := s.halfCell (j, false, e)) (p' := 0)
            (d := ((j, .inl true), e)) (p := 1) rfl] at this
      · simpa only [Segment.faceSides, hk, hi, movedRow, Segment.innerRow] using
          hr (.inl ((j, .inl false), e))
      · simpa only [Segment.faceSides, hk, hi, Segment.gapSideOf_eq_gapAt, cond_true,
          cond_false] using
          hr (.inl ((j, .inr true), e))
    · exact dmem (G₂ true 0)
    · have := G₂ false 0
      rwa [s.gapAt_end false true (by simp)] at this
    · rw [s.sides_topLayer, dmem (G₂ false _), zt, dmem (G₁ false _), zb]
    · rw [s.sides_topLayer]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact (dmem (H j true e).1).trans (congrArg (_ * ·) zb)
      all_goals simp only [Segment.topLayer, Segment.outerCells, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      · simpa only [Segment.faceSides, hk, hi, Segment.gapSideOf_eq_gapAt, cond_true,
          cond_false] using
          hr (.inr (.inl (j, false, e)))
      · simpa only [Segment.faceSides, hk, hi, movedRow, Segment.innerRow] using
          hr (.inl ((j, .inl true), e))
      · simpa only [Segment.faceSides, hk, hi, movedRow, Segment.innerRow] using
          hr (.inl ((j, .inl false), e))
      · simpa only [Segment.faceSides, hk, hi, Segment.gapSideOf_eq_gapAt, cond_true,
          cond_false] using
          hr (.inr (.inl (j, true, e)))
  · rintro ⟨⟨⟨zb, -, -, -, -, c₁⟩, zt, -, -, -, -, c₂⟩, G₁, G₂, H⟩
    refine ⟨?_, ?_⟩
    · rintro ((_ | _) | ⟨⟨j, b, e⟩, (_ | _)⟩ | ⟨q, (_ | _)⟩)
      · rw [zb, hzb]
      · rw [zt, hzt]
      · rw [dmem (H j b e).1, (s.colourDeg_edgePoint w ρ (j, b, e)).1, hχ, zb, hzb]
      · rw [dmem (H j b e).2, (s.colourDeg_edgePoint w ρ (j, b, e)).2.1, hχ, zt, hzt]
      · have := (s.colourDeg_edgePoint w ρ (s.gapHalf q)).2.2.1
        rw [s.gapSideOf_gapHalf] at this
        rw [this]
        have hq := G₁ q.1.2 q.1.1
        rw [← innerSide_gapHalf, s.gapAt_self] at hq
        rw [dmem hq, hχ, zb, hzb]
      · have h₁ := (s.colourDeg_edgePoint w ρ (s.gapHalf q)).2.2.1
        have h₂ := (s.colourDeg_edgePoint w ρ (s.gapHalf q)).2.2.2
        rw [s.gapSideOf_gapHalf] at h₁ h₂
        have hq := G₁ q.1.2 q.1.1
        have hq' := G₂ q.1.2 q.1.1
        rw [← innerSide_gapHalf, s.gapAt_self] at hq
        rw [s.gapAt_self] at hq'
        rw [h₂, h₁, dmem hq', dmem hq, hχ, zt, hzt, zb, hzb]
    · rintro (⟨⟨j, (_ | _) | (_ | _)⟩, e⟩ | ⟨j, (_ | _), e⟩ | ⟨⟨j, b, e⟩, (_ | _)⟩ | ⟨q, (_ | _)⟩)
      all_goals simp only [Segment.faceSides, hk, hi, Segment.gapSideOf_eq_gapAt, cond_true,
        cond_false]
      · exact (c₁ e j).2.2.2.1
      · exact (c₂ e j).2.2.1
      · have := (c₁ e j).2.1
        rw [s.sides_bottomLayer] at this
        exact this
      · exact (c₁ e j).2.2.2.2
      · have := (c₂ e j).2.1
        rw [s.sides_topLayer] at this
        exact this
      · exact (c₂ e j).2.2.2.2
      · exact (H j b e).1
      · exact (H j b e).2
      · have hq := G₁ q.1.2 q.1.1
        rwa [← innerSide_gapHalf, s.gapAt_self] at hq
      · have hq' := G₂ q.1.2 q.1.1
        rwa [s.gapAt_self] at hq'

omit hS hst

variable (hvan : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)

include hvan

omit [RightRigidCategory C] [PivotalCategoryB C] [Fintype J] [DecidableEq J] [DecidableEq I₀] in
/-- The states at a slot at the bottom are among those of their labels. -/
theorem mem_of_bottomWeight_ne_zero {e : Bool} {z i v lo : J} {a : I₀} {x x' : Cell J I₀} {a' : I₀}
    {c : Bool → I₀} (h : bottomWeight S B B' hB e z i v lo a x x' a' c ≠ 0) :
    a ∈ st v i z ∧ a' ∈ st x.side x'.side z ∧ c false ∈ st x.downLeft x'.downLeft z ∧
      c true ∈ st x.cut x'.cut z := by
  simp only [bottomWeight, ne_eq, mul_eq_zero, not_or] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals by_contra hn
  · refine h.1.1 ?_
    cases e <;> simp only [cond_true, cond_false]
    exacts [gn_eq_zero_of_notMem S B B' hB hvan (.inr (.inr (.inl hn))),
      gp_eq_zero_of_notMem S B B' hB hvan (.inr (.inr (.inl hn)))]
  · refine h.2 ?_
    cases e <;> simp only [cond_true, cond_false]
    exacts [gp_eq_zero_of_notMem S B B' hB hvan (.inr (.inr (.inl hn))),
      gn_eq_zero_of_notMem S B B' hB hvan (.inr (.inr (.inl hn)))]
  · refine h.1.1 ?_
    cases e <;> simp only [cond_true, cond_false]
    exacts [gn_eq_zero_of_notMem S B B' hB hvan (.inr (.inr (.inr hn))),
      gp_eq_zero_of_notMem S B B' hB hvan (.inr (.inr (.inr hn)))]
  · refine h.2 ?_
    cases e <;> simp only [cond_true, cond_false]
    exacts [gp_eq_zero_of_notMem S B B' hB hvan (.inr (.inr (.inr hn))),
      gn_eq_zero_of_notMem S B B' hB hvan (.inr (.inr (.inr hn)))]

omit [RightRigidCategory C] [PivotalCategoryB C] [Fintype J] [DecidableEq J] [DecidableEq I₀] in
/-- The states at a slot at the top are among those of their labels. -/
theorem mem_of_topWeight_ne_zero {e : Bool} {z i v hi : J} {a : I₀} {x x' : Cell J I₀} {a' : I₀}
    {c : Bool → I₀} (h : topWeight S B B' hB e z i v hi a x x' a' c ≠ 0) :
    a ∈ st z i v ∧ a' ∈ st z x'.side x.side ∧ c false ∈ st z x'.upLeft x.upLeft ∧
      c true ∈ st z x'.upRight x.upRight := by
  simp only [topWeight, ne_eq, mul_eq_zero, not_or] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals by_contra hn
  · refine h.1.1 ?_
    cases e <;> simp only [cond_true, cond_false]
    exacts [gp_eq_zero_of_notMem S B B' hB hvan (.inr (.inl hn)),
      gn_eq_zero_of_notMem S B B' hB hvan (.inr (.inl hn))]
  · refine h.2 ?_
    cases e <;> simp only [cond_true, cond_false]
    exacts [gn_eq_zero_of_notMem S B B' hB hvan (.inr (.inl hn)),
      gp_eq_zero_of_notMem S B B' hB hvan (.inr (.inl hn))]
  · refine h.1.1 ?_
    cases e <;> simp only [cond_true, cond_false]
    exacts [gp_eq_zero_of_notMem S B B' hB hvan (.inl hn),
      gn_eq_zero_of_notMem S B B' hB hvan (.inl hn)]
  · refine h.2 ?_
    cases e <;> simp only [cond_true, cond_false]
    exacts [gn_eq_zero_of_notMem S B B' hB hvan (.inl hn),
      gp_eq_zero_of_notMem S B B' hB hvan (.inl hn)]

include hS hst hdim

omit [RightRigidCategory C] [PivotalCategoryB C] [Fintype J] in
open scoped Classical in
/-- **A term of the two collars at the named middles.** -/
theorem collarTerm_layers (g h : G)
    (hzb : colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl false)) = g)
    (hzt : colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl true)) = h)
    (hχ : ∀ d p, deg (χ (s.innerSide w d p)) =
      colourDeg ρ ((s.doublePattern w).collarSystem id) (s.innerSide w d p))
    (hσ : ∀ d, σ (s.innerMiddle w d) ∈ st (χ (s.innerSide w d 0)) (χ (s.innerSide w d 1))
      (χ (s.innerSide w d 2)))
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k)
    (l : s.EdgeName → J) (r : s.FaceName → I₀) :
    collarTerm deg B B' hB st g h (s.innerFirst w χ)
        (χ (s.innerGap w false (Fin.last s.size))) (s.innerRow w deg χ) (s.innerCells w χ σ)
        (fun a b L Y => entryDims tr S a Y * W a b L Y) (l (.inl false)) (l (.inl true))
        (s.bottomLayer w χ σ l r) (s.topLayer l r) =
      if IsAdmissible w s ρ χ deg st l r then
        entryDims tr S (s.innerFirst w χ) (List.ofFn (s.innerCells w χ σ true)) *
          ((∏ y, tr (S (l y)) (𝟙 (S (l y)))) *
            (W (s.topLayer l r).first ((s.topLayer l r).sides false (Fin.last s.size))
                ((s.topLayer l r).list false) ((s.topLayer l r).list true) *
              ∏ t, cellWeight ((s.doublePattern w).collarSystem id)
                (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn t
                (Function.extend (s.edgePoint w) l χ) (Function.extend (s.facePoint w) r σ)))
      else 0 := by
  have iff := isAdmissible_iff w s hS hst ρ χ σ g h hzb hzt hχ hσ l r
  have dmem : ∀ {a b c : J} {i : I₀}, i ∈ st a b c → deg b = deg a * deg c := fun hi =>
    deg_eq_mul_of_mem S B B' hS hst hi
  by_cases ha : IsAdmissible w s ρ χ deg st l r
  · obtain ⟨⟨hc₁, hc₂⟩, G₁, G₂, H⟩ := iff.1 ha
    have c₁ := hc₁.2.2.2.2.2
    have hin := isStateCell_innerCells w s χ σ (deg := deg) hσ
    have bot : ∀ e (j : Fin s.size),
        bottomFactor S deg B B' hB e (l (.inl false))
            ((s.bottomLayer w χ σ l r).sides e j.castSucc)
            (leftSide (s.innerFirst w χ) (s.innerCells w χ σ e) j.castSucc)
            (s.innerRow w deg χ e j).2.2 ((s.bottomLayer w χ σ l r).beside e j.castSucc)
            (s.innerCells w χ σ e j) ((s.bottomLayer w χ σ l r).cells e j)
            ((s.bottomLayer w χ σ l r).beside e j.succ) ((s.bottomLayer w χ σ l r).corner e j) =
          (bif e then tr (S (s.innerCells w χ σ e j).cut) (𝟙 _) *
              tr (S (s.innerCells w χ σ e j).downLeft) (𝟙 _) *
              tr (S (leftSide (s.innerFirst w χ) (s.innerCells w χ σ e) j.castSucc)) (𝟙 _)
            else tr (S ((s.bottomLayer w χ σ l r).cells e j).downLeft) (𝟙 _) *
              tr (S ((s.bottomLayer w χ σ l r).cells e j).cut) (𝟙 _) *
              tr (S ((s.bottomLayer w χ σ l r).cells e j).side) (𝟙 _)) *
            bottomWeight S B B' hB e (l (.inl false))
              ((s.bottomLayer w χ σ l r).sides e j.castSucc)
              (leftSide (s.innerFirst w χ) (s.innerCells w χ σ e) j.castSucc)
              (s.innerRow w deg χ e j).2.2 ((s.bottomLayer w χ σ l r).beside e j.castSucc)
              (s.innerCells w χ σ e j) ((s.bottomLayer w χ σ l r).cells e j)
              ((s.bottomLayer w χ σ l r).beside e j.succ)
              ((s.bottomLayer w χ σ l r).corner e j) := fun e j => by
      refine if_pos ⟨rfl, rfl, rfl, fun he => ⟨?_, ?_, ?_⟩, fun he => ⟨?_, ?_, ?_⟩⟩
      · exact (eq_mul_inv_of_mul_eq (dmem (H j true e).1).symm)
      · rw [(deg_of_isStateCell S B B' hS hst (hin e j)).2.2.1, inv_mul_cancel_left]
      · rw [s.leftSide_innerCells]
        exact (deg_of_isStateCell S B B' hS hst (hin e j)).1
      · exact dmem (H j false e).1
      · exact dmem (H j true e).1
      · exact dmem (G₁ e j.succ)
    have top : ∀ e (j : Fin s.size),
        topFactor S deg B B' hB e (l (.inl true)) ((s.topLayer l r).sides e j.castSucc)
            ((s.bottomLayer w χ σ l r).sides e j.castSucc) (s.innerRow w deg χ e j).2.1
            ((s.topLayer l r).beside e j.castSucc) ((s.bottomLayer w χ σ l r).cells e j)
            ((s.topLayer l r).cells e j) ((s.topLayer l r).beside e j.succ)
            ((s.topLayer l r).corner e j) =
          (bif e then tr (S ((s.bottomLayer w χ σ l r).cells e j).upRight) (𝟙 _) *
              tr (S ((s.bottomLayer w χ σ l r).cells e j).upLeft) (𝟙 _) *
              tr (S ((s.bottomLayer w χ σ l r).sides e j.castSucc)) (𝟙 _)
            else tr (S ((s.topLayer l r).cells e j).upLeft) (𝟙 _) *
              tr (S ((s.topLayer l r).cells e j).upRight) (𝟙 _) *
              tr (S ((s.topLayer l r).cells e j).side) (𝟙 _)) *
            topWeight S B B' hB e (l (.inl true)) ((s.topLayer l r).sides e j.castSucc)
              ((s.bottomLayer w χ σ l r).sides e j.castSucc) (s.innerRow w deg χ e j).2.1
              ((s.topLayer l r).beside e j.castSucc) ((s.bottomLayer w χ σ l r).cells e j)
              ((s.topLayer l r).cells e j) ((s.topLayer l r).beside e j.succ)
              ((s.topLayer l r).corner e j) := fun e j => by
      obtain ⟨m₁, m₂, -, m₄⟩ := deg_of_isStateCell S B B' hS hst (c₁ e j)
      refine if_pos ⟨rfl, rfl, rfl, fun he => ⟨?_, ?_, m₂, m₁⟩, fun he => ⟨?_, ?_, ?_⟩⟩
      · exact dmem (G₂ e j.succ)
      · exact eq_mul_inv_of_mul_eq m₄.symm
      · exact dmem (H j false e).2
      · exact dmem (H j true e).2
      · exact dmem (G₂ e j.succ)
    rw [if_pos ha, collarTerm, if_pos ⟨hc₁, hc₂⟩]
    simp only [bot, top, entryDims_ofFn]
    rw [prod_cellWeight_collar S B B' hB w s χ σ l r _ _
      (fun y => (s.edgePoint_injective w).extend_apply _ _ _)
      (extend_edgePoint_innerSide w s χ l) (fun y => (s.facePoint_injective w).extend_apply _ _ _)
      fun d => Function.extend_apply' _ _ _ fun ⟨y, hy⟩ =>
        s.facePoint_notMem_inner w y (hy ▸ Set.mem_range_self _)]
    have cancel : ∀ z i v z' i' a b c W₀ : k, i ≠ 0 → i' ≠ 0 →
        z * (i * v⁻¹ * a) * (z' * (i' * i⁻¹ * b * (i'⁻¹ * c * W₀))) =
          v⁻¹ * (z * z' * a * b * c) * W₀ := fun z i v z' i' a b c W₀ hi hi' => by
      calc z * (i * v⁻¹ * a) * (z' * (i' * i⁻¹ * b * (i'⁻¹ * c * W₀)))
          = (i * i⁻¹) * (i' * i'⁻¹) * (v⁻¹ * (z * z' * a * b * c) * W₀) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hi, mul_inv_cancel₀ hi', one_mul, one_mul]
    rw [cancel _ _ _ _ _ _ _ _ _ (hdim _) (hdim _)]
    obtain ⟨D, hD⟩ : ∃ D : J → k, ∀ j, tr (S j) (𝟙 (S j)) = D j := ⟨_, fun _ => rfl⟩
    simp only [hD, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool,
      Finset.prod_mul_distrib, Segment.prod_gapSide, cond_true, cond_false,
      Segment.sides_bottomLayer, Segment.sides_topLayer, Segment.leftSide_innerCells]
    simp only [Segment.bottomLayer, Segment.topLayer, Segment.middleCells, Segment.outerCells,
      Segment.innerRow, Segment.innerCells]
    ring
  rw [if_neg ha]
  by_contra hne
  refine ha (iff.2 ?_)
  simp only [collarTerm, ite_eq_right_iff, not_forall] at hne
  obtain ⟨hc, hne⟩ := hne
  have hne := mul_ne_zero_iff.1 hne
  have b : ∀ e (j : Fin s.size), _ := fun e j =>
    Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1
    (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne.1).2).2 e (Finset.mem_univ e)) j (Finset.mem_univ j)
  have t : ∀ e (j : Fin s.size), _ := fun e j =>
    Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1
    (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne.2).2).1).2 e (Finset.mem_univ e)) j
      (Finset.mem_univ j)
  simp only [bottomFactor, topFactor, ne_eq, ite_eq_right_iff, not_forall, mul_eq_zero,
    not_or] at b t
  have mb := fun e j => mem_of_bottomWeight_ne_zero hB hvan (b e j).2.2
  have mt := fun e j => mem_of_topWeight_ne_zero hB hvan (t e j).2.2
  have cs : ∀ i : Fin (s.size + 1), (∃ j : Fin s.size, j.castSucc = i) ∨
      ∃ j : Fin s.size, j.succ = i := fun i => by
    cases i using Fin.cases with
    | zero => exact .inl ⟨⟨0, s.size_pos⟩, rfl⟩
    | succ j => exact .inr ⟨j, rfl⟩
  refine ⟨hc, fun e i => ?_, fun e i => ?_, fun j c e => ⟨?_, ?_⟩⟩
  · rcases cs i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have := (mb e j).1
      rw [s.leftSide_innerCells, s.sides_bottomLayer] at this
      exact this
    · exact (mb e j).2.1
  · rcases cs i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have := (mt e j).1
      rw [s.sides_topLayer, s.sides_bottomLayer] at this
      exact this
    · exact (mt e j).2.1
  · cases c
    exacts [(mb e j).2.2.1, (mb e j).2.2.2]
  · cases c
    exacts [(mt e j).2.2.1, (mt e j).2.2.2]

omit hS hst hdim hvan in
/-- The middles of edges away from the inner end are the named ones. -/
theorem mem_filter_edgeCentres_iff [DecidablePred (· ∈ Set.range (s.doublePattern w).inner)]
    (p : (s.doublePattern w).Space) :
    p ∈ ((s.doublePattern w).collarSystem id).edgeCentres.filter
      (· ∉ Set.range (s.doublePattern w).inner) ↔ ∃ y, s.edgePoint w y = p := by
  rw [Finset.mem_filter, s.mem_edgeCentres_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hy | ⟨d, l, rfl⟩, hn⟩
    exacts [hy, absurd (Set.mem_range_self _) hn]
  · rintro ⟨y, rfl⟩
    exact ⟨.inl ⟨y, rfl⟩, s.edgePoint_notMem_inner w y⟩

omit hS hst hdim hvan in
/-- The middles of faces away from the inner end are the named ones. -/
theorem mem_filter_faceCentres_iff [DecidablePred (· ∈ Set.range (s.doublePattern w).inner)]
    (p : (s.doublePattern w).Space) :
    p ∈ ((s.doublePattern w).collarSystem id).faceCentres.filter
      (· ∉ Set.range (s.doublePattern w).inner) ↔ ∃ y, s.facePoint w y = p := by
  rw [Finset.mem_filter, s.mem_faceCentres_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hy | ⟨d, rfl⟩, hn⟩
    exacts [hy, absurd (Set.mem_range_self _) hn]
  · rintro ⟨y, rfl⟩
    exact ⟨.inl ⟨y, rfl⟩, s.facePoint_notMem_inner w y⟩

omit [RightRigidCategory C] [PivotalCategoryB C] in
open scoped Classical in
/-- **The collar of a coupon is the collar at the bottom after the collar at the top.** -/
theorem collarSum_eq_collars (g h : G)
    (hzb : colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl false)) = g)
    (hzt : colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl true)) = h)
    (hχ : ∀ d p, deg (χ (s.innerSide w d p)) =
      colourDeg ρ ((s.doublePattern w).collarSystem id) (s.innerSide w d p))
    (hσ : ∀ d, σ (s.innerMiddle w d) ∈ st (χ (s.innerSide w d 0)) (χ (s.innerSide w d 1))
      (χ (s.innerSide w d 2)))
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k) :
    let v := s.innerFirst w χ
    let t' := χ (s.innerGap w false (Fin.last s.size))
    let ts := fun e => List.ofFn (s.innerRow w deg χ e)
    let ts' := fun e => List.ofFn (movedRow g (s.innerRow w deg χ) e)
    entryDims tr S v (List.ofFn (s.innerCells w χ σ true)) *
        collarSum deg B B' hB st w s ρ W χ σ =
      ∑ zb ∈ Finset.univ.filter (fun zb => deg zb = g), tr (S zb) (𝟙 (S zb)) *
        bottomCollar S deg B B' hB zb v t' (ts false) (ts true) st
          (keepEnd (stateMatrix st deg (deg t' * g) (ts' false) (ts' true) fun i u L Y =>
            ∑ zt ∈ Finset.univ.filter (fun zt => deg zt = h), tr (S zt) (𝟙 (S zt)) *
              topCollar S deg B B' hB zt i u (ts' false) (ts' true) st
                (keepEnd (stateMatrix st deg (h * (deg t' * g)) (ts' false) (ts' true)
                  fun a b L Y => entryDims tr S a Y * W a b L Y)) L Y))
          (List.ofFn (s.innerCells w χ σ false)) (List.ofFn (s.innerCells w χ σ true)) := by
  intro v t' ts ts'
  let T := (s.doublePattern w).collarSystem id
  have hE := mem_filter_edgeCentres_iff w s
  have hF := mem_filter_faceCentres_iff w s
  rw [sum_collars_eq_sum_collarTerm deg B B' hB st g h v t' (s.innerRow w deg χ)
    (s.innerCells w χ σ) ((s.leftSide_innerCells w χ σ true _).trans
      (congrArg χ (s.innerGap_last w true false)))]
  simp only [← Fintype.sum_prod_type']
  let term : J × J × Layer J I₀ s.size × Layer J I₀ s.size → k := fun q =>
    collarTerm deg B B' hB st g h v t' (s.innerRow w deg χ) (s.innerCells w χ σ)
      (fun a b L Y => entryDims tr S a Y * W a b L Y) q.1 q.2.1 q.2.2.1 q.2.2.2
  let val : (s.EdgeName → J) × (s.FaceName → I₀) → k := fun p => term
    (p.1 (.inl false), p.1 (.inl true), s.bottomLayer w χ σ p.1 p.2, s.topLayer p.1 p.2)
  refine Eq.trans ?_ (Fintype.sum_of_injective _ (s.layers_injective w χ σ) val term
    (fun q hq => ?_) fun p => rfl)
  swap
  · by_contra hne
    refine hq ⟨(s.edgeLabels q.1 q.2.1 q.2.2.1 q.2.2.2, s.faceStates q.2.2.1 q.2.2.2), ?_⟩
    simp only [term, collarTerm, ite_eq_right_iff, not_forall] at hne
    obtain ⟨⟨hc₁, hc₂⟩, hne⟩ := hne
    have hne := mul_ne_zero_iff.1 hne
    obtain ⟨e₁, e₂⟩ := s.layers_of_joins w χ σ q.1 q.2.1 hc₁.2.2.2.1 hc₂.2.2.2.1
      (fun e j => by
        have h := Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1
          (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne.1).2).2 e (Finset.mem_univ e)) j
          (Finset.mem_univ j)
        simp only [bottomFactor, ne_eq, ite_eq_right_iff, not_forall] at h
        exact ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩)
      (fun e j => by
        have h := Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1
          (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hne.2).2).1).2 e
            (Finset.mem_univ e)) j (Finset.mem_univ j)
        simp only [topFactor, ne_eq, ite_eq_right_iff, not_forall] at h
        exact ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩)
    simp only [e₁, e₂]
    rfl
  simp only [val, term, v, t', collarTerm_layers hB w s hS hst hdim ρ χ σ hvan g h hzb hzt hχ hσ]
  rw [@Fintype.sum_prod_type, collarSum, assignSum_eq_sum_extend (s.edgePoint_injective w) hE,
    Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_subset (s₁ := Fintype.piFinset fun y =>
    Finset.univ.filter fun j => deg j = colourDeg ρ T (s.edgePoint w y))
    (fun _ _ => by simp) fun l _ hl =>
      Finset.sum_eq_zero fun r _ => if_neg fun ha => hl (Fintype.mem_piFinset.2 fun y =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ha.1 y⟩))
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [assignSum_eq_sum_extend (s.facePoint_injective w) hF, Finset.mul_sum, Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_subset (s₁ := Fintype.piFinset fun y =>
    stateSet T st (Function.extend (s.edgePoint w) l χ) (s.facePoint w y))
    (fun _ _ => by simp) fun r _ hr =>
      if_neg fun ha => hr (Fintype.mem_piFinset.2 fun y => by
        rw [s.stateSet_facePoint]
        exact ha.2 y))
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [if_pos ⟨fun y => (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hl y)).2, fun y => by
    have := Fintype.mem_piFinset.1 hr y
    rwa [s.stateSet_facePoint] at this⟩]
  rw [show T.edgeCentres.filter (· ∉ Set.range (s.doublePattern w).inner) =
      Finset.univ.image (s.edgePoint w) by ext p; rw [hE]; simp,
    Finset.prod_image fun a _ b _ h => s.edgePoint_injective w h,
    show Function.extend (s.edgePoint w) l χ ∘ s.edgePoint w = l from
      funext fun y => (s.edgePoint_injective w).extend_apply _ _ _,
    show Function.extend (s.facePoint w) r σ ∘ s.facePoint w = r from
      funext fun y => (s.facePoint_injective w).extend_apply _ _ _]
  congr 2
  exact Finset.prod_congr rfl fun x _ => by rw [(s.edgePoint_injective w).extend_apply]

end FieldTheoryResults.CouponWeights

end
