/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.SegsKernel
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowsSetting

/-!
# Completeness of the cells of a slit

The covectors of the four triangles of a cell in the reverse order, after the projection of the
induced object onto the block at the cut, give covectors of the cells of a part of a row.  With the
dimensions of the labels as weights the covectors followed by the vectors add up to the identity of
the side after the part and the induced objects of its slits.

## Main definitions

* `FieldTheoryResults.CouponRows.cutPi`: the projection onto the block at a cut.
* `FieldTheoryResults.CouponRows.cellCovector`, `FieldTheoryResults.CouponRows.cellsCovector`: the covectors.
* `FieldTheoryResults.CouponRows.cellsDims`: the weights.
* `FieldTheoryResults.CouponRows.IsCellsCovered`: the degrees inside the cells are covered.

## Main results

* `FieldTheoryResults.CouponRows.sum_cellCovector_comp_cellVector`: one cell.
* `FieldTheoryResults.CouponRows.sum_cellsCovector_comp_cellsVector`: a part of a row.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork FieldTheoryResults.SurgeryHQFT

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} [Fintype J]
  [DecidableEq J] (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

open scoped Classical in
/-- **The projection of the induced object at a slit onto the block at a cut**, when the blocks
resolve it; zero when the cut has another degree, as is the block. -/
def cutPi (t : G × J × J) (j : J) : cutObj S S' R t ⟶ cutBlock S S' t.2.1 t.2.2 j :=
  if h : IsResolution (Finset.univ.filter fun j => deg j = t.1)
      (fun j => cutIota S S' D hR hS t j) then (if deg j = t.1 then h.choose j else 0) else 0

omit [PivotalCategoryB C] [DecidableEq J] in
/-- The projections onto the blocks followed by the blocks add up to the identity. -/
theorem sum_cutPi_comp_cutIota (hL : Graded.IsLabelFamily k γ deg S) (t : G × J × J)
    (hg : Graded.Covers γ deg S t.1) :
    ∑ j ∈ Finset.univ.filter (fun j => deg j = t.1),
        cutPi S S' D hR hS t j ≫ cutIota S S' D hR hS t j = 𝟙 (cutObj S S' R t) := by
  have h : IsResolution (Finset.univ.filter fun j => deg j = t.1)
      (fun j => cutIota S S' D hR hS t j) := isResolution_cutIota D hL hR t hg
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) h.choose_spec.2.2
  simp only [cutPi, dif_pos h, if_pos (Finset.mem_filter.1 hj).2]

/-- **The covector of a cell.** -/
def cellCovector (t : G × J × J) (v : J) (y : Cell J I₀) : S y.side ⊗ cutObj S S' R t ⟶ S v :=
  (S y.side ◁ cutPi S S' D hR hS t y.cut) ⊗≫
      ((covec102 S S' D B B' y.upRight y.side y.cut (y.state 3) ▷ S t.2.1 ≫
          covec012 S S' D B B' y.upRight y.upLeft t.2.1 (y.state 1)) ⊗ₘ
        covec021 S S' D B B' t.2.2 y.cut y.downLeft (y.state 2)) ≫
      covec012 S S' D B B' y.upLeft v y.downLeft (y.state 0)

/-- **The covector of a part of a row in cells**, zero unless there is one cell for every slit. -/
def cellsCovector : ∀ (ts : List (G × J × J)) (v : J) (_ : List (Cell J I₀)) {X : C}
    (_ : ∀ j, X ⟶ S j), slotsObj S S' R ts X ⟶ S v
  | [], v, [], _, e => e v
  | t :: ts, v, y :: l, _, e =>
    cellsCovector ts y.side l e ▷ cutObj S S' R t ≫ cellCovector S S' D B B' hR hS t v y
  | [], _, _ :: _, _, _ => 0
  | _ :: _, _, [], _, _ => 0

/-- The identity at the side `t'`, zero at the others, the other way. -/
def fromSide (t' j : J) : S t' ⟶ S j :=
  if h : t' = j then eqToHom (congrArg S h) else 0

variable (tr) in
/-- The weight of the cells of a part of a row that begins at `v`: the dimensions of the side before
each cell and of its three sides at the ends of the slit that no projection weighs. -/
def cellsDims (v : J) : List (Cell J I₀) → k
  | [] => 1
  | y :: l => (tr (S v) (𝟙 _) * tr (S y.upLeft) (𝟙 _) * tr (S y.upRight) (𝟙 _) *
      tr (S y.downLeft) (𝟙 _)) * cellsDims y.side l

variable (deg γ) in
/-- The degrees inside some cells whose last side has the degree `g` are covered. -/
def IsCellsCovered : List (G × J × J) → G → Prop
  | [], _ => True
  | t :: ts, g =>
    (Graded.Covers γ deg S t.1 ∧ Graded.Covers γ deg S (cellsDegree deg ts g * t.1⁻¹) ∧
      Graded.Covers γ deg S (cellsDegree deg ts g * t.1⁻¹ * deg t.2.1) ∧
      Graded.Covers γ deg S ((deg t.2.2)⁻¹ * t.1) ∧
      Graded.Covers γ deg S (cellsDegree deg (t :: ts) g)) ∧
    IsCellsCovered ts g

variable (hL : Graded.IsLabelFamily k γ deg S) (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)

section Complete

omit [Fintype J] [DecidableEq J] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A weighted sum in the middle of a composite. -/
theorem sum_smul_comp_mid {α : Type*} (A : Finset α) (a : α → k) {P Q P' Q' : C} (f : P ⟶ Q)
    (g : α → (Q ⟶ Q')) (h : Q' ⟶ P') :
    ∑ x ∈ A, a x • (f ≫ g x ≫ h) = f ≫ (∑ x ∈ A, a x • g x) ≫ h := by
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]

omit [Fintype J] [DecidableEq J] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A product of two weighted morphisms. -/
theorem smul_tensorHom_smul (a a' : k) {P Q P' Q' : C} (f : P ⟶ Q) (g : P' ⟶ Q') :
    (a • f) ⊗ₘ (a' • g) = (a * a') • (f ⊗ₘ g) := by
  simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]

variable [Fintype I₀] (hB : ∀ a b c : J,
    IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

omit [DecidableEq J] [Group G] in
/-- A sum over all labels of a product that vanishes away from a degree. -/
theorem sum_univ_eq_sum_degree {M : Type*} [AddCommMonoid M] (g : G) (F : J → M)
    (h : ∀ j, deg j ≠ g → F j = 0) :
    ∑ j, F j = ∑ j ∈ Finset.univ.filter (fun j => deg j = g), F j :=
  (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => h j (by simpa using hj)).symm

include hL hinv hB hcyc in
omit [DecidableEq J] in
/-- **Completeness of one cell** with the side `b` after it. -/
theorem sum_cellCovector_comp_cellVector (t : G × J × J) (b : J)
    (h₀ : Graded.Covers γ deg S t.1) (h₁ : Graded.Covers γ deg S (deg b * t.1⁻¹))
    (h₂ : Graded.Covers γ deg S (deg b * t.1⁻¹ * deg t.2.1))
    (h₃ : Graded.Covers γ deg S ((deg t.2.2)⁻¹ * t.1))
    (h₄ : Graded.Covers γ deg S (deg b * t.1⁻¹ * deg t.2.1 * ((deg t.2.2)⁻¹ * t.1))) :
    ∑ cut, ∑ p : J × I₀, ∑ q : J × I₀, ∑ r : J × I₀, ∑ i : I₀, ∑ v,
      (tr (S v) (𝟙 _) * tr (S r.1) (𝟙 _) * tr (S p.1) (𝟙 _) * tr (S q.1) (𝟙 _)) •
        (cellCovector S S' D B B' hR hS t v ⟨r.1, q.1, p.1, cut, b, ![i, r.2, q.2, p.2]⟩ ≫
          cellVector S S' D B B' hR hS t v ⟨r.1, q.1, p.1, cut, b, ![i, r.2, q.2, p.2]⟩) =
      𝟙 (S b ⊗ cutObj S S' R t) := by
  classical
  have hS' := hL.dual S' D hinv
  rw [sum_univ_eq_sum_degree (deg := deg) t.1 _ fun cut hcut =>
      Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun v _ => by
          simp [cellVector, cutIota, hcut, monoidalComp],
    ← MonoidalCategory.whiskerLeft_id, ← sum_cutPi_comp_cutIota S S' D hR hS hL t h₀,
    whiskerLeft_sum]
  refine Finset.sum_congr rfl fun cut hcut => ?_
  obtain hcut : deg cut = t.1 := by simpa using hcut
  -- the two triangles at the cut
  have m₁ : ∑ p : J × I₀, tr (S p.1) (𝟙 _) •
      (covec102 S S' D B B' p.1 b cut p.2 ≫ vec102 S S' D B B' p.1 b cut p.2) =
        𝟙 (S b ⊗ S' cut) := by
    rw [Fintype.sum_prod_type, sum_univ_eq_sum_degree (deg := deg) (deg b * (deg cut)⁻¹) _
      fun j hj => Finset.sum_eq_zero fun i _ => by
        simp [γ.eq_zero_of_ne hj (hL.mem j) (γ.tensor_mem (hL.mem b) (hS'.mem cut))
          (vec102 S S' D B B' j b cut i)],
      ← hL.sum_covec102_comp_vec102 D hcyc hB hinv b cut (by rwa [hcut])]
    simp only [Finset.smul_sum]
  have m₂ : ∑ q : J × I₀, tr (S q.1) (𝟙 _) •
      (covec021 S S' D B B' t.2.2 cut q.1 q.2 ≫ vec021 S S' D B B' t.2.2 cut q.1 q.2) =
        𝟙 (S' t.2.2 ⊗ S cut) := by
    rw [Fintype.sum_prod_type, sum_univ_eq_sum_degree (deg := deg) ((deg t.2.2)⁻¹ * deg cut) _
      fun j hj => Finset.sum_eq_zero fun i _ => by
        simp [γ.eq_zero_of_ne hj (hL.mem j) (γ.tensor_mem (hS'.mem t.2.2) (hL.mem cut))
          (vec021 S S' D B B' t.2.2 cut j i)],
      ← hL.sum_covec021_comp_vec021 D hcyc hB hinv t.2.2 cut (by rwa [hcut])]
    simp only [Finset.smul_sum]
  -- the triangle above the slit
  have m₃ : ∀ P, deg P = deg b * t.1⁻¹ → ∑ r : J × I₀, tr (S r.1) (𝟙 _) •
      (covec012 S S' D B B' P r.1 t.2.1 r.2 ≫ vec012 S S' D B B' P r.1 t.2.1 r.2) =
        𝟙 (S P ⊗ S t.2.1) := fun P hP => by
    rw [Fintype.sum_prod_type, sum_univ_eq_sum_degree (deg := deg) (deg P * deg t.2.1) _
      fun j hj => Finset.sum_eq_zero fun i _ => by
        simp [γ.eq_zero_of_ne hj (hL.mem j) (γ.tensor_mem (hL.mem P) (hL.mem t.2.1))
          (vec012 S S' D B B' P j t.2.1 i)],
      ← hL.sum_covec012_comp_vec012 D hcyc hB P t.2.1 (by rwa [hP])]
    simp only [Finset.smul_sum]
  -- the triangle at the left end
  have m₄ : ∀ U L, deg U = deg b * t.1⁻¹ * deg t.2.1 → deg L = (deg t.2.2)⁻¹ * t.1 →
      ∑ i, ∑ v, tr (S v) (𝟙 _) •
        (covec012 S S' D B B' U v L i ≫ vec012 S S' D B B' U v L i) = 𝟙 (S U ⊗ S L) :=
    fun U L hU hD => by
    rw [Finset.sum_comm, sum_univ_eq_sum_degree (deg := deg) (deg U * deg L) _
      fun j hj => Finset.sum_eq_zero fun i _ => by
        simp [γ.eq_zero_of_ne hj (hL.mem j) (γ.tensor_mem (hL.mem U) (hL.mem L))
          (vec012 S S' D B B' U j L i)],
      ← hL.sum_covec012_comp_vec012 D hcyc hB U L (by rwa [hU, hD])]
    simp only [Finset.smul_sum]
  -- the middle of the cell
  have inner : ∀ p q r : J × I₀,
      ∑ i, ∑ v, tr (S v) (𝟙 _) •
          (((covec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1 ≫
              covec012 S S' D B B' p.1 r.1 t.2.1 r.2) ⊗ₘ
              covec021 S S' D B B' t.2.2 cut q.1 q.2) ≫
            (covec012 S S' D B B' r.1 v q.1 i ≫ vec012 S S' D B B' r.1 v q.1 i) ≫
            ((vec012 S S' D B B' p.1 r.1 t.2.1 r.2 ≫ vec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1) ⊗ₘ
              vec021 S S' D B B' t.2.2 cut q.1 q.2)) =
        (covec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1 ≫
            (covec012 S S' D B B' p.1 r.1 t.2.1 r.2 ≫ vec012 S S' D B B' p.1 r.1 t.2.1 r.2) ≫
            vec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1) ⊗ₘ
          (covec021 S S' D B B' t.2.2 cut q.1 q.2 ≫
            vec021 S S' D B B' t.2.2 cut q.1 q.2) := by
    intro p q r
    by_cases hq : deg q.1 = (deg t.2.2)⁻¹ * deg cut
    swap
    · simp [γ.eq_zero_of_ne hq (hL.mem q.1) (γ.tensor_mem (hS'.mem t.2.2) (hL.mem cut))
        (vec021 S S' D B B' t.2.2 cut q.1 q.2)]
    by_cases hp : deg p.1 = deg b * (deg cut)⁻¹
    swap
    · simp [γ.eq_zero_of_ne hp (hL.mem p.1) (γ.tensor_mem (hL.mem b) (hS'.mem cut))
        (vec102 S S' D B B' p.1 b cut p.2)]
    by_cases hr : deg r.1 = deg p.1 * deg t.2.1
    swap
    · simp [γ.eq_zero_of_ne hr (hL.mem r.1) (γ.tensor_mem (hL.mem p.1) (hL.mem t.2.1))
        (vec012 S S' D B B' p.1 r.1 t.2.1 r.2)]
    rw [hcut] at hp hq
    simp only [sum_smul_comp_mid, ← Preadditive.sum_comp, ← Preadditive.comp_sum]
    rw [m₄ r.1 q.1 (by rw [hr, hp]) hq, Category.id_comp, tensorHom_comp_tensorHom]
    simp only [Category.assoc]
  have middle : ∑ p : J × I₀, ∑ q : J × I₀, ∑ r : J × I₀,
      (tr (S r.1) (𝟙 _) * tr (S p.1) (𝟙 _) * tr (S q.1) (𝟙 _)) •
        ((covec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1 ≫
            (covec012 S S' D B B' p.1 r.1 t.2.1 r.2 ≫ vec012 S S' D B B' p.1 r.1 t.2.1 r.2) ≫
            vec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1) ⊗ₘ
          (covec021 S S' D B B' t.2.2 cut q.1 q.2 ≫
            vec021 S S' D B B' t.2.2 cut q.1 q.2)) = 𝟙 _ := by
    have h : ∀ p : J × I₀, tr (S p.1) (𝟙 _) • ∑ r : J × I₀, tr (S r.1) (𝟙 _) •
        (covec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1 ≫
          (covec012 S S' D B B' p.1 r.1 t.2.1 r.2 ≫ vec012 S S' D B B' p.1 r.1 t.2.1 r.2) ≫
          vec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1) =
        tr (S p.1) (𝟙 _) • (covec102 S S' D B B' p.1 b cut p.2 ≫
          vec102 S S' D B B' p.1 b cut p.2) ▷ S t.2.1 := by
      intro p
      by_cases hp : deg p.1 = deg b * (deg cut)⁻¹
      swap
      · simp [γ.eq_zero_of_ne hp (hL.mem p.1) (γ.tensor_mem (hL.mem b) (hS'.mem cut))
          (vec102 S S' D B B' p.1 b cut p.2)]
      rw [sum_smul_comp_mid, m₃ p.1 (by rw [hp, hcut]), Category.id_comp, comp_whiskerRight]
    calc _ = (∑ p : J × I₀, tr (S p.1) (𝟙 _) • ∑ r : J × I₀, tr (S r.1) (𝟙 _) •
        (covec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1 ≫
          (covec012 S S' D B B' p.1 r.1 t.2.1 r.2 ≫ vec012 S S' D B B' p.1 r.1 t.2.1 r.2) ≫
          vec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1)) ⊗ₘ
        (∑ q : J × I₀, tr (S q.1) (𝟙 _) •
          (covec021 S S' D B B' t.2.2 cut q.1 q.2 ≫
            vec021 S S' D B B' t.2.2 cut q.1 q.2)) := by
          simp only [sum_tensor, tensor_sum, Finset.smul_sum, smul_smul, smul_tensorHom_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun r _ => congrArg (· • _) ?_
          ring
      _ = _ := by
        simp only [h, ← MonoidalLinear.smul_whiskerRight, ← sum_whiskerRight, m₁, m₂,
          id_whiskerRight, id_tensorHom_id]
  -- a composite of covector and vector through the middle
  have term : ∀ (p q r : J × I₀) (i : I₀) (v : J),
      cellCovector S S' D B B' hR hS t v ⟨r.1, q.1, p.1, cut, b, ![i, r.2, q.2, p.2]⟩ ≫
          cellVector S S' D B B' hR hS t v ⟨r.1, q.1, p.1, cut, b, ![i, r.2, q.2, p.2]⟩ =
        (S b ◁ cutPi S S' D hR hS t cut) ⊗≫
          (((covec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1 ≫
              covec012 S S' D B B' p.1 r.1 t.2.1 r.2) ⊗ₘ
              covec021 S S' D B B' t.2.2 cut q.1 q.2) ≫
            (covec012 S S' D B B' r.1 v q.1 i ≫ vec012 S S' D B B' r.1 v q.1 i) ≫
            ((vec012 S S' D B B' p.1 r.1 t.2.1 r.2 ≫ vec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1) ⊗ₘ
              vec021 S S' D B B' t.2.2 cut q.1 q.2)) ⊗≫
          (S b ◁ cutIota S S' D hR hS t cut) := by
    intro p q r i v
    simp only [cellVector, cellCovector, node, tensorHom_id, Matrix.cons_val, monoidalComp,
      Category.assoc, Category.id_comp]
  calc ∑ p : J × I₀, ∑ q : J × I₀, ∑ r : J × I₀, ∑ i : I₀, ∑ v, _
      = ∑ p : J × I₀, ∑ q : J × I₀, ∑ r : J × I₀,
          (tr (S r.1) (𝟙 _) * tr (S p.1) (𝟙 _) * tr (S q.1) (𝟙 _)) • ∑ i : I₀, ∑ v,
            tr (S v) (𝟙 _) • _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => by
            simp only [Finset.smul_sum, smul_smul]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ =>
              congrArg (· • _) (by ring)
    _ = ∑ p : J × I₀, ∑ q : J × I₀, ∑ r : J × I₀,
          (tr (S r.1) (𝟙 _) * tr (S p.1) (𝟙 _) * tr (S q.1) (𝟙 _)) •
            ((S b ◁ cutPi S S' D hR hS t cut ≫ ⊗𝟙.hom) ≫
              ((covec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1 ≫
                (covec012 S S' D B B' p.1 r.1 t.2.1 r.2 ≫ vec012 S S' D B B' p.1 r.1 t.2.1 r.2) ≫
                vec102 S S' D B B' p.1 b cut p.2 ▷ S t.2.1) ⊗ₘ
              (covec021 S S' D B B' t.2.2 cut q.1 q.2 ≫
                vec021 S S' D B B' t.2.2 cut q.1 q.2)) ≫
              ⊗𝟙.hom ≫ S b ◁ cutIota S S' D hR hS t cut) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun r _ => by
            refine congrArg _ ?_
            rw [← inner]
            simp only [term, monoidalComp, Category.assoc, Preadditive.sum_comp,
              Preadditive.comp_sum,
              Linear.smul_comp, Linear.comp_smul]
    _ = _ := by
      simp only [sum_smul_comp_mid, ← Preadditive.sum_comp, ← Preadditive.comp_sum, middle]
      simp

/-- A cell is the side after it, the cut and the four triangles. -/
def cellParts : J × J × (J × I₀) × (J × I₀) × (J × I₀) × I₀ ≃ Cell J I₀ where
  toFun x := ⟨x.2.2.2.2.1.1, x.2.2.2.1.1, x.2.2.1.1, x.2.1, x.1,
    ![x.2.2.2.2.2, x.2.2.2.2.1.2, x.2.2.2.1.2, x.2.2.1.2]⟩
  invFun y := (y.side, y.cut, (y.upRight, y.state 3), (y.downLeft, y.state 2),
    (y.upLeft, y.state 1), y.state 0)
  left_inv _ := rfl
  right_inv y := by
    obtain ⟨_, _, _, _, _, s⟩ := y
    simp only [Cell.mk.injEq, true_and]
    funext i
    fin_cases i <;> rfl

include hL hinv hB hcyc in
/-- **Completeness of the cells of a part of a row** up to the side `t'`. -/
theorem sum_cellsCovector_comp_cellsVector : ∀ (ts : List (G × J × J)) (t' : J)
    (_ : IsCellsCovered S γ deg ts (deg t')),
    ∑ v, ∑ l ∈ cellLists J I₀ ts.length, cellsDims tr S v l •
        (cellsCovector S S' D B B' hR hS ts v l (fromSide S t') ≫
          cellsVector S S' D B B' hR hS ts v l (endTo S t')) =
      𝟙 (slotsObj S S' R ts (S t'))
  | [], t', _ => by
    rw [Finset.sum_eq_single t' (fun v _ hv => ?_) (by simp),
      show ([] : List (G × J × J)).length = 0 from rfl, sum_cellLists_zero]
    · simp only [cellsVector, cellsCovector, cellsDims, endTo, fromSide, dif_pos]
      exact (one_smul k _).trans (Category.comp_id _)
    · refine Finset.sum_eq_zero fun l hl => ?_
      obtain rfl : l = [] := List.length_eq_zero_iff.1 (length_of_mem_cellLists hl)
      simp only [cellsVector, cellsCovector, endTo, fromSide]
      rw [dif_neg (Ne.symm hv)]
      exact (congrArg (_ • ·) zero_comp).trans (smul_zero _)
  | t :: ts, t', ⟨⟨h₀, h₁, h₂, h₃, h₄⟩, hc⟩ => by
    have ih := sum_cellsCovector_comp_cellsVector ts t' hc
    calc _ = ∑ b, ∑ l ∈ cellLists J I₀ ts.length,
          cellsDims tr S b l • (cellsCovector S S' D B B' hR hS ts b l (fromSide S t') ▷
              cutObj S S' R t ≫
            (∑ cut, ∑ p : J × I₀, ∑ q : J × I₀, ∑ r : J × I₀, ∑ i : I₀, ∑ v,
              (tr (S v) (𝟙 _) * tr (S r.1) (𝟙 _) * tr (S p.1) (𝟙 _) * tr (S q.1) (𝟙 _)) •
                (cellCovector S S' D B B' hR hS t v
                    ⟨r.1, q.1, p.1, cut, b, ![i, r.2, q.2, p.2]⟩ ≫
                  cellVector S S' D B B' hR hS t v
                    ⟨r.1, q.1, p.1, cut, b, ![i, r.2, q.2, p.2]⟩)) ≫
              cellsVector S S' D B B' hR hS ts b l (endTo S t') ▷ cutObj S S' R t) := by
          rw [show (t :: ts).length = ts.length + 1 from rfl]
          simp only [sum_cellLists_succ]
          rw [Finset.sum_comm, ← Fintype.sum_equiv cellParts _ _ fun _ => rfl,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [Fintype.sum_prod_type, Preadditive.sum_comp, Preadditive.comp_sum,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun cut _ => Finset.sum_congr rfl fun pj _ =>
            Finset.sum_congr rfl fun pi _ => Finset.sum_congr rfl fun qj _ =>
              Finset.sum_congr rfl fun qi _ => Finset.sum_congr rfl fun rj _ =>
                Finset.sum_congr rfl fun ri _ => Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun v _ => ?_
          rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
          refine congrArg₂ (· • ·) (mul_comm _ _) ?_
          simp only [cellsVector, cellsCovector]
          exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
      _ = ∑ b, ∑ l ∈ cellLists J I₀ ts.length,
          cellsDims tr S b l • (cellsCovector S S' D B B' hR hS ts b l (fromSide S t') ≫
            cellsVector S S' D B B' hR hS ts b l (endTo S t')) ▷ cutObj S S' R t := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
        by_cases hb : deg b = cellsDegree deg ts (deg t')
        · rw [sum_cellCovector_comp_cellVector S S' D B B' hR hS hL hinv hB hcyc t b h₀
            (by rw [hb]; exact h₁) (by rw [hb]; exact h₂) h₃ (by rw [hb]; exact h₄),
            Category.id_comp, comp_whiskerRight]
        · rw [cellsVector_eq_zero_of_degree S S' D B B' hR hS hL hinv (endTo S t')
            (fun _ h => endTo_eq_zero S h) ts b l hb]
          simp
      _ = _ := by
        simp only [← MonoidalLinear.smul_whiskerRight, ← sum_whiskerRight, ih]
        exact id_whiskerRight _ _

end Complete

end FieldTheoryResults.CouponRows

end
