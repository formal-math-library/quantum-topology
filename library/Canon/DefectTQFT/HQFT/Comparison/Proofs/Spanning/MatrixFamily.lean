/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.CellOrthogonal
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.NaturalFamily

/-!
# Every matrix on cells with states is the matrix of morphisms

A matrix on the cells with states of two parts of a row is the matrix of a morphism of their
slits, for every last side: the covectors carry it there.  The morphisms at the last sides of one
degree are the values of a family natural in all objects.

## Main definitions

* `FieldTheoryResults.CouponRows.stateLists`: the lists of cells with states.
* `FieldTheoryResults.CouponRows.endFamily`: a family natural in the end, on the slits of a part of a row.

## Main results

* `FieldTheoryResults.CouponRows.exists_endFamily_of_matrix`: every matrix is one of a natural family.
* `FieldTheoryResults.CouponRows.tr_cellsVector_comp_cellsCovector`: the entries of the matrix of a morphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork FieldTheoryResults.SurgeryHQFT

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} [Fintype J]
  [DecidableEq J] (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (deg : J → G)
  (st : J → J → J → Finset I₀)

open scoped Classical in
/-- The lists of cells with states of a part of a row from `v` to `t'`. -/
def stateLists (ts : List (G × J × J)) (v t' : J) : Finset (List (Cell J I₀)) :=
  (cellLists J I₀ ts.length).filter (IsStateCells deg st t' ts v)

variable {deg st}

omit [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] [DecidableEq G] [Group G] in
/-- Cells with states are one for every slit. -/
theorem length_of_isStateCells (t' : J) : ∀ (ts : List (G × J × J)) (v : J)
    (l : List (Cell J I₀)), IsStateCells deg st t' ts v l → l.length = ts.length
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | _ :: ts, _, y :: l, h => congrArg (· + 1) (length_of_isStateCells t' ts y.side l h.2)

omit [DecidableEq J] [DecidableEq I₀] [DecidableEq G] [Group G] in
/-- The lists of cells with states. -/
@[simp]
theorem mem_stateLists {ts : List (G × J × J)} {v t' : J} {l : List (Cell J I₀)} :
    l ∈ stateLists deg st ts v t' ↔ IsStateCells deg st t' ts v l := by
  classical
  simp only [stateLists, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => mem_cellLists_of_length (length_of_isStateCells t' ts v l h)

omit [Fintype J] [DecidableEq J] [Fintype I₀] [DecidableEq I₀] [MonoidalCategory C] [Group G]
  [DecidableEq G] in
/-- The weight of cells is not zero. -/
theorem cellsDims_ne_zero (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0) :
    ∀ (v : J) (l : List (Cell J I₀)), cellsDims tr S v l ≠ 0
  | _, [] => one_ne_zero
  | v, y :: l => mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (hdim v) (hdim _)) (hdim _)) (hdim _))
      (cellsDims_ne_zero hdim y.side l)

/-- A family natural in all objects, acting beside the end on the slits of a part of a row. -/
def endFamily {ts us : List (G × J × J)}
    (M : ∀ U : C, U ⊗ slotsObj S S' R ts (𝟙_ C) ⟶ U ⊗ slotsObj S S' R us (𝟙_ C)) (X : C) :
    slotsObj S S' R ts X ⟶ slotsObj S S' R us X :=
  (slotsObjIso R S S' ts X).hom ≫ M X ≫ (slotsObjIso R S S' us X).inv

variable (hS : ∀ j, γ.component (deg j) (S j))
  (hL : Graded.IsLabelFamily k γ deg S) (hst : IsStateBases S B B' tr st)
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)

include hL hst hcyc hdim

omit [PivotalCategoryB C] in
/-- **The entries of the matrix of a morphism**: its traces against the covectors. -/
theorem tr_cellsVector_comp_cellsCovector {ts us : List (G × J × J)}
    (hus : ∀ t ∈ us, Graded.Covers γ deg S t.1) (v t' : J) {l : List (Cell J I₀)}
    (M : slotsObj S S' R ts (S t') ⟶ slotsObj S S' R us (S t'))
    (W : List (Cell J I₀) → k)
    (hM : cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ M =
      ∑ y ∈ stateLists deg st us v t', W y • cellsVector S S' D B B' hR hS us v y (endTo S t'))
    {y : List (Cell J I₀)} (hy : IsStateCells deg st t' us v y) :
    cellsDims tr S v y * (tr (S v) (𝟙 _))⁻¹ *
        tr (S v) (cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ M ≫
          cellsCovector S S' D B B' hR hS us v y (fromSide S t')) = W y := by
  classical
  rw [← Category.assoc, hM, Preadditive.sum_comp, map_sum, Finset.sum_eq_single y,
    Linear.smul_comp, map_smul,
    (cellsVector_comp_cellsCovector S S' D B B' hR hS hL hst hcyc hdim t' us hus v v y y hy
      hy).1 rfl rfl rfl]
  · have hd : cellsDims tr S v y ≠ 0 := cellsDims_ne_zero S hdim v y
    simp only [map_smul, smul_eq_mul, eqToHom_refl]
    field_simp [hdim v]
  · intro y' hy' hne
    rw [Linear.smul_comp, (cellsVector_comp_cellsCovector S S' D B B' hR hS hL hst hcyc hdim t' us
      hus v v y' y (mem_stateLists.1 hy') hy).2 (fun h => hne h.2), smul_zero, map_zero]
  · exact fun h => absurd (mem_stateLists.2 hy) h

omit [PivotalCategoryB C] in
/-- **Every matrix on cells with states is one of a family natural in the end**, at all last sides
of one degree `a`. -/
theorem exists_endFamily_of_matrix {a : G} {m : ℕ} (e : Fin m → J)
    (he : γ.IsRepresentativeSimples k a fun i => S (e i)) {ts us : List (G × J × J)}
    (hts : ∀ t ∈ ts, Graded.Covers γ deg S t.1)
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k) :
    ∃ M : ∀ U : C, U ⊗ slotsObj S S' R ts (𝟙_ C) ⟶ U ⊗ slotsObj S S' R us (𝟙_ C),
      (∀ {U U' : C} (g : U ⟶ U'), g ▷ _ ≫ M U' = M U ≫ g ▷ _) ∧
        ∀ i v, ∀ l ∈ stateLists deg st ts v (e i),
          cellsVector S S' D B B' hR hS ts v l (endTo S (e i)) ≫
              endFamily S S' M (S (e i)) =
            ∑ y ∈ stateLists deg st us v (e i), W v (e i) l y •
              cellsVector S S' D B B' hR hS us v y (endTo S (e i)) := by
  classical
  let N : ∀ t', slotsObj S S' R ts (S t') ⟶ slotsObj S S' R us (S t') := fun t' =>
    ∑ v, ∑ l ∈ stateLists deg st ts v t', cellsDims tr S v l •
      (cellsCovector S S' D B B' hR hS ts v l (fromSide S t') ≫
        ∑ y ∈ stateLists deg st us v t', W v t' l y •
          cellsVector S S' D B B' hR hS us v y (endTo S t'))
  obtain ⟨M, hnat, hM⟩ := exists_natural_family he fun i =>
    (slotsObjIso R S S' ts (S (e i))).inv ≫ N (e i) ≫ (slotsObjIso R S S' us (S (e i))).hom
  refine ⟨M, hnat, fun i v l hl => ?_⟩
  have hMN : endFamily S S' M (S (e i)) = N (e i) := by
    simp [endFamily, hM i]
  rw [hMN]
  simp only [N, Preadditive.comp_sum, Linear.comp_smul]
  have orth := fun (v' : J) (l' : List (Cell J I₀)) (hl' : l' ∈ stateLists deg st ts v' (e i)) =>
    cellsVector_comp_cellsCovector S S' D B B' hR hS hL hst hcyc hdim (e i) ts hts v v' l l'
      (mem_stateLists.1 hl) (mem_stateLists.1 hl')
  rw [Finset.sum_eq_single v (fun v' _ hv => Finset.sum_eq_zero fun l' hl' => ?_) (by simp),
    Finset.sum_eq_single l (fun l' hl' hne => ?_) (fun h => absurd hl h), Finset.smul_sum]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Category.assoc, (orth v l hl).1 rfl rfl rfl, eqToHom_refl, Linear.smul_comp,
      Category.id_comp, smul_smul, smul_smul]
    refine congrArg (· • _) ?_
    field_simp [cellsDims_ne_zero S hdim v l]
  · simp [← Category.assoc, (orth v l' hl').2 fun h => hne h.2.symm]
  · simp [← Category.assoc, (orth v' l' hl').2 fun h => hv h.1.symm]

end FieldTheoryResults.CouponRows

end
