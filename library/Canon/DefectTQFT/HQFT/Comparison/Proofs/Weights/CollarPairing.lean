/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.PushImage

/-!
# The two collars of a coupon on its matrix

The entries of the matrix of a morphism of slits on cells with states are its traces against the
covectors.  The collar at the bottom after the one at the top, summed over the labels of the two
sides to the private vertices with their dimensions, carries the entries of the pushed morphism
between the private vertices to those of the morphism, times the two sums of squared dimensions.

## Main definitions

* `FieldTheoryResults.CouponWeights.slotsEntry`: the entries of a morphism of slits.

## Main results

* `FieldTheoryResults.CouponWeights.sum_bottomCollar_topCollar`: both collars on the entries.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat TensorNetwork
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows FieldTheoryResults.SurgeryHQFT Pivotal
open DefectTQFT DefectTQFT.SurgeryHQFT

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w} [Group G] [DecidableEq G]
  {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  {J : Type*} [Fintype J] [DecidableEq J] {S S' : J → C} (D : ∀ j, TraceDual tr (S j) (S' j))
  {deg : J → G} {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
  (hS : ∀ j, γ.component (deg j) (S j))

variable (B B') in
/-- **The entry of a morphism of slits** at cells `l` and `y` between the sides `v` and `t'`. -/
def slotsEntry {ts us : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) (v t' : J)
    (l y : List (Cell J I₀)) : k :=
  cellsDims tr S v y * (tr (S v) (𝟙 (S v)))⁻¹ *
    tr (S v) (cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ slotsHom R S S' m (S t') ≫
      cellsCovector S S' D B B' hR hS us v y (fromSide S t'))

section Degrees

variable {st : J → J → J → Finset I₀} (hst : IsStateBases S B B' tr st)

omit [PivotalCategoryB C] [Group G] [DecidableEq G] [Fintype J] [DecidableEq J] in
/-- A multiple of a morphism of slits. -/
theorem slotsHom_smul {ts us : List (G × J × J)} (c : k)
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) (X : C) :
    slotsHom R S S' (c • m) X = c • slotsHom R S S' m X := by
  simp [slotsHom]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype I₀] in
include hS hst in
/-- The pushes to the new top of cells with states are covered. -/
theorem isPushTopCovered_of_isStateCells (z : J) {p : J} (hp : deg z * deg p ∈
      {g | Graded.Covers γ deg S g}) :
    ∀ (ts : List (G × J × J)) (v : J) (l : List (Cell J I₀)),
      IsStateCells deg st p ts v l → IsCellsCovered S γ deg ts (deg z * deg p) →
      IsPushTopCovered γ deg (S := S) z l ∧
        cellsDegree deg ts (deg z * deg p) = deg z * deg v
  | [], v, [], h, _ => ⟨fun _ hy => absurd hy (List.not_mem_nil),
      congrArg (deg z * ·) (congrArg deg (show v = p from h)).symm⟩
  | [], _, _ :: _, h, _ => h.elim
  | _ :: _, _, [], h, _ => h.elim
  | t :: ts, v, y :: l, h, hc => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := deg_of_isStateCell S B B' hS hst h.1
    obtain ⟨ih, e⟩ := isPushTopCovered_of_isStateCells z hp ts y.side l h.2 hc.2
    have eR : cellsDegree deg ts (deg z * deg p) * t.1⁻¹ = deg z * deg y.upRight := by
      rw [e, ← h.1.1, h₄]
      group
    have eL : cellsDegree deg ts (deg z * deg p) * t.1⁻¹ * deg t.2.1 = deg z * deg y.upLeft := by
      rw [eR, h₂, mul_assoc]
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · refine ⟨eL ▸ hc.1.2.2.1, eR ▸ hc.1.2.1, ?_⟩
        rw [← e]
        cases ts with
        | nil => exact hp
        | cons u us => exact hc.2.1.2.2.2.2
      · exact ih x hx
    · simp only [cellsDegree, eL]
      rw [mul_assoc, h₁, ← h.1.1, h₃, inv_mul_cancel_left]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype I₀] in
include hS hst in
/-- The pushes to the new bottom of cells with states are covered. -/
theorem isPushCovered_of_isStateCells (z : J) {p : J} (hp : deg p * deg z ∈
      {g | Graded.Covers γ deg S g}) :
    ∀ (ts : List (G × J × J)) (v : J) (l : List (Cell J I₀)),
      IsStateCells deg st p ts v l →
      IsCellsCovered S γ deg (ts.map (shiftSlit deg z)) (deg p * deg z) →
      IsPushCovered γ deg (S := S) z l ∧
        cellsDegree deg (ts.map (shiftSlit deg z)) (deg p * deg z) = deg v * deg z
  | [], v, [], h, _ => ⟨fun _ hy => absurd hy (List.not_mem_nil),
      congrArg (· * deg z) (congrArg deg (show v = p from h)).symm⟩
  | [], _, _ :: _, h, _ => h.elim
  | _ :: _, _, [], h, _ => h.elim
  | t :: ts, v, y :: l, h, hc => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := deg_of_isStateCell S B B' hS hst h.1
    obtain ⟨ih, e⟩ := isPushCovered_of_isStateCells z hp ts y.side l h.2 hc.2
    have eD : (deg t.2.2)⁻¹ * (t.1 * deg z) = deg y.downLeft * deg z := by
      rw [← h.1.1, h₃]
      group
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · refine ⟨eD ▸ hc.1.2.2.2.1, by rw [h.1.1]; exact hc.1.1, ?_⟩
        rw [← e]
        cases ts with
        | nil => exact hp
        | cons u us => exact hc.2.1.2.2.2.2
      · exact ih x hx
    · simp only [List.map_cons, cellsDegree, shiftSlit, e, eD]
      rw [h₁, h₂, h₄, ← h.1.1]
      group

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype I₀] in
include hS hst in
/-- The pulls from the new top of cells with states are covered. -/
theorem isPullTopCovered_of_isStateCells (z : J) {g : G} {p : J} (hp : deg p = deg z * g) :
    ∀ (us : List (G × J × J)) (i : J) (l : List (Cell J I₀)),
      IsStateCells deg st p us i l → IsCellsCovered S γ deg us g →
      IsPullTopCovered γ deg (S := S) z us l ∧ cellsDegree deg us g = (deg z)⁻¹ * deg i
  | [], i, [], h, _ => ⟨trivial, by
      rw [show i = p from h, hp, inv_mul_cancel_left]
      rfl⟩
  | [], _, _ :: _, h, _ => h.elim
  | _ :: _, _, [], h, _ => h.elim
  | t :: ts, i, y :: l, h, hc => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := deg_of_isStateCell S B B' hS hst h.1
    obtain ⟨ih, e⟩ := isPullTopCovered_of_isStateCells z hp ts y.side l h.2 hc.2
    have eR : cellsDegree deg ts g * t.1⁻¹ = (deg z)⁻¹ * deg y.side * (deg y.cut)⁻¹ := by
      rw [e, h.1.1]
    have eV : cellsDegree deg ts g * t.1⁻¹ * deg t.2.1 * ((deg t.2.2)⁻¹ * t.1) =
        (deg z)⁻¹ * deg y.side * (deg y.cut)⁻¹ * deg t.2.1 * deg y.downLeft := by
      rw [eR, ← h.1.1, h₃, inv_mul_cancel_left]
    refine ⟨⟨⟨eR ▸ hc.1.2.1, eR ▸ hc.1.2.2.1, eV ▸ hc.1.2.2.2.2⟩, ih⟩, ?_⟩
    simp only [cellsDegree, eV]
    rw [h₁, h₂, h₄]
    group

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype I₀] in
include hS hst in
/-- The pulls from the new bottom of cells with states are covered. -/
theorem isPullCovered_of_isStateCells (z : J) {g : G} {p : J} (hp : deg p = g * deg z) :
    ∀ (us : List (G × J × J)) (i : J) (l : List (Cell J I₀)),
      IsStateCells deg st p (us.map (shiftSlit deg z)) i l → IsCellsCovered S γ deg us g →
      (∀ t ∈ us, Graded.Covers γ deg S t.1⁻¹) →
      IsPullCovered γ deg (S := S) z us l ∧ deg i = cellsDegree deg us g * deg z
  | [], i, [], h, _, _ => ⟨trivial, by
      rw [show i = p from h, hp]
      rfl⟩
  | [], _, _ :: _, h, _, _ => h.elim
  | _ :: _, _, [], h, _, _ => h.elim
  | t :: ts, i, y :: l, h, hc, hi => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := deg_of_isStateCell S B B' hS hst h.1
    obtain ⟨ih, e⟩ := isPullCovered_of_isStateCells z hp ts y.side l h.2 hc.2
      fun u hu => hi u (List.mem_cons_of_mem t hu)
    have hcut : deg y.cut = t.1 * deg z := h.1.1
    have eU : deg y.upLeft = cellsDegree deg ts g * t.1⁻¹ * deg t.2.1 := by
      have : deg y.upRight = cellsDegree deg ts g * t.1⁻¹ := by
        rw [e, hcut] at h₄
        rw [eq_mul_inv_of_mul_eq h₄.symm]
        group
      rw [h₂, this]
    have eC : deg y.cut * (deg z)⁻¹ = t.1 := by rw [hcut, mul_inv_cancel_right]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ih⟩, ?_⟩
    · rw [show deg z * (deg y.cut)⁻¹ = t.1⁻¹ by rw [hcut]; group]
      exact hi t List.mem_cons_self
    · rw [eC]
      exact hc.1.2.2.2.1
    · rw [eC, eU]
      exact hc.1.2.2.2.2
    · simp only [cellsDegree]
      rw [h₁, eU]
      have h₃' : deg y.cut = deg t.2.2 * deg y.downLeft := h₃
      rw [eq_inv_mul_of_mul_eq h₃'.symm, hcut]
      group

end Degrees

variable {st : J → J → J → Finset I₀}

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hL : StateSum.Graded.IsLabelFamily k γ deg S)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hinv : ∀ g, StateSum.Graded.Covers γ deg S (deg g)⁻¹)
  (hvan : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)

include hcyc hL hB hinv hvan hdim

omit [DecidableEq I₀] in
/-- **A morphism of slits on cells by its entries.** -/
theorem cellsVector_slotsHom {ts us : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) (v t' : J)
    (hc : IsCellsCovered S γ deg us (deg t')) (l : List (Cell J I₀)) :
    cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ slotsHom R S S' m (S t') =
      ∑ y ∈ cellLists J I₀ us.length,
        stateMatrix st deg (deg t') ts us (slotsEntry hR D B B' hS m) v t' l y •
        cellsVector S S' D B B' hR hS us v y (endTo S t') := by
  classical
  by_cases hl : IsStateCells deg st t' ts v l
  swap
  · rw [cellsVector_eq_zero_of_not_isStateCells S S' D B B' hR hS hvan t' ts v l hl, zero_comp]
    exact (Finset.sum_eq_zero fun y _ => by simp [stateMatrix, mem_stateLists, hl]).symm
  have h : cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ slotsHom R S S' m (S t') =
      ∑ y ∈ cellLists J I₀ us.length, slotsEntry hR D B B' hS m v t' l y •
        cellsVector S S' D B B' hR hS us v y (endTo S t') := by
    simp only [slotsEntry, ← Category.assoc]
    generalize cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ slotsHom R S S' m (S t') = f
    conv_lhs =>
      rw [← Category.comp_id f,
        ← sum_cellsCovector_comp_cellsVector S S' D B B' hR hS hL hinv hB hcyc us t' hc]
    simp only [Preadditive.comp_sum]
    rw [Finset.sum_eq_single v (fun v' _ hv => Finset.sum_eq_zero fun y _ => ?_) (by simp)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      obtain ⟨a, ha⟩ := hL.exists_smul_id_eq v
        (f ≫ cellsCovector S S' D B B' hR hS us v y (fromSide S t'))
      rw [Linear.comp_smul, ← Category.assoc, ← ha, map_smul, smul_eq_mul, Linear.smul_comp,
        Category.id_comp, smul_smul]
      refine congrArg (· • _) ?_
      field_simp [hdim v]
    · rw [Linear.comp_smul, ← Category.assoc, hL.eq_zero v v' (Ne.symm hv)
        (f ≫ cellsCovector S S' D B B' hR hS us v' y (fromSide S t')), zero_comp, smul_zero]
  rw [h]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : IsStateCells deg st t' us v y
  · rw [stateMatrix, if_pos ⟨rfl, mem_stateLists.2 hl, mem_stateLists.2 hy⟩]
  · rw [cellsVector_eq_zero_of_not_isStateCells S S' D B B' hR hS hvan t' us v y hy, smul_zero,
      smul_zero]

variable (hst : IsStateBases S B B' tr st)

include hst

omit [PivotalCategoryB C] hB hinv in
/-- The entries are determined by the action on cells with states. -/
theorem eq_slotsEntry {ts us : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) (v t' : J)
    (hus : ∀ t ∈ us, Graded.Covers γ deg S t.1) (c : List (Cell J I₀) → k)
    {l y : List (Cell J I₀)} (hy : IsStateCells deg st t' us v y)
    (h : cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ slotsHom R S S' m (S t') =
      ∑ x ∈ cellLists J I₀ us.length, c x • cellsVector S S' D B B' hR hS us v x (endTo S t')) :
    c y = slotsEntry hR D B B' hS m v t' l y := by
  classical
  refine (tr_cellsVector_comp_cellsCovector S S' D B B' hR hS hL hst hcyc hdim hus v t' _ c
    (h.trans ?_) hy).symm
  exact (Finset.sum_subset (fun x hx => mem_cellLists_of_length (length_of_isStateCells t' us v x
      (mem_stateLists.1 hx))) fun x _ hx => by
    rw [cellsVector_eq_zero_of_not_isStateCells S S' D B B' hR hS hvan t' us v x
      (fun h => hx (mem_stateLists.2 h)), smul_zero]).symm

include hsep in
/-- **Both collars on the entries**: summed over the sides to the private vertices with their
dimensions they carry the entries of the pushed morphism to those of the morphism, times the sums
of squared dimensions. -/
theorem sum_bottomCollar_topCollar (s h : G) (cs ch : k)
    (hcs : ∑ z ∈ Finset.univ.filter (fun z => deg z = s), tr (S z) (𝟙 (S z)) ^ 2 = cs)
    (hch : ∑ z ∈ Finset.univ.filter (fun z => deg z = h), tr (S z) (𝟙 (S z)) ^ 2 = ch)
    (hmul : ∀ a b, tr (S a ⊗ S b) (𝟙 _) = tr (S a) (𝟙 _) * tr (S b) (𝟙 _))
    (ts us : List (G × J × J)) {ts' us' : List (G × J × J)}
    (hts' : ts' = ts.map fun t => (t.1 * s, t.2)) (hus' : us' = us.map fun t => (t.1 * s, t.2))
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C))
    (m' : slotsObj S S' R ts' (𝟙_ C) ⟶ slotsObj S S' R us' (𝟙_ C))
    (hm : ∀ z, deg z = s → ∀ (e : ts.map (shiftSlit deg z) = ts')
      (e' : us.map (shiftSlit deg z) = us') (X : C),
      pushCuts S S' D hR hS z ts X ≫
          eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z)) e) ≫
          slotsHom R S S' m' (X ⊗ S z) =
        slotsHom R S S' m X ▷ S z ≫ pushCuts S S' D hR hS z us X ≫
          eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z)) e'))
    (v t' : J) (hv : Graded.Covers γ deg S (deg v * s))
    (hv' : Graded.Covers γ deg S (h * (deg v * s))) (ht : Graded.Covers γ deg S (deg t' * s))
    (ht' : Graded.Covers γ deg S (h * (deg t' * s)))
    (hus : ∀ t ∈ us, Graded.Covers γ deg S t.1)
    (husi : ∀ t ∈ us, Graded.Covers γ deg S t.1⁻¹)
    (hcu : IsCellsCovered S γ deg us (deg t'))
    (hct' : IsCellsCovered S γ deg ts' (deg t' * s))
    (hcu' : IsCellsCovered S γ deg us' (deg t' * s))
    (hct'' : IsCellsCovered S γ deg ts' (h * (deg t' * s)))
    (hcu'' : IsCellsCovered S γ deg us' (h * (deg t' * s)))
    {l y : List (Cell J I₀)} (hl : IsStateCells deg st t' ts v l)
    (hy : IsStateCells deg st t' us v y) :
    ∑ zb ∈ Finset.univ.filter (fun zb => deg zb = s), tr (S zb) (𝟙 (S zb)) *
        bottomCollar S deg B B' hB zb v t' ts us st
          (keepEnd (stateMatrix st deg (deg t' * s) ts' us' fun i u l x =>
            ∑ zt ∈ Finset.univ.filter (fun zt => deg zt = h), tr (S zt) (𝟙 (S zt)) *
              topCollar S deg B B' hB zt i u ts' us' st
                (keepEnd (stateMatrix st deg (h * (deg t' * s)) ts' us'
                  (slotsEntry hR D B B' hS m'))) l x)) l y =
      cs * ch * slotsEntry hR D B B' hS m v t' l y := by
  classical
  set W₁ := stateMatrix st deg (h * (deg t' * s)) ts' us' (slotsEntry hR D B B' hS m') with hW₁
  set W₂ := stateMatrix st deg (deg t' * s) ts' us' fun i u l x =>
    ∑ zt ∈ Finset.univ.filter (fun zt => deg zt = h), tr (S zt) (𝟙 (S zt)) *
      topCollar S deg B B' hB zt i u ts' us' st (keepEnd W₁) l x with hW₂
  have hzero : ∀ a b c i, i ∉ st a b c → vec012 S S' D B B' a b c i = 0 := fun a b c i hi =>
    (cornerState_eq_zero S S' D B B' a b c i (hvan a b c i hi).1 (hvan a b c i hi).2 _ _ _ _ _ _).1
  have hlen : ∀ {L : List (G × J × J)} {i u : J} {x : List (Cell J I₀)},
      IsStateCells deg st u L i x → x ∈ cellLists J I₀ L.length := fun hx =>
    mem_cellLists_of_length (length_of_isStateCells _ _ _ _ hx)
  -- the collar at the top between the middle and the outer end
  have top : ∀ i u, deg i = deg v * s → deg u = deg t' * s → ∀ x,
      IsStateCells deg st u ts' i x →
      ch • (cellsVector S S' D B B' hR hS ts' i x (endTo S u) ≫ slotsHom R S S' m' (S u)) =
        ∑ y' ∈ cellLists J I₀ us'.length,
          (∑ zt ∈ Finset.univ.filter (fun zt => deg zt = h), tr (S zt) (𝟙 (S zt)) *
            topCollar S deg B B' hB zt i u ts' us' st
              (keepEnd W₁) x y') •
            cellsVector S S' D B B' hR hS us' i y' (endTo S u) := by
    intro i u hi hu x hx
    rw [← hch, Finset.sum_smul]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm (s := cellLists J I₀ us'.length)]
    refine Finset.sum_congr rfl fun zt hzt => ?_
    obtain hzt : deg zt = h := (Finset.mem_filter.1 hzt).2
    simp only [← smul_smul, ← Finset.smul_sum]
    rw [pow_two, ← smul_smul]
    refine congrArg (tr (S zt) (𝟙 (S zt)) • ·) ?_
    refine topCollar_slotsHom hR D hS hcyc hsep hL hB hinv hst hzero hdim zt i u ts' us'
      (by rw [hzt, hi]; exact hv') (hmul zt i) m' _ (fun a b _ hb x' _ => ?_) ?_ x (hlen hx) ?_ ?_
    · have e := cellsVector_slotsHom hR D hS hcyc hL hB hinv hvan hdim m' a b
        (by rw [hb, hzt, hu]; exact hcu'') x'
      rw [hb, hzt, hu] at e
      exact e
    · intro a b x' x'' hne
      simp only [W₁, stateMatrix, ne_eq, ite_eq_right_iff, not_forall] at hne
      obtain ⟨⟨hb, -, hx''⟩, -⟩ := hne
      exact (isPullTopCovered_of_isStateCells hS hst zt (g := deg u) (by rw [hzt, hu, hb]) us' a
        x'' (mem_stateLists.1 hx'') (by rw [hu]; exact hcu')).1
    · exact endSide_of_isStateCells u ts' i x hx
    · exact (isPushTopCovered_of_isStateCells hS hst zt
        (show _ by rw [hzt, hu]; exact ht') ts' i x hx (by rw [hzt, hu]; exact hct'')).1
  -- the collar at the bottom below it
  have bot : cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫
        slotsHom R S S' ((cs * ch) • m) (S t') =
      ∑ y' ∈ cellLists J I₀ us.length,
        (∑ zb ∈ Finset.univ.filter (fun zb => deg zb = s), tr (S zb) (𝟙 (S zb)) *
          bottomCollar S deg B B' hB zb v t' ts us st (keepEnd W₂) l y') •
          cellsVector S S' D B B' hR hS us v y' (endTo S t') := by
    rw [slotsHom_smul, Linear.comp_smul, ← hcs, Finset.sum_mul, Finset.sum_smul]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm (s := cellLists J I₀ us.length)]
    refine Finset.sum_congr rfl fun zb hzb => ?_
    obtain hzb : deg zb = s := (Finset.mem_filter.1 hzb).2
    simp only [← smul_smul, ← Finset.smul_sum]
    rw [pow_two, ← smul_smul, ← Linear.comp_smul, ← slotsHom_smul]
    refine congrArg (tr (S zb) (𝟙 (S zb)) • ·) ?_
    obtain rfl : ts.map (shiftSlit deg zb) = ts' := by rw [hts', ← hzb]
    obtain rfl : us.map (shiftSlit deg zb) = us' := by rw [hus', ← hzb]
    refine bottomCollar_slotsHom hR D hS hcyc hsep hL hB hinv hst hzero hdim zb v t' ts us
      (by rw [hzb]; exact hv) (hmul v zb) (ch • m) (ch • m') ?_ _ (fun i u hi hu x _ => ?_) ?_ l
      (hlen hl) (endSide_of_isStateCells t' ts v l hl) ?_
    · have e := hm zb hzb rfl rfl (S t')
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
      simp only [slotsHom_smul, Linear.comp_smul, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, e]
    · rw [slotsHom_smul, Linear.comp_smul]
      by_cases hx : IsStateCells deg st u (ts.map (shiftSlit deg zb)) i x
      · rw [top i u (by rw [hi, hzb]) (by rw [hu, hzb]) x hx]
        refine Finset.sum_congr (by rw [List.length_map]) fun y' _ => ?_
        by_cases hy' : IsStateCells deg st u (us.map (shiftSlit deg zb)) i y'
        · exact congrArg (· • _) (Eq.symm <| by
            simp only [W₂, stateMatrix]
            rw [if_pos ⟨by rw [hu, hzb], mem_stateLists.2 hx, mem_stateLists.2 hy'⟩])
        · rw [cellsVector_eq_zero_of_not_isStateCells S S' D B B' hR hS hvan u _ i y' hy',
            smul_zero, smul_zero]
      · rw [cellsVector_eq_zero_of_not_isStateCells S S' D B B' hR hS hvan u _ i x hx, zero_comp,
          smul_zero]
        exact (Finset.sum_eq_zero fun y' _ => by simp [W₂, stateMatrix, mem_stateLists, hx]).symm
    · intro i u x x' hne
      simp only [W₂, stateMatrix, ne_eq, ite_eq_right_iff, not_forall] at hne
      obtain ⟨⟨hu, -, hx'⟩, -⟩ := hne
      exact (isPullCovered_of_isStateCells hS hst zb (hu.trans (by rw [hzb])) us i x'
        (mem_stateLists.1 hx') hcu husi).1
    · exact (isPushCovered_of_isStateCells hS hst zb
        (show _ by rw [hzb]; exact ht) ts v l hl (hzb ▸ hct')).1
  rw [eq_slotsEntry hR D hS hcyc hL hvan hdim hst ((cs * ch) • m) v t' hus _ hy bot]
  simp only [slotsEntry, slotsHom_smul, Linear.comp_smul, Linear.smul_comp, map_smul, smul_eq_mul]
  ring

end FieldTheoryResults.CouponWeights

end
