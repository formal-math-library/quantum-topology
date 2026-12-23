/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.CellCovectors
import Canon.Lemmas.StateSum.CornerFrame

/-!
# The cells of a part of a row are dual bases

When the states of the triangles are dual bases, the vectors of the cells of a part of a row are
orthogonal to the covectors of other cells, and each pairs with its own covector to a multiple of
the identity, the inverse of the weight of the cells.

## Main definitions

* `FieldTheoryResults.CouponRows.IsStateCell`, `FieldTheoryResults.CouponRows.IsStateCells`: the cells with states.

## Main results

* `FieldTheoryResults.CouponRows.cellVector_comp_cellCovector`: one cell.
* `FieldTheoryResults.CouponRows.cellsVector_comp_cellsCovector`: a part of a row.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork FieldTheoryResults.SurgeryHQFT

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} [Fintype J]
  [DecidableEq J] (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*} [DecidableEq I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] (deg : J → G)
  (st : J → J → J → Finset I₀)

/-- The cut of a cell has the degree of its slit and its triangles have states. -/
def IsStateCell (t : G × J × J) (v : J) (y : Cell J I₀) : Prop :=
  deg y.cut = t.1 ∧ y.state 0 ∈ st y.upLeft v y.downLeft ∧
    y.state 1 ∈ st y.upRight y.upLeft t.2.1 ∧ y.state 2 ∈ st t.2.2 y.cut y.downLeft ∧
      y.state 3 ∈ st y.upRight y.side y.cut

/-- The cells of a part of a row from `v` to `t'` have states, one cell for every slit. -/
def IsStateCells (t' : J) : List (G × J × J) → J → List (Cell J I₀) → Prop
  | [], v, [] => v = t'
  | t :: ts, v, y :: l => IsStateCell deg st t v y ∧ IsStateCells t' ts y.side l
  | _, _, _ => False

variable {deg st} (hS : ∀ j, γ.component (deg j) (S j))
  (hL : Graded.IsLabelFamily k γ deg S) (hst : IsStateBases S B B' tr st)
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)

omit [Fintype J] [MonoidalPreadditive C] [MonoidalLinear k C] [DecidableEq G] [Group G]
  [RightRigidCategory C] [PivotalCategoryB C] [MonoidalCategory C] [DecidableEq I₀]
  [DecidableEq J] in
/-- An endomorphism of a label is the multiple of the identity by its normalised trace. -/
theorem eq_smul_id_of_trace (hsimple : ∀ j, ∀ f : S j ⟶ S j, ∃ a : k, a • 𝟙 (S j) = f)
    (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0) (j : J) (f : S j ⟶ S j) :
    f = (tr (S j) f * (tr (S j) (𝟙 (S j)))⁻¹) • 𝟙 (S j) := by
  obtain ⟨a, rfl⟩ := hsimple j f
  rw [map_smul, smul_eq_mul, mul_inv_cancel_right₀ (hdim j)]

include hL hst hcyc hdim

omit [DecidableEq J] [DecidableEq G] [Fintype J] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- The vector and the covector of two states of one triangle in the order `012`. -/
theorem vec012_comp_covec012 (a b c : J) (i i' : I₀) (hi : i ∈ st a b c) (hi' : i' ∈ st a b c) :
    vec012 S S' D B B' a b c i ≫ covec012 S S' D B B' a b c i' =
      (if i = i' then (tr (S b) (𝟙 (S b)))⁻¹ else 0) • 𝟙 (S b) := by
  rw [eq_smul_id_of_trace (tr := tr) S (fun j => hL.exists_smul_id_eq j) hdim b (_ ≫ _)]
  refine congrArg (· • _) ?_
  have h := (hst.cornerState S' D hcyc a b c 0 1 2 (by decide) (by decide) (by decide)).2
    i hi i' hi'
  erw [h]
  split_ifs <;> simp

omit [DecidableEq J] [DecidableEq G] [Fintype J] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- The vector and the covector of two states of one triangle in the order `021`. -/
theorem vec021_comp_covec021 (a b c : J) (i i' : I₀) (hi : i ∈ st a b c) (hi' : i' ∈ st a b c) :
    vec021 S S' D B B' a b c i ≫ covec021 S S' D B B' a b c i' =
      (if i = i' then (tr (S c) (𝟙 (S c)))⁻¹ else 0) • 𝟙 (S c) := by
  rw [eq_smul_id_of_trace (tr := tr) S (fun j => hL.exists_smul_id_eq j) hdim c (_ ≫ _)]
  refine congrArg (· • _) ?_
  have h := (hst.cornerState S' D hcyc a b c 0 2 1 (by decide) (by decide) (by decide)).2
    i hi i' hi'
  erw [h]
  split_ifs <;> simp

omit [DecidableEq J] [DecidableEq G] [Fintype J] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- The vector and the covector of two states of one triangle in the order `102`. -/
theorem vec102_comp_covec102 (a b c : J) (i i' : I₀) (hi : i ∈ st a b c) (hi' : i' ∈ st a b c) :
    vec102 S S' D B B' a b c i ≫ covec102 S S' D B B' a b c i' =
      (if i = i' then (tr (S a) (𝟙 (S a)))⁻¹ else 0) • 𝟙 (S a) := by
  rw [eq_smul_id_of_trace (tr := tr) S (fun j => hL.exists_smul_id_eq j) hdim a (_ ≫ _)]
  refine congrArg (· • _) ?_
  have h := (hst.cornerState S' D hcyc a b c 1 0 2 (by decide) (by decide) (by decide)).2
    i hi i' hi'
  erw [h]
  split_ifs <;> simp

omit [DecidableEq J] [PivotalCategoryB C] hst hcyc hdim in
/-- The blocks at two cuts are orthogonal. -/
theorem cutIota_comp_cutPi (t : G × J × J) (hg : Graded.Covers γ deg S t.1) (c c' : J)
    (hc : deg c = t.1) (hc' : deg c' = t.1) :
    (c = c' → ∀ e : cutBlock S S' t.2.1 t.2.2 c = cutBlock S S' t.2.1 t.2.2 c',
      cutIota S S' D hR hS t c ≫ cutPi S S' D hR hS t c' = eqToHom e) ∧
      (c ≠ c' → cutIota S S' D hR hS t c ≫ cutPi S S' D hR hS t c' = 0) := by
  classical
  have h : IsResolution (Finset.univ.filter fun j => deg j = t.1)
      (fun j => cutIota S S' D hR hS t j) := isResolution_cutIota D hL hR t hg
  simp only [cutPi, dif_pos h, if_pos hc']
  exact ⟨fun he _ => by subst he; simpa using h.choose_spec.1 c (by simpa using hc),
    fun he => h.choose_spec.2.1 c (by simpa using hc) c' (by simpa using hc') he⟩

omit [PivotalCategoryB C] in
/-- **One cell**: the vector against the covector of a cell with the same side after it. -/
theorem cellVector_comp_cellCovector (t : G × J × J) (hg : Graded.Covers γ deg S t.1) (v v' : J)
    (y y' : Cell J I₀) (hy : IsStateCell deg st t v y) (hy' : IsStateCell deg st t v' y')
    (hside : y.side = y'.side) :
    (v = v' → y = y' → ∀ e : S v = S v',
      cellVector S S' D B B' hR hS t v y ≫
          eqToHom (congrArg (fun b => S b ⊗ cutObj S S' R t) hside) ≫
          cellCovector S S' D B B' hR hS t v' y' =
        (tr (S v) (𝟙 _) * tr (S y.upLeft) (𝟙 _) * tr (S y.upRight) (𝟙 _) *
          tr (S y.downLeft) (𝟙 _))⁻¹ • eqToHom e) ∧
      (¬ (v = v' ∧ y = y') → cellVector S S' D B B' hR hS t v y ≫
          eqToHom (congrArg (fun b => S b ⊗ cutObj S S' R t) hside) ≫
          cellCovector S S' D B B' hR hS t v' y' = 0) := by
  obtain ⟨ul, dl, ur, c, b, s⟩ := y
  obtain ⟨ul', dl', ur', c', b', s'⟩ := y'
  obtain rfl : b = b' := hside
  obtain ⟨hc, h0, h1, h2, h3⟩ := hy
  obtain ⟨hc', h0', h1', h2', h3'⟩ := hy'
  dsimp only at hc h0 h1 h2 h3 hc' h0' h1' h2' h3'
  by_cases ec : c = c'
  swap
  · refine ⟨fun _ he => absurd (congrArg Cell.cut he) ec, fun _ => ?_⟩
    simp only [cellVector, cellCovector, monoidalComp, eqToHom_refl, Category.id_comp,
      Category.assoc, ← whiskerLeft_comp_assoc,
      (cutIota_comp_cutPi S S' D hR hS hL t hg c c' hc hc').2 ec,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
  subst ec
  have hcut : cutIota S S' D hR hS t c ≫ cutPi S S' D hR hS t c = 𝟙 _ :=
    (cutIota_comp_cutPi S S' D hR hS hL t hg c c hc hc).1 rfl rfl
  have hmid : cellVector S S' D B B' hR hS t v ⟨ul, dl, ur, c, b, s⟩ ≫
        eqToHom rfl ≫ cellCovector S S' D B B' hR hS t v' ⟨ul', dl', ur', c, b, s'⟩ =
      vec012 S S' D B B' ul v dl (s 0) ≫
        ((vec012 S S' D B B' ur ul t.2.1 (s 1) ≫
            (vec102 S S' D B B' ur b c (s 3) ≫ covec102 S S' D B B' ur' b c (s' 3)) ▷ S t.2.1 ≫
            covec012 S S' D B B' ur' ul' t.2.1 (s' 1)) ⊗ₘ
          (vec021 S S' D B B' t.2.2 c dl (s 2) ≫ covec021 S S' D B B' t.2.2 c dl' (s' 2))) ≫
        covec012 S S' D B B' ul' v' dl' (s' 0) := by
    trans vec012 S S' D B B' ul v dl (s 0) ≫
      (node (vec012 S S' D B B' ur ul t.2.1 (s 1)) (vec102 S S' D B B' ur b c (s 3))
          (𝟙 (S t.2.1)) ⊗ₘ vec021 S S' D B B' t.2.2 c dl (s 2)) ≫
        ((covec102 S S' D B B' ur' b c (s' 3) ▷ S t.2.1 ≫
            covec012 S S' D B B' ur' ul' t.2.1 (s' 1)) ⊗ₘ
          covec021 S S' D B B' t.2.2 c dl' (s' 2)) ≫
        covec012 S S' D B B' ul' v' dl' (s' 0)
    · simp only [cellVector, cellCovector, monoidalComp, eqToHom_refl, Category.id_comp,
        Category.assoc, ← whiskerLeft_comp_assoc, hcut]
      monoidal
    · rw [tensorHom_comp_tensorHom_assoc]
      simp only [node, tensorHom_id, comp_whiskerRight, Category.assoc]
  have hz : ∀ {p q : J}, p ≠ q → ∀ f : S p ⟶ S q, f = 0 := fun h f => hL.eq_zero _ _ h f
  rw [hmid]
  by_cases er : ur = ur'
  swap
  · refine ⟨fun _ he => absurd (congrArg Cell.upRight he) er, fun _ => ?_⟩
    simp [hz er (vec102 S S' D B B' ur b c (s 3) ≫ covec102 S S' D B B' ur' b c (s' 3)),
      MonoidalCategory.tensorHom_def]
  subst er
  by_cases ed : dl = dl'
  swap
  · refine ⟨fun _ he => absurd (congrArg Cell.downLeft he) ed, fun _ => ?_⟩
    simp [hz ed (vec021 S S' D B B' t.2.2 c dl (s 2) ≫
      covec021 S S' D B B' t.2.2 c dl' (s' 2)), MonoidalCategory.tensorHom_def]
  subst ed
  rw [vec102_comp_covec102 S S' D B B' hL hst hcyc hdim _ _ _ _ _ h3 h3',
    vec021_comp_covec021 S S' D B B' hL hst hcyc hdim _ _ _ _ _ h2 h2']
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp]
  by_cases el : ul = ul'
  swap
  · refine ⟨fun _ he => absurd (congrArg Cell.upLeft he) el, fun _ => ?_⟩
    simp [hz el (vec012 S S' D B B' ur ul t.2.1 (s 1) ≫
      covec012 S S' D B B' ur ul' t.2.1 (s' 1)), MonoidalCategory.tensorHom_def]
  subst el
  rw [vec012_comp_covec012 S S' D B B' hL hst hcyc hdim _ _ _ _ _ h1 h1']
  simp only [smul_smul, smul_tensorHom_smul, id_tensorHom_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp]
  by_cases ev : v = v'
  swap
  · refine ⟨fun hv => absurd hv ev, fun _ => ?_⟩
    rw [hz ev (vec012 S S' D B B' ul v dl (s 0) ≫ covec012 S S' D B B' ul v' dl (s' 0)), smul_zero]
  subst ev
  rw [vec012_comp_covec012 S S' D B B' hL hst hcyc hdim _ _ _ _ _ h0 h0']
  constructor
  · intro _ he e
    obtain rfl : s = s' := congrArg Cell.state he
    simp only [if_true, eqToHom_refl, smul_smul]
    refine congrArg (· • _) ?_
    simp only [mul_inv]
    ring
  · intro hne
    have : ∃ l, s l ≠ s' l := by
      by_contra h
      exact hne ⟨rfl, congrArg (Cell.mk ul dl ur c b) 
        (funext fun l => not_not.1 fun hl => h ⟨l, hl⟩)⟩
    obtain ⟨l, hl⟩ := this
    fin_cases l <;> simp_all

omit [PivotalCategoryB C] in
/-- **A part of a row**: the vectors of cells against the covectors, up to the side `t'`. -/
theorem cellsVector_comp_cellsCovector (t' : J) :
    ∀ (ts : List (G × J × J)), (∀ t ∈ ts, Graded.Covers γ deg S t.1) →
    ∀ (v v' : J) (l l' : List (Cell J I₀)),
      IsStateCells deg st t' ts v l → IsStateCells deg st t' ts v' l' →
      (v = v' → l = l' → ∀ e : S v = S v',
        cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫
            cellsCovector S S' D B B' hR hS ts v' l' (fromSide S t') =
          (cellsDims tr S v l)⁻¹ • eqToHom e) ∧
        (¬ (v = v' ∧ l = l') → cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫
            cellsCovector S S' D B B' hR hS ts v' l' (fromSide S t') = 0)
  | [], _, v, v', [], [], hv, hv' => by
    obtain rfl : v = t' := hv
    obtain rfl : v' = v := hv'
    refine ⟨fun _ _ e => ?_, fun h => absurd ⟨rfl, rfl⟩ h⟩
    simp only [cellsVector, cellsCovector, cellsDims, endTo, fromSide, dif_pos, inv_one, one_smul]
    exact (Category.comp_id _).trans rfl
  | [], _, _, _, [], _ :: _, _, h => h.elim
  | [], _, _, _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, _, _, [], _, h, _ => h.elim
  | _ :: _, _, _, _, _ :: _, [], _, h => h.elim
  | t :: ts, hg, v, v', y :: l, y' :: l', hy, hy' => by
    have ih := cellsVector_comp_cellsCovector t' ts (fun s hs => hg s (List.mem_cons_of_mem t hs))
      y.side y'.side l l' hy.2 hy'.2
    have hsplit : cellsVector S S' D B B' hR hS (t :: ts) v (y :: l) (endTo S t') ≫
        cellsCovector S S' D B B' hR hS (t :: ts) v' (y' :: l') (fromSide S t') =
      cellVector S S' D B B' hR hS t v y ≫
        (cellsVector S S' D B B' hR hS ts y.side l (endTo S t') ≫
            cellsCovector S S' D B B' hR hS ts y'.side l' (fromSide S t')) ▷ cutObj S S' R t ≫
          cellCovector S S' D B B' hR hS t v' y' := by
      simp only [cellsVector, cellsCovector, comp_whiskerRight, Category.assoc]
      exact Category.assoc _ _ _
    rw [hsplit]
    by_cases hs : y.side = y'.side ∧ l = l'
    swap
    · refine ⟨fun _ he => absurd ?_ hs, fun _ => ?_⟩
      · exact ⟨congrArg Cell.side (List.cons.inj he).1, (List.cons.inj he).2⟩
      · rw [ih.2 hs, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
    obtain ⟨hside, rfl⟩ := hs
    have hcell := cellVector_comp_cellCovector S S' D B B' hR hS hL hst hcyc hdim t
      (hg t List.mem_cons_self) v v' y y' hy.1 hy'.1 hside
    rw [ih.1 hside rfl (congrArg S hside), MonoidalLinear.smul_whiskerRight,
      eqToHom_whiskerRight, Linear.smul_comp, Linear.comp_smul]
    refine ⟨fun hv he e => ?_, fun hne => ?_⟩
    · rw [hcell.1 hv (List.cons.inj he).1 e, smul_smul, cellsDims]
      refine congrArg (· • _) ?_
      simp only [mul_inv]
      ring
    · rw [hcell.2 fun h => hne ⟨h.1, by rw [h.2]⟩, smul_zero]

end FieldTheoryResults.CouponRows

end
