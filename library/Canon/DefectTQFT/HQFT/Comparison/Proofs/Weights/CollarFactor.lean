/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarTransfer
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarPairing

/-!
# The collar of a coupon on the weight of the rim

The weight of a coupon at cells on its two sheets, over the dimensions of the cuts on the sheet of
its inputs, is summed by the collar to the weight of the morphism that the pushes carry to it,
times the two sums of squared dimensions.

## Main definitions

* `FieldTheoryResults.CouponWeights.slotsFactor`: the weight of a morphism of slits at cells.

## Main results

* `FieldTheoryResults.CouponWeights.segPairing_mul_inv_cuts`: that of a coupon.
* `FieldTheoryResults.CouponWeights.collarSum_slotsFactor`: the collar on it.
* `FieldTheoryResults.CouponWeights.sum_collar_slotsFactor`: the same with the factor of the two vertices.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat TensorNetwork
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows FieldTheoryResults.PinchCollar
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT FieldTheoryResults.SurgeryHQFT

universe u u₁ v₁ w'

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w'} [Group G] [DecidableEq G]
  {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  {J : Type*} [Fintype J] [DecidableEq J] {S S' : J → C} (D : ∀ j, TraceDual tr (S j) (S' j))
  {deg : J → G} {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
  (hS : ∀ j, γ.component (deg j) (S j))

variable (B B') in
/-- **The weight of a morphism of slits** at cells `l` and `y` between the sides `v` and `t'`: its
trace against the covector, over the dimensions of the cuts in `y`. -/
def slotsFactor {ts us : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) (v t' : J)
    (l y : List (Cell J I₀)) : k :=
  tr (S v) (cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ slotsHom R S S' m (S t') ≫
      cellsCovector S S' D B B' hR hS us v y (fromSide S t')) *
    (y.map fun c => tr (S c.cut) (𝟙 (S c.cut))).prod⁻¹

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [Fintype I₀]
  [DecidableEq I₀] in
/-- With the dimensions of a matrix it is the entry. -/
theorem entryDims_mul_slotsFactor (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0) {ts us : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) (v t' : J)
    (l y : List (Cell J I₀)) :
    entryDims tr S v y * slotsFactor hR D B B' hS m v t' l y =
      slotsEntry hR D B B' hS m v t' l y := by
  have h : (y.map fun c => tr (S c.cut) (𝟙 (S c.cut))).prod ≠ 0 := by
    simp [List.prod_eq_zero_iff, hdim]
  rw [entryDims, slotsFactor, slotsEntry]
  field_simp

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [Fintype I₀]
  [DecidableEq I₀] in
/-- The pairing of a coupon over the dimensions of the cuts is the weight of its morphism. -/
theorem segPairing_mul_inv_cuts {ι : Type} (hi lo : ι → J) {M : ℕ}
    (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)
    (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
      slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))
    (c : Fin M) (v t' : J) (l y : List (Cell J I₀)) :
    segPairing S S' D B B' hR hS hi lo inputs outputs shift mc c v t' l y *
        (y.map fun x => tr (S x.cut) (𝟙 (S x.cut))).prod⁻¹ =
      slotsFactor hR D B B' hS (mc c) v t' l y :=
  congrArg (tr (S v) · * _) (Category.assoc _ _ _)

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hL : Graded.IsLabelFamily k γ deg S)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hinv : ∀ g, Graded.Covers γ deg S (deg g)⁻¹)
  {st : J → J → J → Finset I₀} (hst : IsStateBases S B B' tr st)
  (hvan : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)
  {n' : ℕ} (w : List (Fin (n' - 1) × Bool)) (s : Segment n')
  (ρ : PathDegree (s.doublePattern w).Space G)
  {g h : G}
  (hzb : colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl false)) = g)
  (hzt : colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl true)) = h)
  {cs ch : k}
  (hcs : ∑ z ∈ Finset.univ.filter (fun z => deg z = g), tr (S z) (𝟙 (S z)) ^ 2 = cs)
  (hch : ∑ z ∈ Finset.univ.filter (fun z => deg z = h), tr (S z) (𝟙 (S z)) ^ 2 = ch)
  (hmul : ∀ a b, tr (S a ⊗ S b) (𝟙 _) = tr (S a) (𝟙 _) * tr (S b) (𝟙 _))
  {χ : (s.doublePattern w).Space → J} {σ : (s.doublePattern w).Space → I₀}
  (hχ : ∀ d p, deg (χ (s.innerSide w d p)) =
    colourDeg ρ ((s.doublePattern w).collarSystem id) (s.innerSide w d p))
  (hσ : ∀ d, σ (s.innerMiddle w d) ∈ st (χ (s.innerSide w d 0)) (χ (s.innerSide w d 1))
    (χ (s.innerSide w d 2)))
  {ts us ts' us' : List (G × J × J)}
  (hts : ts = List.ofFn (s.innerRow w deg χ false))
  (hus : us = List.ofFn (s.innerRow w deg χ true))
  (hts' : ts' = ts.map fun t => (t.1 * g, t.2)) (hus' : us' = us.map fun t => (t.1 * g, t.2))
  (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C))
  (m' : slotsObj S S' R ts' (𝟙_ C) ⟶ slotsObj S S' R us' (𝟙_ C))
  (hm : ∀ z, deg z = g → ∀ (e : ts.map (shiftSlit deg z) = ts')
    (e' : us.map (shiftSlit deg z) = us') (X : C),
    pushCuts S S' D hR hS z ts X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z)) e) ≫
        slotsHom R S S' m' (X ⊗ S z) =
      slotsHom R S S' m X ▷ S z ≫ pushCuts S S' D hR hS z us X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z)) e'))
  (hv : Graded.Covers γ deg S (deg (s.innerFirst w χ) * g))
  (hv' : Graded.Covers γ deg S (h * (deg (s.innerFirst w χ) * g)))
  (ht : Graded.Covers γ deg S (deg (χ (s.innerGap w false (Fin.last s.size))) * g))
  (ht' : Graded.Covers γ deg S (h * (deg (χ (s.innerGap w false (Fin.last s.size))) * g)))
  (hcover : ∀ t ∈ us, Graded.Covers γ deg S t.1 ∧ Graded.Covers γ deg S t.1⁻¹)
  (hcu : IsCellsCovered S γ deg us (deg (χ (s.innerGap w false (Fin.last s.size)))))
  (hct' : IsCellsCovered S γ deg ts' (deg (χ (s.innerGap w false (Fin.last s.size))) * g))
  (hcu' : IsCellsCovered S γ deg us' (deg (χ (s.innerGap w false (Fin.last s.size))) * g))
  (hct'' : IsCellsCovered S γ deg ts' (h * (deg (χ (s.innerGap w false (Fin.last s.size))) * g)))
  (hcu'' : IsCellsCovered S γ deg us' (h * (deg (χ (s.innerGap w false (Fin.last s.size))) * g)))

include hsep hcyc hL hinv hst hvan hdim hzb hzt hcs hch hmul hχ hσ hts hus hts' hus' hm hv hv'
  ht ht' hcover hcu hct' hcu' hct'' hcu''

/-- **The collar of a coupon on the weight of a morphism** is the weight of the morphism that
the pushes carry to it, times the two sums of squared dimensions. -/
theorem collarSum_slotsFactor :
    collarSum deg B B' hB st w s ρ (slotsFactor hR D B B' hS m') χ σ =
      cs * ch * slotsFactor hR D B B' hS m (s.innerFirst w χ)
        (χ (s.innerGap w false (Fin.last s.size))) (List.ofFn (s.innerCells w χ σ false))
        (List.ofFn (s.innerCells w χ σ true)) := by
  classical
  have hne : entryDims tr S (s.innerFirst w χ) (List.ofFn (s.innerCells w χ σ true)) ≠ 0 := by
    simp [entryDims_ofFn, Finset.prod_ne_zero_iff, hdim]
  refine mul_left_cancel₀ hne ?_
  rw [collarSum_eq_collars hB w s hS hst hdim ρ χ σ hvan g h hzb hzt hχ hσ,
    mul_left_comm (entryDims tr S _ _) (cs * ch), entryDims_mul_slotsFactor hR D hS hdim]
  simp only [entryDims_mul_slotsFactor hR D hS hdim]
  have hrow : ∀ e, List.ofFn (movedRow g (s.innerRow w deg χ) e) =
      (List.ofFn (s.innerRow w deg χ e)).map fun t => (t.1 * g, t.2) := fun e => by
    rw [List.map_ofFn]
    rfl
  have hin := isStateCell_innerCells w s χ σ (deg := deg) hσ
  have hst' : ∀ e, IsStateCells deg st (χ (s.innerGap w false (Fin.last s.size)))
      (List.ofFn (s.innerRow w deg χ e)) (s.innerFirst w χ)
      (List.ofFn (s.innerCells w χ σ e)) := fun e => by
    refine (isStateCells_ofFn deg st _ _ _ _).2 ⟨fun j => ?_, ?_⟩
    · rw [s.leftSide_innerCells]
      exact hin e j
    · rw [s.leftSide_innerCells, s.innerGap_last w e false]
  rw [hrow false, hrow true]
  subst hts hus hts' hus'
  exact sum_bottomCollar_topCollar hR D hS hcyc hsep hL hB hinv hvan hdim hst g h cs ch hcs hch
    hmul _ _ rfl rfl m m' hm _ _ hv hv' ht ht' (fun t hh => (hcover t hh).1)
    (fun t hh => (hcover t hh).2) hcu hct' hcu' hct'' hcu'' (hst' false) (hst' true)

open scoped Classical in
/-- **What the collar of a coupon makes of the weight of a morphism on its outer end**, with the
factor of its two own vertices and the values on the inner end frozen. -/
theorem sum_collar_slotsFactor (c : k) (f : ((s.doublePattern w).Space → J) →
      ((s.doublePattern w).Space → I₀) → k)
    (hf : ∀ μ r,
      (∀ d p, μ (s.innerSide w d p) = χ (s.innerSide w d p)) →
      (∀ d, r (s.innerMiddle w d) = σ (s.innerMiddle w d)) →
      (∀ y, deg (μ (s.edgePoint w y)) =
        colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w y)) →
      let L := s.topLayer (μ ∘ s.edgePoint w) (r ∘ s.facePoint w)
      f μ r = slotsFactor hR D B B' hS m' L.first (L.sides false (Fin.last s.size))
        (L.list false) (L.list true)) :
    c⁻¹ ^ (((s.doublePattern w).collarSystem id).vertexPoints.filter
          fun v => v ∉ {v : (s.doublePattern w).Space | v.1.2 = 0}).card *
        assignSum (fun p => Finset.univ.filter fun j =>
            deg j = colourDeg ρ ((s.doublePattern w).collarSystem id) p)
          (((s.doublePattern w).collarSystem id).edgeCentres.filter
            fun v => v ∉ {v : (s.doublePattern w).Space | v.1.2 = 0}) χ (fun μ =>
          (∏ p ∈ ((s.doublePattern w).collarSystem id).edgeCentres.filter
              fun v => v ∉ {v : (s.doublePattern w).Space | v.1.2 = 0},
            tr (S (μ p)) (𝟙 (S (μ p)))) *
            assignSum (stateSet ((s.doublePattern w).collarSystem id) st μ)
              (((s.doublePattern w).collarSystem id).faceCentres.filter
                fun v => v ∉ {v : (s.doublePattern w).Space | v.1.2 = 0}) σ fun r =>
              f μ r * ∏ t, cellWeight ((s.doublePattern w).collarSystem id)
                (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn t μ r) =
      c⁻¹ ^ 2 * (cs * ch * slotsFactor hR D B B' hS m (s.innerFirst w χ)
        (χ (s.innerGap w false (Fin.last s.size))) (List.ofFn (s.innerCells w χ σ false))
        (List.ofFn (s.innerCells w χ σ true))) := by
  have hr : Set.range (s.doublePattern w).inner = {v : (s.doublePattern w).Space | v.1.2 = 0} := by
    ext v
    exact ⟨by rintro ⟨y, rfl⟩; rfl, fun hv => ⟨v.1.1, Subtype.ext (Prod.ext rfl hv.symm)⟩⟩
  rw [← collarSum_slotsFactor hR D hS hcyc hsep hL hB hinv hst hvan hdim w s ρ hzb hzt hcs hch
    hmul hχ hσ hts hus hts' hus' m m' hm hv hv' ht ht' hcover hcu hct' hcu' hct'' hcu'']
  have hfilter : ∀ A : Finset (s.doublePattern w).Space,
      A.filter (fun v => v ∉ {v : (s.doublePattern w).Space | v.1.2 = 0}) =
        A.filter fun v => v ∉ Set.range (s.doublePattern w).inner := fun A =>
    Finset.filter_congr fun v _ => by rw [hr]
  simp only [hfilter]
  have hcard : ((((s.doublePattern w).collarSystem id).vertexPoints.filter
      fun v => v ∉ Set.range (s.doublePattern w).inner)).card = 2 := by
    rw [← s.card_vertexPoints_notMem_inner w, ← Set.ncard_coe_finset, Finset.coe_filter]
    rfl
  rw [hcard]
  refine congrArg (c⁻¹ ^ 2 * ·) ?_
  rw [collarSum]
  refine assignSum_congr fun μ hE hμ => ?_
  refine congrArg _ (assignSum_congr fun r _ hσ' => ?_)
  rw [hf μ r (fun d p => hμ _ fun hp => (Finset.mem_filter.1 hp).2 ⟨_, rfl⟩)
    (fun d => hσ' _ fun hp => (Finset.mem_filter.1 hp).2 ⟨_, rfl⟩) fun y => ?_]
  exact (Finset.mem_filter.1 (hE _ ((mem_filter_edgeCentres_iff w s _).2 ⟨y, rfl⟩))).2

end FieldTheoryResults.CouponWeights

end
