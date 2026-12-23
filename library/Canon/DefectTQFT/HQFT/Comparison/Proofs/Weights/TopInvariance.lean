/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.SegmentPushTop
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.PushInvariance
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.CellDegrees

/-!
# The collar at the top fixes the weight of a coupon

Let a morphism of the slits of a segment, with the object of a side `z` on the left, be carried to
a morphism of the slits with that object at their end, and let coefficients give the action of the
latter on cells.  Followed by the weights of the tetrahedra at the top on both pages, summed over
the sides and states at the new top, these coefficients give the action of the partial trace over
`z` of the former.  For a morphism of the slits alone this is the dimension of `z` times the
morphism, so the collar at the top carries a matrix of a coupon at the new top to the squared
dimensions of the sides times a matrix of the coupon at the top.

## Main definitions

* `FieldTheoryResults.CouponWeights.topCollar`: the coefficients after the collar, for one side `z`.

## Main results

* `FieldTheoryResults.CouponWeights.topCollar_spec`: any morphism, one side `z`.
* `FieldTheoryResults.CouponWeights.topCollar_slotsHom`: a morphism of the slits.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat TensorNetwork
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows FieldTheoryResults.SurgeryHQFT Pivotal

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w} [Group G] [DecidableEq G]
  {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  {J : Type*} [Fintype J] [DecidableEq J] (S S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j))
  (deg : J → G) {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

section Coefficient

variable (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

/-- **The coefficients after the collar at the top**, for one side `z`: the coefficients `W` at the
new top between the weights of the tetrahedra of the two pages, summed over the left side at the
new top and the states and cells there. -/
def topCollar (z v t' : J) (ts us : List (G × J × J))
    (st : J → J → J → Finset I₀) (W : J → List (Cell J I₀) → I₀ → List (Cell J I₀) → I₀ → k)
    (l y : List (Cell J I₀)) : k :=
  ∑ i ∈ Finset.univ.filter (fun i => deg i = deg z * deg v),
    tr (S i) (𝟙 (S i)) * (tr (S v) (𝟙 (S v)))⁻¹ * ∑ a ∈ st z i v,
      ∑ l' ∈ cellLists J I₀ ts.length, ∑ a', ∑ l'' ∈ cellLists J I₀ us.length, ∑ a'',
        segPushTop S deg B B' hB z ts i v a l l' a' * W i l' a' l'' a'' *
          segPullTop S deg B B' hB z t' us i l'' a'' v a y

end Coefficient

variable {S S' deg B B'} (hS : ∀ j, γ.component (deg j) (S j))
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hL : StateSum.Graded.IsLabelFamily k γ deg S)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hinv : ∀ g, StateSum.Graded.Covers γ deg S (deg g)⁻¹)
  {st : J → J → J → Finset I₀} (hst : IsStateBases S B B' tr st)
  (hzero : ∀ a b c i, i ∉ st a b c → vec012 S S' D B B' a b c i = 0)
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)

include hcyc hsep hL hB hinv hst hzero hdim

/-- **The collar at the top, for one side**: coefficients `W` of `N` on the cells at the new top
give those of the morphism `M` whose traces are those of the morphism `P` that moving to the end
carries to `N`. -/
theorem topCollar_spec (z v t' : J) (ts us : List (G × J × J))
    (hzv : StateSum.Graded.Covers γ deg S (deg z * deg v))
    (P : S z ⊗ slotsObj S S' R ts (S t') ⟶ S z ⊗ slotsObj S S' R us (S t'))
    (N : slotsObj S S' R ts (S z ⊗ S t') ⟶ slotsObj S S' R us (S z ⊗ S t'))
    (hN : frontSlots R S S' (S z) ts (S t') ≫ N = P ≫ frontSlots R S S' (S z) us (S t'))
    (M : slotsObj S S' R ts (S t') ⟶ slotsObj S S' R us (S t'))
    (hM : ∀ (f : S v ⟶ slotsObj S S' R ts (S t')) (g : slotsObj S S' R us (S t') ⟶ S v),
      tr (S z ⊗ S v) (S z ◁ f ≫ P ≫ S z ◁ g) = tr (S v) (f ≫ M ≫ g))
    (W : J → List (Cell J I₀) → I₀ → List (Cell J I₀) → I₀ → k)
    (hW : ∀ (i : J) (a' : I₀), deg i = deg z * deg v → ∀ l' ∈ cellLists J I₀ ts.length,
      cellsVector S S' D B B' hR hS ts i l' (fun u => vec012 S S' D B B' z u t' a') ≫ N =
        ∑ l'' ∈ cellLists J I₀ us.length, ∑ a'', W i l' a' l'' a'' •
          cellsVector S S' D B B' hR hS us i l'' (fun u => vec012 S S' D B B' z u t' a''))
    (hus : ∀ i l' a' l'' a'', W i l' a' l'' a'' ≠ 0 → IsPullTopCovered γ deg (S := S) z us l'')
    (l : List (Cell J I₀)) (hl : l ∈ cellLists J I₀ ts.length) (hend : endSide v l = t')
    (hts : IsPushTopCovered γ deg (S := S) z l) :
    cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ M =
      ∑ y ∈ cellLists J I₀ us.length,
        topCollar S deg B B' hB z v t' ts us st W l y •
          cellsVector S S' D B B' hR hS us v y (endTo S t') := by
  classical
  have := isIso_frontSlots (R := R) S S' (S z) us (S t')
  set T := cellsVector S S' D B B' hR hS ts v l (endTo S t') with hT
  -- the vector at the top with a state beside it, through the morphism and the two moves
  have key : ∀ (i : J) (a : I₀), deg i = deg z * deg v →
      vec012 S S' D B B' z i v a ≫ S z ◁ T ≫ P =
        ∑ j, ∑ b, ∑ y ∈ cellLists J I₀ us.length,
          (∑ l' ∈ cellLists J I₀ ts.length, ∑ a', ∑ l'' ∈ cellLists J I₀ us.length, ∑ a'',
            segPushTop S deg B B' hB z ts i v a l l' a' * W i l' a' l'' a'' *
              segPullTop S deg B B' hB z t' us i l'' a'' j b y) •
          (vec012 S S' D B B' z i j b ≫
            S z ◁ cellsVector S S' D B B' hR hS us j y (endTo S t')) := fun i a hi => by
    rw [← cancel_mono (frontSlots R S S' (S z) us (S t'))]
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, ← hN]
    rw [← Category.assoc (S z ◁ T), ← Category.assoc,
      cellsVector_pushTop hR D hS hcyc hsep hL hB z (endTo S t') ts i v a l hl hts, hend]
    simp only [endTo, dif_pos, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Preadditive.sum_comp,
      Linear.smul_comp, Category.comp_id]
    calc _ = ∑ l' ∈ cellLists J I₀ ts.length, ∑ a', ∑ l'' ∈ cellLists J I₀ us.length, ∑ a'',
          ∑ j, ∑ b, ∑ y ∈ cellLists J I₀ us.length,
            (segPushTop S deg B B' hB z ts i v a l l' a' * W i l' a' l'' a'' *
              segPullTop S deg B B' hB z t' us i l'' a'' j b y) •
            (vec012 S S' D B B' z i j b ≫
              S z ◁ cellsVector S S' D B B' hR hS us j y (endTo S t') ≫
                frontSlots R S S' (S z) us (S t')) := by
          refine Finset.sum_congr rfl fun l' hl' => Finset.sum_congr rfl fun a' _ => ?_
          rw [hW i a' hi l' hl', Finset.smul_sum]
          refine Finset.sum_congr rfl fun l'' hl'' => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a'' _ => ?_
          by_cases h0 : W i l' a' l'' a'' = 0
          · simp [h0]
          have hp := cellsVector_pullTop hR D hS hcyc hsep hL hB hinv z t' (endTo S t') us i a''
            l'' hl'' (hus _ _ _ _ _ h0)
          simp only [endTo, dif_pos, eqToHom_refl, MonoidalCategory.whiskerLeft_id,
            Category.comp_id] at hp
          rw [hp]
          simp only [Finset.smul_sum, smul_smul, mul_assoc]
      _ = _ := by
          simp only [Finset.sum_smul]
          simp only [← Finset.sum_product']
          exact Finset.sum_nbij'
            (fun x => (x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2, x.1, x.2.1, x.2.2.1, x.2.2.2.1))
            (fun x => (x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2, x.1, x.2.1, x.2.2.1))
            (fun x hx => by simpa [and_assoc, and_left_comm, and_comm] using hx)
            (fun x hx => by simpa [and_assoc, and_left_comm, and_comm] using hx)
            (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have hsum := hL.sum_covec012_comp_vec012 D hcyc hB z v hzv
  refine hsep _ _ fun g => ?_
  rw [hcyc, Category.assoc, hcyc _ _ g, Preadditive.sum_comp, map_sum, ← hM T g]
  -- the identity of `z ⊗ v` in front
  conv_lhs => rw [← Category.id_comp (S z ◁ T ≫ P ≫ S z ◁ g), ← hsum]
  simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, smul_eq_mul]
  simp only [topCollar, Finset.sum_mul]
  rw [Finset.sum_comm (s := cellLists J I₀ us.length)]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain hi : deg i = deg z * deg v := (Finset.mem_filter.1 hi).2
  have hδ : ∀ a ∈ st z i v, ∀ b ∈ st z i v,
      tr (S i) (vec012 S S' D B B' z i v b ≫ covec012 S S' D B B' z i v a) =
        if b = a then 1 else 0 := fun a ha b hb =>
    (hst.cornerState S' D hcyc z i v 0 1 2 (by decide) (by decide) (by decide)).2 b hb a ha
  rw [← Finset.sum_subset (Finset.subset_univ (st z i v)) fun a _ ha => by
    simp [hzero z i v a ha]]
  calc tr (S i) (𝟙 (S i)) * ∑ a ∈ st z i v, tr (S z ⊗ S v)
        ((covec012 S S' D B B' z i v a ≫ vec012 S S' D B B' z i v a) ≫ S z ◁ T ≫ P ≫ S z ◁ g) =
      tr (S i) (𝟙 (S i)) * ∑ a ∈ st z i v, ∑ y ∈ cellLists J I₀ us.length,
        (∑ l' ∈ cellLists J I₀ ts.length, ∑ a', ∑ l'' ∈ cellLists J I₀ us.length, ∑ a'',
          segPushTop S deg B B' hB z ts i v a l l' a' * W i l' a' l'' a'' *
            segPullTop S deg B B' hB z t' us i l'' a'' v a y) *
          ((tr (S v) (𝟙 (S v)))⁻¹ *
            tr (S v) (cellsVector S S' D B B' hR hS us v y (endTo S t') ≫ g)) := by
        refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
        rw [Category.assoc, hcyc, ← Category.assoc (S z ◁ T), ← Category.assoc,
          key i a hi]
        simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, smul_eq_mul,
          Category.assoc]
        rw [Finset.sum_eq_single v (fun j _ hj => ?_) (by simp),
          Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
        · refine Finset.sum_congr rfl fun y _ => congrArg _ ?_
          obtain ⟨c, hc⟩ := hL.exists_smul_id_eq v
            (cellsVector S S' D B B' hR hS us v y (endTo S t') ≫ g)
          rw [← whiskerLeft_comp_assoc, ← hc, map_smul, smul_eq_mul,
            MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
          simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, map_smul, smul_eq_mul]
          rw [hδ a ha a ha, if_pos rfl]
          field_simp [hdim v]
        · refine Finset.sum_eq_zero fun y _ => ?_
          obtain ⟨c, hc⟩ := hL.exists_smul_id_eq v
            (cellsVector S S' D B B' hR hS us v y (endTo S t') ≫ g)
          rw [← whiskerLeft_comp_assoc, ← hc, MonoidalLinear.whiskerLeft_smul,
            MonoidalCategory.whiskerLeft_id]
          simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, map_smul, smul_eq_mul]
          by_cases hb' : b ∈ st z i v
          · rw [hδ a ha b hb', if_neg hb]
            simp
          · simp [hzero z i v b hb']
        · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y _ => ?_
          rw [← whiskerLeft_comp_assoc,
            hL.eq_zero j v hj (cellsVector S S' D B B' hR hS us j y (endTo S t') ≫ g)]
          simp
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l' _ =>
          Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun l'' _ =>
            Finset.sum_congr rfl fun a'' _ => ?_
        ring

/-- **A morphism of the slits**: the collar at the top carries a matrix `W` of it at the new top
to one at the top, times the dimension of `z`. -/
theorem topCollar_slotsHom (z v t' : J) (ts us : List (G × J × J))
    (hzv : StateSum.Graded.Covers γ deg S (deg z * deg v))
    (hmul : tr (S z ⊗ S v) (𝟙 _) = tr (S z) (𝟙 _) * tr (S v) (𝟙 _))
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C))
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k)
    (hW : ∀ i u, deg i = deg z * deg v → deg u = deg z * deg t' →
      ∀ l' ∈ cellLists J I₀ ts.length,
      cellsVector S S' D B B' hR hS ts i l' (endTo S u) ≫ slotsHom R S S' m (S u) =
        ∑ l'' ∈ cellLists J I₀ us.length, W i u l' l'' •
          cellsVector S S' D B B' hR hS us i l'' (endTo S u))
    (hus : ∀ i u l' l'', W i u l' l'' ≠ 0 → IsPullTopCovered γ deg (S := S) z us l'')
    (l : List (Cell J I₀)) (hl : l ∈ cellLists J I₀ ts.length) (hend : endSide v l = t')
    (hts : IsPushTopCovered γ deg (S := S) z l) :
    tr (S z) (𝟙 (S z)) •
        (cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ slotsHom R S S' m (S t')) =
      ∑ y ∈ cellLists J I₀ us.length,
        topCollar S deg B B' hB z v t' ts us st (keepEnd W) l y •
          cellsVector S S' D B B' hR hS us v y (endTo S t') := by
  classical
  rw [← Linear.comp_smul]
  refine topCollar_spec hR D hS hcyc hsep hL hB hinv hst hzero hdim z v t' ts us hzv
    (S z ◁ slotsHom R S S' m (S t')) (slotsHom R S S' m (S z ⊗ S t'))
    (frontSlots_slotsHom S S' (S z) m (S t'))
    (tr (S z) (𝟙 (S z)) • slotsHom R S S' m (S t')) (fun f g => ?_) (keepEnd W) ?_ ?_ l hl hend hts
  · obtain ⟨c, hc⟩ := hL.exists_smul_id_eq v (f ≫ slotsHom R S S' m (S t') ≫ g)
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      Linear.smul_comp, Linear.comp_smul, ← hc]
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, map_smul, hmul,
      smul_eq_mul]
    ring
  · intro i a' hi l' hl'
    set u := endSide i l'
    set e : ∀ j, S j ⟶ S z ⊗ S t' := fun j => vec012 S S' D B B' z j t' a' with he
    have hRHS : ∑ l'' ∈ cellLists J I₀ us.length, ∑ a'', keepEnd W i l' a' l'' a'' •
          cellsVector S S' D B B' hR hS us i l'' (fun j => vec012 S S' D B B' z j t' a'') =
        ∑ l'' ∈ cellLists J I₀ us.length, if endSide i l'' = u then W i u l' l'' •
          cellsVector S S' D B B' hR hS us i l'' e else 0 := by
      refine Finset.sum_congr rfl fun l'' _ => ?_
      rw [Finset.sum_eq_single a' (fun b _ hb => by simp [keepEnd, hb]) (by simp)]
      simp only [keepEnd, true_and, u, he]
      split_ifs <;> simp
    rw [hRHS]
    by_cases hu : deg u = deg z * deg t'
    · have h₁ := cellsVector_endTo S S' D B B' hR hS ts i u l' e
      rw [if_pos rfl] at h₁
      rw [← h₁, Category.assoc, endHom_slotsHom, ← Category.assoc, hW i u hi hu l' hl',
        Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun l'' _ => ?_
      rw [Linear.smul_comp, cellsVector_endTo]
      split_ifs <;> simp
    · have h0 : e u = 0 :=
        γ.eq_zero_of_ne hu (hL.mem u) (γ.tensor_mem (hL.mem z) (hL.mem t')) (e u)
      rw [cellsVector_congr S S' D B B' hR hS ts i l' e (fun _ => 0) h0,
        cellsVector_zero, zero_comp]
      refine (Finset.sum_eq_zero fun l'' _ => ?_).symm
      split_ifs with h
      · rw [cellsVector_congr S S' D B B' hR hS us i l'' e (fun _ => 0) (h ▸ h0), cellsVector_zero,
          smul_zero]
      · rfl
  · intro i l' a' l'' a'' h
    simp only [keepEnd, ne_eq, ite_eq_right_iff, not_forall] at h
    exact hus _ _ _ _ h.2

end FieldTheoryResults.CouponWeights

end
