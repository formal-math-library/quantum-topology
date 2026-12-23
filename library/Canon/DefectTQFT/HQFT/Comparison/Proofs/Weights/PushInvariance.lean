/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.SegmentPush
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.CellDegrees

/-!
# The collar at the bottom fixes the weight of a coupon

Let a morphism of the slits of a segment, with the object of a side `z` on the right, be carried by
the pushes to a morphism of the slits at the new vertex, and let coefficients give the action of the
latter on cells.  Followed by the weights of the tetrahedra at the bottom on both pages, summed
over the sides and states at the new vertex, these coefficients give the action of the partial
trace over `z` of the former.  For a morphism that commutes with the pushes this is the dimension
of `z` times the morphism, so the collar at the bottom carries a matrix of a coupon at the new
vertex to the squared dimensions of the sides times a matrix of the coupon at the bottom.

## Main definitions

* `FieldTheoryResults.CouponWeights.bottomCollar`: the coefficients after the collar, for one side `z`.

## Main results

* `FieldTheoryResults.CouponWeights.bottomCollar_spec`: any morphism, one side `z`.
* `FieldTheoryResults.CouponWeights.bottomCollar_slotsHom`: a morphism of the slits that commutes with the
  pushes.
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

/-- **The coefficients after the collar at the bottom**, for one side `z`: the coefficients `W` at
the new vertex between the weights of the tetrahedra of the two pages, summed over the left side
at the new vertex and the states and cells there. -/
def bottomCollar (z v t' : J) (ts us : List (G × J × J))
    (st : J → J → J → Finset I₀) (W : J → List (Cell J I₀) → I₀ → List (Cell J I₀) → I₀ → k)
    (l y : List (Cell J I₀)) : k :=
  ∑ i ∈ Finset.univ.filter (fun i => deg i = deg v * deg z),
    tr (S i) (𝟙 (S i)) * (tr (S v) (𝟙 (S v)))⁻¹ * ∑ a ∈ st v i z,
      ∑ l' ∈ cellLists J I₀ ts.length, ∑ a', ∑ l'' ∈ cellLists J I₀ us.length, ∑ a'',
        segPush S deg B B' hB z ts i v a l l' a' * W i l' a' l'' a'' *
          segPull S deg B B' hB z t' us i l'' a'' v a y

end Coefficient

variable {S S' deg B B'} (hS : ∀ j, γ.component (deg j) (S j))

omit [DecidableEq G] [Fintype J] [DecidableEq J] in
/-- A push through a slit is the crossing of the induced object. -/
theorem pushCut_eq_segIso (t : G × J × J) (z : J) :
    pushCut S S' D hR hS t z =
      (segIso (hR t.1) (hR (t.1 * deg z)) (S t.2.1 ⊗ S' t.2.2) (S z) (hS z) rfl).hom := by
  let _ := (D z).exactPairing
  have h := segHom_natural (hR t.1) (hR (t.1 * deg z)) (S t.2.1 ⊗ S' t.2.2) (S z) (S' z) (S z)
    (S z)ᘁ (hS z) rfl (hS z) rfl (𝟙 _)
  simpa [pushCut] using h.symm

omit [DecidableEq G] [Fintype J] [DecidableEq J] in
/-- The pushes of an object through slits are invertible. -/
theorem isIso_pushCuts (z : J) : ∀ (ts : List (G × J × J)) (X : C),
    IsIso (pushCuts S S' D hR hS z ts X)
  | [], X => by
    change IsIso (𝟙 (X ⊗ S z))
    infer_instance
  | t :: ts, X => by
    have := isIso_pushCuts z ts X
    rw [pushCuts, pushCut_eq_segIso hR D hS t z]
    exact (α_ _ _ _ ≪≫ whiskerLeftIso _ (segIso (hR t.1) (hR (t.1 * deg z))
      (S t.2.1 ⊗ S' t.2.2) (S z) (hS z) rfl) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (asIso (pushCuts S S' D hR hS z ts X)) _).isIso_hom

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hL : StateSum.Graded.IsLabelFamily k γ deg S)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hinv : ∀ g, StateSum.Graded.Covers γ deg S (deg g)⁻¹)
  {st : J → J → J → Finset I₀} (hst : IsStateBases S B B' tr st)
  (hzero : ∀ a b c i, i ∉ st a b c → vec012 S S' D B B' a b c i = 0)
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)

include hcyc hsep hL hB hinv hst hzero hdim

/-- **The collar at the bottom, for one side**: coefficients `W` of `N` on the cells at the new
vertex give those of the morphism `M` whose traces are those of the morphism `P` that the pushes
carry to `N`. -/
theorem bottomCollar_spec (z v t' : J) (ts us : List (G × J × J))
    (hvz : StateSum.Graded.Covers γ deg S (deg v * deg z))
    (P : slotsObj S S' R ts (S t') ⊗ S z ⟶ slotsObj S S' R us (S t') ⊗ S z)
    (N : slotsObj S S' R (ts.map (shiftSlit deg z)) (S t' ⊗ S z) ⟶
      slotsObj S S' R (us.map (shiftSlit deg z)) (S t' ⊗ S z))
    (hN : pushCuts S S' D hR hS z ts (S t') ≫ N = P ≫ pushCuts S S' D hR hS z us (S t'))
    (M : slotsObj S S' R ts (S t') ⟶ slotsObj S S' R us (S t'))
    (hM : ∀ (f : S v ⟶ slotsObj S S' R ts (S t')) (g : slotsObj S S' R us (S t') ⟶ S v),
      tr (S v ⊗ S z) (f ▷ S z ≫ P ≫ g ▷ S z) = tr (S v) (f ≫ M ≫ g))
    (W : J → List (Cell J I₀) → I₀ → List (Cell J I₀) → I₀ → k)
    (hW : ∀ (i : J) (a' : I₀), deg i = deg v * deg z → ∀ l' ∈ cellLists J I₀ ts.length,
      cellsVector S S' D B B' hR hS (ts.map (shiftSlit deg z)) i l'
          (fun u => vec012 S S' D B B' t' u z a') ≫ N =
        ∑ l'' ∈ cellLists J I₀ us.length, ∑ a'', W i l' a' l'' a'' •
          cellsVector S S' D B B' hR hS (us.map (shiftSlit deg z)) i l''
            (fun u => vec012 S S' D B B' t' u z a''))
    (hus : ∀ i l' a' l'' a'', W i l' a' l'' a'' ≠ 0 → IsPullCovered γ deg (S := S) z us l'')
    (l : List (Cell J I₀)) (hl : l ∈ cellLists J I₀ ts.length) (hend : endSide v l = t')
    (hts : IsPushCovered γ deg (S := S) z l) :
    cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ M =
      ∑ y ∈ cellLists J I₀ us.length,
        bottomCollar S deg B B' hB z v t' ts us st W l y •
          cellsVector S S' D B B' hR hS us v y (endTo S t') := by
  classical
  have := isIso_pushCuts hR D hS z us (S t')
  set T := cellsVector S S' D B B' hR hS ts v l (endTo S t') with hT
  -- the vector at the bottom with a state beside it, through the morphism and the two pushes
  have key : ∀ (i : J) (a : I₀), deg i = deg v * deg z →
      vec012 S S' D B B' v i z a ≫ T ▷ S z ≫ P =
        ∑ j, ∑ b, ∑ y ∈ cellLists J I₀ us.length,
          (∑ l' ∈ cellLists J I₀ ts.length, ∑ a', ∑ l'' ∈ cellLists J I₀ us.length, ∑ a'',
            segPush S deg B B' hB z ts i v a l l' a' * W i l' a' l'' a'' *
              segPull S deg B B' hB z t' us i l'' a'' j b y) •
          (vec012 S S' D B B' j i z b ≫
            cellsVector S S' D B B' hR hS us j y (endTo S t') ▷ S z) := fun i a hi => by
    rw [← cancel_mono (pushCuts S S' D hR hS z us (S t'))]
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, ← hN]
    rw [← Category.assoc (T ▷ S z), ← Category.assoc,
      cellsVector_push hR D hS hcyc hsep hL hB z (endTo S t') ts i v a l hl hts, hend]
    simp only
        [endTo, dif_pos, eqToHom_refl, id_whiskerRight, Preadditive.sum_comp, Linear.smul_comp,
      Category.comp_id]
    calc _ = ∑ l' ∈ cellLists J I₀ ts.length, ∑ a', ∑ l'' ∈ cellLists J I₀ us.length, ∑ a'',
          ∑ j, ∑ b, ∑ y ∈ cellLists J I₀ us.length,
            (segPush S deg B B' hB z ts i v a l l' a' * W i l' a' l'' a'' *
              segPull S deg B B' hB z t' us i l'' a'' j b y) •
            (vec012 S S' D B B' j i z b ≫
              cellsVector S S' D B B' hR hS us j y (endTo S t') ▷ S z ≫
                pushCuts S S' D hR hS z us (S t')) := by
          refine Finset.sum_congr rfl fun l' hl' => Finset.sum_congr rfl fun a' _ => ?_
          rw [hW i a' hi l' hl', Finset.smul_sum]
          refine Finset.sum_congr rfl fun l'' hl'' => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a'' _ => ?_
          by_cases h0 : W i l' a' l'' a'' = 0
          · simp [h0]
          have hp := cellsVector_pull hR D hS hcyc hsep hL hB hinv z t' (endTo S t') us i a'' l''
            hl'' (hus _ _ _ _ _ h0)
          simp only [endTo, dif_pos, eqToHom_refl, id_whiskerRight, Category.comp_id] at hp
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
  have hsum := hL.sum_covec012_comp_vec012 D hcyc hB v z hvz
  refine hsep _ _ fun g => ?_
  rw [hcyc, Category.assoc, hcyc _ _ g, Preadditive.sum_comp, map_sum, ← hM T g]
  -- the identity of `v ⊗ z` in front
  conv_lhs => rw [← Category.id_comp (T ▷ S z ≫ P ≫ g ▷ S z), ← hsum]
  simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, smul_eq_mul]
  simp only [bottomCollar, Finset.sum_mul]
  rw [Finset.sum_comm (s := cellLists J I₀ us.length)]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain hi : deg i = deg v * deg z := (Finset.mem_filter.1 hi).2
  have hδ : ∀ a ∈ st v i z, ∀ b ∈ st v i z,
      tr (S i) (vec012 S S' D B B' v i z b ≫ covec012 S S' D B B' v i z a) =
        if b = a then 1 else 0 := fun a ha b hb =>
    (hst.cornerState S' D hcyc v i z 0 1 2 (by decide) (by decide) (by decide)).2 b hb a ha
  rw [← Finset.sum_subset (Finset.subset_univ (st v i z)) fun a _ ha => by
    simp [hzero v i z a ha]]
  calc tr (S i) (𝟙 (S i)) * ∑ a ∈ st v i z, tr (S v ⊗ S z)
        ((covec012 S S' D B B' v i z a ≫ vec012 S S' D B B' v i z a) ≫ T ▷ S z ≫ P ≫ g ▷ S z) =
      tr (S i) (𝟙 (S i)) * ∑ a ∈ st v i z, ∑ y ∈ cellLists J I₀ us.length,
        (∑ l' ∈ cellLists J I₀ ts.length, ∑ a', ∑ l'' ∈ cellLists J I₀ us.length, ∑ a'',
          segPush S deg B B' hB z ts i v a l l' a' * W i l' a' l'' a'' *
            segPull S deg B B' hB z t' us i l'' a'' v a y) *
          ((tr (S v) (𝟙 (S v)))⁻¹ *
            tr (S v) (cellsVector S S' D B B' hR hS us v y (endTo S t') ≫ g)) := by
        refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
        rw [Category.assoc, hcyc, ← Category.assoc (T ▷ S z), ← Category.assoc,
          key i a hi]
        simp only [Preadditive.sum_comp, Linear.smul_comp, map_sum, map_smul, smul_eq_mul,
          Category.assoc]
        rw [Finset.sum_eq_single v (fun j _ hj => ?_) (by simp),
          Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
        · refine Finset.sum_congr rfl fun y _ => congrArg _ ?_
          obtain ⟨c, hc⟩ := hL.exists_smul_id_eq v
            (cellsVector S S' D B B' hR hS us v y (endTo S t') ≫ g)
          rw [← comp_whiskerRight_assoc, ← hc, map_smul, smul_eq_mul,
            MonoidalLinear.smul_whiskerRight, id_whiskerRight]
          simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, map_smul, smul_eq_mul]
          rw [hδ a ha a ha, if_pos rfl]
          field_simp [hdim v]
        · refine Finset.sum_eq_zero fun y _ => ?_
          obtain ⟨c, hc⟩ := hL.exists_smul_id_eq v
            (cellsVector S S' D B B' hR hS us v y (endTo S t') ≫ g)
          rw [← comp_whiskerRight_assoc, ← hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
          simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, map_smul, smul_eq_mul]
          by_cases hb' : b ∈ st v i z
          · rw [hδ a ha b hb', if_neg hb]
            simp
          · simp [hzero v i z b hb']
        · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y _ => ?_
          rw [← comp_whiskerRight_assoc,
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

/-- A matrix of a morphism of the slits, on cells with a state beside their last side, which it
keeps. -/
def keepEnd (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k) (i : J)
    (l : List (Cell J I₀)) (a : I₀) (l' : List (Cell J I₀)) (a' : I₀) : k :=
  if a' = a ∧ endSide i l' = endSide i l then W i (endSide i l) l l' else 0

/-- **A morphism of the slits that commutes with the pushes**: the collar at the bottom carries a
matrix `W` of the pushed morphism to one of the morphism, times the dimension of `z`. -/
theorem bottomCollar_slotsHom (z v t' : J) (ts us : List (G × J × J))
    (hvz : StateSum.Graded.Covers γ deg S (deg v * deg z))
    (hmul : tr (S v ⊗ S z) (𝟙 _) = tr (S v) (𝟙 _) * tr (S z) (𝟙 _))
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C))
    (m' : slotsObj S S' R (ts.map (shiftSlit deg z)) (𝟙_ C) ⟶
      slotsObj S S' R (us.map (shiftSlit deg z)) (𝟙_ C))
    (hm : pushCuts S S' D hR hS z ts (S t') ≫ slotsHom R S S' m' (S t' ⊗ S z) =
      slotsHom R S S' m (S t') ▷ S z ≫ pushCuts S S' D hR hS z us (S t'))
    (W : J → J → List (Cell J I₀) → List (Cell J I₀) → k)
    (hW : ∀ i u, deg i = deg v * deg z → deg u = deg t' * deg z →
      ∀ l' ∈ cellLists J I₀ ts.length,
      cellsVector S S' D B B' hR hS (ts.map (shiftSlit deg z)) i l' (endTo S u) ≫
          slotsHom R S S' m' (S u) =
        ∑ l'' ∈ cellLists J I₀ us.length, W i u l' l'' •
          cellsVector S S' D B B' hR hS (us.map (shiftSlit deg z)) i l'' (endTo S u))
    (hus : ∀ i u l' l'', W i u l' l'' ≠ 0 → IsPullCovered γ deg (S := S) z us l'')
    (l : List (Cell J I₀)) (hl : l ∈ cellLists J I₀ ts.length) (hend : endSide v l = t')
    (hts : IsPushCovered γ deg (S := S) z l) :
    tr (S z) (𝟙 (S z)) •
        (cellsVector S S' D B B' hR hS ts v l (endTo S t') ≫ slotsHom R S S' m (S t')) =
      ∑ y ∈ cellLists J I₀ us.length,
        bottomCollar S deg B B' hB z v t' ts us st (keepEnd W) l y •
          cellsVector S S' D B B' hR hS us v y (endTo S t') := by
  classical
  rw [← Linear.comp_smul]
  refine bottomCollar_spec hR D hS hcyc hsep hL hB hinv hst hzero hdim z v t' ts us hvz
    (slotsHom R S S' m (S t') ▷ S z) (slotsHom R S S' m' (S t' ⊗ S z)) hm
    (tr (S z) (𝟙 (S z)) • slotsHom R S S' m (S t')) (fun f g => ?_) (keepEnd W) ?_ ?_ l hl hend hts
  · obtain ⟨c, hc⟩ := hL.exists_smul_id_eq v (f ≫ slotsHom R S S' m (S t') ≫ g)
    rw [← comp_whiskerRight, ← comp_whiskerRight, Linear.smul_comp, Linear.comp_smul, ← hc]
    simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, map_smul, hmul, smul_eq_mul]
    ring
  · intro i a' hi l' hl'
    set u := endSide i l'
    set e : ∀ j, S j ⟶ S t' ⊗ S z := fun j => vec012 S S' D B B' t' j z a' with he
    have hRHS : ∑ l'' ∈ cellLists J I₀ us.length, ∑ a'', keepEnd W i l' a' l'' a'' •
          cellsVector S S' D B B' hR hS (us.map (shiftSlit deg z)) i l''
            (fun j => vec012 S S' D B B' t' j z a'') =
        ∑ l'' ∈ cellLists J I₀ us.length, if endSide i l'' = u then W i u l' l'' •
          cellsVector S S' D B B' hR hS (us.map (shiftSlit deg z)) i l'' e else 0 := by
      refine Finset.sum_congr rfl fun l'' _ => ?_
      rw [Finset.sum_eq_single a' (fun b _ hb => by simp [keepEnd, hb]) (by simp)]
      simp only [keepEnd, true_and, u, he]
      split_ifs <;> simp
    rw [hRHS]
    by_cases hu : deg u = deg t' * deg z
    · have h₁ := cellsVector_endTo S S' D B B' hR hS (ts.map (shiftSlit deg z)) i u l' e
      rw [if_pos rfl] at h₁
      rw [← h₁, Category.assoc, endHom_slotsHom, ← Category.assoc, hW i u hi hu l' hl',
        Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun l'' _ => ?_
      rw [Linear.smul_comp, cellsVector_endTo]
      split_ifs <;> simp
    · have h0 : e u = 0 :=
        γ.eq_zero_of_ne hu (hL.mem u) (γ.tensor_mem (hL.mem t') (hL.mem z)) (e u)
      rw [cellsVector_congr S S' D B B' hR hS (ts.map (shiftSlit deg z)) i l' e (fun _ => 0) h0,
        cellsVector_zero, zero_comp]
      refine (Finset.sum_eq_zero fun l'' _ => ?_).symm
      split_ifs with h
      · rw [cellsVector_congr S S' D B B' hR hS (us.map (shiftSlit deg z)) i l'' e (fun _ => 0)
          (h ▸ h0), cellsVector_zero, smul_zero]
      · rfl
  · intro i l' a' l'' a'' h
    simp only [keepEnd, ne_eq, ite_eq_right_iff, not_forall] at h
    exact hus _ _ _ _ h.2

end FieldTheoryResults.CouponWeights

end
