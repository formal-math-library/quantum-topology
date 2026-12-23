/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.UnionTransfer

/-!
# The functional of a part on its own middles

Freezing the common middles leaves the sum over the middles of the second part alone, with the
weights of its own vertices and edges.  A product over a family of disjoint sets of middles, each
factor blind to the sets of the others, is summed factor by factor.

## Main results

* `FieldTheoryResults.RimSystem.assignSum_biUnion_prod`: the sum over disjoint families.
* `FieldTheoryResults.RimSystem.transferFunctional_eq_sdiff`: the sum over the middles of a part alone.
-/

open Function Set StateSum
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

/-- **The sum over a disjoint family of a product of factors, each blind to the other sets.** -/
theorem assignSum_biUnion_prod {W J R ι : Type*} [CommSemiring R] {col : W → Finset J}
    (S : Finset ι) {E : ι → Finset W} (b : W → J) {g : ι → (W → J) → R}
    (hdisj : (↑S : Set ι).PairwiseDisjoint E)
    (hg : ∀ i ∈ S, ∀ ⦃χ χ' : W → J⦄,
      (∀ x, (∀ j ∈ S, j ≠ i → x ∉ E j) → χ x = χ' x) → g i χ = g i χ') :
    (assignSum col (S.biUnion E) b fun χ => ∏ i ∈ S, g i χ) =
      ∏ i ∈ S, assignSum col (E i) b (g i) := by
  induction S using Finset.induction_on with
  | empty => simp [assignSum]
  | insert a S ha ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem ha] at hdisj
    have hd : Disjoint (E a) (S.biUnion E) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun i hi => hdisj.2 i hi
    rw [Finset.biUnion_insert, assignSum_union hd, Finset.prod_insert ha,
      ← ih hdisj.1 fun i hi χ χ' h => hg i (Finset.mem_insert_of_mem hi) fun x hx =>
        h x fun j hj => hx j (Finset.mem_insert_of_mem hj),
      assignSum_mul]
    refine assignSum_congr fun κ _ hκ => ?_
    refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only
    rw [Finset.prod_insert ha]
    refine congrArg₂ (· * ·) (hg a (Finset.mem_insert_self a S) fun x hx => dif_neg fun h => ?_)
      (Finset.prod_congr rfl fun i hi => hg i (Finset.mem_insert_of_mem hi) fun x hx => ?_)
    · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.1 h
      exact hx i (Finset.mem_insert_of_mem hi) (fun e => ha (e ▸ hi)) hxi
    · rw [hκ x (hx a (Finset.mem_insert_self a S) fun e => ha (e ▸ hi))]

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

variable {W W₁ W₂ : Type} [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂]
  {B₁ : Set W₁} {B₂ : Set W₂} {T₁ : TetraSystem W₁ B₁} {T₂ : TetraSystem W₂ B₂}
  {i₁ : C(W₁, W)} {i₂ : C(W₂, W)} {G : Type w'} [Group G] {ρ₂ : PathDegree W₂ G} {k : Type*}
  [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀) (col : G → Finset J)
  (st : J → J → J → Finset I₀) (d : J → k) (c : k) [Nonempty J] [Nonempty I₀]

/-- **The functional of a part is the sum over its own middles.** -/
theorem transferFunctional_eq_sdiff (hi₁ : Injective i₁) (hi₂ : Injective i₂) (hc : c ≠ 0)
    (hd : ∀ a, ∀ j ∈ col a, d j ≠ 0)
    (hst : ∀ ⦃κ κ' : W₂ → J⦄, EqOn κ κ' ↑T₂.edgeCentres →
      ∀ x ∈ T₂.faceCentres, stateSet T₂ st κ x = stateSet T₂ st κ' x)
    {Φ₂ : (W₂ → J) → (W₂ → I₀) → k}
    (hΦ₂ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T₂.edgeCentres → EqOn s s' ↑T₂.faceCentres →
      Φ₂ χ s = Φ₂ χ' s')
    (hP : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T₂.edgeCentres → EqOn s s' ↑T₂.faceCentres →
      ∏ t, cellWeight T₂ gp gn t χ s = ∏ t, cellWeight T₂ gp gn t χ' s')
    {χ : W₁ → J} {s : W₁ → I₀} (χ₂ : W₂ → J) (s₂ : W₂ → I₀)
    (hχ₂ : ∀ x ∈ T₁.edgeCentres, ∀ y ∈ T₂.edgeCentres, i₂ y = i₁ x → χ₂ y = χ x)
    (hs₂ : ∀ x ∈ T₁.faceCentres, ∀ y ∈ T₂.faceCentres, i₂ y = i₁ x → s₂ y = s x)
    (hχ : ∀ y ∈ T₂.edgeCentres, i₂ y ∈ T₁.edgeCentres.image i₁ →
      χ₂ y ∈ col (colourDeg ρ₂ T₂ y))
    (hs : ∀ κ : W₂ → J, (∀ y ∈ T₂.edgeCentres, i₂ y ∈ T₁.edgeCentres.image i₁ → κ y = χ₂ y) →
      ∀ y ∈ T₂.faceCentres, i₂ y ∈ T₁.faceCentres.image i₁ → s₂ y ∈ stateSet T₂ st κ y) :
    transferFunctional T₁ T₂ i₁ i₂ ρ₂ gp gn col st d c Φ₂ χ s =
      c⁻¹ ^ (T₂.vertexPoints.filter fun v => i₂ v ∉ T₁.vertexPoints.image i₁).card *
        assignSum (fun p => col (colourDeg ρ₂ T₂ p))
          (T₂.edgeCentres.filter fun y => i₂ y ∉ T₁.edgeCentres.image i₁) χ₂ fun κ =>
          (∏ p ∈ T₂.edgeCentres.filter fun y => i₂ y ∉ T₁.edgeCentres.image i₁, d (κ p)) *
            assignSum (stateSet T₂ st κ)
              (T₂.faceCentres.filter fun y => i₂ y ∉ T₁.faceCentres.image i₁) s₂ fun r =>
              Φ₂ κ r * ∏ t, cellWeight T₂ gp gn t κ r := by
  set KE := T₂.edgeCentres.filter fun y => i₂ y ∈ T₁.edgeCentres.image i₁
  set KF := T₂.faceCentres.filter fun y => i₂ y ∈ T₁.faceCentres.image i₁
  set OE := T₂.edgeCentres.filter fun y => i₂ y ∉ T₁.edgeCentres.image i₁ with hOE
  set OF := T₂.faceCentres.filter fun y => i₂ y ∉ T₁.faceCentres.image i₁ with hOF
  have hKE : KE ⊆ T₂.edgeCentres := Finset.filter_subset _ _
  have hKF : KF ⊆ T₂.faceCentres := Finset.filter_subset _ _
  have hE : T₂.edgeCentres \ KE = OE := by
    rw [hOE, Finset.filter_not]
  have hF : T₂.faceCentres \ KF = OF := by
    rw [hOF, Finset.filter_not]
  -- the frozen values
  set κ₀ : W₂ → J := fun y => if y ∈ KE then χ₂ y else Classical.arbitrary J
  set τ₀ : W₂ → I₀ := fun y => if y ∈ KF then s₂ y else Classical.arbitrary I₀
  have hext : ∀ y ∈ KE, (extend i₁ χ fun _ => Classical.arbitrary J) (i₂ y) = χ₂ y := by
    intro y hy
    obtain ⟨hy₂, hy₁⟩ := Finset.mem_filter.1 hy
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hy₁
    rw [← e, hi₁.extend_apply, hχ₂ x hx y hy₂ e.symm]
  have hext' : ∀ y ∈ KF, (extend i₁ s fun _ => Classical.arbitrary I₀) (i₂ y) = s₂ y := by
    intro y hy
    obtain ⟨hy₂, hy₁⟩ := Finset.mem_filter.1 hy
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hy₁
    rw [← e, hi₁.extend_apply, hs₂ x hx y hy₂ e.symm]
  -- the vertices
  have hV : c ^ (T₁.vertexPoints.image i₁ ∩ T₂.vertexPoints.image i₂).card *
      c⁻¹ ^ T₂.vertexPoints.card =
      c⁻¹ ^ (T₂.vertexPoints.filter fun v => i₂ v ∉ T₁.vertexPoints.image i₁).card := by
    have h := Finset.card_filter_add_card_filter_not (s := T₂.vertexPoints)
      (fun v => i₂ v ∈ T₁.vertexPoints.image i₁)
    have h' : (T₁.vertexPoints.image i₁ ∩ T₂.vertexPoints.image i₂).card =
        (T₂.vertexPoints.filter fun v => i₂ v ∈ T₁.vertexPoints.image i₁).card := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_image,
        Finset.card_image_of_injective _ hi₂]
    rw [← h, h', pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]
  -- the common edges
  have hcomm : ∏ p ∈ T₁.edgeCentres.filter fun x => i₁ x ∈ T₂.edgeCentres.image i₂, d (χ p) =
      ∏ p ∈ KE, d (χ₂ p) := by
    refine (Finset.prod_bij (fun y hy => Classical.choose (Finset.mem_image.1
      (Finset.mem_filter.1 hy).2)) (fun y hy => ?_) (fun y hy y' hy' e => ?_) (fun x hx => ?_)
      fun y hy => ?_).symm
    · obtain ⟨h₁, h₂⟩ := Classical.choose_spec (Finset.mem_image.1 (Finset.mem_filter.1 hy).2)
      exact Finset.mem_filter.2 ⟨h₁,
        Finset.mem_image.2 ⟨y, (Finset.mem_filter.1 hy).1, h₂.symm⟩⟩
    · obtain ⟨-, h₂⟩ := Classical.choose_spec (Finset.mem_image.1 (Finset.mem_filter.1 hy).2)
      obtain ⟨-, h₂'⟩ := Classical.choose_spec (Finset.mem_image.1 (Finset.mem_filter.1 hy').2)
      exact hi₂ (h₂.symm.trans ((congrArg i₁ e).trans h₂'))
    · obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.1 hx
      obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hx₂
      have hyK : y ∈ KE := Finset.mem_filter.2 ⟨hy, e.symm ▸ Finset.mem_image_of_mem _ hx₁⟩
      obtain ⟨-, h₂⟩ := Classical.choose_spec (Finset.mem_image.1 (Finset.mem_filter.1 hyK).2)
      exact ⟨y, hyK, hi₁ (h₂.trans e)⟩
    · obtain ⟨h₁, h₂⟩ := Classical.choose_spec (Finset.mem_image.1 (Finset.mem_filter.1 hy).2)
      exact congrArg d (hχ₂ _ h₁ y (Finset.mem_filter.1 hy).1 h₂.symm)
  have hne : ∏ p ∈ KE, d (χ₂ p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
    hd _ _ (hχ p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2)
  -- the sum with the values frozen
  have hsum : (assignSum (fun p => col (colourDeg ρ₂ T₂ p)) T₂.edgeCentres
      (fun _ => Classical.arbitrary J) fun κ => (∏ p ∈ T₂.edgeCentres, d (κ p)) *
        assignSum (stateSet T₂ st κ) T₂.faceCentres (fun _ => Classical.arbitrary I₀) fun r =>
          frozenAt KE KF ((extend i₁ χ fun _ => Classical.arbitrary J) ∘ i₂)
            ((extend i₁ s fun _ => Classical.arbitrary I₀) ∘ i₂) κ r * Φ₂ κ r *
            ∏ t, cellWeight T₂ gp gn t κ r) =
      (∏ p ∈ KE, d (χ₂ p)) * assignSum (fun p => col (colourDeg ρ₂ T₂ p)) OE χ₂ fun κ =>
        (∏ p ∈ OE, d (κ p)) * assignSum (stateSet T₂ st κ) OF s₂ fun r =>
          Φ₂ κ r * ∏ t, cellWeight T₂ gp gn t κ r := by
    refine Eq.trans (assignSum_congr (F' := fun κ => if ∀ x ∈ KE, κ x = κ₀ x then
        (∏ p ∈ KE, d (χ₂ p)) * ((∏ p ∈ OE, d (κ p)) * assignSum (stateSet T₂ st κ) OF s₂ fun r =>
          Φ₂ κ r * ∏ t, cellWeight T₂ gp gn t κ r) else 0) fun κ _ _ => ?_) ?_
    · by_cases hκ : ∀ x ∈ KE, κ x = κ₀ x
      · rw [if_pos hκ, ← mul_assoc]
        have hsplit : (∏ p ∈ T₂.edgeCentres, d (κ p)) =
            (∏ p ∈ KE, d (χ₂ p)) * ∏ p ∈ OE, d (κ p) := by
          rw [← Finset.prod_sdiff hKE, hE, mul_comm]
          exact congrArg (· * _) (Finset.prod_congr rfl fun p hp =>
            congrArg d ((hκ p hp).trans (if_pos hp)))
        rw [hsplit]
        refine congrArg _ (Eq.trans (assignSum_congr (F' := fun r => if ∀ x ∈ KF, r x = τ₀ x then
          Φ₂ κ r * ∏ t, cellWeight T₂ gp gn t κ r else 0) fun r _ _ => ?_) ?_)
        · by_cases hr : ∀ x ∈ KF, r x = τ₀ x
          · rw [if_pos hr, frozenAt, if_pos, one_mul]
            exact ⟨fun x hx => (hκ x hx).trans ((if_pos hx).trans (hext x hx).symm),
              fun x hx => (hr x hx).trans ((if_pos hx).trans (hext' x hx).symm)⟩
          · rw [if_neg hr, frozenAt, if_neg, zero_mul, zero_mul]
            exact fun h => hr fun x hx => (h.2 x hx).trans ((hext' x hx).trans (if_pos hx).symm)
        · rw [assignSum_ite_eq_sdiff hKF _ (fun x hx => ?_) (fun x hx => if_neg hx), hF]
          · refine assignSum_congr_of_eqOn (A := T₂.faceCentres) (fun r r' h => ?_)
              fun x hx hxO => ?_
            · exact congrArg₂ (· * ·) (hΦ₂ (fun _ _ => rfl) h) (hP (fun _ _ => rfl) h)
            · exact if_pos (Finset.mem_filter.2 ⟨hx, by_contra fun h =>
                hxO (Finset.mem_filter.2 ⟨hx, h⟩)⟩)
          · rw [if_pos hx]
            exact hs κ (fun p hp hp' => (hκ p (Finset.mem_filter.2 ⟨hp, hp'⟩)).trans
              (if_pos (Finset.mem_filter.2 ⟨hp, hp'⟩))) x (Finset.mem_filter.1 hx).1
              (Finset.mem_filter.1 hx).2
      · rw [if_neg hκ]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
        refine mul_eq_zero_of_left (mul_eq_zero_of_left (if_neg ?_) _) _
        exact fun h => hκ fun x hx => (h.1 x hx).trans ((hext x hx).trans (if_pos hx).symm)
    · rw [assignSum_ite_eq_sdiff hKE _ (fun x hx => ?_) (fun x hx => if_neg hx), hE,
        mul_assignSum]
      · refine assignSum_congr_of_eqOn (A := T₂.edgeCentres) (fun κ κ' h => ?_) fun x hx hxO => ?_
        · refine congrArg _ (congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp =>
            congrArg d (h (Finset.mem_filter.1 hp).1)) ?_)
          refine Eq.trans (assignSum_congr_col (fun x hx => hst h x (Finset.mem_filter.1 hx).1) _ _)
            (assignSum_congr fun r _ _ => ?_)
          exact congrArg₂ (· * ·) (hΦ₂ h fun _ _ => rfl) (hP h fun _ _ => rfl)
        · exact if_pos (Finset.mem_filter.2 ⟨hx, by_contra fun h =>
            hxO (Finset.mem_filter.2 ⟨hx, h⟩)⟩)
      · rw [if_pos hx]
        exact hχ x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
  rw [transferFunctional, systemSumWith, hsum, hcomm, ← hV]
  field_simp

end FieldTheoryResults.RimSystem

end
