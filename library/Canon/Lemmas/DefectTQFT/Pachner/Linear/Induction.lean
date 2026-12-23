/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Link
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Perturb
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Regularize

/-!
# The star of a convex ball is joined to a cone

Let `C` be a regular triangulation of a convex body of any dimension and `L` a complete simplicial
fan around it.  The join of `C` and `L` is joined by linear Pachner moves to the cone over its
boundary from a point `w` in general position near an interior point of the body.

* `DefectTQFT.Linear.moves_join_cone`.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

noncomputable section

universe u v

section

variable {V : Type*} [DecidableEq V]

/-- The join of `A` and its link consists of the simplices that contain `A`. -/
theorem join_link_apply (A : Finset V) (L : Chain V) (s : Finset V) :
    join (simplex A) (link A L) s = if A ⊆ s then L s else 0 := by
  rw [join_apply_of_forall (· ∈ A) (fun t ht v hv => ?_) fun t ht v hv h =>
    disjoint_left.1 (mem_support_link.1 ht).1 h hv, link_apply]
  · by_cases h : A ⊆ s
    · have h₁ : s.filter (· ∈ A) = A := by
        rw [filter_mem_eq_inter, inter_eq_right.2 h]
      have h₂ := filter_union_filter_not_eq (· ∈ A) s
      rw [h₁] at h₂
      rw [if_pos h, h₁, Finsupp.single_eq_same, one_mul, if_pos, h₂]
      exact disjoint_right.2 fun v hv => (mem_filter.1 hv).2
    · rw [if_neg h, Finsupp.single_eq_of_ne, zero_mul]
      exact fun h' => h (h' ▸ filter_subset _ _)
  · rw [Finsupp.support_single _ one_ne_zero, mem_singleton] at ht
    exact ht ▸ hv

/-- The simplices of a join. -/
theorem exists_of_mem_support_join {x y : Chain V} {s : Finset V} (hs : s ∈ (join x y).support) :
    ∃ t ∈ x.support, ∃ u ∈ y.support, t ∪ u = s := by
  rw [Finsupp.mem_support_iff, join_apply] at hs
  obtain ⟨t, ht, h⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨u, hu, h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨t, ht, u, hu, (of_not_not fun h' => h (if_neg h')).2⟩

/-- The simplices of a cone. -/
theorem exists_of_mem_support_cone {w : V} {x : Chain V} {s : Finset V}
    (hs : s ∈ (join (simplex {w}) x).support) : ∃ u ∈ x.support, insert w u = s := by
  obtain ⟨t, ht, u, hu, h⟩ := exists_of_mem_support_join hs
  rw [Finsupp.support_single _ one_ne_zero, mem_singleton] at ht
  exact ⟨u, hu, by rw [insert_eq, ← ht, h]⟩

end

section

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ N] in
theorem Regularizable.isFan {r : E →ᵃ[ℝ] N} {k : ℕ} {L : Chain E} (h : Regularizable r k L) :
    IsFan r L := by
  cases k with
  | zero => exact h.1
  | succ k => exact h.1

end

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem replace_eq {w₀ w : E} {s : Finset E} (h : w₀ ∉ s) : replace w₀ w s = s := by
  rw [replace]
  conv_rhs => rw [← image_id (s := s)]
  exact image_congr fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem (mem_coe.1 hx) h) _ _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Simplices without the vertex `w₀` stay when it is moved. -/
theorem mapDomain_replace {w₀ w : E} {T : Chain E} (h : ∀ s ∈ T.support, w₀ ∉ s) :
    T.mapDomain (replace w₀ w) = T := by
  conv_rhs => rw [← Finsupp.mapDomain_id (v := T)]
  exact Finsupp.mapDomain_congr fun s hs => replace_eq (h s hs)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A cone from `w₀` becomes one from `w`. -/
theorem mapDomain_replace_cone {w₀ w : E} {T : Chain E} (h : ∀ s ∈ T.support, w₀ ∉ s)
    (h' : ∀ s ∈ T.support, w ∉ s) :
    (join (simplex {w₀}) T).mapDomain (replace w₀ w) = join (simplex {w}) T := by
  have := cone_mapDomain (n := Function.update id w₀ w) (t := w₀) (x := T) fun s hs _ => by
    have := replace_eq (w := w) (h s hs)
    rw [replace] at this
    rw [this, Function.update_self]
    exact h' s hs
  rw [Function.update_self] at this
  exact this.symm.trans (congrArg _ (mapDomain_replace h))

/-- The statement for all fans of dimension `d` that become regular after `k` starrings. -/
theorem moves_join_cone_aux (d : ℕ) : ∀ (N : Type v) [AddCommGroup N] [Module ℝ N]
    [FiniteDimensional ℝ N], finrank ℝ N = d → ∀ (r : E →ᵃ[ℝ] N) (k : ℕ) (L : Chain E),
    Regularizable r k L → ∀ {w₀ : E} {C : Chain E}, IsConvexBall r w₀ C →
    IsConvexBall r w₀ (join (simplex {w₀}) (bd C)) → ∀ {Y : Set (Finset E)}, Y.Finite →
    (∀ s ∈ (join C L).support, s ∉ Y) →
    (∀ s, s ∈ (bd C).support ∨ s ∈ L.support ∨ s ∈ Y → w₀ ∉ s) →
    ∀ᶠ w in 𝓝 w₀ ⊓ residual E, Moves Y (join C L) (join (simplex {w}) (join (bd C) L)) := by
  classical
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
  intro N _ _ _ hN r k
  induction k with
  | zero =>
    exact fun L hL w₀ C hC _ Y hY hCL hw => moves_join_cone_of_isRegular hC hL.1 hL.2 hY hCL
      fun s hs => hw s (.inr (.inr hs))
  | succ k ihk =>
  rintro L ⟨hL, A, α, hA, hAL, hα, hreg⟩ w₀ C hC hC₀ Y hY hCL hw
  have hAi : LinearIndependent ℝ fun v : A => r v := by
    obtain ⟨s, hs, hAs⟩ := hAL
    exact (hL.linearIndependent s hs).comp _ (Set.inclusion_injective hAs)
  have hr : ∀ δ : ℝ, r (w₀ + ∑ v ∈ A, (δ * α v) • (v - w₀)) = δ • ∑ v ∈ A, α v • r v := fun δ => by
    rw [map_add_sum_smul, hC.map_center, zero_add, smul_sum]
    exact sum_congr rfl fun v _ => by rw [sub_zero, mul_smul]
  -- a centre near the face `A`, away from all vertices
  set Z : Finset E := insert w₀ ((C.support ∪ L.support ∪ hY.toFinset).biUnion id) with hZ
  obtain ⟨δ, hδ, hδ', hδZ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∑ v ∈ A, δ * α v < 1 ∧
      w₀ + ∑ v ∈ A, (δ * α v) • (v - w₀) ∉ Z := by
    have hy : ∑ v ∈ A, α v • r v ≠ 0 := fun h => by
      obtain ⟨v, hv⟩ := hA
      exact (hα v hv).ne' (linearIndependent_iff_weights.1 hAi α h v hv)
    have hinj : Function.Injective fun δ : ℝ => w₀ + ∑ v ∈ A, (δ * α v) • (v - w₀) :=
      fun δ δ' h => smul_left_injective ℝ hy ((hr δ).symm.trans ((congrArg r h).trans (hr δ')))
    have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, w₀ + ∑ v ∈ A, (δ * α v) • (v - w₀) ∉ Z :=
      ((nhdsWithin_mono _ fun x hx => ne_of_gt hx).trans (nhdsNE_le_cofinite 0))
        (Z.finite_toSet.preimage hinj.injOn).compl_mem_cofinite
    have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∑ v ∈ A, δ * α v < 1 := by
      have : Continuous fun δ : ℝ => ∑ v ∈ A, δ * α v := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_lt_const (by simp)
    obtain ⟨δ, h₁, h₂, h₃⟩ := (h₁.and (h₂.and self_mem_nhdsWithin)).exists
    exact ⟨δ, h₃, h₂, h₁⟩
  set t₀ := w₀ + ∑ v ∈ A, (δ * α v) • (v - w₀) with ht₀
  have ht₀Z : t₀ ≠ w₀ ∧ ∀ s, s ∈ C.support ∨ s ∈ L.support ∨ s ∈ Y → t₀ ∉ s :=
    ⟨fun h => hδZ (h ▸ mem_insert_self _ _), fun s hs h => hδZ (mem_insert_of_mem
      (mem_biUnion.2 ⟨s, by simpa [or_assoc] using hs, h⟩))⟩
  -- the star of `A` and its cones
  set S := join (simplex A) (link A L) with hS
  set C₀ := join (simplex {w₀}) (bd C) with hC₀'
  have hdim : finrank ℝ (N ⧸ Submodule.span ℝ (r '' A)) < d := by
    have h₁ := finrank_project hAi
    have h₂ := hA.card_pos
    omega
  obtain ⟨k₁, hk₁⟩ := exists_regularizable (hL.link hAL)
  have hSs : ∀ s ∈ S.support, s ∈ L.support ∧ A ⊆ s := fun s hs => by
    rw [Finsupp.mem_support_iff, join_link_apply] at hs
    split_ifs at hs with h
    · exact ⟨Finsupp.mem_support_iff.2 hs, h⟩
    · exact absurd rfl hs
  have hLS : ∀ s ∈ (L + S).support, s ∈ L.support ∧ ¬A ⊆ s := fun s hs => by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, join_link_apply] at hs
    split_ifs at hs with h
    · exact absurd (ZModModule.add_self _) hs
    · exact ⟨Finsupp.mem_support_iff.2 (add_zero (L s) ▸ hs), h⟩
  have hS0 : ∀ s ∈ S.support, ∀ v ∈ s, ¬r v = 0 := fun s hs => hL.ne_zero s (hSs s hs).1
  have hLS0 : ∀ s ∈ (L + S).support, ∀ v ∈ s, ¬r v = 0 := fun s hs => hL.ne_zero s (hLS s hs).1
  have hbdS : bd S = join (bd (simplex A)) (link A L) := by
    rw [hS, bd_join, (hL.link hAL).bd_eq_zero, map_zero, add_zero]
  have hstar : ∀ t, starAt A t L = L + S + join (simplex {t}) (bd S) := fun t => by
    rw [hbdS, add_assoc]
    rfl
  have key : ∀ {B : Chain E}, IsConvexBall r w₀ B → (∀ s ∈ (join B S).support, s ∉ Y) →
      (∀ s ∈ B.support, t₀ ∉ s) → ∀ᶠ t in 𝓝 t₀ ⊓ residual E,
        Moves (Y ∪ (join B (L + S)).support) (join B S)
          (join (simplex {t}) (join (bd B) S + join B (bd S))) := by
    intro B hB hBS ht₀B
    have h₁ : join (join B (simplex A)) (link A L) = join B S := join_assoc _ _ _
    have h₂ : join (bd (join B (simplex A))) (link A L) = join (bd B) S + join B (bd S) := by
      rw [hbdS, bd_join, map_add, LinearMap.add_apply, join_assoc, join_assoc]
    obtain ⟨s₁, hs₁, hAs₁⟩ := hAL
    have ht₀A : ∀ s ∈ (join B (simplex A)).support, t₀ ∉ s := fun s hs h => by
      obtain ⟨F, hF, t, ht, rfl⟩ := (mem_support_join_iff (r · = 0) hB.map_eq_zero
        fun t ht v hv => by
          rw [Finsupp.support_single _ one_ne_zero, mem_singleton] at ht
          exact hL.ne_zero s₁ hs₁ v (hAs₁ (ht ▸ hv))).1 hs
      rw [Finsupp.support_single _ one_ne_zero, mem_singleton] at ht
      exact (mem_union.1 h).elim (ht₀B F hF) fun h => ht₀Z.2 s₁ (.inr (.inl hs₁)) (hAs₁ (ht ▸ h))
    have hBA := hB.join_simplex hAi (fun v hv => mul_pos hδ (hα v hv)) hδ'
    have h₃ := ihd _ hdim (N ⧸ Submodule.span ℝ (r '' A)) rfl (project r A) k₁ (link A L) hk₁ hBA
      (hBA.cone ht₀A) (hY.union (join B (L + S)).support.finite_toSet) ?_ ?_
    · rwa [h₁, h₂] at h₃
    · rw [h₁]
      rintro s hs (h | h)
      · exact hBS s hs h
      · exact (hLS _ ((mem_support_join _ hB.map_eq_zero hLS0).1 h).2).2
          (hSs _ ((mem_support_join _ hB.map_eq_zero hS0).1 hs).2).2
    · rintro s (hs | hs | hs | hs) h
      · obtain ⟨F, hF, q, -, rfl⟩ := exists_of_mem_support_bd hs
        exact ht₀A F hF (mem_of_mem_erase h)
      · exact ht₀Z.2 _ (.inr (.inl (mem_support_link.1 hs).2)) (mem_union_right _ h)
      · exact ht₀Z.2 s (.inr (.inr hs)) h
      · obtain ⟨F, hF, t, ht, rfl⟩ := (mem_support_join_iff _ hB.map_eq_zero hLS0).1 hs
        exact (mem_union.1 h).elim (ht₀B F hF) (ht₀Z.2 t (.inr (.inl (hLS t ht).1)))
  have hbd : ∀ s ∈ (bd C).support, (∀ v ∈ s, r v = 0) ∧ w₀ ∉ s ∧ t₀ ∉ s := fun s hs => by
    have hws := hw s (.inl hs)
    obtain ⟨F, hF, q, -, rfl⟩ := exists_of_mem_support_bd hs
    exact ⟨fun v hv => hC.map_eq_zero F hF v (mem_of_mem_erase hv), hws,
      fun h => ht₀Z.2 F (.inl hF) (mem_of_mem_erase h)⟩
  have h₁ := key hC (fun s hs => hCL s <| by
    rw [mem_support_join (r · = 0) hC.map_eq_zero hL.ne_zero]
    have := (mem_support_join (r · = 0) hC.map_eq_zero hS0).1 hs
    exact ⟨this.1, (hSs _ this.2).1⟩) fun s hs => ht₀Z.2 s (.inl hs)
  have h₂ := key hC₀ (fun s hs h => by
    obtain ⟨F, hF, t, -, rfl⟩ := (mem_support_join_iff (r · = 0) hC₀.map_eq_zero hS0).1 hs
    obtain ⟨u, -, rfl⟩ := exists_of_mem_support_cone hF
    exact hw _ (.inr (.inr h)) (mem_union_left _ (mem_insert_self _ _))) fun s hs h => by
    obtain ⟨u, hu, rfl⟩ := exists_of_mem_support_cone hs
    exact (mem_insert.1 h).elim ht₀Z.1 (hbd u hu).2.2
  have h₃ := (hreg t₀ (fun s hs => ht₀Z.2 s (.inr (.inl hs))) ⟨δ, hδ, hr δ⟩).and
    (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hδZ)
  obtain ⟨t, h₁, h₂, hreg, htZ⟩ := (h₁.and (h₂.and (h₃.filter_mono inf_le_left))).exists
  have htZ' : t ≠ w₀ ∧ ∀ s, s ∈ C.support ∨ s ∈ L.support ∨ s ∈ Y → t ∉ s :=
    ⟨fun h => htZ (h ▸ mem_insert_self _ _), fun s hs h => htZ (mem_insert_of_mem
      (mem_biUnion.2 ⟨s, by simpa [or_assoc] using hs, h⟩))⟩
  have hL' : ∀ s ∈ (starAt A t L).support, s ∈ L.support ∨ t ∈ s ∧ w₀ ∉ s := fun s hs => by
    rcases mem_support_starAt (fun s hs => htZ'.2 s (.inr (.inl hs))) hs with
      h | ⟨u, hu, -, x, -, rfl⟩
    · exact .inl h.1
    · exact .inr ⟨mem_insert_self _ _, fun h => (mem_insert.1 h).elim (Ne.symm htZ'.1)
        fun h => hw u (.inr (.inl hu)) (mem_of_mem_erase h)⟩
  have hX : ∀ s ∈ (join (bd C) S).support, w₀ ∉ s := fun s hs h => by
    obtain ⟨F, hF, u, hu, rfl⟩ := exists_of_mem_support_join hs
    exact (mem_union.1 h).elim (hbd F hF).2.1 (hw u (.inr (.inl (hSs u hu).1)))
  -- the fan with `A` starred
  have h₄ := ihk (starAt A t L) hreg hC hC₀
    (hY.union (join (simplex {t}) (join (bd C) S)).support.finite_toSet) ?_ ?_
  rotate_left
  · rintro s hs h
    obtain ⟨F, hF, u, hu, rfl⟩ :=
      (mem_support_join_iff (r · = 0) hC.map_eq_zero hreg.isFan.ne_zero).1 hs
    rcases h with h | h
    · exact (hL' u hu).elim (fun hu => hCL _ (union_mem_support_join (r · = 0) hC.map_eq_zero
        hL.ne_zero hF hu) h) fun hu => htZ'.2 _ (.inr (.inr h)) (mem_union_right _ hu.1)
    · obtain ⟨u', hu', h⟩ := exists_of_mem_support_cone h
      obtain ⟨F', hF', v, hv, rfl⟩ := exists_of_mem_support_join hu'
      obtain ⟨F'', hF'', q, hq, rfl⟩ := exists_of_mem_support_bd hF'
      have h₅ : F ⊆ F''.erase q := fun x hx => by
        have h₆ : x ∈ insert t (F''.erase q ∪ v) := h ▸ mem_union_left _ hx
        have h₇ := (mem_insert.1 h₆).resolve_left fun h => htZ'.2 F (.inl hF) (h ▸ hx)
        exact (mem_union.1 h₇).resolve_right fun h => hS0 v hv x h (hC.map_eq_zero F hF x hx)
      have h₆ := card_le_card h₅
      have h₇ := card_erase_add_one hq
      have h₈ := hC.card_eq F hF
      have h₉ := hC.card_eq F'' hF''
      omega
  · rintro s (hs | hs | hs | hs) h
    · exact hw s (.inl hs) h
    · exact (hL' s hs).elim (fun hs => hw s (.inr (.inl hs)) h) fun hs => hs.2 h
    · exact hw s (.inr (.inr hs)) h
    · obtain ⟨u, hu, rfl⟩ := exists_of_mem_support_cone hs
      exact (mem_insert.1 h).elim (Ne.symm htZ'.1) (hX u hu)
  -- the cone from `w₀`, which is moved to `w`
  have h₅ := h₂.eventually (hY.union (join C₀ (L + S)).support.finite_toSet) w₀
  have hwZ : ∀ᶠ w in 𝓝 w₀, w ∉ (insert t Z).erase w₀ :=
    ((insert t Z).erase w₀).finite_toSet.isClosed.isOpen_compl.mem_nhds (notMem_erase _ _)
  filter_upwards [h₄, h₅.filter_mono inf_le_left, hwZ.filter_mono inf_le_left] with w h₄ h₅ hwZ
  -- chains without `w₀` and `w`
  let good : Chain E → Prop := fun T => ∀ s ∈ T.support, w₀ ∉ s ∧ s ⊆ insert t Z
  have hw' : ∀ {T}, good T → ∀ s ∈ T.support, w ∉ s := fun hT s hs h =>
    hwZ (mem_erase.2 ⟨fun h' => (hT s hs).1 (h' ▸ h), (hT s hs).2 h⟩)
  have hjoin : ∀ {T T'}, good T → good T' → good (join T T') := fun hT hT' s hs => by
    obtain ⟨u, hu, v, hv, rfl⟩ := exists_of_mem_support_join hs
    exact ⟨fun h => (mem_union.1 h).elim (hT u hu).1 (hT' v hv).1,
      union_subset (hT u hu).2 (hT' v hv).2⟩
  have hgbd : ∀ {T}, good T → good (bd T) := fun hT s hs => by
    obtain ⟨u, hu, v, -, rfl⟩ := exists_of_mem_support_bd hs
    exact ⟨fun h => (hT u hu).1 (mem_of_mem_erase h), (erase_subset _ _).trans (hT u hu).2⟩
  have hZ' : ∀ s, s ∈ C.support ∨ s ∈ L.support → s ⊆ insert t Z := fun s hs x hx =>
    mem_insert_of_mem (mem_insert_of_mem
      (mem_biUnion.2 ⟨s, mem_union_left _ (mem_union.2 hs), hx⟩))
  have hgC : good (bd C) := fun s hs => ⟨hw s (.inl hs), by
    obtain ⟨F, hF, q, -, rfl⟩ := exists_of_mem_support_bd hs
    exact (erase_subset q F).trans (hZ' F (.inl hF))⟩
  have hgL : ∀ s ∈ L.support, w₀ ∉ s ∧ s ⊆ insert t Z := fun s hs =>
    ⟨hw s (.inr (.inl hs)), hZ' s (.inr hs)⟩
  have hgS : good S := fun s hs => hgL s (hSs s hs).1
  have hgLS : good (L + S) := fun s hs => hgL s (hLS s hs).1
  have hgt : good (simplex {t}) := fun s hs => by
    rw [Finsupp.support_single _ one_ne_zero, mem_singleton] at hs
    rw [hs]
    exact ⟨fun h => htZ'.1 (mem_singleton.1 h).symm, singleton_subset_iff.2 (mem_insert_self _ _)⟩
  have hbdC₀ : bd C₀ = bd C := by rw [hC₀', bd_cone, bd_bd, map_zero, add_zero]
  have e₁ : (join C₀ S).mapDomain (replace w₀ w) = join (simplex {w}) (join (bd C) S) := by
    rw [hC₀', join_assoc, mapDomain_replace_cone (fun s hs => (hjoin hgC hgS s hs).1)
      (hw' (hjoin hgC hgS))]
  have e₂ : (join (simplex {t}) (join (bd C₀) S + join C₀ (bd S))).mapDomain (replace w₀ w) =
      join (simplex {t}) (join (bd C) S) +
        join (simplex {w}) (join (simplex {t}) (join (bd C) (bd S))) := by
    have h := hjoin hgt (hjoin hgC (hgbd hgS))
    have h' : join (simplex {t}) (join C₀ (bd S)) =
        join (simplex {w₀}) (join (simplex {t}) (join (bd C) (bd S))) := by
      rw [hC₀', join_assoc, ← join_assoc, join_comm (simplex {t}) (simplex {w₀}), join_assoc]
    rw [hbdC₀, map_add, Finsupp.mapDomain_add, h',
      mapDomain_replace fun s hs => (hjoin hgt (hjoin hgC hgS) s hs).1,
      mapDomain_replace_cone (fun s hs => (h s hs).1) (hw' h)]
  have e₃ : (join C₀ (L + S)).mapDomain (replace w₀ w) =
      join (simplex {w}) (join (bd C) (L + S)) := by
    rw [hC₀', join_assoc, mapDomain_replace_cone (fun s hs => (hjoin hgC hgLS s hs).1)
      (hw' (hjoin hgC hgLS))]
  rw [e₁, e₂] at h₅
  have h₅' := Moves.add (Y := Y) (R := join (simplex {w}) (join (bd C) (L + S))) <| h₅.mono <| by
    rintro s (hs | hs)
    · exact ⟨s, .inl hs, replace_eq (hw s (.inr (.inr hs)))⟩
    · rw [← e₃] at hs
      obtain ⟨u, hu, rfl⟩ := mem_image.1 (Finsupp.mapDomain_support hs)
      exact ⟨u, .inr hu, rfl⟩
  have h₁' := h₁.add
  have h₄' := h₄.add
  have e₄ : S + (L + S) = L := by rw [add_comm, add_assoc, ZModModule.add_self, add_zero]
  have e₅ : join (bd C) (starAt A t L) = join (bd C) (L + S) +
      join (simplex {t}) (join (bd C) (bd S)) := by
    rw [hstar, map_add, ← join_assoc, join_comm (bd C) (simplex {t}), join_assoc]
  have e₆ : join C (starAt A t L) = join C (L + S) + join (simplex {t}) (join C (bd S)) := by
    rw [hstar, map_add, ← join_assoc, join_comm C (simplex {t}), join_assoc]
  have e₇ : join (simplex {w}) (join (bd C) S) + join (simplex {w}) (join (bd C) (L + S)) =
      join (simplex {w}) (join (bd C) L) := by rw [← map_add, ← map_add, e₄]
  rw [← map_add, e₄] at h₁'
  rw [e₇] at h₅'
  rw [e₅, e₆, map_add (join (simplex {w}))] at h₄'
  have hcomm : ∀ x y z : Chain E, x + y + z = z + y + x := fun x y z => by
    rw [add_comm x, add_comm, add_assoc]
  rw [map_add (join (simplex {t})), hcomm] at h₁'
  rw [hcomm] at h₅'
  exact (h₁'.trans h₄').trans h₅'.symm

/-- The join of a regular convex ball and a complete fan is joined to a cone, also when the centre
`w₀` is a vertex of the ball such that the cone over the boundary is a regular convex ball. -/
theorem moves_join_cone {N : Type v} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    {r : E →ᵃ[ℝ] N} {w₀ : E} {C L : Chain E} (hC : IsConvexBall r w₀ C)
    (hC' : IsConvexBall r w₀ (join (simplex {w₀}) (bd C))) (hL : IsFan r L)
    {Y : Set (Finset E)} (hY : Y.Finite) (hCL : ∀ s ∈ (join C L).support, s ∉ Y)
    (hw : ∀ s, s ∈ (bd C).support ∨ s ∈ L.support ∨ s ∈ Y → w₀ ∉ s) :
    ∀ᶠ w in 𝓝 w₀ ⊓ residual E, Moves Y (join C L) (join (simplex {w}) (join (bd C) L)) := by
  obtain ⟨k, hk⟩ := exists_regularizable hL
  exact moves_join_cone_aux _ N rfl r k L hk hC hC' hY hCL hw

end

end DefectTQFT.Linear
