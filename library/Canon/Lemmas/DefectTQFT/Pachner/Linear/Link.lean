/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.ConvexBall
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Stellar
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Links in fans and larger convex balls

* `DefectTQFT.Linear.IsFan.link`: the link of a simplex of a fan is a fan around it.
* `DefectTQFT.Linear.IsConvexBall.join_simplex`: the join of a convex ball and a simplex is convex.
* `DefectTQFT.Linear.IsConvexBall.cone`: a convex ball may be replaced by a cone.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

noncomputable section

/-- The coefficients of a link. -/
theorem link_apply {V : Type*} [DecidableEq V] (A : Finset V) (T : Chain V) (s : Finset V) :
    link A T s = if Disjoint A s then T (A ∪ s) else 0 := by
  induction T using Finsupp.induction_linear with
  | zero => simp
  | add T T' h h' =>
    rw [map_add, Finsupp.add_apply, h, h', Finsupp.add_apply]
    split_ifs <;> simp
  | single t b =>
    have key : (A ⊆ t ∧ t \ A = s) ↔ (Disjoint A s ∧ t = A ∪ s) := by
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨disjoint_sdiff, (union_sdiff_of_subset h).symm⟩
      · rintro ⟨h, rfl⟩
        exact ⟨subset_union_left, union_sdiff_cancel_left h⟩
    rw [link, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
    by_cases h₁ : A ⊆ t <;> by_cases h₂ : t \ A = s <;> by_cases h₃ : Disjoint A s <;>
      by_cases h₄ : t = A ∪ s <;> simp_all

theorem mem_support_link {V : Type*} [DecidableEq V] {A : Finset V} {T : Chain V} {s : Finset V} :
    s ∈ (link A T).support ↔ Disjoint A s ∧ A ∪ s ∈ T.support := by
  rw [Finsupp.mem_support_iff, link_apply, Finsupp.mem_support_iff]
  split_ifs with h <;> simp [h]

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N] {r : E →ᵃ[ℝ] N}
  {A : Finset E} {L : Chain E}

/-- The rays of `A` are projected away. -/
def project (r : E →ᵃ[ℝ] N) (A : Finset E) : E →ᵃ[ℝ] N ⧸ Submodule.span ℝ (r '' A) :=
  (Submodule.mkQ _).toAffineMap.comp r

omit [FiniteDimensional ℝ E] [DecidableEq E] [FiniteDimensional ℝ N] in
theorem project_eq_zero {x : E} :
    project r A x = 0 ↔ r x ∈ Submodule.span ℝ (r '' A) := by
  simp [project]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The dimension of the quotient. -/
theorem finrank_project (hA : LinearIndependent ℝ fun v : A => r v) :
    finrank ℝ (N ⧸ Submodule.span ℝ (r '' A)) + A.card = finrank ℝ N := by
  rw [← Submodule.finrank_quotient_add_finrank (Submodule.span ℝ (r '' A)), add_right_inj,
    Set.image_eq_range]
  exact ((finrank_span_eq_card hA).trans (Fintype.card_coe A)).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ N] in
/-- Vectors that are independent together with those of `A` are independent modulo them. -/
theorem linearIndependent_project {s : Finset E} (hs : Disjoint A s)
    (h : LinearIndependent ℝ fun v : ↥(A ∪ s) => r v) :
    LinearIndependent ℝ fun v : s => project r A v := by
  rw [linearIndependent_iff_weights] at h ⊢
  intro c hc x hx
  have h₁ : ∑ v ∈ s, c v • r v ∈ Submodule.span ℝ (r '' A) := by
    rw [← Submodule.ker_mkQ (Submodule.span ℝ (r '' A)), LinearMap.mem_ker, map_sum, ← hc]
    exact sum_congr rfl fun v _ => map_smul _ _ _
  obtain ⟨d, hd⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 h₁
  have := h (fun v => if v ∈ A then - d v else c v) ?_ x (mem_union_right _ hx)
  · rwa [if_neg (disjoint_right.1 hs hx)] at this
  have h₂ : ∑ v ∈ A, (if v ∈ A then - d v else c v) • r v = -∑ v ∈ A, d v • r v := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun v hv => by rw [if_pos hv, neg_smul]
  rw [sum_union hs, h₂, hd, neg_add_eq_zero]
  exact sum_congr rfl fun v hv => by rw [if_neg (disjoint_right.1 hs hv)]

omit [FiniteDimensional ℝ E] in
/-- The link of a simplex of a fan is a fan around it. -/
theorem IsFan.link (hL : IsFan r L) (hA : ∃ s ∈ L.support, A ⊆ s) :
    IsFan (project r A) (link A L) where
  bd_eq_zero := by rw [bd_link, hL.bd_eq_zero, map_zero]
  card_eq s hs := by
    obtain ⟨t, ht, hAt⟩ := hA
    have h₁ := finrank_project (r := r) (A := A) ((hL.linearIndependent t ht).comp
      (Set.inclusion hAt) (Set.inclusion_injective hAt))
    have h₂ := hL.card_eq _ (mem_support_link.1 hs).2
    rw [card_union_of_disjoint (mem_support_link.1 hs).1] at h₂
    omega
  linearIndependent s hs := linearIndependent_project (mem_support_link.1 hs).1
    (hL.linearIndependent _ (mem_support_link.1 hs).2)
  opposite s hs t ht v hv u hu hvu hne := by
    rw [mem_support_link] at hs ht
    have hvA : v ∉ A := disjoint_right.1 hs.1 hv
    have huA : u ∉ A := disjoint_right.1 ht.1 hu
    obtain ⟨φ, h₁, h₂, h₃⟩ := hL.opposite _ hs.2 _ ht.2 v (mem_union_right _ hv) u
      (mem_union_right _ hu) (by rw [erase_union_distrib, erase_union_distrib, hvu,
        erase_eq_of_notMem hvA, erase_eq_of_notMem huA]) hne
    refine ⟨(Submodule.span ℝ (r '' A)).liftQ φ (Submodule.span_le.2 ?_), fun x hx => ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact h₁ x (mem_erase.2 ⟨fun h => hvA (h ▸ hx), mem_union_left _ hx⟩)
    · exact h₁ x (mem_erase.2 ⟨(mem_erase.1 hx).1, mem_union_right _ (mem_of_mem_erase hx)⟩)
    · exact h₂
    · exact h₃

/-- The simplices of a join of chains whose vertices are told apart by `p`. -/
theorem mem_support_join_iff {V : Type*} [DecidableEq V] {x y : Chain V} (p : V → Prop)
    (hx : ∀ t ∈ x.support, ∀ v ∈ t, p v) (hy : ∀ t ∈ y.support, ∀ v ∈ t, ¬p v) {s : Finset V} :
    s ∈ (join x y).support ↔ ∃ t ∈ x.support, ∃ u ∈ y.support, t ∪ u = s := by
  classical
  refine ⟨fun h => ?_, fun ⟨t, ht, u, hu, h⟩ => h ▸ union_mem_support_join p hx hy ht hu⟩
  obtain ⟨h₁, h₂⟩ := (mem_support_join p hx hy).1 h
  exact ⟨_, h₁, _, h₂, filter_union_filter_not_eq p s⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] [FiniteDimensional ℝ N] in
theorem map_add_sum_smul (g : E →ᵃ[ℝ] N) (w₀ : E) (A : Finset E) (α : E → ℝ) :
    g (w₀ + ∑ v ∈ A, α v • (v - w₀)) = g w₀ + ∑ v ∈ A, α v • (g v - g w₀) := by
  have h := g.map_vadd w₀ (∑ v ∈ A, α v • (v - w₀))
  rw [vadd_eq_add, add_comm] at h
  rw [h, vadd_eq_add, add_comm, map_sum]
  congr 1
  exact sum_congr rfl fun v _ => by rw [map_smul, ← vsub_eq_sub, g.linearMap_vsub, vsub_eq_sub]

omit [FiniteDimensional ℝ E] in
/-- The join of a convex ball and a simplex `A` is a convex ball.  Its centre is moved a little
towards the vertices of `A`. -/
theorem IsConvexBall.join_simplex {w₀ : E} {C : Chain E} (hC : IsConvexBall r w₀ C)
    (hA : LinearIndependent ℝ fun v : A => r v) {α : E → ℝ} (hα : ∀ v ∈ A, 0 < α v)
    (hα' : ∑ v ∈ A, α v < 1) :
    IsConvexBall (project r A) (w₀ + ∑ v ∈ A, α v • (v - w₀)) (join C (simplex A)) := by
  classical
  have hA0 : ∀ v ∈ A, ¬r v = 0 := fun v hv => hA.ne_zero ⟨v, hv⟩
  have hs₁ : ∀ t ∈ (simplex A).support, t = A := fun t ht => by
    rwa [Finsupp.support_single _ one_ne_zero, mem_singleton] at ht
  have hsupp : ∀ s ∈ (join C (simplex A)).support, ∃ F ∈ C.support, F ∪ A = s := fun s hs => by
    obtain ⟨F, hF, t, ht, h⟩ := (mem_support_join_iff (r · = 0) hC.map_eq_zero
      fun t ht v hv => hA0 v (hs₁ t ht ▸ hv)).1 hs
    exact ⟨F, hF, hs₁ t ht ▸ h⟩
  have hdisj : ∀ F ∈ C.support, Disjoint F A := fun F hF => disjoint_left.2 fun x hx hxA =>
    hA0 x hxA (hC.map_eq_zero F hF x hx)
  have hval : ∀ f : E →ᵃ[ℝ] ℝ, (∀ v ∈ A, f v = 0) →
      f (w₀ + ∑ v ∈ A, α v • (v - w₀)) = (1 - ∑ v ∈ A, α v) * f w₀ := fun f hf => by
    rw [map_add_sum_smul, sub_mul, one_mul, sum_mul, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun v hv => by rw [hf v hv, zero_sub, smul_eq_mul, mul_neg]
  refine ⟨?_, fun s hs x hx => ?_, fun s hs => ?_, fun s hs => ?_, ?_, fun s hs => ?_⟩
  · rw [project_eq_zero, map_add_sum_smul, hC.map_center, zero_add]
    exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _
      (by rw [sub_zero]; exact Submodule.subset_span ⟨v, hv, rfl⟩)
  · obtain ⟨F, hF, rfl⟩ := hsupp s hs
    rw [project_eq_zero]
    rcases mem_union.1 hx with hx | hx
    · rw [hC.map_eq_zero F hF x hx]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨x, hx, rfl⟩
  · obtain ⟨F, hF, rfl⟩ := hsupp s hs
    have h₁ := hC.card_eq F hF
    have h₂ := finrank_project hA
    rw [card_union_of_disjoint (hdisj F hF)]
    omega
  · obtain ⟨F, hF, rfl⟩ := hsupp s hs
    exact affineIndependent_union (hC.map_eq_zero F hF) (hC.affineIndependent F hF) hA
  · obtain ⟨h, hh⟩ := hC.convex
    refine ⟨fun x => if r x = 0 then h x else 0, fun s hs => ?_⟩
    obtain ⟨F, hF, rfl⟩ := hsupp s hs
    obtain ⟨a, ha, ha'⟩ := hh F hF
    obtain ⟨ψ, hψ⟩ := exists_dual_eq hA a
    refine ⟨a - ψ.toAffineMap.comp r, fun x hx => ?_, fun s' hs' x hx hxs => ?_⟩
    · rcases mem_union.1 hx with hx | hx
      · simp [hC.map_eq_zero F hF x hx, ha x hx]
      · simp [hA0 x hx, hψ x hx]
    · obtain ⟨F', hF', rfl⟩ := hsupp s' hs'
      rcases mem_union.1 hx with hx | hx
      · simpa [hC.map_eq_zero F' hF' x hx] using
          ha' F' hF' x hx fun h => hxs (mem_union_left _ h)
      · exact (hxs (mem_union_right _ hx)).elim
  · rw [bd_join] at hs
    rcases mem_union.1 (Finsupp.support_add hs) with hs | hs
    · have hbd : ∀ t ∈ (bd C).support, ∀ v ∈ t, r v = 0 := fun t ht v hv => by
        obtain ⟨F, hF, q, -, rfl⟩ := exists_of_mem_support_bd ht
        exact hC.map_eq_zero F hF v (mem_of_mem_erase hv)
      obtain ⟨s', hs', t, ht, rfl⟩ := (mem_support_join_iff (r · = 0) hbd
        fun t ht v hv => hA0 v (hs₁ t ht ▸ hv)).1 hs
      obtain rfl := hs₁ t ht
      obtain ⟨φ, h₁, h₂, h₃⟩ := hC.wall s' hs'
      obtain ⟨ψ, hψ⟩ := exists_dual_eq hA φ
      have hφ : ∀ v ∈ t, (φ - ψ.toAffineMap.comp r) v = 0 := fun v hv => by simp [hψ v hv]
      refine ⟨φ - ψ.toAffineMap.comp r, fun x hx => ?_, ?_, fun s hs x hx => ?_⟩
      · rcases mem_union.1 hx with hx | hx
        exacts [by simp [hbd s' hs' x hx, h₁ x hx], hφ x hx]
      · rw [hval _ hφ]
        refine mul_pos (sub_pos.2 hα') ?_
        simpa [hC.map_center] using h₂
      · obtain ⟨F, hF, rfl⟩ := hsupp s hs
        rcases mem_union.1 hx with hx | hx
        · have hx0 := hC.map_eq_zero F hF x hx
          have h₄ : (φ - ψ.toAffineMap.comp r) x = φ x := by simp [hx0]
          rw [h₄]
          refine ⟨(h₃ F hF x hx).1, fun h => (h₃ F hF x hx).2 ?_⟩
          have h₅ := congrArg (filter (r · = 0)) h
          rwa [filter_erase, filter_union, filter_union, filter_false_of_mem hA0, union_empty,
            union_empty, filter_true_of_mem (hC.map_eq_zero F hF),
            filter_true_of_mem (hbd s' hs')] at h₅
        · exact ⟨(hφ x hx).ge, fun h => (notMem_erase x (F ∪ t) (h ▸ mem_union_right _ hx)).elim⟩
    · obtain ⟨F₀, hF₀, t, ht, rfl⟩ := (mem_support_join_iff (r · = 0) hC.map_eq_zero
        fun t ht v hv => by
          obtain ⟨A', hA', q, -, rfl⟩ := exists_of_mem_support_bd ht
          exact hA0 v (hs₁ A' hA' ▸ mem_of_mem_erase hv)).1 hs
      obtain ⟨A', hA', q, hq, rfl⟩ := exists_of_mem_support_bd ht
      obtain rfl := hs₁ A' hA'
      obtain ⟨ψ, hψ⟩ := exists_dual_eq hA fun v => if v = q then 1 else 0
      have hq₀ : q ∉ F₀ ∪ A'.erase q := fun h => (mem_union.1 h).elim
        (fun h => disjoint_left.1 (hdisj F₀ hF₀) h hq) (notMem_erase q A')
      refine ⟨ψ.toAffineMap.comp r, fun x hx => ?_, ?_, fun s hs x hx => ?_⟩
      · rcases mem_union.1 hx with hx | hx
        · simp [hC.map_eq_zero F₀ hF₀ x hx]
        · simp [hψ x (mem_of_mem_erase hx), (mem_erase.1 hx).1]
      · rw [map_add_sum_smul]
        simp only [AffineMap.comp_apply, LinearMap.coe_toAffineMap, hC.map_center, map_zero,
          sub_zero, zero_add]
        rw [sum_congr rfl fun v hv => by rw [hψ v hv]]
        simpa [hq] using hα q hq
      · obtain ⟨F, hF, rfl⟩ := hsupp s hs
        have h₄ : (F ∪ A').erase x = F₀ ∪ A'.erase q → x = q := fun h => by
          by_contra hne
          exact hq₀ (h ▸ mem_erase.2 ⟨Ne.symm hne, mem_union_right _ hq⟩)
        rcases mem_union.1 hx with hx | hx
        · refine ⟨by simp [hC.map_eq_zero F hF x hx], fun h => ?_⟩
          exact (disjoint_left.1 (hdisj F hF) hx (h₄ h ▸ hq)).elim
        · have h₅ : (ψ.toAffineMap.comp r) x = if x = q then 1 else 0 := hψ x hx
          rw [h₅]
          exact ⟨by split_ifs <;> norm_num, fun h => by rw [if_pos (h₄ h)]; exact one_pos⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ N] in
/-- The cone over the boundary of a convex ball from its centre is a convex ball. -/
theorem IsConvexBall.cone {w₀ : E} {C : Chain E} (hC : IsConvexBall r w₀ C)
    (hw : ∀ F ∈ C.support, w₀ ∉ F) : IsConvexBall r w₀ (join (simplex {w₀}) (bd C)) := by
  classical
  have hwbd : ∀ s ∈ (bd C).support, w₀ ∉ s := fun s hs => by
    obtain ⟨F, hF, q, -, rfl⟩ := exists_of_mem_support_bd hs
    exact fun h => hw F hF (mem_of_mem_erase h)
  have hs₁ : ∀ t ∈ (simplex {w₀}).support, t = {w₀} := fun t ht => by
    rwa [Finsupp.support_single _ one_ne_zero, mem_singleton] at ht
  have hsupp : ∀ s ∈ (join (simplex {w₀}) (bd C)).support, ∃ t ∈ (bd C).support,
      insert w₀ t = s := fun s hs => by
    obtain ⟨u, hu, t, ht, h⟩ := (mem_support_join_iff (· = w₀)
      (fun u hu v hv => mem_singleton.1 (hs₁ u hu ▸ hv))
      fun t ht v hv h => hwbd t ht (h ▸ hv)).1 hs
    exact ⟨t, ht, by rw [← h, hs₁ u hu, insert_eq]⟩
  obtain ⟨h, hh⟩ := hC.convex
  choose! a ha ha' using hh
  choose! φ hφ hφw hφC using hC.wall
  have hF : ∀ s ∈ (bd C).support, ∃ F ∈ C.support, ∃ q ∈ F, F.erase q = s := fun s hs =>
    exists_of_mem_support_bd hs
  choose! F hFC q hq hFq using hF
  refine ⟨hC.map_center, fun s hs x hx => ?_, fun s hs => ?_, fun s hs => ?_, ?_, fun s hs => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hsupp s hs
    rcases mem_insert.1 hx with rfl | hx
    · exact hC.map_center
    · exact hC.map_eq_zero _ (hFC t ht) x (mem_of_mem_erase (hFq t ht ▸ hx))
  · obtain ⟨t, ht, rfl⟩ := hsupp s hs
    rw [card_insert_of_notMem (hwbd t ht), ← hFq t ht, card_erase_add_one (hq t ht)]
    exact hC.card_eq _ (hFC t ht)
  · obtain ⟨t, ht, rfl⟩ := hsupp s hs
    refine affineIndependent_insert ?_ fun h => ?_
    · rw [← hFq t ht]
      exact (hC.affineIndependent _ (hFC t ht)).mono (erase_subset _ _)
    · obtain ⟨β, -, -, hβ⟩ := exists_coord h
      obtain ⟨v, hv⟩ := (affineSpan_nonempty ℝ).1 ⟨w₀, h⟩
      have := hβ v hv (φ t) fun x hx => hφ t ht x (mem_of_mem_erase hx)
      rw [hφ t ht v hv, mul_zero] at this
      exact (hφw t ht).ne' this
  · have hK : ∀ᶠ K : ℝ in atTop, ∀ s ∈ (bd C).support, ∀ F' ∈ C.support, ∀ x ∈ F', x ∉ s →
        a (F s) x - (K + a (F s) w₀) / φ s w₀ * φ s x < h x := by
      refine (eventually_all_finset _).2 fun s hs => (eventually_all_finset _).2 fun F' hF' =>
        (eventually_all_finset _).2 fun x hx => eventually_imp_distrib_left.2 fun hxs => ?_
      rcases (hφC s hs F' hF' x hx).1.eq_or_lt with h₀ | h₀
      · refine .of_forall fun K => ?_
        rw [← h₀, mul_zero, sub_zero]
        refine ha' _ (hFC s hs) F' hF' x hx fun hxF => ?_
        have hxq : x = q s := by
          by_contra hne
          exact hxs (hFq s hs ▸ mem_erase.2 ⟨hne, hxF⟩)
        exact ((hφC s hs _ (hFC s hs) x hxF).2 (hxq ▸ hFq s hs)).ne h₀
      · have h₁ := ((tendsto_atTop_add_const_right _ (a (F s) w₀) tendsto_id).atTop_div_const
          (hφw s hs)).atTop_mul_const h₀
        filter_upwards [h₁.eventually_gt_atTop (a (F s) x - h x)] with K hK
        simp only [id] at hK
        linarith
    obtain ⟨K, hK⟩ := hK.exists
    refine ⟨fun x => if x = w₀ then -K else h x, fun s hs => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hsupp s hs
    refine ⟨a (F t) - ((K + a (F t) w₀) / φ t w₀) • φ t, fun x hx => ?_, fun s' hs' x hx hxs => ?_⟩
    · rcases mem_insert.1 hx with rfl | hx
      · simp [div_mul_cancel₀ _ (hφw t ht).ne']
      · have h₁ : x ≠ w₀ := fun h => hwbd t ht (h ▸ hx)
        simp [h₁, hφ t ht x hx, ha _ (hFC t ht) x (mem_of_mem_erase (hFq t ht ▸ hx))]
    · obtain ⟨t', ht', rfl⟩ := hsupp s' hs'
      have h₁ : x ≠ w₀ := fun h => hxs (h ▸ mem_insert_self _ _)
      simpa [h₁] using hK t ht _ (hFC t' ht') x
        (mem_of_mem_erase (hFq t' ht' ▸ (mem_insert.1 hx).resolve_left h₁))
        fun h => hxs (mem_insert_of_mem h)
  · rw [bd_cone, bd_bd, map_zero, add_zero] at hs
    refine ⟨φ s, hφ s hs, hφw s hs, fun G hG x hx => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hsupp G hG
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨(hφw s hs).le, fun _ => hφw s hs⟩
    · refine ⟨(hφC s hs _ (hFC t ht) x (mem_of_mem_erase (hFq t ht ▸ hx))).1, fun h => ?_⟩
      exact (hwbd s hs (h ▸ mem_erase.2 ⟨fun h => hwbd t ht (h ▸ hx), mem_insert_self _ _⟩)).elim

end

end DefectTQFT.Linear
