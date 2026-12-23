/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Basic

/-!
# Linear Pachner moves keep embedded complexes

A complex is embedded when convex weights on the vertices of a simplex are determined by their
point.  A linear Pachner move keeps this, and the set that the simplices cover.

* `DefectTQFT.Linear.IsEmbedded`: embedded complexes of top dimension.
* `DefectTQFT.Linear.IsMove.isEmbedded`, `DefectTQFT.Linear.IsMove.carrier_eq`: moves.
* `DefectTQFT.Linear.affineIndependent_of_injOn`: their simplices are affinely independent.
* `DefectTQFT.Linear.IsEmbedded.exists_wall`: two of them with a common wall are on different sides.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

noncomputable section

section Weights

variable {V E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The total weight. -/
def mass : (V →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun _ => 1

/-- The point with given weights. -/
def point : (E →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ id

theorem mass_eq_sum {Q : Finset V} {x : V →₀ ℝ} (h : x.support ⊆ Q) : mass x = ∑ q ∈ Q, x q := by
  rw [mass, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h _ (by simp)]
  simp

theorem point_eq_sum {Q : Finset E} {x : E →₀ ℝ} (h : x.support ⊆ Q) :
    point x = ∑ q ∈ Q, x q • q := by
  rw [point, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h _ (by simp)]
  rfl

/-- Convex weights on the vertices of simplices of `T`. -/
def weights (T : Chain V) : Set (V →₀ ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ mass x = 1 ∧ ∃ F ∈ T.support, x.support ⊆ F}

/-- The simplices of `T` have top dimension and are those of an embedded complex. -/
structure IsEmbedded (T : Chain E) : Prop where
  card_eq : ∀ F ∈ T.support, F.card = finrank ℝ E + 1
  injOn : Set.InjOn point (weights T)

/-- The weights `f` on the set `Q`. -/
def weigh (Q : Finset V) (f : V → ℝ) : V →₀ ℝ := ∑ q ∈ Q, Finsupp.single q (f q)

theorem weigh_apply_of_mem {Q : Finset V} (f : V → ℝ) {v : V} (hv : v ∈ Q) :
    weigh Q f v = f v := by
  classical
  rw [weigh, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, sum_ite_eq', if_pos hv]

theorem weigh_apply_of_notMem {Q : Finset V} (f : V → ℝ) {v : V} (hv : v ∉ Q) :
    weigh Q f v = 0 := by
  classical
  rw [weigh, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, sum_ite_eq', if_neg hv]

theorem support_weigh (Q : Finset V) (f : V → ℝ) : (weigh Q f).support ⊆ Q := fun v hv => by
  by_contra h
  exact Finsupp.mem_support_iff.1 hv (weigh_apply_of_notMem f h)

theorem mass_weigh (Q : Finset V) (f : V → ℝ) : mass (weigh Q f) = ∑ q ∈ Q, f q := by
  rw [mass_eq_sum (support_weigh Q f)]
  exact sum_congr rfl fun q hq => weigh_apply_of_mem f hq

theorem point_weigh (Q : Finset E) (f : E → ℝ) : point (weigh Q f) = ∑ q ∈ Q, f q • q := by
  rw [point_eq_sum (support_weigh Q f)]
  exact sum_congr rfl fun q hq => by rw [weigh_apply_of_mem f hq]

theorem weigh_mem_weights {T : Chain V} {F : Finset V} (hF : F ∈ T.support) {f : V → ℝ}
    (hf : ∀ v ∈ F, 0 ≤ f v) (h₁ : ∑ v ∈ F, f v = 1) : weigh F f ∈ weights T := by
  refine ⟨fun v => ?_, (mass_weigh F f).trans h₁, F, hF, support_weigh F f⟩
  by_cases hv : v ∈ F
  · rw [weigh_apply_of_mem f hv]
    exact hf v hv
  · rw [weigh_apply_of_notMem f hv]

/-- Positive numbers stay positive when they are moved a little towards others. -/
theorem exists_forall_pos (Q : Finset V) {f : V → ℝ} (g : V → ℝ) (hf : ∀ q ∈ Q, 0 < f q) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ q ∈ Q, 0 < (1 - ε) * f q + ε * g q := by
  have h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ Q, 0 < (1 - ε) * f q + ε * g q := by
    refine (eventually_all_finset Q).2 fun q hq => ?_
    have h₂ : Continuous fun ε : ℝ => (1 - ε) * f q + ε * g q := by fun_prop
    exact (h₂.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_const_lt
      (by simpa using hf q hq)
  obtain ⟨ε, h₁, h₂, h₃⟩ := (h₁.and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨ε, h₂, h₃, h₁⟩

end Weights

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

namespace IsCircuit

variable {Q : Finset E} {c : E → ℝ}

theorem mass_weigh (h : IsCircuit Q c) : mass (weigh Q c) = 0 :=
  (Linear.mass_weigh Q c).trans h.sum_eq_zero

theorem point_weigh (h : IsCircuit Q c) : point (weigh Q c) = 0 :=
  (Linear.point_weigh Q c).trans h.sum_smul_eq_zero

theorem mass_sub (h : IsCircuit Q c) (x : E →₀ ℝ) (t : ℝ) : mass (x - t • weigh Q c) = mass x := by
  rw [map_sub, map_smul, h.mass_weigh, smul_zero, sub_zero]

theorem point_sub (h : IsCircuit Q c) (x : E →₀ ℝ) (t : ℝ) :
    point (x - t • weigh Q c) = point x := by
  rw [map_sub, map_smul, h.point_weigh, smul_zero, sub_zero]

omit [AddCommGroup E] [Module ℝ E] in
theorem support_sub {x : E →₀ ℝ} (hx : x.support ⊆ Q) (t : ℝ) :
    (x - t • weigh Q c).support ⊆ Q :=
  Finsupp.support_sub.trans (union_subset hx (Finsupp.support_smul.trans (support_weigh Q c)))

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
theorem sub_apply {q : E} (hq : q ∈ Q) (x : E →₀ ℝ) (t : ℝ) :
    (x - t • weigh Q c) q = x q - t * c q := by
  rw [Finsupp.sub_apply, Finsupp.smul_apply, weigh_apply_of_mem c hq, smul_eq_mul]

theorem nonempty (h : IsCircuit Q c) : Q.Nonempty := card_pos.1 (by rw [h.card_eq]; omega)

/-- Two combinations of the points that give one point differ by a multiple of the relation. -/
theorem exists_eq_sub (h : IsCircuit Q c) {x y : E →₀ ℝ} (hx : x.support ⊆ Q) (hy : y.support ⊆ Q)
    (hm : mass x = mass y) (hp : point x = point y) : ∃ t : ℝ, y = x - t • weigh Q c := by
  obtain ⟨q, hq⟩ := h.nonempty
  refine ⟨(x q - y q) / c q, ?_⟩
  set d := x - ((x q - y q) / c q) • weigh Q c - y with hd
  have hdq : d q = 0 := by
    rw [hd, Finsupp.sub_apply, sub_apply hq, div_mul_cancel₀ _ (h.ne_zero q hq), sub_sub_cancel,
      sub_self]
  have hd' : d.support ⊆ Q.erase q := fun v hv =>
    mem_erase.2 ⟨fun e => Finsupp.mem_support_iff.1 hv (e ▸ hdq),
      (Finsupp.support_sub.trans (union_subset (support_sub hx _) hy)) hv⟩
  have key : ∀ v ∈ Q.erase q, d v = 0 := by
    refine (h.affineIndependent q hq).eq_zero_of_sum_eq_zero_subtype ?_ ?_
    · rw [← mass_eq_sum hd', hd, map_sub, h.mass_sub, hm, sub_self]
    · rw [← point_eq_sum hd', hd, map_sub, h.point_sub, hp, sub_self]
  refine (sub_eq_zero.1 (Finsupp.ext fun v => ?_)).symm
  by_contra hv
  exact hv (key v (hd' (Finsupp.mem_support_iff.2 hv)))

/-- Along the relation, nonnegative weights reach such without one of the points with positive
coefficient. -/
theorem exists_sub (h : IsCircuit Q c) {x : E →₀ ℝ} (hx : x.support ⊆ Q) (h₀ : ∀ v, 0 ≤ x v) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ v, 0 ≤ (x - t • weigh Q c) v) ∧
      ∃ p ∈ Q, 0 < c p ∧ (x - t • weigh Q c).support ⊆ Q.erase p := by
  have hne : (Q.filter fun q => 0 < c q).Nonempty := by
    obtain ⟨q, hq⟩ := h.nonempty
    obtain ⟨p, hp, hc⟩ := exists_pos_of_sum_zero_of_exists_nonzero _ h.sum_eq_zero
      ⟨q, hq, h.ne_zero q hq⟩
    exact ⟨p, mem_filter.2 ⟨hp, hc⟩⟩
  obtain ⟨p, hp, hmin⟩ := exists_min_image _ (fun q => x q / c q) hne
  obtain ⟨hpQ, hcp⟩ := mem_filter.1 hp
  have ht : 0 ≤ x p / c p := div_nonneg (h₀ p) hcp.le
  refine ⟨x p / c p, ht, fun v => ?_, p, hpQ, hcp, fun v hv => mem_erase.2 ⟨fun e => ?_,
    support_sub hx _ hv⟩⟩
  · by_cases hv : v ∈ Q
    · rw [sub_apply hv, sub_nonneg]
      rcases lt_or_ge 0 (c v) with hc | hc
      · rw [← le_div_iff₀ hc]
        exact hmin v (mem_filter.2 ⟨hv, hc⟩)
      · exact (mul_nonpos_of_nonneg_of_nonpos ht hc).trans (h₀ v)
    · rw [Finsupp.notMem_support_iff.1 fun h' => hv (support_sub hx _ h')]
  · refine Finsupp.mem_support_iff.1 hv ?_
    rw [e, sub_apply hpQ, div_mul_cancel₀ _ hcp.ne', sub_self]

/-- The points span the space. -/
theorem exists_point_eq [FiniteDimensional ℝ E] (h : IsCircuit Q c) (b : E) :
    ∃ x : E →₀ ℝ, x.support ⊆ Q ∧ mass x = 1 ∧ point x = b := by
  obtain ⟨p, hp⟩ := h.nonempty
  have hb : b ∈ affineSpan ℝ (Set.range ((↑) : Q.erase p → E)) := by
    rw [(h.affineIndependent p hp).affineSpan_eq_top_iff_card_eq_finrank_add_one.2]
    · exact AffineSubspace.mem_top ..
    · rw [Fintype.card_coe, card_erase_of_mem hp, h.card_eq]
      rfl
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hb
  refine ⟨∑ v : Q.erase p, Finsupp.single (v : E) (w v), fun v hv => ?_, ?_, ?_⟩
  · obtain ⟨u, -, hu⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hv)
    rw [mem_singleton.1 (Finsupp.support_single_subset hu)]
    exact mem_of_mem_erase u.2
  · rw [map_sum, ← hw]
    exact sum_congr rfl fun v _ => by simp [mass]
  · rw [map_sum, Finset.affineCombination_eq_linear_combination _ _ _ hw]
    exact sum_congr rfl fun v _ => by simp [point]

variable {T : Chain E}

/-- The simplices after a move. -/
theorem mem_support_iff (hc : IsCircuit Q c)
    (hQ : ∀ q ∈ Q, T (Q.erase q) = if 0 < c q then 1 else 0) {F : Finset E} :
    F ∈ (T + bd (simplex Q)).support ↔
      (F ∈ T.support ∧ ∀ q ∈ Q, Q.erase q ≠ F) ∨ ∃ q ∈ Q, c q < 0 ∧ Q.erase q = F := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, bd_simplex_apply, Finsupp.mem_support_iff]
  by_cases h : ∃ q ∈ Q, Q.erase q = F
  · rw [if_pos h]
    obtain ⟨q, hq, rfl⟩ := h
    have h₁ : ¬∀ r ∈ Q, Q.erase r ≠ Q.erase q := fun h' => h' q hq rfl
    have h₂ : (∃ r ∈ Q, c r < 0 ∧ Q.erase r = Q.erase q) ↔ c q < 0 :=
      ⟨fun ⟨r, hr, hcr, e⟩ => erase_injOn Q hr hq e ▸ hcr, fun h' => ⟨q, hq, h', rfl⟩⟩
    rw [h₂, hQ q hq]
    rcases (hc.ne_zero q hq).lt_or_gt with h | h
    · simp [h, h.not_gt]
    · simp only [h, h.not_gt, h₁, if_true, and_false, or_false, iff_false, not_not]
      decide
  · rw [if_neg h, add_zero]
    push Not at h
    exact ⟨fun h' => .inl ⟨h', h⟩, fun h' => h'.elim And.left fun ⟨q, hq, _, e⟩ => (h q hq e).elim⟩

/-- Along the relation, convex weights on the points reach a simplex on the first side. -/
theorem exists_mem_weights (hc : IsCircuit Q c)
    (hQ : ∀ q ∈ Q, T (Q.erase q) = if 0 < c q then 1 else 0) {x : E →₀ ℝ} (h₀ : ∀ v, 0 ≤ x v)
    (h₁ : mass x = 1) (hx : x.support ⊆ Q) :
    ∃ t : ℝ, 0 ≤ t ∧ x - t • weigh Q c ∈ weights T ∧
      ∃ p ∈ Q, (x - t • weigh Q c).support ⊆ Q.erase p := by
  obtain ⟨t, ht, h', p, hp, hcp, hs⟩ := hc.exists_sub hx h₀
  refine ⟨t, ht, ⟨h', (hc.mass_sub x t).trans h₁, Q.erase p, ?_, hs⟩, p, hp, hs⟩
  rw [Finsupp.mem_support_iff, hQ p hp, if_pos hcp]
  exact one_ne_zero

/-- Convex weights on the points and on a simplex that is no side of `Q` have one point only if they
are equal. -/
theorem eq_of_point_eq [FiniteDimensional ℝ E] (hc : IsCircuit Q c)
    (hQ : ∀ q ∈ Q, T (Q.erase q) = if 0 < c q then 1 else 0) (hT : IsEmbedded T) {x y : E →₀ ℝ}
    (hx₀ : ∀ v, 0 ≤ x v) (hx₁ : mass x = 1) (hxQ : x.support ⊆ Q) (hy₀ : ∀ v, 0 ≤ y v)
    (hy₁ : mass y = 1) {S : Finset E} (hS : S ∈ T.support) (hSQ : ∀ q ∈ Q, Q.erase q ≠ S)
    (hyS : y.support ⊆ S) (hxy : point x = point y) : x = y := by
  obtain ⟨t, ht, hxt, -⟩ := hc.exists_mem_weights hQ hx₀ hx₁ hxQ
  have e : x - t • weigh Q c = y :=
    hT.injOn hxt ⟨hy₀, hy₁, S, hS, hyS⟩ ((hc.point_sub x t).trans hxy)
  rcases ht.eq_or_lt with rfl | ht
  · rw [← e, zero_smul, sub_zero]
  exfalso
  -- the point lies inside the convex hull of `Q`
  set w := x - (t / 2) • weigh Q c with hw
  have hwQ : w.support ⊆ Q := support_sub hxQ _
  have hpos : ∀ q ∈ Q, 0 < w q := by
    intro q hq
    have h₁ : x q - t * c q = y q := by rw [← e, sub_apply hq]
    rw [hw, sub_apply hq]
    rcases (hc.ne_zero q hq).lt_or_gt with h | h
    · nlinarith [hx₀ q]
    · nlinarith [hy₀ q]
  -- the barycentre of `S`
  have hS₀ : 0 < (S.card : ℝ)⁻¹ := by
    rw [hT.card_eq S hS]
    positivity
  set z := weigh S fun _ => (S.card : ℝ)⁻¹
  have hz : z ∈ weights T := by
    refine weigh_mem_weights hS (fun _ _ => hS₀.le) ?_
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 hS₀).ne']
  obtain ⟨β, hβQ, hβ₁, hβ⟩ := hc.exists_point_eq (point z)
  obtain ⟨ε, hε₀, hε₁, hε⟩ := exists_forall_pos Q β hpos
  have hu₀ : ∀ v, 0 ≤ ((1 - ε) • w + ε • β) v := by
    intro v
    by_cases hv : v ∈ Q
    · exact (hε v hv).le
    · have h₁ : w v = 0 := Finsupp.notMem_support_iff.1 fun h' => hv (hwQ h')
      have h₂ : β v = 0 := Finsupp.notMem_support_iff.1 fun h' => hv (hβQ h')
      rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h₁, h₂]
      simp
  obtain ⟨s, -, hs, p, hp, hsp⟩ := hc.exists_mem_weights hQ hu₀
    (by rw [map_add, map_smul, map_smul, hc.mass_sub, hx₁, hβ₁]; simp)
    (Finsupp.support_add.trans
      (union_subset (Finsupp.support_smul.trans hwQ) (Finsupp.support_smul.trans hβQ)))
  have hv₀ : ∀ r, 0 ≤ (1 - ε) * y r := fun r => mul_nonneg (by linarith) (hy₀ r)
  have huv : (1 - ε) • w + ε • β - s • weigh Q c = (1 - ε) • y + ε • z := by
    refine hT.injOn hs ⟨fun r => add_nonneg (hv₀ r) (mul_nonneg hε₀.le (hz.1 r)), ?_, S, hS,
      Finsupp.support_add.trans (union_subset (Finsupp.support_smul.trans hyS)
        (Finsupp.support_smul.trans (support_weigh _ _)))⟩ ?_
    · rw [map_add, map_smul, map_smul, hy₁, hz.2.1]
      simp
    · rw [hc.point_sub, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hβ, hc.point_sub,
        hxy]
  have hsub : S ⊆ Q.erase p := fun r hr => hsp <| by
    rw [huv, Finsupp.mem_support_iff]
    refine ne_of_gt (add_pos_of_nonneg_of_pos (hv₀ r) (mul_pos hε₀ ?_))
    rw [weigh_apply_of_mem _ hr]
    exact hS₀
  refine hSQ p hp (eq_of_subset_of_card_le hsub ?_).symm
  rw [card_erase_of_mem hp, hc.card_eq, hT.card_eq S hS]
  omega

end IsCircuit

variable {Y : Set (Finset E)} {T T' : Chain E}

private theorem carrier_subset (h : IsMove Y T T') : point '' weights T' ⊆ point '' weights T := by
  obtain ⟨Q, c, hc, hQ, rfl⟩ := h
  rintro _ ⟨x, ⟨h₀, h₁, F, hF, hx⟩, rfl⟩
  rcases (hc.mem_support_iff fun q hq => (hQ q hq).2).1 hF with hF | ⟨q, _, _, rfl⟩
  · exact ⟨x, ⟨h₀, h₁, F, hF.1, hx⟩, rfl⟩
  · obtain ⟨t, _, ht, _⟩ := hc.exists_mem_weights (fun q hq => (hQ q hq).2) h₀ h₁
      (hx.trans (erase_subset _ _))
    exact ⟨_, ht, hc.point_sub x t⟩

/-- A move does not change the carrier of a complex. -/
theorem IsMove.carrier_eq (h : IsMove Y T T') : point '' weights T' = point '' weights T :=
  (carrier_subset h).antisymm (carrier_subset h.symm)

/-- A move keeps embedded complexes. -/
theorem IsMove.isEmbedded [FiniteDimensional ℝ E] (h : IsMove Y T T') (hT : IsEmbedded T) :
    IsEmbedded T' := by
  obtain ⟨Q, c, hc, hQ, rfl⟩ := h
  have hQ' : ∀ q ∈ Q, T (Q.erase q) = if 0 < c q then 1 else 0 := fun q hq => (hQ q hq).2
  refine ⟨fun F hF => ?_, ?_⟩
  · rcases (hc.mem_support_iff hQ').1 hF with hF | ⟨q, hq, _, rfl⟩
    · exact hT.card_eq F hF.1
    · rw [card_erase_of_mem hq, hc.card_eq]
      rfl
  · rintro x ⟨hx₀, hx₁, F, hF, hxF⟩ y ⟨hy₀, hy₁, G, hG, hyG⟩ hxy
    rcases (hc.mem_support_iff hQ').1 hF with hF | ⟨q, hq, hcq, rfl⟩ <;>
      rcases (hc.mem_support_iff hQ').1 hG with hG | ⟨r, hr, hcr, rfl⟩
    · exact hT.injOn ⟨hx₀, hx₁, F, hF.1, hxF⟩ ⟨hy₀, hy₁, G, hG.1, hyG⟩ hxy
    · exact (hc.eq_of_point_eq hQ' hT hy₀ hy₁ (hyG.trans (erase_subset _ _)) hx₀ hx₁ hF.1 hF.2 hxF
        hxy.symm).symm
    · exact hc.eq_of_point_eq hQ' hT hx₀ hx₁ (hxF.trans (erase_subset _ _)) hy₀ hy₁ hG.1 hG.2 hyG
        hxy
    · obtain ⟨t, rfl⟩ := hc.exists_eq_sub (hxF.trans (erase_subset _ _))
        (hyG.trans (erase_subset _ _)) (hx₁.trans hy₁.symm) hxy
      have h₁ : x q = 0 := Finsupp.notMem_support_iff.1 fun h => notMem_erase q Q (hxF h)
      have h₂ : x r - t * c r = 0 := by
        rw [← IsCircuit.sub_apply hr]
        exact Finsupp.notMem_support_iff.1 fun h => notMem_erase r Q (hyG h)
      have h₃ := hy₀ q
      rw [IsCircuit.sub_apply hq, h₁] at h₃
      have h₄ := hx₀ r
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · linarith [mul_pos_of_neg_of_neg ht hcq]
      · rw [zero_smul, sub_zero]
      · linarith [mul_neg_of_pos_of_neg ht hcr]

omit [DecidableEq E] in
/-- The simplices of an embedded complex are affinely independent. -/
theorem affineIndependent_of_injOn (hT : Set.InjOn point (weights T)) {F : Finset E}
    (hF : F ∈ T.support) : AffineIndependent ℝ ((↑) : F → E) := by
  by_contra h
  obtain ⟨f, hf, hf₀, v, hv, hfv⟩ := exists_nontrivial_relation_sum_zero_of_not_affine_ind h
  have hF₀ : 0 < (F.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast card_pos.2 ⟨v, hv⟩)
  have h₁ : ∑ _u ∈ F, (F.card : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 hF₀).ne']
  obtain ⟨ε, hε₀, -, hε⟩ := exists_forall_pos F (fun u => (F.card : ℝ)⁻¹ + f u) fun _ _ => hF₀
  have key := hT (weigh_mem_weights hF (fun u hu => (hε u hu).le) ?_)
    (weigh_mem_weights hF (fun _ _ => hF₀.le) h₁) ?_
  · have := DFunLike.congr_fun key v
    rw [weigh_apply_of_mem _ hv, weigh_apply_of_mem _ hv] at this
    exact mul_ne_zero hε₀.ne' hfv (by linarith)
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, hf₀, h₁]
    ring
  · simp only [point_weigh]
    rw [← sub_eq_zero, ← sum_sub_distrib]
    have : ∀ u : E, ((1 - ε) * (F.card : ℝ)⁻¹ + ε * ((F.card : ℝ)⁻¹ + f u)) • u -
        (F.card : ℝ)⁻¹ • u = ε • f u • u := fun u => by module
    rw [sum_congr rfl fun u _ => this u, ← smul_sum, hf, smul_zero]

/-- Two simplices of an embedded complex with a common wall lie on different sides of it. -/
theorem IsEmbedded.exists_wall [FiniteDimensional ℝ E] (hT : IsEmbedded T) {F F' : Finset E}
    (hF : F ∈ T.support) (hF' : F' ∈ T.support) {q q' : E} (hq : q ∈ F) (hq' : q' ∈ F')
    (hw : F.erase q = F'.erase q') (hqq : q ≠ q') :
    ∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ F.erase q, φ x = 0) ∧ 0 < φ q ∧ φ q' < 0 := by
  have hq'F : q' ∉ F := fun h => notMem_erase q' F' (hw ▸ mem_erase.2 ⟨hqq.symm, h⟩)
  have hF₀ := affineIndependent_of_injOn hT.injOn hF
  have hspan : affineSpan ℝ (Set.range ((↑) : F → E)) = ⊤ := by
    rw [hF₀.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_coe, hT.card_eq F hF]
  let b : AffineBasis F ℝ E := ⟨(↑), hF₀, hspan⟩
  refine ⟨b.coord ⟨q, hq⟩, fun x hx => ?_, ?_, ?_⟩
  · exact b.coord_apply_ne (j := ⟨x, mem_of_mem_erase hx⟩) fun h =>
      ne_of_mem_erase hx (congrArg Subtype.val h).symm
  · exact (b.coord_apply_eq ⟨q, hq⟩).symm ▸ one_pos
  by_contra! hneg
  -- the other vertex in the coordinates of `F`
  let β : E → ℝ := fun v => if h : v ∈ F then b.coord ⟨v, h⟩ q' else 0
  have hβ (i : F) : β i = b.coord i q' := dif_pos i.2
  have hβ₁ : mass (weigh F β) = 1 := by
    rw [mass_weigh, ← sum_coe_sort, sum_congr rfl fun i _ => hβ i, b.sum_coord_apply_eq_one]
  have hβq : point (weigh F β) = q' := by
    rw [point_weigh, ← sum_coe_sort F fun v => β v • v, sum_congr rfl fun i _ => by rw [hβ i]]
    exact b.linear_combination_coord_eq_self q'
  have hW : 0 < ((F.erase q).card : ℝ)⁻¹ := by
    refine inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => hqq ?_))
    rw [card_erase_of_mem hq, hT.card_eq F hF, Nat.add_sub_cancel] at h
    have := finrank_zero_iff.1 h
    exact Subsingleton.elim q q'
  obtain ⟨ε, hε₀, hε₁, hε⟩ := exists_forall_pos (F.erase q) β fun _ _ => hW
  set ω := weigh (F.erase q) fun _ => (1 - ε) * ((F.erase q).card : ℝ)⁻¹ with hω
  have hω₁ : mass ω = 1 - ε := by
    rw [mass_weigh, sum_const, nsmul_eq_mul, mul_left_comm, mul_inv_cancel₀ (inv_pos.1 hW).ne',
      mul_one]
  have hωs : ω.support ⊆ F.erase q := support_weigh _ _
  have key := hT.injOn (x₁ := ω + ε • weigh F β) (x₂ := ω + ε • Finsupp.single q' 1)
    ⟨fun v => ?_, ?_, F, hF, Finsupp.support_add.trans (union_subset
      (hωs.trans (erase_subset _ _)) (Finsupp.support_smul.trans (support_weigh _ _)))⟩
    ⟨fun v => ?_, ?_, F', hF', Finsupp.support_add.trans (union_subset
      (hωs.trans (hw ▸ erase_subset _ _)) (Finsupp.support_smul.trans
        (Finsupp.support_single_subset.trans (singleton_subset_iff.2 hq'))))⟩ ?_
  · have := DFunLike.congr_fun (add_left_cancel key) q'
    rw [Finsupp.smul_apply, Finsupp.smul_apply, weigh_apply_of_notMem β hq'F,
      Finsupp.single_eq_same, smul_zero, smul_eq_mul, mul_one] at this
    exact hε₀.ne this
  · rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hv : v ∈ F.erase q
    · rw [hω, weigh_apply_of_mem _ hv, weigh_apply_of_mem _ (mem_of_mem_erase hv)]
      exact (hε v hv).le
    · rw [hω, weigh_apply_of_notMem _ hv, zero_add]
      refine mul_nonneg hε₀.le ?_
      by_cases hvF : v ∈ F
      · have : v = q := by_contra fun h => hv (mem_erase.2 ⟨h, hvF⟩)
        rw [weigh_apply_of_mem _ hvF, this]
        exact (hβ ⟨q, hq⟩).symm ▸ hneg
      · rw [weigh_apply_of_notMem _ hvF]
  · rw [map_add, map_smul, hω₁, hβ₁]
    simp
  · rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    refine add_nonneg ?_ (mul_nonneg hε₀.le ?_)
    · by_cases hv : v ∈ F.erase q
      · rw [hω, weigh_apply_of_mem _ hv]
        exact mul_nonneg (by linarith) hW.le
      · rw [hω, weigh_apply_of_notMem _ hv]
    · rw [Finsupp.single_apply]
      split_ifs
      exacts [zero_le_one, le_rfl]
  · rw [map_add, map_smul, hω₁]
    simp [mass]
  · rw [map_add, map_add, map_smul, map_smul, hβq]
    simp [point]

end

end DefectTQFT.Linear
