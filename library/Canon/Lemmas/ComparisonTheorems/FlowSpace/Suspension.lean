/-
The space of heights over the pairs of boundary points.
-/
import Canon.Lemmas.ComparisonTheorems.FlowSpace.Height
import Canon.Lemmas.ComparisonTheorems.FlowSpace.InvariantMetric
import Mathlib.Dynamics.Flow
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The suspension of a height

A height for an action of a group `G` on a space `P` gives each `p : P` a function on `G`, up to a
constant, in an equivariant way. It twists the action on `P × ℝ`, on which `ℝ` acts by
translations. When the height is coarsely the parameter along quasi-lines `c` in `G`, one for each
`p`, the twisted action is properly discontinuous and cocompact.

## Main definitions

* `ComparisonTheorems.FlowSpace.Height`: heights.
* `ComparisonTheorems.FlowSpace.Height.Suspension`: the space `P × ℝ` with the twisted action.
-/

open Function Set Topology

universe u

namespace ComparisonTheorems.FlowSpace

/-- A sequence of numbers that grows about linearly comes near every number above the first. -/
theorem exists_abs_sub_le {f : ℕ → ℝ} {L M : ℝ}
    (hf : ∀ i j : ℕ, i ≤ j → (j : ℝ) - i - M ≤ f j - f i ∧ f j - f i ≤ L * (j - i) + M) {r : ℝ}
    (hr : f 0 ≤ r) : ∃ i, |f i - r| ≤ L + M := by
  classical
  have hex : ∃ i, r < f i := by
    obtain ⟨i, hi⟩ := exists_nat_gt (r - f 0 + M)
    have h := (hf 0 i (Nat.zero_le i)).1
    push_cast at h
    exact ⟨i, by linarith⟩
  obtain h0 | h0 := Nat.eq_zero_or_pos (Nat.find hex)
  · have := Nat.find_spec hex
    rw [h0] at this
    exact absurd hr this.not_ge
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' h0
  have h1 := Nat.find_spec hex
  have h2 := Nat.find_min hex (m := i) (by omega)
  rw [hi] at h1
  have h3 := (hf i (i + 1) i.le_succ).2
  push_cast at h3
  exact ⟨i, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Two parts of a metric space are at finite distance when translates bring their points back to
one bounded set. -/
theorem hausdorffEDist_ne_top {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
    [IsIsometricSMul G X] {K A : Set X} (hK : Bornology.IsBounded K) {c : ℕ → G} (u : X)
    (h1 : ∀ a ∈ A, ∃ i, (c i)⁻¹ • a ∈ K) (h2 : ∀ i, ∃ a ∈ A, (c i)⁻¹ • a ∈ K) :
    Metric.hausdorffEDist A (range fun i => c i • u) ≠ ⊤ := by
  obtain ⟨D, hD⟩ := hK.subset_closedBall u
  have key : ∀ i a, (c i)⁻¹ • a ∈ K → edist a (c i • u) ≤ ENNReal.ofReal D := fun i a ha => by
    rw [← edist_smul_left (c i)⁻¹, inv_smul_smul, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hD ha)
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Metric.hausdorffEDist_le_of_mem_edist
    (r := ENNReal.ofReal D) (fun a ha => ?_) ?_)
  · obtain ⟨i, hi⟩ := h1 a ha
    exact ⟨_, ⟨i, rfl⟩, key i a hi⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha, hi⟩ := h2 i
    exact ⟨a, ha, by rw [edist_comm]; exact key i a hi⟩

/-- A **height**: a function on `G` for each point of `P`, equivariant up to a constant. -/
structure Height (G P : Type*) [Group G] [TopologicalSpace P] [MulAction G P] where
  /-- The height of an element of the group. -/
  toFun : P → G → ℝ
  continuous_apply : ∀ x, Continuous fun p => toFun p x
  smul_sub : ∀ g p x y, toFun (g • p) (g * x) - toFun (g • p) (g * y) = toFun p x - toFun p y

namespace Height

variable {G P : Type*} [Group G] [TopologicalSpace P] [MulAction G P]

/-- The space `P × ℝ` with the action twisted by a height. -/
def Suspension (_ : Height G P) : Type _ := P × ℝ

variable (H : Height G P)

instance : TopologicalSpace H.Suspension := inferInstanceAs (TopologicalSpace (P × ℝ))

instance [T2Space P] : T2Space H.Suspension := inferInstanceAs (T2Space (P × ℝ))

instance [LocallyCompactSpace P] : LocallyCompactSpace H.Suspension :=
  inferInstanceAs (LocallyCompactSpace (P × ℝ))

instance [SecondCountableTopology P] : SecondCountableTopology H.Suspension :=
  inferInstanceAs (SecondCountableTopology (P × ℝ))

instance : MulAction G H.Suspension where
  smul g u := (g • u.1, u.2 + (H.toFun u.1 1 - H.toFun u.1 g⁻¹))
  one_smul u := Prod.ext (one_smul G u.1) (by
    show u.2 + (H.toFun u.1 1 - H.toFun u.1 1⁻¹) = u.2
    simp)
  mul_smul g h u := Prod.ext (mul_smul g h u.1) (by
    show u.2 + (H.toFun u.1 1 - H.toFun u.1 (g * h)⁻¹) = u.2 + (H.toFun u.1 1 - H.toFun u.1 h⁻¹) +
      (H.toFun (h • u.1) 1 - H.toFun (h • u.1) g⁻¹)
    have := H.smul_sub h u.1 h⁻¹ (h⁻¹ * g⁻¹)
    rw [mul_inv_cancel, mul_inv_cancel_left] at this
    rw [this, mul_inv_rev]
    ring)

/-- The first coordinate of a translate in the suspension is the translate of the point. -/
theorem fst_smul (g : G) (u : H.Suspension) : (g • u).1 = g • u.1 := rfl

/-- The second coordinate of a translate in the suspension: the height adds its change. -/
theorem snd_smul (g : G) (u : H.Suspension) :
    (g • u).2 = u.2 + (H.toFun u.1 1 - H.toFun u.1 g⁻¹) := rfl

instance [ContinuousConstSMul G P] : ContinuousConstSMul G H.Suspension where
  continuous_const_smul g := by
    refine Continuous.prodMk ((continuous_const_smul g).comp continuous_fst) ?_
    exact continuous_snd.add (((H.continuous_apply 1).comp continuous_fst).sub
      ((H.continuous_apply g⁻¹).comp continuous_fst))

/-- The flow on the suspension: the translations of the heights. -/
def flow : Flow ℝ H.Suspension where
  toFun t u := (u.1, u.2 + t)
  cont' := Continuous.prodMk (continuous_fst.comp continuous_snd)
    ((continuous_snd.comp continuous_snd).add continuous_fst)
  map_add' s t u := Prod.ext rfl (by
    show u.2 + (s + t) = u.2 + t + s
    ring)
  map_zero' u := Prod.ext rfl (add_zero _)

/-- The flow of the suspension commutes with the group. -/
theorem flow_smul (t : ℝ) (g : G) (u : H.Suspension) : H.flow t (g • u) = g • H.flow t u :=
  Prod.ext rfl (add_right_comm _ _ _)

/-- The action on the suspension is properly discontinuous when the elements that keep a point of a
compact set in it and change its height by a bounded amount are finitely many. -/
theorem properlyDiscontinuousSMul
    (h : ∀ K : Set P, IsCompact K → ∀ T,
      {g : G | ∃ p ∈ K, g • p ∈ K ∧ |H.toFun p 1 - H.toFun p g⁻¹| ≤ T}.Finite) :
    ProperlyDiscontinuousSMul G H.Suspension where
  finite_disjoint_inter_image {K L} hK hL := by
    have hKL := hK.union hL
    obtain ⟨T, hT⟩ := (hKL.image continuous_snd).isBounded.exists_norm_le
    refine (h _ (hKL.image continuous_fst) (2 * T)).subset ?_
    rintro g ⟨_, ⟨u, hu, rfl⟩, hgu⟩
    refine ⟨u.1, ⟨u, Or.inl hu, rfl⟩, ⟨g • u, Or.inr hgu, rfl⟩, ?_⟩
    have h1 := hT _ ⟨u, Or.inl hu, rfl⟩
    have h2 := hT _ ⟨g • u, Or.inr hgu, rfl⟩
    rw [snd_smul, Real.norm_eq_abs] at h2
    rw [Real.norm_eq_abs] at h1
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Half flow lines.** Let `c` be a sequence in `G` whose inverses keep `u.1` in the set `K` and
along which the height rises (for `ε = 1`) or falls (for `ε = -1`) about linearly. Then the half
flow line through `u` and the sequence `c` are close: the inverses of elements of `c` move the
points of the half line to one bounded set. -/
theorem exists_halfLine {K : Set P} {c : ℕ → G} {u : H.Suspension} {L M ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hK : ∀ i, (c i)⁻¹ • u.1 ∈ K)
    (hc : ∀ i j : ℕ, i ≤ j → (j : ℝ) - i - M ≤ ε * H.toFun u.1 (c j) - ε * H.toFun u.1 (c i) ∧
      ε * H.toFun u.1 (c j) - ε * H.toFun u.1 (c i) ≤ L * (j - i) + M) :
    ∃ R, (∀ t, 0 ≤ t → ∃ i, (c i)⁻¹ • H.flow (ε * t) u ∈ K ×ˢ Icc (-R) R) ∧
      ∀ i, ∃ t, 0 ≤ t ∧ (c i)⁻¹ • H.flow (ε * t) u ∈ K ×ˢ Icc (-R) R := by
  obtain ⟨R, hR⟩ : ∃ R, |u.2| + |H.toFun u.1 1 - H.toFun u.1 (c 0)| + |L + M| + |M| = R := ⟨_, rfl⟩
  have hmem : ∀ i t, |u.2 + ε * t + (H.toFun u.1 1 - H.toFun u.1 (c i))| ≤ R →
      (c i)⁻¹ • H.flow (ε * t) u ∈ K ×ˢ Icc (-R) R := fun i t h =>
    ⟨hK i, abs_le.1 (by rw [snd_smul, inv_inv]; exact h)⟩
  have e1 := abs_le.1 (le_refl |u.2|)
  have e2 := abs_le.1 (le_refl |H.toFun u.1 1 - H.toFun u.1 (c 0)|)
  have e3 := le_abs_self (L + M)
  have e4 := le_abs_self M
  refine ⟨R, fun t ht => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := exists_abs_sub_le (f := fun i => ε * H.toFun u.1 (c i)) hc
      (r := ε * H.toFun u.1 (c 0) + t) (by linarith)
    refine ⟨i, hmem i t ?_⟩
    have h1 := abs_le.1 hi
    have h3 := abs_nonneg M
    rcases hε with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine ⟨max 0 (ε * H.toFun u.1 (c i) - ε * H.toFun u.1 (c 0)), le_max_left _ _, hmem i _ ?_⟩
    have h1 := (hc 0 i (Nat.zero_le i)).1
    have h2 := abs_nonneg M
    have h3 := abs_nonneg (L + M)
    have h4 : (0 : ℝ) ≤ i := i.cast_nonneg
    push_cast at h1
    rcases le_total 0 (ε * H.toFun u.1 (c i) - ε * H.toFun u.1 (c 0)) with h | h
    · rw [max_eq_right h]
      rcases hε with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [max_eq_left h]
      rcases hε with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Every point of the suspension is moved to one compact set when every point of `P` has a sequence
along which the height grows about linearly and whose inverses keep it in one compact set. -/
theorem exists_isCompact {K : Set P} (hK : IsCompact K) {L M : ℝ}
    (hc : ∀ p, ∃ c : ℤ → G, (∀ i, (c i)⁻¹ • p ∈ K) ∧ ∀ i j : ℤ, i ≤ j →
      (j : ℝ) - i - M ≤ H.toFun p (c j) - H.toFun p (c i) ∧
        H.toFun p (c j) - H.toFun p (c i) ≤ L * (j - i) + M) :
    ∃ K' : Set H.Suspension, IsCompact K' ∧ ∀ u, ∃ g : G, g • u ∈ K' := by
  refine ⟨K ×ˢ Icc (-(L + M)) (L + M), hK.prod isCompact_Icc, fun u => ?_⟩
  obtain ⟨c, hcK, hc⟩ := hc u.1
  obtain ⟨n, hn⟩ := exists_nat_gt (H.toFun u.1 (c 0) - (H.toFun u.1 1 + u.2) + M)
  have h0 := (hc (-n) 0 (by omega)).1
  push_cast at h0
  obtain ⟨i, hi⟩ := exists_abs_sub_le (f := fun i : ℕ => H.toFun u.1 (c (-n + i))) (L := L) (M := M)
    (r := H.toFun u.1 1 + u.2) (fun i j hij => by
      have := hc (-n + i) (-n + j) (by omega)
      push_cast at this
      ring_nf at this ⊢
      exact this) (by simp only [Nat.cast_zero, add_zero]; linarith)
  refine ⟨(c (-n + i))⁻¹, hcK _, ?_⟩
  have h1 := abs_le.1 hi
  rw [snd_smul, inv_inv]
  exact ⟨by linarith, by linarith⟩

end Height

namespace IsEndMap

variable {G P : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace P]
  [MulAction G P] {ℓ : G → ℕ} {e : Line ℓ → P}

omit [DiscreteTopology G] in
/-- Only finitely many elements keep a point of a compact set of pairs of ends in it and change its
height by a bounded amount. -/
theorem finite_setOf_height_le [T2Space P] (he : IsEndMap e) (hℓ : IsProperLength ℓ)
    (H : Height G P) {L M : ℝ} (hH : ∀ (γ : Line ℓ) (i j : ℤ), i ≤ j →
      (j - i : ℝ) - M ≤ H.toFun (e γ) (γ j) - H.toFun (e γ) (γ i) ∧
        H.toFun (e γ) (γ j) - H.toFun (e γ) (γ i) ≤ L * (j - i) + M)
    {K : Set P} (hK : IsCompact K) (T : ℝ) :
    {g : G | ∃ p ∈ K, g • p ∈ K ∧ |H.toFun p 1 - H.toFun p g⁻¹| ≤ T}.Finite := by
  obtain ⟨n, hn⟩ := he.exists_subset_interior hK
  obtain ⟨C, hC⟩ := he.exists_close
  obtain ⟨B, hB⟩ : ∃ B, ∀ p ∈ K, ∀ x, ℓ x ≤ n + C → |H.toFun p 1 - H.toFun p x| ≤ B := by
    choose b hb using fun x => hK.exists_bound_of_continuousOn
      ((H.continuous_apply 1).sub (H.continuous_apply x)).continuousOn
    obtain ⟨B, hB⟩ := ((hℓ.finite_le (n + C)).image b).bddAbove
    exact ⟨B, fun p hp x hx => (hb x p hp).trans (hB ⟨x, hx, rfl⟩)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (T + 2 * B + M)
  refine (hℓ.finite_le (n + N + (n + C))).subset ?_
  rintro g ⟨p, hp, hgp, hT⟩
  obtain ⟨γ, hγ, rfl⟩ := interior_subset (hn hp)
  obtain ⟨δ, hδ, hδ'⟩ := interior_subset (hn hgp)
  obtain ⟨k, hk⟩ := hC γ (g⁻¹ • δ) (by rw [he.map_smul, hδ', inv_smul_smul])
  have h1 : ℓ (g * γ k) ≤ n + C := by
    have h2 := hk 0
    rw [Line.smul_apply, mul_inv_rev, inv_inv, mul_assoc, zero_add] at h2
    exact (hℓ.le_add (δ 0) (g * γ k)).trans (add_le_add hδ h2)
  have h2 := hB _ hgp _ h1
  have h3 := H.smul_sub g (e γ) g⁻¹ (γ k)
  rw [mul_inv_cancel] at h3
  rw [h3] at h2
  have h4 := hB _ hp (γ 0) (le_add_right hγ)
  have h5 : k.natAbs ≤ N := by
    have h6 := abs_le.1 hT
    have h7 := abs_le.1 h2
    have h8 := abs_le.1 h4
    have h9 : |(k : ℝ)| ≤ N := by
      rcases le_total 0 k with h | h
      · have h10 := (hH γ 0 k h).1
        push_cast at h10
        rw [abs_of_nonneg (by exact_mod_cast h)]
        linarith
      · have h10 := (hH γ k 0 h).1
        push_cast at h10
        rw [abs_of_nonpos (by exact_mod_cast h)]
        linarith
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at h9
    exact_mod_cast h9
  have h6 := hℓ.le_add (γ 0) (γ k)
  have h7 := hℓ.map_mul_le (g * γ k) (γ k)⁻¹
  have h8 : ℓ (γ 0) ≤ n := hγ
  rw [γ.dist_eq, sub_zero] at h6
  rw [mul_inv_cancel_right, hℓ.map_inv] at h7
  show ℓ g ≤ _
  omega

/-- **The suspension over the pairs of ends.** If the lines of a group with a proper length have
ends in `P`, there is a proper metric space `X` with an isometric, properly discontinuous and
cocompact action and a commuting flow, whose space of flow lines is `P`. The flow line over the ends
of a line `γ` runs along the translates of any of its points by the elements of `γ`. -/
theorem exists_suspension {P : Type u} [TopologicalSpace P] [MulAction G P] {e : Line ℓ → P}
    [T2Space P] [SecondCountableTopology P] [ContinuousConstSMul G P] (he : IsEndMap e)
    (hℓ : IsProperLength ℓ) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : MulAction G X) (φ : Flow ℝ X) (π : X → P),
      ProperSpace X ∧ IsIsometricSMul G X ∧ ProperlyDiscontinuousSMul G X ∧
      (∃ K : Set X, IsCompact K ∧ ∀ u : X, ∃ g : G, g • u ∈ K) ∧
      (∀ t (g : G) (u : X), φ t (g • u) = g • φ t u) ∧ (∀ u v, π u = π v ↔ ∃ t, φ t u = v) ∧
      IsQuotientMap π ∧ ∀ (γ : Line ℓ) u, π u = e γ →
        Metric.hausdorffEDist ((φ · u) '' Ici 0) (range fun i : ℕ => γ i • u) ≠ ⊤ ∧
        Metric.hausdorffEDist ((φ · u) '' Iic 0) (range fun i : ℕ => γ (-i) • u) ≠ ⊤ := by
  obtain ⟨D, hD, hDadd, hDsmul, L, M, hDM⟩ := he.exists_height hℓ
  have hDsub : ∀ p x y, D p 1 y - D p 1 x = D p x y := fun p x y => by
    rw [← hDadd p 1 x y, add_sub_cancel_left]
  let H : Height G P :=
    { toFun := fun p x => D p 1 x
      continuous_apply := fun x => hD 1 x
      smul_sub := fun g p x y => by rw [hDsub, hDsub, hDsmul] }
  have hH : ∀ (γ : Line ℓ) (i j : ℤ), i ≤ j →
      (j - i : ℝ) - M ≤ H.toFun (e γ) (γ j) - H.toFun (e γ) (γ i) ∧
        H.toFun (e γ) (γ j) - H.toFun (e γ) (γ i) ≤ L * (j - i) + M := fun γ i j hij => by
    show _ ≤ D _ _ _ - D _ _ _ ∧ D _ _ _ - D _ _ _ ≤ _
    rw [hDsub]
    exact hDM γ i j hij
  -- the elements of a line bring its ends back to the core
  have hcore : ∀ (γ : Line ℓ) i, (γ i)⁻¹ • e γ ∈ core e 0 := fun γ i =>
    ⟨(γ i)⁻¹ • γ.shift i, by simp [hℓ.map_one], by rw [he.map_smul, he.map_shift]⟩
  have hK := he.isCompact_core hℓ 0
  have := he.locallyCompactSpace hℓ
  have hpd := H.properlyDiscontinuousSMul fun K hK T => he.finite_setOf_height_le hℓ H hH hK T
  obtain ⟨K, hKc, hcov⟩ := H.exists_isCompact hK (L := L) (M := M) fun p => by
    obtain ⟨γ, rfl⟩ := he.surjective p
    exact ⟨γ, hcore γ, hH γ⟩
  obtain ⟨m, hm, hproper, hiso, -⟩ := exists_invariant_properMetric hKc hcov
    (ℓ := fun g => (ℓ g : ℝ)) (fun g => by rw [hℓ.map_inv])
    (fun g h => by exact_mod_cast hℓ.map_mul_le g h) fun r => by
      refine (hℓ.finite_le ⌊r⌋₊).subset fun g hg => Nat.le_floor hg
  let m' : MetricSpace H.Suspension := m.replaceTopology hm.symm
  have hmm : m' = m := m.replaceTopology_eq hm.symm
  have hb : ∀ R, Bornology.IsBounded (α := H.Suspension) (core e 0 ×ˢ Icc (-R) R) := fun R =>
    IsCompact.isBounded (α := H.Suspension) (hK.prod isCompact_Icc)
  have hproper : @ProperSpace _ m'.toPseudoMetricSpace := hmm ▸ hproper
  have hiso : @IsIsometricSMul G _ m'.toPseudoMetricSpace.toPseudoEMetricSpace _ := hmm ▸ hiso
  refine ⟨H.Suspension, m', inferInstance, H.flow, Prod.fst, hproper, hiso, hpd,
    ⟨K, hKc, hcov⟩, H.flow_smul, fun u v => ⟨fun h => ⟨v.2 - u.2, Prod.ext h ?_⟩, ?_⟩,
    isQuotientMap_fst, fun γ u hu => ⟨?_, ?_⟩⟩
  · exact add_sub_cancel u.2 v.2
  · rintro ⟨t, rfl⟩
    rfl
  · obtain ⟨R, h1, h2⟩ := H.exists_halfLine (u := u) (K := core e 0) (c := fun i => γ i) (L := L)
      (M := M) (Or.inl rfl) (fun i => hu ▸ hcore γ i) fun i j hij => by
        have := hH γ i j (by omega)
        rw [hu]
        push_cast at this
        simpa using this
    refine hausdorffEDist_ne_top (hb R) u ?_ fun i => ?_
    · rintro _ ⟨t, ht, rfl⟩
      have := h1 t ht
      rw [one_mul] at this
      exact this
    · obtain ⟨t, ht, h⟩ := h2 i
      exact ⟨_, ⟨1 * t, by rwa [one_mul], rfl⟩, h⟩
  · obtain ⟨R, h1, h2⟩ := H.exists_halfLine (u := u) (K := core e 0) (c := fun i => γ (-i)) (L := L)
      (M := M) (Or.inr rfl) (fun i => hu ▸ hcore γ (-i)) fun i j hij => by
        have := hH γ (-j) (-i) (by omega)
        rw [hu]
        push_cast at this
        constructor <;> linarith
    refine hausdorffEDist_ne_top (hb R) u ?_ fun i => ?_
    · rintro _ ⟨t, ht, rfl⟩
      have := h1 (-t) (neg_nonneg.2 ht)
      rw [neg_mul_neg, one_mul] at this
      exact this
    · obtain ⟨t, ht, h⟩ := h2 i
      exact ⟨_, ⟨-1 * t, by simpa using ht, rfl⟩, h⟩

end IsEndMap

end ComparisonTheorems.FlowSpace
