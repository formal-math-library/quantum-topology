/-
Segments joined end to end by a permutation make circles.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Polygon
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Circles of segments

Finitely many segments, each followed by one that starts at its end, with distinct starts and
without common points but ends, are finitely many disjoint embedded circles.

## Main results

* `LowDimensionalTopology.Tower.exists_circles_of_segments`.

This file contains auxiliary lemmas only.
-/

open Set Function Real Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The circle is run through by whole turns and equal times. -/
theorem exists_turn_time {n : ℕ} (hn : 0 < n) (z : Circle) :
    ∃ (m : ℕ) (t : ℝ), m < n ∧ t ∈ Ico (0 : ℝ) 1 ∧ z = Circle.exp (2 * π * ((m + t) / n)) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  set s := θ * n / (2 * π)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm0 := Int.emod_nonneg ⌊s⌋ hnz
  have hm1 := Int.emod_lt_of_pos ⌊s⌋ (show (0 : ℤ) < n by exact_mod_cast hn)
  refine ⟨(⌊s⌋ % n).toNat, Int.fract s, by omega, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩,
    Circle.exp_eq_exp.2 ⟨⌊s⌋ / n, ?_⟩⟩
  have h1 : ((⌊s⌋ % n).toNat : ℝ) = ((⌊s⌋ % n : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm0
  have h2 : ((⌊s⌋ % n : ℤ) : ℝ) + (n : ℝ) * ((⌊s⌋ / n : ℤ) : ℝ) = (⌊s⌋ : ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv ⌊s⌋ n
  have h3 : (⌊s⌋ : ℝ) + Int.fract s = s := Int.floor_add_fract s
  have h4 : θ = 2 * π * (s / n) := by
    simp only [s]
    field_simp
  generalize Int.fract s = f at h3 ⊢
  rw [h4, h1]
  generalize ⌊s⌋ = k at h2 h3 ⊢
  rw [← h3, ← h2]
  field_simp
  ring

/-- **Segments joined end to end make circles.** -/
theorem exists_circles_of_segments {ι : Type*} [Finite ι] (a : ι → E) (σ : ι → ι)
    (ha : Injective a) (hσ : Injective σ) (hne : ∀ i, a (σ i) ≠ a i)
    (hmeet : ∀ i j, (openSegment ℝ (a i) (a (σ i)) ∩ segment ℝ (a j) (a (σ j))).Nonempty →
      i = j) :
    ∃ (k : ℕ) (r : Fin k → C(Circle, E)), (∀ i, IsEmbedding (r i)) ∧
      Pairwise (fun i j => Disjoint (range (r i)) (range (r j))) ∧
      (⋃ i, range (r i)) = ⋃ i, segment ℝ (a i) (a (σ i)) := by
  classical
  let e : Equiv.Perm ι := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
  have he : ∀ (i : ι) (m : ℕ), (e ^ m) i = σ^[m] i := fun i m => by
    rw [← Equiv.Perm.iterate_eq_pow]
    rfl
  let s : Setoid ι := Equiv.Perm.SameCycle.setoid e
  have := Fintype.ofFinite (Quotient s)
  let c : Fin (Fintype.card (Quotient s)) → ι := fun j =>
    ((Fintype.equivFin (Quotient s)).symm j).out
  have hc : ∀ j j', e.SameCycle (c j) (c j') → j = j' := fun j j' h => by
    refine (Fintype.equivFin (Quotient s)).symm.injective ?_
    rw [← Quotient.out_eq ((Fintype.equivFin (Quotient s)).symm j),
      ← Quotient.out_eq ((Fintype.equivFin (Quotient s)).symm j')]
    exact Quotient.sound h
  -- one cycle
  have cycle : ∀ i, ∃ r : C(Circle, E), IsEmbedding r ∧
      range r = ⋃ m : ℕ, segment ℝ (a (σ^[m] i)) (a (σ^[m + 1] i)) := by
    intro i
    set n := minimalPeriod σ i
    have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts (hσ.mem_periodicPts i)
    have hmod : ∀ m : ℕ, σ^[m % n] i = σ^[m] i := fun m => iterate_mod_minimalPeriod_eq
    obtain ⟨g, hg⟩ := exists_polygonLoop (R := univ) hn (A := fun m => a (σ^[m] i))
      (fun m => by show a (σ^[m + n] i) = _; rw [← hmod, Nat.add_mod_right, hmod])
      fun m => subset_univ _
    let r : C(Circle, E) := ⟨fun z => (g z : E), continuous_subtype_val.comp g.continuous⟩
    have hr : ∀ m : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, r (Circle.exp (2 * π * ((m + t) / n))) =
        (1 - t) • a (σ^[m] i) + t • a (σ (σ^[m] i)) := fun m t ht => by
      rw [← iterate_succ_apply' σ m i]
      exact hg m t ht
    refine ⟨r, (r.continuous.isClosedEmbedding fun z z' hzz => ?_).isEmbedding,
      Subset.antisymm ?_ ?_⟩
    · obtain ⟨m, t, hm, ht, rfl⟩ := exists_turn_time hn z
      obtain ⟨m', t', hm', ht', rfl⟩ := exists_turn_time hn z'
      rw [hr m t ⟨ht.1, ht.2.le⟩, hr m' t' ⟨ht'.1, ht'.2.le⟩] at hzz
      have inj : ∀ {m m'}, m < n → m' < n → σ^[m] i = σ^[m'] i → m = m' := fun hm hm' h =>
        iterate_injOn_Iio_minimalPeriod (mem_Iio.2 hm) (mem_Iio.2 hm') h
      have key : ∀ {m m' : ℕ} {t t' : ℝ}, m < n → m' < n → t ∈ Ioo (0 : ℝ) 1 →
          t' ∈ Icc (0 : ℝ) 1 → (1 - t) • a (σ^[m] i) + t • a (σ (σ^[m] i)) =
            (1 - t') • a (σ^[m'] i) + t' • a (σ (σ^[m'] i)) → m = m' ∧ t = t' := by
        intro m m' t t' hm hm' ht ht' hzz
        have h := hmeet _ _ ⟨_, (openSegment_eq_image ℝ (a (σ^[m] i)) _).symm.subset ⟨t, ht, rfl⟩,
          (segment_eq_image ℝ (a (σ^[m'] i)) _).symm.subset ⟨t', ht', hzz.symm⟩⟩
        obtain rfl := inj hm hm' h
        refine ⟨rfl, ?_⟩
        have h2 : (t - t') • (a (σ (σ^[m] i)) - a (σ^[m] i)) = 0 := by
          linear_combination (norm := module) hzz
        exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 (hne _)))
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rcases eq_or_lt_of_le ht'.1 with rfl | ht0'
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at hzz
          rw [inj hm hm' (ha hzz)]
        · obtain ⟨rfl, h⟩ := key hm' hm ⟨ht0', ht'.2⟩ ⟨le_rfl, zero_le_one⟩ hzz.symm
          rw [h]
      · obtain ⟨rfl, h⟩ := key hm hm' ⟨ht0, ht.2⟩ ⟨ht'.1, ht'.2.le⟩ hzz
        rw [h]
    · rintro _ ⟨z, rfl⟩
      obtain ⟨m, t, -, ht, rfl⟩ := exists_turn_time hn z
      rw [hr m t ⟨ht.1, ht.2.le⟩]
      refine mem_iUnion.2 ⟨m, ?_⟩
      rw [iterate_succ_apply', segment_eq_image]
      exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    · refine iUnion_subset fun m => ?_
      rw [iterate_succ_apply', segment_eq_image]
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, hr m t ht⟩
  choose r hr hrange using cycle
  have hmem : ∀ (i : ι) (x : E), x ∈ range (r i) →
      ∃ j, e.SameCycle i j ∧ x ∈ segment ℝ (a j) (a (σ j)) := fun i x hx => by
    rw [hrange] at hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    refine ⟨σ^[m] i, ⟨(m : ℤ), by rw [zpow_natCast, he]⟩, ?_⟩
    rwa [← iterate_succ_apply' σ m i]
  refine ⟨_, fun j => r (c j), fun j => hr _, fun j j' hjj => disjoint_left.2 fun x hx hx' =>
    hjj (hc j j' ?_), Subset.antisymm (iUnion_subset fun j x hx => ?_)
      (iUnion_subset fun i x hx => ?_)⟩
  · obtain ⟨p, hp, hxp⟩ := hmem _ x hx
    obtain ⟨q, hq, hxq⟩ := hmem _ x hx'
    refine hp.trans (Equiv.Perm.SameCycle.trans ?_ hq.symm)
    have ends : ∀ {p q}, x ∈ segment ℝ (a p) (a (σ p)) → x ∈ segment ℝ (a q) (a (σ q)) →
        p ≠ q → x = a p ∨ x = a (σ p) := fun {p q} hp hq hpq => by
      rw [← insert_endpoints_openSegment] at hp
      rcases hp with rfl | rfl | hp
      exacts [.inl rfl, .inr rfl, absurd (hmeet p q ⟨x, hp, hq⟩) hpq]
    by_cases hpq : p = q
    · exact hpq ▸ Equiv.Perm.SameCycle.refl _ _
    have hσc : ∀ i, e.SameCycle i (σ i) := fun i => ⟨1, by simp [e]⟩
    rcases ends hxp hxq hpq with h | h <;> rcases ends hxq hxp (Ne.symm hpq) with h' | h'
    · exact absurd (ha (h.symm.trans h')) hpq
    · exact ha (h.symm.trans h') ▸ (hσc q).symm
    · exact ha (h'.symm.trans h) ▸ hσc p
    · exact absurd (hσ (ha (h.symm.trans h'))) hpq
  · obtain ⟨i, -, hi⟩ := hmem _ x hx
    exact mem_iUnion.2 ⟨i, hi⟩
  · obtain ⟨m, hm⟩ := (Quotient.exact (Quotient.out_eq (Quotient.mk s i)) :
      e.SameCycle (Quotient.mk s i).out i).exists_nat_pow_eq
    rw [he] at hm
    refine mem_iUnion.2 ⟨Fintype.equivFin (Quotient s) (Quotient.mk s i), ?_⟩
    show x ∈ range (r (((Fintype.equivFin (Quotient s)).symm _).out))
    rw [Equiv.symm_apply_apply, hrange]
    refine mem_iUnion.2 ⟨m, ?_⟩
    rwa [iterate_succ_apply', hm]

end LowDimensionalTopology.Tower
