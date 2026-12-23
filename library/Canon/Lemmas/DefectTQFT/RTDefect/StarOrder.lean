/-
Plane charts around vertices, with the neighbours in a given order.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.StarChart
import Canon.Lemmas.FurtherNotions.RTDefect.VertexTriangles

/-!
# The star of a vertex in the plane, in either direction

The star chart of a vertex, turned and reflected so that given neighbours in their cyclic order come
to the roots of unity.

## Main results

* `DefectTQFT.RTDefect.exists_isStarChart`
-/

open Finset DefectTQFT.StratifiedComplex FurtherNotions.RTDefect

noncomputable section

universe u

namespace DefectTQFT.RTDefect

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {v : ℕ} (C : CyclicOrder (S.link v))

/-- Neighbours in the positive order. -/
theorem exists_eq_vertex {s : ℕ → ℕ} (h : ∀ i, IsTri S 1 v (s i) (s (i + 1))) :
    ∃ j, ∀ i, s i = C.vertex (j + i) := by
  have hn := (h 0).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have h0 : {s 0} ∈ (S.link v).faces := mem_faces_link.2 ⟨by simpa using hn.1.1, by simp,
    S.isSome_of_subset (s := {v, s 0, s 1}) (t := {v, s 0}) (h 0).2.1 (by intro; simp; tauto)
      (by simp)⟩
  obtain ⟨j, hj⟩ := exists_vertex_eq C h0
  refine ⟨j + 1, fun i => ?_⟩
  induction i with
  | zero => exact hj.symm
  | succ i ih => exact (ih ▸ h i).eq_vertex

/-- The chart at a vertex that carries the neighbours `s 0, s 1, …` in their order to the roots of
unity. -/
structure IsStarChart (v : ℕ) (s : ℕ → ℕ) (n : ℕ) (A : S.Space → ℂ) : Prop where
  continuous : Continuous A
  injOn : Set.InjOn A {x | 0 < x.1 v}
  edge : ∀ i x, S.support x.1 ⊆ {v, s i} →
    A x = x.1 (s i) * Complex.exp ((2 * Real.pi * i / n : ℝ) * Complex.I)
  triangle : ∀ i x, S.support x.1 = {v, s i, s (i + 1)} → ∃ ρ : ℝ, 0 < ρ ∧
    ∃ t ∈ Set.Ioo (i : ℝ) (i + 1), A x = ρ * Complex.exp ((2 * Real.pi * t / n : ℝ) * Complex.I)

include C in
theorem exists_isStarChart {ε : ℤˣ} {s : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hs : s.Periodic n)
    (hi : Set.InjOn s (Set.Iio n)) (h : ∀ i, IsTri S ε v (s i) (s (i + 1))) :
    ∃ A : S.Space → ℂ, IsStarChart v s n A := by
  have key {s : ℕ → ℕ} (hs : s.Periodic n) (hi : Set.InjOn s (Set.Iio n))
      (h : ∀ i, IsTri S 1 v (s i) (s (i + 1))) : ∃ A : S.Space → ℂ, IsStarChart v s n A := by
    obtain ⟨j, hj⟩ := exists_eq_vertex C h
    have hnC : n = C.size := by
      refine Nat.dvd_antisymm ?_ ?_
      · have h1 : s C.size = s 0 := by
          rw [hj, hj, add_zero, C.periodic]
        rw [← hs.map_mod_nat C.size] at h1
        exact Nat.dvd_of_mod_eq_zero (hi (Nat.mod_lt _ hn) hn h1)
      · have h1 := hs 0
        rw [zero_add, hj, hj, add_zero, C.vertex_eq_iff] at h1
        exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' j
          (show j + n ≡ j + 0 [MOD C.size] from h1))
    subst hnC
    have hn' : (C.size : ℂ) ≠ 0 := Nat.cast_ne_zero.2 C.size_pos.ne'
    set ζ : ℂ := Complex.exp (-(2 * Real.pi * j / C.size : ℝ) * Complex.I)
    have hζ (t : ℝ) : Complex.exp (2 * Real.pi * Complex.I * (j + t : ℝ) / C.size) * ζ =
        Complex.exp ((2 * Real.pi * t / C.size : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    refine ⟨fun x => starMap C x * ζ, (continuous_starMap C).mul continuous_const,
      fun x hx y hy hxy => injOn_starMap C hx hy (mul_right_cancel₀ (Complex.exp_ne_zero _) hxy),
      fun i x hx => ?_, fun i x hx => ?_⟩
    · rw [hj] at hx ⊢
      have := hζ i
      rw [starMap_edge C hx, mul_assoc, ← this]
      push_cast
      rfl
    · rw [hj, hj, ← add_assoc] at hx
      obtain ⟨ρ, hρ, t, ht, h⟩ := starMap_triangle C hx
      push_cast at ht
      refine ⟨ρ, hρ, t - j, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [h, mul_assoc, ← hζ, add_sub_cancel]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact key hs hi h
  have hne (i : ℕ) : s i ≠ s (i + 1) := fun e => by simpa [e] using (h i).1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by
    have : n ≠ 1 := fun e => hne 0 ((hs 0).symm.trans (by rw [e]))
    omega⟩
  have hmul (i j : ℕ) : s (i + j * (m + 2)) = s i := by
    have := hs.nat_mul j i
    rwa [Nat.cast_id] at this
  have hback (i : ℕ) : s ((m + 1) * ((m + 1) * i)) = s i := by
    rw [← hmul i (m * i)]
    congr 1
    ring
  have hsucc (i : ℕ) : s ((m + 1) * (i + 1) + 1) = s ((m + 1) * i) := by
    rw [← hmul ((m + 1) * i) 1]
    congr 1
    ring
  have hp : Function.Periodic (fun i => s ((m + 1) * i)) (m + 2) := fun i => by
    change s ((m + 1) * (i + (m + 2))) = _
    rw [mul_add]
    exact hmul _ _
  have hi' : Set.InjOn (fun i => s ((m + 1) * i)) (Set.Iio (m + 2)) := fun i hi₁ j hj₁ hij => by
    have hij : s ((m + 1) * i) = s ((m + 1) * j) := hij
    rw [← hs.map_mod_nat, ← hs.map_mod_nat ((m + 1) * j)] at hij
    have h1 : (m + 1) * i ≡ (m + 1) * j [MOD m + 2] :=
      hi (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hij
    have h2 : i ≡ j [MOD m + 2] := Nat.ModEq.cancel_left_of_coprime
      ((Nat.coprime_self_add_right (m := m + 1) (n := 1)).2 (Nat.coprime_one_right _)).symm h1
    exact h2.eq_of_lt_of_lt hi₁ hj₁
  obtain ⟨A, hA⟩ := key hp hi' fun i => (hsucc i ▸ (h ((m + 1) * (i + 1)))).swap
  have hn' : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hconj (ρ t : ℝ) (i : ℕ) : (starRingEnd ℂ) (ρ * Complex.exp
      ((2 * Real.pi * (i * (m + 2 : ℕ) - t) / (m + 2 : ℕ) : ℝ) * Complex.I)) =
      ρ * Complex.exp ((2 * Real.pi * t / (m + 2 : ℕ) : ℝ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-i, ?_⟩
    rw [show 2 * Real.pi * (i * (m + 2 : ℕ) - t) / (m + 2 : ℕ) =
      2 * Real.pi * i - 2 * Real.pi * t / (m + 2 : ℕ) by field_simp]
    push_cast
    ring
  refine ⟨fun x => (starRingEnd ℂ) (A x), Complex.continuous_conj.comp hA.continuous,
    fun x hx y hy hxy => hA.injOn hx hy ((starRingEnd ℂ).injective hxy), fun i x hx => ?_,
    fun i x hx => ?_⟩
  · have e := hA.edge ((m + 1) * i) x (by simpa only [hback] using hx)
    rw [hback, show 2 * Real.pi * ((m + 1) * i : ℕ) / (m + 2 : ℕ) =
      2 * Real.pi * (i * (m + 2 : ℕ) - i) / (m + 2 : ℕ) by push_cast; ring] at e
    exact (congrArg _ e).trans (hconj _ _ i)
  · obtain ⟨ρ, hρ, t, ht, h⟩ := hA.triangle ((m + 1) * (i + 1)) x (by
      have e : s ((m + 1) * ((m + 1) * (i + 1) + 1)) = s i := by
        rw [← hmul i (m * (i + 1) + 1)]
        congr 1
        ring
      rw [hback, e, hx, Finset.pair_comm])
    refine ⟨ρ, hρ, (i + 1 : ℕ) * (m + 2 : ℕ) - t, ?_, ?_⟩
    · push_cast at ht ⊢
      constructor <;> linarith [ht.1, ht.2]
    · rw [show 2 * Real.pi * t / (m + 2 : ℕ) = 2 * Real.pi * ((i + 1 : ℕ) * (m + 2 : ℕ) -
        ((i + 1 : ℕ) * (m + 2 : ℕ) - t)) / (m + 2 : ℕ) by rw [sub_sub_cancel]] at h
      exact (congrArg _ h).trans (hconj _ _ (i + 1))

end DefectTQFT.RTDefect

end
