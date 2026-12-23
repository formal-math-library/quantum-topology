/-
The group of the cores with the arch moved, for the rounded cores.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ArchMovedGroup
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CoreCurves

/-!
# The cores through their boxes

A rounded core is straight between its turns, and its turns lie within a hair of the vertices.  So
where it meets a box that only one sloping edge meets, its height determines the time up to the
period.  With this the criterion for the side with the arch moved applies to the cores.

## Main results

* `FarFloer.HaydenSundberg.injOn_pairCore_height`;
* `FarFloer.HaydenSundberg.eq_one_of_shelf_killed_pairCore`.
-/

open Set Knot Knot.PolygonChain
open scoped Real Manifold ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

open ArchMoved

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **The height tells the time**: on times less than a period apart at which a core is in a box
that only one sloping edge meets, the height is injective. -/
theorem injOn_pairCore_height {i : Fin 2} {k₀ : ℕ} {b : Point × Point}
    (hk₀ : k₀ < (pairCorePolygons i).length) (hlen : 1 < (pairCorePolygons i).length)
    (hclear : ∀ k < (pairCorePolygons i).length, k ≠ k₀ → Clear b.1 b.2
      ((pairCorePolygons i).getD (k % (pairCorePolygons i).length) (0, 0, 0))
      ((pairCorePolygons i).getD ((k + 1) % (pairCorePolygons i).length) (0, 0, 0)))
    (hslope : (coreEnd i k₀).2.1 ≠ (coreEnd i (k₀ + 1)).2.1) {S : Set ℝ}
    (hS : ∀ t ∈ S, pairCore i t ∈ intBox b) (hdiam : ∀ s ∈ S, ∀ t ∈ S, |s - t| < 2 * π) :
    InjOn (fun t => pairCore i t 1) S := by
  obtain ⟨hρ, hρ4⟩ := pairRounding_mem
  have hπ := Real.two_pi_pos
  set N := (pairCorePolygons i).length with hN
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.2 (length_pairCorePolygons_pos i)
  -- a point of the box is near the edge
  have key : ∀ t ∈ S, ∀ j : ℤ, t * N / (2 * π) ∈ Icc (j - pairRounding) (j + 1 + pairRounding) →
      j % (N : ℤ) = k₀ := by
    intro t ht j hj
    obtain ⟨x, hx, hd⟩ := exists_mem_segment_near hρ hρ4 (v := coreVertex i)
      (norm_coreVertex_sub_le i) hj
    obtain ⟨a, ha, haj, he⟩ := exists_coreEnd i j
    have h₀ := he 0
    have h₁ := he 1
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h₀ h₁
    rw [h₀, h₁] at hx
    by_contra hne
    refine notMem_intBox_of_clear (hclear a ha fun h => hne ?_) hx (hd.trans ?_) (hS t ht)
    · rw [← haj, h]
    · norm_num [pairRounding]
  -- so it is on the straight part of that edge
  have line : ∀ t ∈ S, ∃ j : ℤ, j % (N : ℤ) = k₀ ∧ pairCore i t 1 =
      (1/200000 : ℝ) * ((coreEnd i k₀).2.1 + (t * N / (2 * π) - j) *
        (((coreEnd i (k₀ + 1)).2.1 : ℝ) - (coreEnd i k₀).2.1)) := by
    intro t ht
    set τ := t * (N : ℝ) / (2 * π) with hτ
    have hfl := Int.floor_le τ
    have hfl' := Int.lt_floor_add_one τ
    have hj := key t ht ⌊τ⌋ ⟨by linarith, by linarith⟩
    have hnext : ∀ z : ℤ, z % (N : ℤ) = k₀ → (z + 1) % (N : ℤ) ≠ k₀ := fun z hz h => by
      have hd : (N : ℤ) ∣ 1 := by
        have := Int.sub_emod (z + 1) z N
        rw [add_sub_cancel_left, h, hz, sub_self, Int.zero_emod] at this
        exact Int.dvd_of_emod_eq_zero this
      have := Int.le_of_dvd one_pos hd
      omega
    have hlo : ⌊τ⌋ + pairRounding ≤ τ := by
      by_contra hn
      refine hnext (⌊τ⌋ - 1) (key t ht _ ?_) (by rwa [sub_add_cancel])
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hhi : τ ≤ ⌊τ⌋ + 1 - pairRounding := by
      by_contra hn
      refine hnext ⌊τ⌋ hj (key t ht _ ?_)
      push_cast
      exact ⟨by linarith, by linarith⟩
    refine ⟨⌊τ⌋, hj, ?_⟩
    obtain ⟨a, ha, haj, he⟩ := exists_coreEnd i ⌊τ⌋
    have hak : a = k₀ := by exact_mod_cast haj.trans hj
    subst hak
    have h₀ := he 0
    have h₁ := he 1
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h₀ h₁
    rw [pairCore_eq_line i ⌊τ⌋ ⟨hlo, hhi⟩, h₀, h₁]
    simp [point, -Int.self_sub_floor]
    ring
  intro s hs t ht hst
  obtain ⟨j, hj, hjs⟩ := line s hs
  obtain ⟨l, hl, hlt⟩ := line t ht
  have hst' : pairCore i s 1 = pairCore i t 1 := hst
  have hne : ((coreEnd i (k₀ + 1)).2.1 : ℝ) - (coreEnd i k₀).2.1 ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast hslope.symm)
  have htime : s * N / (2 * π) - j = t * N / (2 * π) - l := by
    apply mul_right_cancel₀ hne
    linarith
  obtain ⟨m, hm⟩ : (N : ℤ) ∣ j - l := Int.dvd_of_emod_eq_zero (by
    rw [Int.sub_emod, hj, hl, sub_self, Int.zero_emod])
  have hsub : s - t = (m : ℝ) * (2 * π) := by
    have hm' : (j : ℝ) - l = N * m := by exact_mod_cast hm
    field_simp at htime
    apply mul_right_cancel₀ hN₀.ne'
    linear_combination htime + 2 * π * hm'
  have h := hdiam s hs t ht
  rw [hsub, abs_mul, abs_of_pos hπ, mul_lt_iff_lt_one_left hπ, ← Int.cast_abs] at h
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hsub
  exact hsub

/-- **The side with the arch moved, for the cores**: a homomorphism of the group of the placed
cores that kills the loops of the shelf contractible in the thick sheet is trivial. -/
theorem eq_one_of_shelf_killed_pairCore {L : Knot.Link (𝓡 3) E3 2}
    (hL : ∀ i t, L i t = pairPlacement 1 (pairCore i t)) (T : Knot.Tube L) {G : Type*} [Group G]
    {p₀ : L.complementOf Finset.univ}
    (φ : FundamentalGroup (L.complementOf Finset.univ) p₀ →* G)
    (hφ : ∀ γ : C(Circle, L.complementOf Finset.univ), (∀ z, (γ z : E3) ∈ pairSheet.shelf) →
      ∀ γ' : C(Circle, {p : E3 | 1 ≤ pairSheet.colFun p}), (∀ z, (γ' z : E3) = γ z) →
        γ'.Nullhomotopic → FundamentalGroup.KillsLoop φ γ) :
    φ = 1 := by
  obtain ⟨e, he, hper, hnear, -⟩ := exists_pairCore_natBreaks
  have hnear' : ∀ i k, ∀ t ∈ Icc (e i k) (e i (k + 1)), ∃ x ∈ segment ℝ
      (point ((200000 : ℕ) : ℝ)⁻¹
        ((pairCorePolygons i).getD (k % (pairCorePolygons i).length) (0, 0, 0)))
      (point ((200000 : ℕ) : ℝ)⁻¹
        ((pairCorePolygons i).getD ((k + 1) % (pairCorePolygons i).length) (0, 0, 0))),
      ‖pairCore i t - x‖ ≤ 1/10000 := fun i k t ht =>
    (hnear i k t ht).imp fun x h => ⟨h.1, h.2.trans (by norm_num)⟩
  have hlen : ∀ i, e i (pairCorePolygons i).length = e i 0 + 2 * π := fun i => by
    simpa using hper i 0
  have hdiam : ∀ i k, k + 1 < (pairCorePolygons i).length →
      ∀ s ∈ Icc (e i k) (e i (k + 1)), ∀ t ∈ Icc (e i k) (e i (k + 1)), |s - t| < 2 * π := by
    intro i k hk s hs t ht
    have h₁ : e i 0 ≤ e i k := (he i).monotone (Nat.zero_le _)
    have h₂ : e i (k + 1) < e i (pairCorePolygons i).length := he i hk
    rw [hlen] at h₂
    exact abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hregion : ∀ i t, pairCore i t ∈ pairSheet.modelRegion := fun i t => by
    simpa using pairCore_mem_region i t (s := 0) (by simp)
  refine eq_one_of_shelf_killed_archMoved hL hregion periodic_pairCore hlen hnear'
    (fun i => (contDiff_pairCore i).continuous) he ?_ ?_ T φ hφ
  · refine injOn_pairCore_height (k₀ := 41) (b := archBox) (by decide) (by decide)
      (fun k hk hne => clear_archBox 0 k hk fun h => hne h.2) (by decide) ?_
      fun s hs t ht => hdiam 0 41 (by decide) s hs.1 t ht.1
    rintro t ⟨ht, h₁, h₂⟩
    obtain ⟨x, hx, hd⟩ := hnear' 0 41 t ht
    obtain ⟨α, β, -, -, hab, e₀, -, e₂⟩ := exists_combination_near hx hd
    norm_num [pairCorePolygons, abs_le] at e₀ e₂
    refine mem_intBox_of_between (x₀ := -50) (x₁ := 150) (z₀ := -2) (z₁ := 2) ⟨?_, ?_⟩ ⟨h₁, h₂⟩
      ⟨?_, ?_⟩ (mk_mem_intBox_iff.2 (by norm_num [archBox]))
      (mk_mem_intBox_iff.2 (by norm_num [archBox])) <;> linarith
  · refine injOn_pairCore_height (k₀ := 78) (b := bandBox) (by decide) (by decide)
      clear_bandBox (by decide) ?_ fun s hs t ht => hdiam 1 78 (by decide) s hs.1 t ht.1
    rintro t ⟨ht, h₁, h₂⟩
    obtain ⟨x, hx, hd⟩ := hnear' 1 78 t ht
    obtain ⟨α, β, -, -, hab, e₀, -, e₂⟩ := exists_combination_near hx hd
    norm_num [pairCorePolygons, abs_le] at e₀ e₂
    refine mem_intBox_of_between (x₀ := 334) (x₁ := 471) (z₀ := -2) (z₁ := 2) ⟨?_, ?_⟩ ⟨h₁, h₂⟩
      ⟨?_, ?_⟩ (mk_mem_intBox_iff.2 (by norm_num [bandBox]))
      (mk_mem_intBox_iff.2 (by norm_num [bandBox])) <;> linarith

end FarFloer.HaydenSundberg

end
