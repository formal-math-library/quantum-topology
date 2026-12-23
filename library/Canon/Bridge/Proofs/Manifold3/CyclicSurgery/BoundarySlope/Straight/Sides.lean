/-
The two sides of a surface alternate along the circles that it has on a boundary torus.
-/
import Canon.TopManifold.Boundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sides along the torus

Two closed sets cover a manifold and are the two half spaces in a boundary chart at each common
point of the torus.  When their common points on the torus are `n` equally spaced parallel circles,
the annuli between them lie alternately in the two sets, so `n = 2 m`, and after a turn of the
second coordinate the sets are told apart by the sign of `Im (z ^ m)`.

## Main results

* `CyclicSurgery.exists_turn_alternating`
-/

open Set Topology Real Metric

namespace CyclicSurgery

/-- The sine keeps the sign `(-1) ^ j` strictly between `j` and `j + 1` half turns. -/
theorem neg_one_pow_mul_sin_pos {j : ℕ} {t : ℝ} (ht : t ∈ Ioo (j : ℝ) (j + 1)) :
    0 < (-1) ^ j * sin (π * t) := by
  have h : sin (π * t) = (-1) ^ j * sin (π * (t - j)) := by
    rw [show π * t = π * (t - j) + j * π by ring, sin_add_nat_mul_pi]
  rw [h, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨j, rfl⟩, one_mul]
  exact sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (by linarith [ht.1]))
    (mul_lt_of_lt_one_right pi_pos (by linarith [ht.2]))

/-- **Alternation.** The circles are even in number and, after a turn of the second coordinate,
the sign of `Im (z ^ m)` tells the sides. -/
theorem exists_turn_alternating {M : Type*} [TopologicalSpace M] {τ : Circle × Circle → M}
    {A₁ A₂ : Set M} (hτ : IsEmbedding τ) (hbd : range τ = TopManifold.boundary 3 M)
    (h₁ : IsClosed A₁) (h₂ : IsClosed A₂) (hu : A₁ ∪ A₂ = univ)
    (hchart : ∀ x ∈ A₁ ∩ A₂, x ∈ range τ →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source ∧ (Φ x).1 0 = 0 ∧
        ∀ y ∈ Φ.source, (y ∈ A₁ ↔ 0 ≤ (Φ y).1 2) ∧ (y ∈ A₂ ↔ (Φ y).1 2 ≤ 0))
    {n : ℕ} (hn : 0 < n)
    (hcirc : τ ⁻¹' (A₁ ∩ A₂) = univ ×ˢ ((fun k : ℕ => Circle.exp (2 * π * k / n)) '' Iio n)) :
    ∃ (m : ℕ) (a : Circle), 0 < m ∧ n = 2 * m ∧ ∀ u z : Circle,
      (τ (u, a * z) ∈ A₁ ↔ ((z : ℂ) ^ m).im ≤ 0) ∧ (τ (u, a * z) ∈ A₂ ↔ 0 ≤ ((z : ℂ) ^ m).im) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let pt : ℝ → Circle := fun t => Circle.exp (2 * π * t / n)
  have hpt_add : ∀ t, pt (t + n) = pt t := fun t => by
    simp only [pt]
    rw [show 2 * π * (t + n) / n = 2 * π * t / n + 2 * π by field_simp, Circle.exp_add,
      Circle.exp_two_pi, mul_one]
  have hpt_eq : ∀ s t, pt s = pt t → ∃ k : ℤ, s = t + k * n := fun s t h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    refine ⟨k, ?_⟩
    field_simp at hk
    nlinarith [pi_pos]
  have hroot : ∀ (t : ℝ) (u : Circle), τ (u, pt t) ∈ A₁ ∩ A₂ ↔ ∃ k : ℤ, t = k := fun t u => by
    rw [← mem_preimage, hcirc]
    constructor
    · rintro ⟨-, k, -, hk⟩
      obtain ⟨j, hj⟩ := hpt_eq t k hk.symm
      exact ⟨k + j * n, by rw [hj]; push_cast; ring⟩
    · rintro ⟨k, rfl⟩
      have h0 : 0 ≤ k % n := Int.emod_nonneg k (by omega)
      refine ⟨mem_univ _, (k % n).toNat, ?_, ?_⟩
      · show (k % n).toNat < n
        have := Int.emod_lt_of_pos k (show (0 : ℤ) < n by omega)
        omega
      · refine Circle.exp_eq_exp.2 ⟨-(k / n), ?_⟩
        have e : ((k % n).toNat : ℝ) = (k : ℝ) - (k / n : ℤ) * n := by
          have h := Int.mul_ediv_add_emod k n
          have h' : ((k % n).toNat : ℤ) = k - (k / n) * n := by
            rw [Int.toNat_of_nonneg h0]; linarith
          exact_mod_cast h'
        rw [e]
        push_cast
        field_simp
        ring
  let arc : ℕ → Set (Circle × Circle) := fun k => univ ×ˢ (pt '' Ioo (k : ℝ) (k + 1))
  have harc : ∀ k, τ '' arc k ⊆ A₂ᶜ ∨ τ '' arc k ⊆ A₁ᶜ := fun k => by
    have hc : IsPreconnected (τ '' arc k) :=
      ((isPreconnected_univ.prod (isPreconnected_Ioo.image pt (by fun_prop)))).image τ
        hτ.continuous.continuousOn
    have hmiss : ∀ q ∈ arc k, τ q ∉ A₁ ∩ A₂ := by
      rintro ⟨u, w⟩ ⟨-, t, ht, rfl⟩ h
      obtain ⟨j, rfl⟩ := (hroot t u).1 h
      have h1 : (k : ℤ) < j := by exact_mod_cast ht.1
      have h2 : j < (k : ℤ) + 1 := by exact_mod_cast ht.2
      omega
    refine (IsPreconnected.subset_or_subset h₂.isOpen_compl h₁.isOpen_compl ?_ ?_ hc)
    · rw [disjoint_compl_left_iff_subset]
      exact fun y hy => ((hu.symm ▸ mem_univ y : y ∈ A₁ ∪ A₂)).resolve_left hy
    · rintro _ ⟨q, hq, rfl⟩
      exact not_and_or.1 (hmiss q hq) |>.symm.imp id id
  let σ : ℕ → Prop := fun k => τ (1, pt (k + 1 / 2)) ∈ A₁
  have hmid : ∀ k : ℕ, τ (1, pt (k + 1 / 2)) ∈ τ '' arc k := fun k =>
    mem_image_of_mem τ ⟨mem_univ _, _, ⟨by linarith, by linarith⟩, rfl⟩
  have hone : ∀ k, σ k → ∀ q ∈ arc k, τ q ∈ A₁ ∧ τ q ∉ A₂ := fun k hk q hq => by
    have h := (harc k).resolve_right fun h => h (hmid k) hk
    have := h (mem_image_of_mem τ hq)
    exact ⟨((hu.symm ▸ mem_univ (τ q) : τ q ∈ A₁ ∪ A₂)).resolve_right this, this⟩
  have htwo : ∀ k, ¬ σ k → ∀ q ∈ arc k, τ q ∈ A₂ ∧ τ q ∉ A₁ := fun k hk q hq => by
    have h : τ '' arc k ⊆ A₁ᶜ := (harc k).resolve_left fun h =>
      hk (((hu.symm ▸ mem_univ _ : τ (1, pt (k + 1 / 2)) ∈ A₁ ∪ A₂)).resolve_right (h (hmid k)))
    have := h (mem_image_of_mem τ hq)
    exact ⟨((hu.symm ▸ mem_univ (τ q) : τ q ∈ A₁ ∪ A₂)).resolve_left this, this⟩
  -- the two sides meet at every circle
  have hflip : ∀ k, σ (k + 1) ↔ ¬ σ k := fun k => by
    have hx := (hroot ((k : ℝ) + 1) 1).2 ⟨(k : ℤ) + 1, by push_cast; ring⟩
    obtain ⟨Φ, hxΦ, hx0, hΦ⟩ := hchart _ hx (mem_range_self _)
    have hW : IsOpen (univ ×ˢ (pt '' Ioo (k : ℝ) (k + 2)) : Set (Circle × Circle)) := by
      refine isOpen_univ.prod ?_
      have : pt '' Ioo (k : ℝ) (k + 2) =
          Circle.exp '' ((Homeomorph.mulLeft₀ (2 * π / n) (by positivity)) ''
            Ioo (k : ℝ) (k + 2)) := by
        rw [image_image]
        refine image_congr fun t _ => ?_
        show Circle.exp (2 * π * t / n) = Circle.exp (2 * π / n * t)
        congr 1
        ring
      rw [this]
      exact Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _
        ((Homeomorph.mulLeft₀ _ _).isOpen_image.2 isOpen_Ioo)
    obtain ⟨O, hO, hOW⟩ := hτ.isInducing.isOpen_iff.1 hW
    have hxO : τ (1, pt ((k : ℝ) + 1)) ∈ O := by
      rw [← mem_preimage, hOW]
      exact ⟨mem_univ _, _, ⟨by linarith, by linarith⟩, rfl⟩
    have hopen : IsOpen (Φ.target ∩ Φ.symm ⁻¹' O) := Φ.symm.isOpen_inter_preimage hO
    have hmem : Φ (τ (1, pt ((k : ℝ) + 1))) ∈ Φ.target ∩ Φ.symm ⁻¹' O :=
      ⟨Φ.map_source hxΦ, by rwa [mem_preimage, Φ.left_inv hxΦ]⟩
    obtain ⟨O₁, hO₁, hO₁e⟩ := isOpen_induced_iff.1 hopen
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO₁ _ (hO₁e.symm ▸ hmem :
      Φ (τ (1, pt ((k : ℝ) + 1))) ∈ Subtype.val ⁻¹' O₁)
    have hx2 : (Φ (τ (1, pt ((k : ℝ) + 1)))).1 2 = 0 :=
      le_antisymm ((hΦ _ hxΦ).2.1 hx.2) ((hΦ _ hxΦ).1.1 hx.1)
    -- on the boundary the chart has points of both signs
    have hsigned : ∀ δ : ℝ, |δ| < ε → δ ≠ 0 →
        ∃ j, (j = k ∨ j = k + 1) ∧ ∃ q ∈ arc j, (0 ≤ δ ↔ τ q ∈ A₁) := by
      intro δ hδ hδ0
      let v : EuclideanHalfSpace 3 :=
        ⟨(Φ (τ (1, pt ((k : ℝ) + 1)))).1 + EuclideanSpace.single 2 δ, by simp [hx0]⟩
      have hv : v ∈ Φ.target ∩ Φ.symm ⁻¹' O := hO₁e ▸ (hball (by
        rw [mem_ball, dist_eq_norm]
        simpa [v] using hδ) : v ∈ Subtype.val ⁻¹' O₁)
      have hvs : Φ.symm v ∈ Φ.source := Φ.map_target hv.1
      have hv0 : (Φ (Φ.symm v)).1 0 = 0 := by rw [Φ.right_inv hv.1]; simp [v, hx0]
      obtain ⟨q, hq⟩ : Φ.symm v ∈ range τ := hbd.symm ▸ ⟨Φ, hvs, hv0⟩
      have hv2 : (Φ (τ q)).1 2 = δ := by rw [hq, Φ.right_inv hv.1]; simp [v, hx2]
      have hqW : q ∈ univ ×ˢ (pt '' Ioo (k : ℝ) (k + 2)) := by
        rw [← hOW, mem_preimage, hq]; exact hv.2
      obtain ⟨u, w⟩ := q
      obtain ⟨-, t, ht, rfl⟩ := hqW
      have hsrc : τ (u, pt t) ∈ Φ.source := hq ▸ hvs
      have hne : t ≠ (k : ℝ) + 1 := fun h => by
        have := (hroot t u).2 ⟨(k : ℤ) + 1, by rw [h]; push_cast; ring⟩
        have h1 := (hΦ _ hsrc).1.1 this.1
        have h2 := (hΦ _ hsrc).2.1 this.2
        rw [hv2] at h1 h2
        exact hδ0 (le_antisymm h2 h1)
      have hiff : 0 ≤ δ ↔ τ (u, pt t) ∈ A₁ := by rw [(hΦ _ hsrc).1, hv2]
      rcases hne.lt_or_gt with h | h
      · exact ⟨k, .inl rfl, (u, pt t), ⟨mem_univ _, t, ⟨ht.1, h⟩, rfl⟩, hiff⟩
      · refine ⟨k + 1, .inr rfl, (u, pt t), ⟨mem_univ _, t, ⟨?_, ?_⟩, rfl⟩, hiff⟩ <;>
          push_cast <;> linarith [ht.2]
    obtain ⟨i, hi, p, hp, hpA⟩ := hsigned (ε / 2) (by rw [abs_of_pos] <;> linarith)
      (by linarith)
    obtain ⟨j, hj, q, hq, hqA⟩ := hsigned (-(ε / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith)
      (by linarith)
    have hσi : σ i := by_contra fun h => (htwo i h p hp).2 (hpA.1 (by linarith))
    have hσj : ¬ σ j := fun h => absurd (hqA.2 (hone j h q hq).1) (by linarith)
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> tauto
  have hpar : ∀ k, σ k ↔ (σ 0 ↔ Even k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [hflip, ih, Nat.even_add_one]; tauto
  have heven : Even n := by
    have h : σ n ↔ σ 0 := by
      simp only [σ, Nat.cast_zero, zero_add]
      rw [add_comm (n : ℝ), hpt_add]
    have := hpar n
    tauto
  obtain ⟨m, rfl⟩ := heven
  classical
  let s : ℕ := if σ 0 then 1 else 0
  have hs : ∀ j, σ (j + s) ↔ Odd j := fun j => by
    rw [hpar, Nat.even_add]
    simp only [s]
    split_ifs with h <;> simp [h, ← Nat.not_even_iff_odd]
  refine ⟨m, pt s, by omega, by omega, fun u z => ?_⟩
  obtain ⟨θ, hθ0, rfl⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ Circle.exp θ = z := by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    refine ⟨2 * π * Int.fract (θ / (2 * π)), mul_nonneg two_pi_pos.le (Int.fract_nonneg _),
      Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π)⌋, ?_⟩⟩
    simp only [Int.fract]; push_cast; field_simp; ring
  set t : ℝ := θ * (m + m : ℕ) / (2 * π) with htdef
  have ht0 : 0 ≤ t := by positivity
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have ez : pt s * Circle.exp θ = pt (s + t) := by
    simp only [pt, ← Circle.exp_add, htdef]
    congr 1
    push_cast
    field_simp
  have eim : ((Circle.exp θ : ℂ) ^ m).im = sin (π * t) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul,
      show (m : ℂ) * (θ * Complex.I) = ((m * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, htdef]
    congr 1
    push_cast
    field_simp
    ring
  rw [ez, eim]
  have hj := Nat.floor_le ht0
  rcases hj.eq_or_lt with heq | hlt
  · obtain ⟨hA₁, hA₂⟩ := (hroot (s + t) u).2 ⟨(s : ℤ) + ⌊t⌋₊, by push_cast; rw [heq]⟩
    have : sin (π * t) = 0 := by rw [← heq, mul_comm]; exact sin_nat_mul_pi _
    exact ⟨iff_of_true hA₁ this.le, iff_of_true hA₂ this.ge⟩
  · have hsign := neg_one_pow_mul_sin_pos ⟨hlt, Nat.lt_floor_add_one t⟩
    have hmem : (u, pt (s + t)) ∈ arc (⌊t⌋₊ + s) := ⟨mem_univ _, _,
      ⟨by push_cast; linarith, by push_cast; linarith [Nat.lt_floor_add_one t]⟩, rfl⟩
    by_cases hodd : Odd ⌊t⌋₊
    · rw [hodd.neg_one_pow] at hsign
      obtain ⟨ha, hb⟩ := hone _ ((hs _).2 hodd) _ hmem
      exact ⟨iff_of_true ha (by linarith), iff_of_false hb (by linarith)⟩
    · rw [(Nat.not_odd_iff_even.1 hodd).neg_one_pow] at hsign
      obtain ⟨ha, hb⟩ := htwo _ (fun h => hodd ((hs _).1 h)) _ hmem
      exact ⟨iff_of_false hb (by linarith), iff_of_true ha (by linarith)⟩

end CyclicSurgery
