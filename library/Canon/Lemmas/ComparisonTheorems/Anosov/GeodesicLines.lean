/-
Geodesic lines with the same ends in hyperbolic graphs.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.Rays
import Mathlib.Data.Int.LeastGreatest

/-!
# Geodesic lines with the same ends

* Two geodesic lines at bounded distance are uniformly close after one shift.
* Two geodesic rays from one vertex that are far apart at one index, for its size, stay so.
-/

open Filter SimpleGraph

namespace ComparisonTheorems.Anosov

variable {V : Type*} {Γ : SimpleGraph V} {δ : ℕ}

/-- Two geodesic lines at bounded distance are within `4 δ` of each other after one shift. -/
theorem exists_shift_dist_le (hΓ : Γ.Connected)
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    {c c' : ℤ → V} (hc : ∀ i j, i ≤ j → (Γ.dist (c i) (c j) : ℤ) = j - i)
    (hc' : ∀ i j, i ≤ j → (Γ.dist (c' i) (c' j) : ℤ) = j - i) {D : ℕ}
    (hD : ∀ i, Γ.dist (c i) (c' i) ≤ D) :
    ∃ k : ℤ, ∀ i, Γ.dist (c' i) (c (i + k)) ≤ 4 * δ := by
  -- the shift is read off from the distances to a far point of the first line
  obtain ⟨k, ⟨N₀, hN₀⟩, hk⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ N : ℕ, z = N - Γ.dist (c' 0) (c N)) ⟨D, by
      rintro z ⟨N, rfl⟩
      have h1 := hc 0 N (by omega)
      have h2 := hΓ.dist_triangle (u := c 0) (v := c' 0) (w := c N)
      have h3 := hD 0
      omega⟩ ⟨_, 0, rfl⟩
  have hfar : ∀ N : ℕ, N₀ ≤ N → (Γ.dist (c' 0) (c N) : ℤ) = N - k := by
    intro N hN
    have h1 := hk _ ⟨N, rfl⟩
    have h2 := hc N₀ N (by omega)
    have h3 := hΓ.dist_triangle (u := c' 0) (v := c N₀) (w := c N)
    omega
  refine ⟨k, fun i => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = N₀ + 10 * (i.natAbs + k.natAbs + D + δ + 1) := ⟨_, rfl⟩
  have e1 : (Γ.dist (c' i) (c N) : ℤ) ≤ N - i - k + δ ∧
      N - i - k - δ ≤ (Γ.dist (c' i) (c N) : ℤ) := by
    have hP := hfar N (by omega)
    have d1 := hD N
    have b2 := hc' i N (by omega)
    have b4 := hc' 0 N (by omega)
    have s7 := Γ.dist_comm (u := c' i) (v := c' 0)
    clear hk hfar hD
    rcases le_total 0 i with h | h
    · have h1 := hc' 0 i h
      have h2 := hδ (c' i) (c' 0) (c N) (c' N)
      have h3 := hΓ.dist_triangle (u := c' 0) (v := c' i) (w := c N)
      omega
    · have h1 := hc' i 0 h
      have h2 := hδ (c' 0) (c' i) (c N) (c' N)
      have h3 := hΓ.dist_triangle (u := c' i) (v := c' 0) (w := c N)
      omega
  have a1 := hc (-N) N (by omega)
  have b2 := hc' i N (by omega)
  have s3 := Γ.dist_comm (u := c N) (v := c (-N))
  have e2 : (Γ.dist (c' i) (c (-N)) : ℤ) ≤ Γ.dist (c' N) (c (-N)) - (N - i) + δ := by
    have d2 := hD (-N)
    have b1 := hc' (-N) N (by omega)
    have b3 := hc' (-N) i (by omega)
    have s1 := Γ.dist_comm (u := c' i) (v := c' (-N))
    have s4 := Γ.dist_comm (u := c' N) (v := c' (-N))
    have h := hδ (c' i) (c' N) (c (-N)) (c' (-N))
    clear e1
    omega
  have e3 : (Γ.dist (c' i) (c N) : ℤ) + Γ.dist (c' N) (c (-N)) ≤ N - i + 2 * N + δ := by
    have d1 := hD N
    have h := hδ (c' i) (c' N) (c N) (c (-N))
    have s2 := Γ.dist_comm (u := c N) (v := c' N)
    omega
  have a2 := hc (i + k) N (by omega)
  have a3 := hc (-N) (i + k) (by omega)
  have s5 := Γ.dist_comm (u := c N) (v := c (i + k))
  have s6 := Γ.dist_comm (u := c (i + k)) (v := c (-N))
  have h := hδ (c' i) (c N) (c (i + k)) (c (-N))
  clear hk hfar hD hN b2
  omega

/-- If two geodesic rays from one vertex are far apart at one index, compared with twice that
index, then they are so at each index. -/
theorem two_mul_le_dist_ray (hΓ : Γ.Connected)
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    {r r' : ℕ → V} (hr : ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i)
    (hr' : ∀ i j, i ≤ j → Γ.dist (r' i) (r' j) = j - i) (h0 : r 0 = r' 0) {D m : ℕ}
    (hm : D + 2 * δ < 2 * m) (h : 2 * m ≤ Γ.dist (r m) (r' m) + D) (n : ℕ) :
    2 * n ≤ Γ.dist (r n) (r' n) + (D + 2 * δ) := by
  rcases le_total n m with hn | hn
  · have h1 := hr n m hn
    have h2 := hr' n m hn
    have h3 := hΓ.dist_triangle (u := r m) (v := r n) (w := r' m)
    have h4 := hΓ.dist_triangle (u := r n) (v := r' n) (w := r' m)
    have h5 := Γ.dist_comm (u := r m) (v := r n)
    omega
  · have h1 := hr 0 m (by omega)
    have h2 := hr' 0 m (by omega)
    have h3 := hr 0 n (by omega)
    have h4 := hr' 0 n (by omega)
    have h5 := hr m n hn
    have h6 := hr' m n hn
    rw [← h0] at h2 h4
    have c1 := Γ.dist_comm (u := r' n) (v := r 0)
    have c2 := Γ.dist_comm (u := r' n) (v := r n)
    have c3 := Γ.dist_comm (u := r' m) (v := r 0)
    have c4 := Γ.dist_comm (u := r n) (v := r 0)
    have c5 := Γ.dist_comm (u := r m) (v := r 0)
    have c6 := Γ.dist_comm (u := r n) (v := r' m)
    have h7 := hδ (r m) (r n) (r' m) (r 0)
    have h8 := hδ (r' m) (r' n) (r n) (r 0)
    omega

end ComparisonTheorems.Anosov
