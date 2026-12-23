import Canon.Lemmas.ComplementaryLemmas.Associahedron.Sides
import Mathlib.Tactic.Linarith

/-!
# The inequalities of Loday's associahedron

For a triangulation of the polygon with the vertices `0, …, n` the coordinates of Loday's point that
belong to the vertices between `p` and `q` add up to at least `(q - p) (q - p - 1) / 2`, and to this
number exactly if the segment from `p` to `q` is a side of a triangle.

* `ComplementaryLemmas.Triangulation.between`: the sum of the coordinates between two vertices.
* `ComplementaryLemmas.Triangulation.between_lodayVertex`: the inequality.
-/

open Associahedron

namespace ComplementaryLemmas.Triangulation

variable {n : ℕ}

/-- The sum of the first `k` coordinates. -/
def partialSum (n k : ℕ) : (Fin (n - 1) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i with i.val < k, LinearMap.proj i

theorem partialSum_succ {k : ℕ} (hk : k < n - 1) (x : Fin (n - 1) → ℝ) :
    partialSum n (k + 1) x = partialSum n k x + x ⟨k, hk⟩ := by
  have h : (Finset.univ.filter fun i : Fin (n - 1) => i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin (n - 1) => i.val < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [partialSum, h, Finset.sum_insert (by simp), add_comm]
  rfl

/-- The sum of the coordinates that belong to the vertices between `p` and `q`. -/
def between (n p q : ℕ) : (Fin (n - 1) → ℝ) →ₗ[ℝ] ℝ :=
  partialSum n (q - 1) - partialSum n p

theorem between_add {p v q : ℕ} (h₁ : p < v) (h₂ : v < q) (h₃ : q ≤ n) (x : Fin (n - 1) → ℝ) :
    between n p q x = between n p v x + x ⟨v - 1, by omega⟩ + between n v q x := by
  have h := partialSum_succ (n := n) (k := v - 1) (by omega) x
  rw [show v - 1 + 1 = v by omega] at h
  simp only [between, LinearMap.sub_apply, h]
  ring

/-- The number of pairs in a set with `k` elements. -/
noncomputable def pairs (k : ℝ) : ℝ :=
  k * (k - 1) / 2

/-- Loday's point has the coordinate `(v - a) (b - v)` at the middle vertex `v` of a triangle with
the vertices `a < v < b`. -/
theorem lodayVertex_eq {F : Face n} {a v b : ℕ} (h₁ : Side F a v) (h₂ : Side F v b)
    (h₃ : Side F a b) (i : Fin (n - 1)) (hi : i.val = v - 1) :
    lodayVertex F i = (v - a) * (b - v) := by
  have ha := h₁.1
  have hb := h₂.1
  have hn := h₂.2.1
  rw [lodayVertex, Finset.sum_eq_single_of_mem
    ((⟨a, by omega⟩, ⟨v, by omega⟩, ⟨b, by omega⟩) : Fin (n + 1) × Fin (n + 1) × Fin (n + 1))]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Fin.mk_lt_mk.2 ha, Fin.mk_lt_mk.2 hb, by omega, (side_iff F (Fin.mk_lt_mk.2 ha)).1 h₁,
      (side_iff F (Fin.mk_lt_mk.2 hb)).1 h₂, (side_iff F (Fin.mk_lt_mk.2 (ha.trans hb))).1 h₃⟩
  · rintro ⟨a', v', b'⟩ ht hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := ht
    have hv : v'.val = v := by omega
    rw [← side_iff F k₁, hv] at k₄
    rw [← side_iff F k₂, hv] at k₅
    rw [← side_iff F (k₁.trans k₂)] at k₆
    obtain ⟨e, e'⟩ := apex_unique k₄ k₅ k₆ h₁ h₂ h₃
    exact absurd (Prod.ext (Fin.ext e) (Prod.ext (Fin.ext hv) (Fin.ext e'))) hne

/-- The inequality for a pair of vertices, and the case of equality. -/
theorem between_lodayVertex {F : Face n} (hF : IsMin F) {p q : ℕ} (h : p < q) (hq : q ≤ n) :
    pairs (q - p) ≤ between n p q (fun i => (lodayVertex F i : ℝ)) ∧
      (between n p q (fun i => (lodayVertex F i : ℝ)) = pairs (q - p) ↔ Side F p q) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, k = q - p := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing p q with
  | _ k ih =>
    by_cases h₁ : q = p + 1
    · subst h₁
      have h₀ : between n p (p + 1) (fun i => (lodayVertex F i : ℝ)) = 0 := by
        simp [between]
      have h₀' : pairs (((p + 1 : ℕ) : ℝ) - p) = 0 := by
        simp [pairs]
      rw [h₀, h₀']
      exact ⟨le_rfl, iff_of_true rfl ⟨h, hq, .inl rfl⟩⟩
    -- the shortest side `(a, b)` above the pair, and its triangle
    obtain ⟨⟨a, b⟩, hab, hmin⟩ := Finset.exists_min_image
      ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun t =>
        Side F t.1 t.2 ∧ t.1 ≤ p ∧ q ≤ t.2) (fun t => t.2 - t.1)
      ⟨(0, n), by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, le_rfl, .inr (.inl ⟨rfl, rfl⟩)⟩, by omega, hq⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.forall, and_imp]
      at hab hmin
    obtain ⟨-, hs, hap, hqb⟩ := hab
    have hbn := hs.2.1
    obtain ⟨v, hav, hvb, hs₁, hs₂⟩ := exists_between hF hs (by omega)
    have hpv : p < v := by
      by_contra hc
      have := hmin v b (by omega) (by omega) hs₂ (by omega) hqb
      omega
    have hvq : v < q := by
      by_contra hc
      have := hmin a v (by omega) (by omega) hs₁ hap (by omega)
      omega
    obtain ⟨i₁, e₁⟩ := ih (v - p) (by omega) hpv (by omega) rfl
    obtain ⟨i₂, e₂⟩ := ih (q - v) (by omega) hvq hq rfl
    have hL := lodayVertex_eq hs₁ hs₂ hs ⟨v - 1, by omega⟩ rfl
    rw [between_add hpv hvq hq, hL]
    push_cast [Nat.cast_sub hav.le, Nat.cast_sub hvb.le]
    have c₁ : (a : ℝ) ≤ p := Nat.cast_le.2 hap
    have c₂ : (q : ℝ) ≤ b := Nat.cast_le.2 hqb
    have c₃ : (p : ℝ) < v := Nat.cast_lt.2 hpv
    have c₄ : (v : ℝ) < q := Nat.cast_lt.2 hvq
    have key : pairs ((q : ℝ) - p) = pairs (v - p) + (v - p) * (q - v) + pairs (q - v) := by
      simp only [pairs]
      ring
    have hle : ((v : ℝ) - p) * (q - v) ≤ (v - a) * (b - v) := by
      apply mul_le_mul <;> linarith
    refine ⟨by rw [key]; linarith, fun he => ?_, fun hpq => ?_⟩
    · have h₂ : ((v : ℝ) - p) * (q - v) = (v - a) * (b - v) := by
        rw [key] at he
        linarith
      have ha : (a : ℝ) = p := by
        by_contra hne
        have : (a : ℝ) < p := lt_of_le_of_ne c₁ hne
        nlinarith
      have hb : (b : ℝ) = q := by
        by_contra hne
        have : (q : ℝ) < b := lt_of_le_of_ne c₂ (Ne.symm hne)
        nlinarith
      rwa [← Nat.cast_injective ha, ← Nat.cast_injective hb]
    · have := hmin p q (by omega) (by omega) hpq le_rfl le_rfl
      obtain rfl : a = p := by omega
      obtain rfl : b = q := by omega
      rw [e₁.2 hs₁, e₂.2 hs₂, key]

end ComplementaryLemmas.Triangulation
