/-
The Verlinde formula for the number of colourings of a banded graph.
-/
import Canon.Lemmas.Verlinde.SineSums
import Canon.WRT.Colouring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp

/-!
# The Verlinde formula

The colourings of a banded graph index a basis of the space of the surface in which the graph
ends, so their number should be the dimension that the Verlinde formula gives.  It is:
`Checks.KirbyColours.ncard_colourings_eq_sum` proves, for every level `N` and every connected
graph with vertices of degree three, of genus `g`, with ends at points of colours `c`, that
`WRT.colourings` has

`∑ j, (N / (4 sin² θ_j)) ^ (g - 1) * ∏ x, sin ((c x + 1) θ_j) / sin θ_j`

elements, where `θ_j = 2 π j / N` and `1 ≤ j ≤ (N - 1) / 2`.  In particular the number depends on
the surface and the colours of its points alone, not on the graph.

The proof writes the condition at a vertex through the matrix of the `sin ((a + 1) θ_j)`
(`sum_sin_eq_ite_admissible`), whose rows and columns are orthogonal, and sums over the colours of
the edges first (`sum_prod_vertices_eq`).
-/

namespace Checks.KirbyColours

open Finset Matrix Real WRT

/-- Let `M` be a matrix with orthonormal columns and let the half-edges `H` of a connected graph
with vertices `W` lie in pairs on its edges `E`.  The sum over the labels of the edges of the
product of the weights `∑ l, g w l * ∏ h, M (τ (edge h)) l` of the vertices, `h` running through
the half-edges at `w`, is the sum of the products of the `g w l` with one `l` for all vertices. -/
theorem sum_prod_vertices_eq {W H E ι : Type*} [Fintype W] [Fintype H] [Fintype E] [Fintype ι]
    [DecidableEq W] [DecidableEq E] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : Mᵀ * M = 1) (site : H → W) (edge : H → E)
    (h2 : ∀ e, (univ.filter fun h => edge h = e).card = 2)
    (hc : (SimpleGraph.fromRel fun a b => ∃ h h', edge h = edge h' ∧ site h = a ∧
      site h' = b).Connected) (g : W → ι → ℝ) :
    ∑ τ : E → ι, ∏ w, ∑ l, g w l * ∏ h with site h = w, M (τ (edge h)) l =
      ∑ l, ∏ w, g w l := by
  classical
  have hM' : ∀ l l', ∑ a, M a l * M a l' = if l = l' then 1 else 0 := fun l l' => by
    have := congrFun (congrFun hM l) l'
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have hedge : ∀ (J : W → ι) (e : E), ∑ a, ∏ h with edge h = e, M a (J (site h)) =
      if ∀ h h', edge h = e → edge h' = e → J (site h) = J (site h') then 1 else 0 := by
    intro J e
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 (h2 e)
    have hx : edge x = e := by
      have : x ∈ univ.filter fun h => edge h = e := by rw [hs]; simp
      simpa using this
    have hy : edge y = e := by
      have : y ∈ univ.filter fun h => edge h = e := by rw [hs]; simp
      simpa using this
    simp only [hs, Finset.prod_pair hxy, hM']
    refine if_congr ⟨fun h a b ha hb => ?_, fun h => h x y hx hy⟩ rfl rfl
    have ha' : a ∈ ({x, y} : Finset H) := by rw [← hs]; simpa using ha
    have hb' : b ∈ ({x, y} : Finset H) := by rw [← hs]; simpa using hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [h]
  calc ∑ τ : E → ι, ∏ w, ∑ l, g w l * ∏ h with site h = w, M (τ (edge h)) l
      = ∑ τ : E → ι, ∑ J : W → ι, (∏ w, g w (J w)) * ∏ h, M (τ (edge h)) (J (site h)) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise univ site]
        congr 1
        refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun h hh => ?_
        rw [(Finset.mem_filter.1 hh).2]
    _ = ∑ J : W → ι, (∏ w, g w (J w)) * ∏ e, ∑ a, ∏ h with edge h = e, M a (J (site h)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [← Finset.mul_sum, Fintype.prod_sum]
        congr 1
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← Finset.prod_fiberwise univ edge]
        refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun h hh => ?_
        rw [(Finset.mem_filter.1 hh).2]
    _ = ∑ J : W → ι, if ∃ l, J = fun _ => l then ∏ w, g w (J w) else 0 := by
        refine Finset.sum_congr rfl fun J _ => ?_
        simp only [hedge, Finset.prod_ite_zero, Finset.prod_const_one, mul_ite, mul_one, mul_zero]
        refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
        · obtain ⟨w₀⟩ := hc.nonempty
          refine ⟨J w₀, funext fun w => ?_⟩
          obtain ⟨p⟩ := hc.preconnected w w₀
          induction p with
          | nil => rfl
          | cons hadj _ ih =>
            rw [← ih]
            obtain ⟨-, ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩⟩ := hadj
            · exact h _ (Finset.mem_univ _) x y rfl hxy.symm
            · exact h _ (Finset.mem_univ _) y x rfl hxy
        · rintro ⟨l, rfl⟩ e - x y - -
          rfl
    _ = ∑ l, ∏ w, g w l := by
        obtain ⟨w₀⟩ := hc.nonempty
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij (fun l _ => fun _ => l) (fun l _ => ?_) (fun l _ l' _ h => ?_)
          (fun J hJ => ?_) fun l _ => rfl).symm
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, l, rfl⟩
        · exact congrFun h w₀
        · obtain ⟨l, rfl⟩ := (Finset.mem_filter.1 hJ).2
          exact ⟨l, Finset.mem_univ _, rfl⟩

/-- **The fusion rule** of the colours at a level, as a sum over the labels. -/
theorem sum_sin_mul_sin_mul_sin {r a : ℕ} (ha : 0 < a) (har : a < r) {b c : ℕ} (hb : b ≤ r)
    (hc : c ≤ r) :
    ∑ j ∈ range r, sin (π * a * j / r) * sin (π * b * j / r) * sin (π * c * j / r) /
        sin (π * j / r) =
      if (a + b + c) % 2 = 1 ∧ a < b + c ∧ b < a + c ∧ c < a + b ∧ a + b + c < 2 * r
        then (r : ℝ) / 2 else 0 := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (ha.trans har).ne'
  have h0 (x : ℝ) (j : ℕ) : x * sin (π * r * j / r) = 0 := by
    rw [show π * r * j / r = j * π by field_simp, sin_nat_mul_pi, mul_zero]
  induction b using Nat.twoStepInduction generalizing c with
  | zero =>
    rw [if_neg (by omega)]
    simp
  | one =>
    obtain rfl | hc₀ := Nat.eq_zero_or_pos c
    · rw [if_neg (by omega)]
      simp
    obtain rfl | hcr := hc.eq_or_lt
    · rw [if_neg (by omega)]
      exact sum_eq_zero fun j _ => by rw [h0, zero_div]
    rw [sum_congr rfl (g := fun j : ℕ => sin (π * a * j / r) * sin (π * c * j / r)) fun j hj => ?_,
      Verlinde.sum_sin_mul_sin_pi_div r a c ha har hc₀ hcr]
    · exact if_congr (by omega) rfl rfl
    · obtain rfl | hj₀ := Nat.eq_zero_or_pos j
      · simp
      have := (Verlinde.sin_pi_mul_div_pos j r hj₀ (mem_range.1 hj)).ne'
      rw [Nat.cast_one, mul_one]
      field_simp
  | more b ih₀ ih₁ =>
    obtain _ | c := c
    · rw [if_neg (by omega)]
      simp
    obtain hcr | hcr := hc.eq_or_lt
    · rw [if_neg (by omega), hcr]
      exact sum_eq_zero fun j _ => by rw [h0, zero_div]
    have key (j : ℕ) : sin (π * a * j / r) * sin (π * (b + 2 : ℕ) * j / r) *
        sin (π * (c + 1 : ℕ) * j / r) / sin (π * j / r) =
        sin (π * a * j / r) * sin (π * (b + 1 : ℕ) * j / r) *
          sin (π * (c + 2 : ℕ) * j / r) / sin (π * j / r) +
        sin (π * a * j / r) * sin (π * (b + 1 : ℕ) * j / r) *
          sin (π * c * j / r) / sin (π * j / r) -
        sin (π * a * j / r) * sin (π * b * j / r) *
          sin (π * (c + 1 : ℕ) * j / r) / sin (π * j / r) := by
      have e (d : ℕ) : sin (π * (d + 2 : ℕ) * j / r) =
          2 * cos (π * j / r) * sin (π * (d + 1 : ℕ) * j / r) - sin (π * d * j / r) := by
        rw [show π * (d + 2 : ℕ) * j / r = π * (d + 1 : ℕ) * j / r + π * j / r by push_cast; ring,
          show π * d * j / r = π * (d + 1 : ℕ) * j / r - π * j / r by push_cast; ring,
          sin_add, sin_sub]
        ring
      rw [e b, e c]
      ring
    rw [sum_congr rfl fun j _ => key j, sum_sub_distrib, sum_add_distrib, ih₁ (by omega) (by omega),
      ih₁ (by omega) (by omega), ih₀ (by omega) hc]
    split_ifs <;> first | (exfalso; omega) | ring1

/-- A sum over the numbers below `2 m + 1` of a function `f` with `f (2 m + 1 - j) = f j` is twice
the sum over the even ones. -/
theorem sum_range_eq_two_mul {f : ℕ → ℝ} (m : ℕ) (h0 : f 0 = 0)
    (h : ∀ j, j < m → f (2 * (m - 1 - j) + 1) = f (2 * (j + 1))) :
    ∑ j ∈ range (2 * m + 1), f j = 2 * ∑ j ∈ range m, f (2 * (j + 1)) := by
  have key (n : ℕ) : ∑ j ∈ range (2 * n + 1), f j =
      f 0 + ∑ j ∈ range n, f (2 * j + 1) + ∑ j ∈ range n, f (2 * (j + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, sum_range_succ, show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
      ring
  rw [key, h0, ← sum_range_reflect (fun j => f (2 * j + 1)) m,
    sum_congr rfl fun j hj => h j (mem_range.1 hj)]
  ring

/-- For an odd multiple the sine is the same at `2 m + 1 - j` and at `j`. -/
theorem sin_odd_reflect (a : ℕ) {m i : ℕ} (hi : i < m) :
    sin (π * (2 * a + 1 : ℕ) * (2 * (m - 1 - i) + 1 : ℕ) / (2 * m + 1 : ℕ)) =
      sin (π * (2 * a + 1 : ℕ) * (2 * (i + 1) : ℕ) / (2 * m + 1 : ℕ)) := by
  have hm : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h₁ : ((2 * (m - 1 - i) + 1 : ℕ) : ℝ) = (2 * m + 1 : ℕ) - (2 * (i + 1) : ℕ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (by omega : 2 * (m - 1 - i) + 1 + 2 * (i + 1) = 2 * m + 1)
  have h₂ : π * (2 * a + 1 : ℕ) * (2 * (m - 1 - i) + 1 : ℕ) / (2 * m + 1 : ℕ) =
      (2 * a + 1 : ℕ) * π - π * (2 * a + 1 : ℕ) * (2 * (i + 1) : ℕ) / (2 * m + 1 : ℕ) := by
    rw [h₁]
    field_simp
  rw [h₂, sin_nat_mul_pi_sub, Odd.neg_one_pow ⟨a, rfl⟩, neg_one_mul, neg_neg]

/-- The condition on the three colours at a vertex, at the level `N`, through the sines. -/
theorem sum_sin_eq_ite_admissible {N a b c : ℕ}
    (ha : a + 2 ≤ colourLevel N ∧ (Odd N → Even a))
    (hb : b + 2 ≤ colourLevel N ∧ (Odd N → Even b))
    (hc : c + 2 ≤ colourLevel N ∧ (Odd N → Even c)) :
    ∑ j ∈ range ((N - 1) / 2), 4 / N * (sin ((a + 1 : ℝ) * (2 * π * (j + 1 : ℕ) / N)) *
        sin ((b + 1 : ℝ) * (2 * π * (j + 1 : ℕ) / N)) *
        sin ((c + 1 : ℝ) * (2 * π * (j + 1 : ℕ) / N)) / sin (2 * π * (j + 1 : ℕ) / N)) =
      if TuraevViro.Admissible (colourLevel N) a b c then 1 else 0 := by
  rw [← mul_sum]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
  · have hl : colourLevel (2 * m) = m := by
      rw [colourLevel, if_neg (Nat.not_odd_iff_even.2 (even_two_mul m))]
      omega
    rw [hl] at ha hb hc ⊢
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have key := sum_sin_mul_sin_mul_sin (r := r + 1) (a := a + 1) (b := b + 1) (c := c + 1)
      (by omega) (by omega) (by omega) (by omega)
    have h (x j : ℕ) : ((x : ℝ) + 1) * (2 * π * (j + 1 : ℕ) / (2 * (r + 1) : ℕ)) =
        π * (x + 1 : ℕ) * (j + 1 : ℕ) / (r + 1 : ℕ) := by
      push_cast
      field_simp
    have h' (j : ℕ) : 2 * π * (j + 1 : ℕ) / (2 * (r + 1) : ℕ) =
        π * (j + 1 : ℕ) / (r + 1 : ℕ) := by
      push_cast
      field_simp
    rw [sum_range_succ', Nat.cast_zero, mul_zero, zero_div, sin_zero, zero_mul, zero_mul, zero_div,
      add_zero] at key
    simp only [h]
    simp only [h']
    rw [show (2 * (r + 1) - 1) / 2 = r by omega, key, mul_ite, mul_zero]
    refine if_congr ?_ ?_ rfl
    · rw [TuraevViro.Admissible, Nat.even_iff]
      omega
    · push_cast
      field_simp
      norm_num
  · have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [colourLevel, if_pos ho] at ha hb hc ⊢
    obtain ⟨a, rfl⟩ := (ha.2 ho).two_dvd
    obtain ⟨b, rfl⟩ := (hb.2 ho).two_dvd
    obtain ⟨c, rfl⟩ := (hc.2 ho).two_dvd
    have key := sum_sin_mul_sin_mul_sin (r := 2 * m + 1) (a := 2 * a + 1) (b := 2 * b + 1)
      (c := 2 * c + 1) (by omega) (by omega) (by omega) (by omega)
    rw [sum_range_eq_two_mul m (by simp) fun i hi => by
      have := sin_odd_reflect 0 hi
      rw [mul_zero, zero_add, Nat.cast_one, mul_one] at this
      rw [sin_odd_reflect _ hi, sin_odd_reflect _ hi, sin_odd_reflect _ hi, this]] at key
    have h (x j : ℕ) : (((2 * x : ℕ) : ℝ) + 1) * (2 * π * (j + 1 : ℕ) / (2 * m + 1 : ℕ)) =
        π * (2 * x + 1 : ℕ) * (2 * (j + 1) : ℕ) / (2 * m + 1 : ℕ) := by
      push_cast
      ring
    have h' (j : ℕ) : 2 * π * (j + 1 : ℕ) / (2 * m + 1 : ℕ) =
        π * (2 * (j + 1) : ℕ) / (2 * m + 1 : ℕ) := by
      push_cast
      ring
    simp only [h]
    simp only [h']
    rw [show (2 * m + 1 - 1) / 2 = m by omega, show (4 / (2 * m + 1 : ℕ) : ℝ) =
      2 / (2 * m + 1 : ℕ) * 2 by ring, mul_assoc, key, mul_ite, mul_zero]
    refine if_congr ?_ ?_ rfl
    · rw [TuraevViro.Admissible, Nat.even_iff]
      omega
    · push_cast
      field_simp

/-- The sines `sin (2 π (j + 1) / N)` of the lower half of the period are positive. -/
theorem sin_pos_of_lt {N j : ℕ} (hj : j < (N - 1) / 2) : 0 < sin (2 * π * (j + 1 : ℕ) / N) := by
  have h1 : 2 * (j + 1) < N := by omega
  have h2 : (2 * (j + 1 : ℕ) : ℝ) < N := by exact_mod_cast h1
  have h3 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) h2
  refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ h3]
  nlinarith [pi_pos]

/-- The colours at the level `N` are listed without repetition by `(N - 1) / 2` indices. -/
theorem exists_colour_list (N : ℕ) : ∃ c : Fin ((N - 1) / 2) → ℕ, Function.Injective c ∧
    ∀ a, a + 2 ≤ colourLevel N ∧ (Odd N → Even a) ↔ ∃ i, c i = a := by
  rcases Nat.even_or_odd' N with ⟨r, rfl | rfl⟩
  · have ho : ¬ Odd (2 * r) := by rw [Nat.not_odd_iff_even]; exact even_two_mul r
    have hl : colourLevel (2 * r) = r := by rw [colourLevel, if_neg ho]; omega
    refine ⟨fun i => i, Fin.val_injective, fun a => ⟨fun h => ⟨⟨a, by omega⟩, rfl⟩, ?_⟩⟩
    rintro ⟨i, rfl⟩
    have := i.isLt
    exact ⟨by dsimp only; omega, fun h => absurd h ho⟩
  · have ho : Odd (2 * r + 1) := odd_two_mul_add_one r
    refine ⟨fun i => 2 * i, fun i i' h => Fin.ext (by simpa using h), fun a => ⟨fun h => ?_, ?_⟩⟩
    · rw [colourLevel, if_pos ho] at h
      obtain ⟨k, hk⟩ := h.2 ho
      exact ⟨⟨k, by omega⟩, by simp only; omega⟩
    · rintro ⟨i, rfl⟩
      have := i.isLt
      rw [colourLevel, if_pos ho]
      exact ⟨by dsimp only; omega, fun _ => even_two_mul _⟩

/-- The rows of the matrix of the sines are orthonormal: the case of a vertex one of whose edges
has the colour `0`. -/
theorem sum_sin_mul_sin_colour {N a b : ℕ} (ha : a + 2 ≤ colourLevel N ∧ (Odd N → Even a))
    (hb : b + 2 ≤ colourLevel N ∧ (Odd N → Even b)) :
    ∑ j ∈ range ((N - 1) / 2), 4 / N * (sin ((a + 1 : ℝ) * (2 * π * (j + 1 : ℕ) / N)) *
        sin ((b + 1 : ℝ) * (2 * π * (j + 1 : ℕ) / N))) = if a = b then 1 else 0 := by
  have h0 : 0 + 2 ≤ colourLevel N ∧ (Odd N → Even 0) := ⟨by omega, fun _ => ⟨0, rfl⟩⟩
  have h := sum_sin_eq_ite_admissible ha hb h0
  have hadm : TuraevViro.Admissible (colourLevel N) a b 0 ↔ a = b := by
    unfold TuraevViro.Admissible
    rw [Nat.even_iff]
    omega
  rw [if_congr hadm rfl rfl] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.cast_zero, zero_add, one_mul,
    mul_div_cancel_right₀ _ (sin_pos_of_lt (Finset.mem_range.1 hj)).ne']

/-- **The Verlinde formula.**  Let a connected graph of genus `g` have vertices `V` of degree three
and ends `P` of degree one, at banded points with colours that exist at the level `N`.  The number
of its colourings is the dimension of the space of a surface of genus `g` with these points:
the sum over `1 ≤ j ≤ (N - 1) / 2`, with `θ = 2 π j / N`, of
`(N / (4 sin² θ)) ^ (g - 1) * ∏ x, sin ((colour x + 1) θ) / sin θ`.

The half-edges are the pairs of a vertex and one of its three places, and the ends at the points;
each edge has two of them. -/
theorem ncard_colourings_eq_sum {V E P : Type*} [Fintype V] [Fintype E] [Fintype P] (N : ℕ)
    (ends : V → Fin 3 → E) (leg : P → E) (colour : P → ℕ)
    (hcol : ∀ x, colour x + 2 ≤ colourLevel N ∧ (Odd N → Even (colour x)))
    (h2 : ∀ e, Nat.card {h : V × Fin 3 ⊕ P // Sum.elim (fun h => ends h.1 h.2) leg h = e} = 2)
    (hc : (SimpleGraph.fromRel fun a b : V ⊕ P => ∃ h h' : V × Fin 3 ⊕ P,
      Sum.elim (fun h => ends h.1 h.2) leg h = Sum.elim (fun h => ends h.1 h.2) leg h' ∧
        Sum.map Prod.fst id h = a ∧ Sum.map Prod.fst id h' = b).Connected)
    (g : ℕ) (hg : Fintype.card V + 2 = 2 * g + Fintype.card P) :
    ((colourings N ends leg colour).ncard : ℝ) = ∑ j ∈ Icc 1 ((N - 1) / 2),
      (N / (4 * sin (2 * π * j / N) ^ 2)) ^ ((g : ℤ) - 1) *
        ∏ x, sin ((colour x + 1) * (2 * π * j / N)) / sin (2 * π * j / N) := by
  classical
  obtain ⟨c, hinj, hc'⟩ := exists_colour_list N
  have hcol' : ∀ i, c i + 2 ≤ colourLevel N ∧ (Odd N → Even (c i)) := fun i => (hc' _).2 ⟨i, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin ((N - 1) / 2) → ℝ, ∀ j, θ j = 2 * π * (j + 1 : ℕ) / N :=
    ⟨fun j => _, fun _ => rfl⟩
  have hpos : ∀ j, 0 < sin (θ j) := fun j => by
    rw [hθ]
    exact sin_pos_of_lt j.isLt
  have hq : ∀ j : Fin ((N - 1) / 2), (0 : ℝ) < 2 / √N ∧ 2 / √N * (2 / √N) = (4 / N : ℝ) :=
      fun j => by
    have h1 : 0 < N := by have := j.isLt; omega
    have h2 : (0 : ℝ) < N := by exact_mod_cast h1
    refine ⟨by positivity, ?_⟩
    rw [div_mul_div_comm, Real.mul_self_sqrt h2.le]
    norm_num
  have hsum : ∀ f : ℝ → ℝ, ∑ j ∈ range ((N - 1) / 2), f (2 * π * (j + 1 : ℕ) / N) = ∑ j, f (θ j) :=
    fun f => by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => by rw [hθ]
  -- the matrix of the fusion rules
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Fin ((N - 1) / 2) → ℝ, ∀ a j,
      M a j = 2 / √N * sin ((a + 1 : ℝ) * θ j) := ⟨fun a j => _, fun _ _ => rfl⟩
  have hrow : ∀ {a b : ℕ}, a + 2 ≤ colourLevel N ∧ (Odd N → Even a) →
      b + 2 ≤ colourLevel N ∧ (Odd N → Even b) → ∑ j, M a j * M b j = if a = b then 1 else 0 :=
    fun {a b} ha hb => by
      rw [← sum_sin_mul_sin_colour ha hb,
        hsum fun t => 4 / N * (sin ((a + 1 : ℝ) * t) * sin ((b + 1 : ℝ) * t))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hM, hM, ← (hq j).2]
      ring
  have hvertex : ∀ {a b d : ℕ}, a + 2 ≤ colourLevel N ∧ (Odd N → Even a) →
      b + 2 ≤ colourLevel N ∧ (Odd N → Even b) → d + 2 ≤ colourLevel N ∧ (Odd N → Even d) →
      ∑ j, (2 / √N * sin (θ j))⁻¹ * (M a j * M b j * M d j) =
        if TuraevViro.Admissible (colourLevel N) a b d then 1 else 0 := fun {a b d} ha hb hd => by
    rw [← sum_sin_eq_ite_admissible ha hb hd, hsum fun t => 4 / N * (sin ((a + 1 : ℝ) * t) *
      sin ((b + 1 : ℝ) * t) * sin ((d + 1 : ℝ) * t) / sin t)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := (hpos j).ne'
    have h2 := (hq j).1.ne'
    rw [hM, hM, hM, ← (hq j).2]
    generalize (2 / √N : ℝ) = q at h2 ⊢
    field_simp
  have hortho : (Matrix.of fun i j => M (c i) j)ᵀ * (Matrix.of fun i j => M (c i) j) = 1 := by
    rw [mul_eq_one_comm]
    ext i i'
    rw [Matrix.mul_apply, Matrix.one_apply, ← if_congr hinj.eq_iff rfl rfl,
      ← hrow (hcol' i) (hcol' i')]
    rfl
  have hcount : ((colourings N ends leg colour).ncard : ℝ) = ∑ τ : E → Fin ((N - 1) / 2),
      if (∀ v, TuraevViro.Admissible (colourLevel N) (c (τ (ends v 0))) (c (τ (ends v 1)))
        (c (τ (ends v 2)))) ∧ ∀ x, c (τ (leg x)) = colour x then 1 else 0 := by
    rw [Finset.sum_boole, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _
      (f := fun (τ : E → Fin ((N - 1) / 2)) e => c (τ e))
      fun τ τ' h => funext fun e => hinj (congrFun h e)]
    congr 2
    ext σ
    constructor
    · rintro ⟨h1, h2, h3⟩
      choose τ hτ using fun e => (hc' (σ e)).1 (h1 e)
      obtain rfl : (fun e => c (τ e)) = σ := funext hτ
      exact ⟨τ, by simpa using ⟨h2, h3⟩, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      have hτ' := (Finset.mem_filter.1 (Finset.mem_coe.1 hτ)).2
      exact ⟨fun e => hcol' _, hτ'.1, hτ'.2⟩
  have hmain := sum_prod_vertices_eq (Matrix.of fun i j => M (c i) j) hortho
    (Sum.map Prod.fst id : V × Fin 3 ⊕ P → V ⊕ P)
    (Sum.elim (fun h => ends h.1 h.2) leg) (fun e => by
      rw [← h2 e, Nat.card_eq_fintype_card, Fintype.card_subtype]) hc
    (Sum.elim (fun _ l => (2 / √N * sin (θ l))⁻¹) fun x l => M (colour x) l)
  rw [hcount]
  trans
  · refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) hmain
    have hf : ∀ (f : V × Fin 3 ⊕ P → ℝ) (v : V),
        ∏ h with Sum.map Prod.fst id h = (Sum.inl v : V ⊕ P), f h =
          f (Sum.inl (v, 0)) * f (Sum.inl (v, 1)) * f (Sum.inl (v, 2)) := fun f v => by
      rw [Finset.prod_filter, Fintype.prod_sum_type, Fintype.prod_prod_type,
        Fintype.prod_eq_single v fun v' hv => by simp [hv], Fin.prod_univ_three]
      simp
    have hf' : ∀ (f : V × Fin 3 ⊕ P → ℝ) (x : P),
        ∏ h with Sum.map Prod.fst id h = (Sum.inr x : V ⊕ P), f h = f (Sum.inr x) :=
      fun f x => by
        rw [Finset.prod_filter, Fintype.prod_sum_type]
        simp
    simp only [Fintype.prod_sum_type, hf, hf', Sum.elim_inl, Sum.elim_inr, Matrix.of_apply]
    rw [Finset.prod_congr rfl fun v _ => hvertex (hcol' _) (hcol' _) (hcol' _),
      Finset.prod_congr rfl fun x _ => hrow (hcol x) (hcol' _), Finset.prod_boole,
      Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies, ite_and, eq_comm (b := colour _), ite_mul, one_mul,
      zero_mul]
  · have hIcc : Icc 1 ((N - 1) / 2) = (univ : Finset (Fin ((N - 1) / 2))).image
        fun j : Fin ((N - 1) / 2) => (j : ℕ) + 1 := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun h => ⟨⟨m - 1, by omega⟩, by simp only; omega⟩, ?_⟩
      rintro ⟨i, rfl⟩
      have := i.isLt
      omega
    rw [hIcc, Finset.sum_image fun i _ j _ h => Fin.ext (by simpa using h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hθ, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hM, Finset.prod_const, Finset.card_univ]
    have h1 := (hpos j).ne'
    have hs : 2 / √N * sin (θ j) ≠ 0 := mul_ne_zero (hq j).1.ne' h1
    have hx : ∀ x, 2 / √N * sin ((colour x + 1) * θ j) =
        2 / √N * sin (θ j) * (sin ((colour x + 1) * θ j) / sin (θ j)) := fun x => by
      field_simp
    have h4 : (N / (4 * sin (θ j) ^ 2) : ℝ) = (2 / √N * sin (θ j)) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, mul_pow, sq (2 / √N), (hq j).2, div_mul_eq_mul_div, inv_div]
    rw [Finset.prod_congr rfl fun x _ => hx x, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ← mul_assoc, h4, ← zpow_mul, inv_pow, ← zpow_natCast, ← zpow_natCast,
      ← zpow_neg, ← zpow_add₀ hs]
    congr 2
    omega

end Checks.KirbyColours
