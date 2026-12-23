/-
The twist of a strand added at the left end, modulo the ideal on the left.
-/
import Canon.FoamCategories.Webster.Proofs.CrossingStrand

/-!
# The word across all strands, modulo the ideal on the left

The cyclotomic ideal of `n` strands spans with all diagrams on the right a subspace of the diagrams
on `n + 1` strands. Modulo it the word that takes the first strand across to the last place
carries the diagrams under a first strand to those under a last strand, if the polynomial of the
colour of that strand is `1`. The library has these steps only modulo the ideal on both sides.

## Main definitions

* `FloerLinks.Webster.RedCut.killedLeft`: that subspace.

## Main statements

* `FloerLinks.Webster.RedCut.fullCycle_twist_mem_killedLeft`: the exchange.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra
open scoped Classical

namespace FloerLinks.Webster.RedCut

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {n : ℕ} {a : I → Polynomial k}

variable (P n a) in
/-- The cyclotomic ideal of `n` strands on the left of a diagram. -/
def killedLeft : Submodule k (SizeAlgebra P (n + 1)) :=
  Submodule.span k {z | ∃ r ∈ cyclotomicIdeal P n a, ∃ y, z = addStrand P n r * y}

theorem addStrand_mul_mem_killedLeft {r : SizeAlgebra P n} (hr : r ∈ cyclotomicIdeal P n a)
    (y : SizeAlgebra P (n + 1)) : addStrand P n r * y ∈ killedLeft P n a :=
  Submodule.subset_span ⟨r, hr, y, rfl⟩

/-- The old diagrams keep the subspace from the left. -/
theorem addStrand_mul_killedLeft (r : SizeAlgebra P n) {y : SizeAlgebra P (n + 1)}
    (hy : y ∈ killedLeft P n a) : addStrand P n r * y ∈ killedLeft P n a := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, hs, y, rfl⟩ := hz
    rw [← mul_assoc, ← map_mul]
    exact addStrand_mul_mem_killedLeft (Ideal.mul_mem_left _ r hs) y
  | zero => simp
  | add u w _ _ hu hw => rw [mul_add]; exact add_mem hu hw
  | smul t u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ t hu

/-- The error of moving a dot through a loop is killed. -/
theorem cycle_sameColour_lowerLoop_memLeft {b : ℕ} (hb : b < n) (f : I → Polynomial k)
    (y : SizeAlgebra P (n + 1)) :
    cycle P n (n - 1 - b) * sameColour P b * lowerLoop P n a f b * y ∈ killedLeft P n a := by
  have hC (i : I) : Commute (colour (n := n + 1) P b i) (cycle P n (n - 1 - b)) :=
    commute_cycle (by omega) fun _ _ _ => (commute_T_colour (by omega) (by omega) i).symm
  have hL : Commute (cycle P n (n - 1 - b)) (lowerLoop P n a f b) :=
    commute_cycle_lowerLoop (by omega) f
  rw [sameColour, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine sum_mem fun i _ => ?_
  rw [← mul_assoc (cycle P n (n - 1 - b)), ← (hC i).eq,
    mul_assoc (_ * cycle P n (n - 1 - b)), (commute_colour_lowerLoop (Nat.lt_succ_self b) i f).eq,
    ← mul_assoc (_ * cycle P n (n - 1 - b)), mul_assoc (colour P b i), hL.eq,
    ← mul_assoc (colour P b i), lowerLoop_eq_addStrand hb, ← addStrand_colour (P := P) hb,
    ← map_mul, mul_assoc, mul_assoc]
  exact addStrand_mul_mem_killedLeft (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
    (bottom_mul_mem_cyclotomicIdeal f))) _

/-- The last dot moves to the bottom of a loop. -/
theorem X_mul_cycle_memLeft {d : ℕ} (hd : d ≤ n) (f : I → Polynomial k)
    (y : SizeAlgebra P (n + 1)) :
    (X P n * cycle P n d - cycle P n d * X P (n - d)) * lowerLoop P n a f (n - d) * y ∈
      killedLeft P n a := by
  induction d generalizing y with
  | zero => simp [cycle]
  | succ d ih =>
    have hstep : X (n := n + 1) P n * cycle P n (d + 1) - cycle P n (d + 1) * X P (n - (d + 1)) =
        (X P n * cycle P n d - cycle P n d * X P (n - d)) * T P (n - 1 - d) -
          cycle P n d * sameColour P (n - 1 - d) := by
      have hX := X_succ_mul_T (P := P) (n := n + 1) (a := n - 1 - d) (by omega)
      rw [show n - 1 - d + 1 = n - d by omega] at hX
      rw [cycle, sub_mul, mul_assoc (cycle P n d) (X P (n - d)), hX,
        show n - (d + 1) = n - 1 - d by omega, mul_sub]
      simp only [mul_assoc]
      abel
    rw [hstep, sub_mul, sub_mul]
    refine sub_mem ?_ ?_
    · have hlow : T P (n - 1 - d) * lowerLoop P n a f (n - (d + 1)) =
          lowerLoop P n a f (n - d) := by
        rw [lowerLoop, lowerLoop, show n - (d + 1) = n - 1 - d by omega, ← mul_assoc,
          ← cycle_succ,
          show n - 1 - d + 1 = n - d by omega]
      rw [mul_assoc _ (T P (n - 1 - d)), hlow]
      exact ih (by omega) y
    · have h := cycle_sameColour_lowerLoop_memLeft (a := a) (b := n - 1 - d) (by omega) f y
      rw [show n - 1 - (n - 1 - d) = d by omega] at h
      rwa [show n - (d + 1) = n - 1 - d by omega]

/-- The last dot moves to the bottom of the word across all strands. -/
theorem X_mul_fullCycle_memLeft (f : I → Polynomial k) (y : SizeAlgebra P (n + 1)) :
    (X P n * fullCycle P n - fullCycle P n * X P 0) * bottom P (a * f) * y ∈
      killedLeft P n a := by
  have h := X_mul_cycle_memLeft (a := a) (le_refl n) f y
  rwa [Nat.sub_self, lowerLoop_zero] at h

/-- An old dot moves through the word to the next position. -/
theorem X_old_mul_fullCycle_memLeft {c : ℕ} (hc : c < n) (f : I → Polynomial k)
    (y : SizeAlgebra P (n + 1)) :
    (X P c * fullCycle P n - fullCycle P n * X P (c + 1)) * bottom P (a * f) * y ∈
      killedLeft P n a := by
  have hV : fullCycle P n = cycle P n (n - 1 - c) * T P c * cycle P c c := by
    have h := cycle_add (P := P) (N := n + 1) (m := n) (n - 1 - c) (c + 1)
    rw [show n - 1 - c + (c + 1) = n by omega, show n - (n - 1 - c) = c + 1 by omega,
      cycle_succ, ← mul_assoc] at h
    exact h
  have h1 : Commute (X (n := n + 1) P c) (cycle P n (n - 1 - c)) :=
    commute_cycle (by omega) fun _ _ _ => (commute_T_X (by omega) (by omega)).symm
  have h2 : Commute (X (n := n + 1) P (c + 1)) (cycle P c c) :=
    commute_cycle le_rfl fun _ _ _ => (commute_T_X (by omega) (by omega)).symm
  have hstep : X P c * fullCycle P n - fullCycle P n * X P (c + 1) =
      cycle P n (n - 1 - c) * sameColour P c * cycle P c c := by
    rw [hV, ← mul_assoc, ← mul_assoc, h1.eq, mul_assoc _ (X P c) (T P c),
      X_mul_T (by omega), mul_add, add_mul, mul_assoc _ (cycle P c c) (X P (c + 1)), ← h2.eq]
    simp only [mul_assoc]
    abel
  rw [hstep, mul_assoc _ (cycle P c c)]
  exact cycle_sameColour_lowerLoop_memLeft hc f y

/-- A power product on three consecutive strands splits around a loop. -/
theorem cycle_mul_colours_lowerLoop_memLeft {c : ℕ} (hc : c + 1 < n) (u v w : ℕ) (i j l : I)
    (f : I → Polynomial k) (y : SizeAlgebra P (n + 1)) :
    cycle P n (n - 2 - c) * (X P c ^ u * X P (c + 1) ^ v * X P (c + 2) ^ w *
        (colour P c i * colour P (c + 1) j * colour P (c + 2) l)) *
      lowerLoop P n a f c * y ∈ killedLeft P n a := by
  let Z₀ : SizeAlgebra P n := X P c ^ u * X P (c + 1) ^ v * (colour P c i * colour P (c + 1) j)
  let H : SizeAlgebra P (n + 1) := X P (c + 2) ^ w * colour P (c + 2) l
  have hZ : addStrand P n Z₀ = X P c ^ u * X P (c + 1) ^ v *
      (colour P c i * colour P (c + 1) j) := by
    simp only [Z₀, map_mul, map_pow, addStrand_X (show c < n by omega), addStrand_X hc,
      addStrand_colour (show c < n by omega), addStrand_colour hc]
  have hw : X (n := n + 1) P c ^ u * X P (c + 1) ^ v * X P (c + 2) ^ w *
      (colour P c i * colour P (c + 1) j * colour P (c + 2) l) = addStrand P n Z₀ * H := by
    have h : Commute (X (n := n + 1) P (c + 2) ^ w) (colour P c i * colour P (c + 1) j) :=
      ((commute_X_colour _ _ i).mul_right (commute_X_colour _ _ j)).pow_left w
    rw [hZ, show H = X P (c + 2) ^ w * colour P (c + 2) l from rfl, h.mul_mul_mul_comm]
  have hA : Commute (addStrand P n Z₀) (cycle P n (n - 2 - c)) := by
    refine commute_cycle (by omega) fun t _ _ => ?_
    rw [hZ]
    exact (((commute_T_X (by omega) (by omega)).symm.pow_left u).mul_left
      ((commute_T_X (by omega) (by omega)).symm.pow_left v)).mul_left
      ((commute_T_colour (by omega) (by omega) i).symm.mul_left
        (commute_T_colour (by omega) (by omega) j).symm)
  have hH : Commute H (lowerLoop P n a f c) :=
    ((commute_X_lowerLoop (by omega) f).pow_left w).mul_left
      (commute_colour_lowerLoop (by omega) l f)
  have hL : Commute (cycle P n (n - 2 - c)) (lowerLoop P n a f c) :=
    commute_cycle_lowerLoop (by omega) f
  rw [hw, ← mul_assoc (cycle P n (n - 2 - c)), ← hA.eq, mul_assoc _ H, hH.eq, ← mul_assoc,
    mul_assoc (addStrand P n Z₀), hL.eq, ← mul_assoc (addStrand P n Z₀),
    lowerLoop_eq_addStrand (show c < n by omega), ← map_mul, mul_assoc, mul_assoc]
  exact addStrand_mul_mem_killedLeft (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
    (bottom_mul_mem_cyclotomicIdeal f))) _

/-- An old crossing moves through the word to the next position. -/
theorem T_old_mul_fullCycle_memLeft {c : ℕ} (hc : c + 1 < n) (f : I → Polynomial k)
    (y : SizeAlgebra P (n + 1)) :
    (T P c * fullCycle P n - fullCycle P n * T P (c + 1)) * bottom P (a * f) * y ∈
      killedLeft P n a := by
  have hV : fullCycle P n = cycle P n (n - 2 - c) * (T P (c + 1) * T P c) * cycle P c c := by
    have h := cycle_add (P := P) (N := n + 1) (m := n) (n - 2 - c) (c + 1 + 1)
    rw [show n - 2 - c + (c + 1 + 1) = n by omega, show n - (n - 2 - c) = c + 1 + 1 by omega,
      cycle_succ, cycle_succ, ← mul_assoc (T P (c + 1)), ← mul_assoc] at h
    exact h
  have h1 : Commute (T (n := n + 1) P c) (cycle P n (n - 2 - c)) :=
    commute_cycle (by omega) fun _ _ _ => commute_T (by omega)
  have h2 : Commute (T (n := n + 1) P (c + 1)) (cycle P c c) :=
    commute_cycle le_rfl fun _ _ _ => (commute_T (by omega)).symm
  have hstep : T P c * fullCycle P n - fullCycle P n * T P (c + 1) =
      cycle P n (n - 2 - c) * (T P c * T P (c + 1) * T P c - T P (c + 1) * T P c * T P (c + 1)) *
        cycle P c c := by
    rw [hV, ← mul_assoc, ← mul_assoc, h1.eq, mul_assoc _ (cycle P c c) (T P (c + 1)), ← h2.eq]
    simp only [mul_sub, sub_mul, mul_assoc]
  have hone : T (n := n + 1) P c * T P (c + 1) * T P c - T P (c + 1) * T P c * T P (c + 1) =
      ∑ i, ∑ j, ∑ l, if i = l then dividedDiff (P.Q i j) (X P c) (X P (c + 1)) (X P (c + 2)) *
        (colour P c i * colour P (c + 1) j * colour P (c + 2) l) else 0 := by
    conv_lhs => rw [← mul_one (T P c * T P (c + 1) * T P c - _),
      show (1 : SizeAlgebra P (n + 1)) = (∑ i, colour P c i) * (∑ j, colour P (c + 1) j) *
          ∑ l, colour P (c + 2) l by
        rw [sum_colour (show c < n + 1 by omega), sum_colour (show c + 1 < n + 1 by omega),
          sum_colour (show c + 2 < n + 1 by omega), one_mul, one_mul]]
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, braid (show c + 2 < n + 1 by omega)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hstep, mul_assoc _ (cycle P c c), hone]
  show cycle P n (n - 2 - c) * _ * lowerLoop P n a f c * y ∈ _
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine sum_mem fun i _ => sum_mem fun j _ => sum_mem fun l _ => ?_
  split_ifs
  · rw [dividedDiff]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    refine sum_mem fun m _ => Submodule.smul_mem _ _ (sum_mem fun u _ => ?_)
    rw [((commute_X (n := n + 1) (P := P) (c + 2) (c + 1)).pow_pow _ _).right_comm]
    exact cycle_mul_colours_lowerLoop_memLeft hc u _ _ i j l f y
  · simp

theorem X_zero_mul_bottom (f : I → Polynomial k) :
    X (n := n + 1) P 0 * bottom P f = bottom P ((fun _ => Polynomial.X) * f) := by
  rw [bottom_mul]
  congr 1
  rw [bottom]
  simp only [Polynomial.aeval_X]
  rw [← Finset.mul_sum, sum_colour (Nat.succ_pos n), mul_one]


/-- **The word across all strands carries a first strand to a last one**, modulo the ideal on the
left, for a colour with polynomial `1`. -/
theorem fullCycle_twist_mem_killedLeft {c : I} (hc : a c = 1) (g : SizeAlgebra P n)
    (y : SizeAlgebra P (n + 1)) :
    (addStrand P n g * fullCycle P n - fullCycle P n * addFirst P n c g) * colour P 0 c * y ∈
      killedLeft P n a := by
  have hb : bottom (n := n + 1) P (a * Pi.single c 1) = colour P 0 c := by
    rw [show a * Pi.single c 1 = Pi.single c 1 by
      funext i; by_cases h : i = c <;> simp [h, hc], bottom_single, map_one, one_mul]
  induction g using SizeAlgebra.induction generalizing y with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    have h : addFirst P n c (r • (1 : SizeAlgebra P n)) = r • colour P 0 c := by
      rw [← addFirst_one]
      simp [addFirst_apply, addLast_apply]
    rw [h, smul_mul_assoc, one_mul, mul_smul_comm, ← smul_sub, smul_mul_assoc, sub_mul, mul_assoc,
      colour_mul_self, sub_self, smul_zero, zero_mul]
    exact zero_mem _
  | E l =>
    suffices h : (addStrand P n (E P l) * fullCycle P n -
        fullCycle P n * addFirst P n c (E P l)) * colour P 0 c = 0 by
      rw [h, zero_mul]; exact zero_mem _
    by_cases hl : l.length = n
    · rw [addStrand_E, if_pos hl, addFirst_E c hl, sub_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_eq_single c]
      · rw [E_mul_fullCycle l c hl, sub_self]
      · intro j _ hj
        rw [E_mul_fullCycle l j hl, mul_assoc, E_mul_colour, if_neg (by simpa using hj), mul_zero]
      · simp
    · have h0 : E (n := n) P l = 0 := funext fun ν => E_apply_of_ne _ fun h =>
        hl (by simpa using (Seq.length_eq ⟨l, h⟩).trans ν.2)
      rw [h0, map_zero, map_zero, zero_mul, mul_zero, sub_zero, zero_mul]
  | X m hm =>
    have h := X_old_mul_fullCycle_memLeft (P := P) (a := a) hm (Pi.single c 1) y
    rw [hb] at h
    rwa [addStrand_X hm, addFirst_X c hm, ← mul_assoc, sub_mul,
      mul_assoc (fullCycle P n * X P (m + 1)), colour_mul_self, ← sub_mul]
  | T m hm =>
    have h := T_old_mul_fullCycle_memLeft (P := P) (a := a) hm (Pi.single c 1) y
    rw [hb] at h
    rwa [addStrand_T hm, addFirst_T c hm, ← mul_assoc, sub_mul,
      mul_assoc (fullCycle P n * T P (m + 1)), colour_mul_self, ← sub_mul]
  | add r s hr hs =>
    rw [map_add, map_add, add_mul, mul_add, add_sub_add_comm, add_mul, add_mul]
    exact add_mem (hr y) (hs y)
  | mul r s hr hs =>
    have hcol : colour P 0 c * addFirst P n c s = addFirst P n c s := by
      rw [← addFirst_one, ← map_mul, one_mul]
    convert add_mem (addStrand_mul_killedLeft r (hs y))
      (hr (addFirst P n c s * (colour P 0 c * y))) using 1
    rw [map_mul, map_mul]
    simp only [sub_mul, mul_sub, mul_assoc]
    rw [← mul_assoc (colour P 0 c) (addFirst P n c s), hcol]
    abel

end FloerLinks.Webster.RedCut

end
