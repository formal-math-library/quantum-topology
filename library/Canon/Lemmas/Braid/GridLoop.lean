/-
Loops of configurations in grid position, and the grid diagrams of the links that wind along
them.
-/
import Canon.Lemmas.Grid.Rectilinear
import Canon.Lemmas.Braid.ClosedBraid.PathLoop

/-!
# Loops of configurations in grid position

A loop of configurations (`Braid.IsConfLoop`) is in grid position when, during each turn, every
strand runs through `M` horizontal parts below the plane and `M` vertical parts above it, with
exact corners in the plane.  The horizontal part number `u` of the strand `a` takes the angles
from `lo a u` to `hi a u`, at the ordinate `row a u`; the vertical part before it is at the
abscissa `col a u`.  After the last horizontal part of a turn the strand `a` continues on the
first vertical part of the strand `π a`.  A link that winds around the axis along such a loop is
in rectilinear position, so it is isotopic to a link of a grid diagram.

## Main definitions and results

* `Grid.Diagram.exists_isGridLink_isotopic_of_strands`: a link that winds around the axis along
  strands in rectilinear position, described along the whole length of every strand, is
  isotopic to a link in grid position.
* `Braid.IsGridLoop`: the loops of configurations in grid position, described turn by turn.
* `Braid.IsGridLoop.exists_isGridLink_isotopic`: a link that winds around the axis along a loop
  of configurations in grid position is isotopic to a link in grid position.
-/

open scoped Manifold ContDiff

namespace Grid

/-! ### Strands in rectilinear position -/

/-- If a family of sequences indexed by the slots satisfies `F k (q + s) = F (ρ k) q + c` for a
permutation `ρ` of the slots, then `F k (q + s * i) = F ((ρ ^ i) k) q + i * c` for every
integer `i`. -/
theorem apply_add_mul_of_apply_add {N : ℕ} (ρ : Equiv.Perm (Fin N)) {F : Fin N → ℤ → ℝ} {s : ℤ}
    {c : ℝ} (h : ∀ k q, F k (q + s) = F (ρ k) q + c) (i : ℤ) (k : Fin N) (q : ℤ) :
    F k (q + s * i) = F ((ρ ^ i) k) q + i * c := by
  induction i using Int.induction_on generalizing k with
  | zero => simp
  | succ i ih =>
    rw [show q + s * ((i : ℤ) + 1) = q + s * i + s by ring, h, ih, zpow_add_one,
      Equiv.Perm.mul_apply]
    push_cast
    ring
  | pred i ih =>
    have h1 := h (ρ⁻¹ k) (q + s * (-(i : ℤ) - 1))
    have e0 : ρ (ρ⁻¹ k) = k := by simp
    rw [e0, show q + s * (-(i : ℤ) - 1) + s = q + s * (-(i : ℤ)) by ring, ih] at h1
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    push_cast at h1 ⊢
    linarith

namespace Diagram

open Braid.ClosedBraid in
/-- **A link of strands in rectilinear position has a grid presentation.**  Let a link wind
around the vertical axis along a family of strands, the strand `k` being at the angle `θ` at the
radius and height `P k θ`, its components following the strands through base slots that meet
every cycle of the permutation `ρ` of the slots once.  Suppose that every strand `k` runs
alternately below and above the plane of the first two coordinates, with `D` parts of each kind
in every turn: for the angles between `lo k q` and `hi k q` it lies below the plane, joins the
points `(A k q, B k q, 0)` and `(A k (q + 1), B k q, 0)`, its second coordinate stays closer to
`B k q` than to any other of the numbers `B k' q'`, and its first coordinate moves with nonzero
velocity; for the angles between `hi k q` and `lo k (q + 1)` it lies above the plane, joins
`(A k (q + 1), B k q, 0)` and `(A k (q + 1), B k (q + 1), 0)`, its first coordinate stays closer
to `A k (q + 1)` than to any other of the numbers `A k' q'`, and its second coordinate moves
with nonzero velocity.  The data of the strand `k` after a full turn are those of the strand
`ρ k`.  If the positions `A k q` of the vertical parts of one turn of all strands are pairwise
different, and the positions `B k q` of the horizontal parts as well, then the link is isotopic
to a link in grid position for a grid diagram. -/
theorem exists_isGridLink_isotopic_of_strands {N m : ℕ} (ρ : Equiv.Perm (Fin N))
    (P : Fin N → ℝ → ℝ × ℝ) (f : Fin m → Fin N)
    (hf : ∀ k : Fin N, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (P (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t))
    (D : ℕ) (hD : 0 < D) (lo hi A B : Fin N → ℤ → ℝ)
    (hlohi : ∀ k q, lo k q < hi k q) (hhilo : ∀ k q, hi k q < lo k (q + 1))
    (hloρ : ∀ k q, lo k (q + D) = lo (ρ k) q + 2 * Real.pi)
    (hhiρ : ∀ k q, hi k (q + D) = hi (ρ k) q + 2 * Real.pi)
    (hAρ : ∀ k q, A k (q + D) = A (ρ k) q) (hBρ : ∀ k q, B k (q + D) = B (ρ k) q)
    (hAinj : ∀ k k' (q q' : ℤ), 0 ≤ q → q < D → 0 ≤ q' → q' < D → A k q = A k' q' →
      k = k' ∧ q = q')
    (hBinj : ∀ k k' (q q' : ℤ), 0 ≤ q → q < D → 0 ≤ q' → q' < D → B k q = B k' q' →
      k = k' ∧ q = q')
    (hO : ∀ k q, (P k (lo k q)).1 * Real.cos (lo k q) = A k q ∧
      (P k (lo k q)).1 * Real.sin (lo k q) = B k q ∧ (P k (lo k q)).2 = 0)
    (hX : ∀ k q, (P k (hi k q)).1 * Real.cos (hi k q) = A k (q + 1) ∧
      (P k (hi k q)).1 * Real.sin (hi k q) = B k q ∧ (P k (hi k q)).2 = 0)
    (hH : ∀ k q, ∀ θ ∈ Set.Ioo (lo k q) (hi k q),
      (∀ k' q', B k' q' ≠ B k q →
        |(P k θ).1 * Real.sin θ - B k q| < |(P k θ).1 * Real.sin θ - B k' q'|) ∧
        0 < (A k (q + 1) - A k q) * deriv (fun t => (P k t).1 * Real.cos t) θ ∧
        (P k θ).2 < 0)
    (hV : ∀ k q, ∀ θ ∈ Set.Ioo (hi k q) (lo k (q + 1)),
      (∀ k' q', A k' q' ≠ A k (q + 1) →
        |(P k θ).1 * Real.cos θ - A k (q + 1)| < |(P k θ).1 * Real.cos θ - A k' q'|) ∧
        0 < (B k (q + 1) - B k q) * deriv (fun t => (P k t).1 * Real.sin t) θ ∧
        0 < (P k θ).2) :
    ∃ (n : ℕ) (G : Diagram n) (start : Fin m → Fin n)
      (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      (0 < m → 0 < n) ∧ G.IsGridLink L' start ∧ L'.IsotopicB L := by
  have hℓ : ∀ c, 0 < Function.minimalPeriod ρ (f c) := fun c => minimalPeriod_pos ρ (f c)
  have hℓ' : ∀ c, (0 : ℝ) < Function.minimalPeriod ρ (f c) := fun c => Nat.cast_pos.2 (hℓ c)
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have hpow : ∀ c, (ρ ^ (Function.minimalPeriod ρ (f c) : ℤ)) (f c) = f c := fun c => by
    rw [zpow_natCast]
    exact pow_minimalPeriod_apply ρ (f c)
  have hmul : ∀ c (x : ℝ), (Function.minimalPeriod ρ (f c) : ℝ) *
      (x / Function.minimalPeriod ρ (f c)) = x := fun c x => mul_div_cancel₀ x (hℓ' c).ne'
  -- the data of a strand after several turns
  have hloz := apply_add_mul_of_apply_add ρ hloρ
  have hhiz := apply_add_mul_of_apply_add ρ hhiρ
  have hAz : ∀ (i : ℤ) k q, A k (q + D * i) = A ((ρ ^ i) k) q := fun i k q => by
    have h := apply_add_mul_of_apply_add ρ (F := A) (s := D) (c := 0)
      (fun k q => by rw [hAρ, add_zero]) i k q
    rw [mul_zero, add_zero] at h
    exact h
  have hBz : ∀ (i : ℤ) k q, B k (q + D * i) = B ((ρ ^ i) k) q := fun i k q => by
    have h := apply_add_mul_of_apply_add ρ (F := B) (s := D) (c := 0)
      (fun k q => by rw [hBρ, add_zero]) i k q
    rw [mul_zero, add_zero] at h
    exact h
  -- positions that agree belong to the same part of the same component
  have hred : ∀ F : Fin N → ℤ → ℝ, (∀ (i : ℤ) k q, F k (q + D * i) = F ((ρ ^ i) k) q) →
      (∀ k k' (q q' : ℤ), 0 ≤ q → q < D → 0 ≤ q' → q' < D → F k q = F k' q' →
        k = k' ∧ q = q') →
      ∀ c c' (q q' : ℤ), F (f c) q = F (f c') q' →
        c = c' ∧ ((D * Function.minimalPeriod ρ (f c) : ℕ) : ℤ) ∣ q - q' := by
    intro F hFz hFinj c c' q q' h
    have e1 : F (f c) q = F ((ρ ^ (q / D)) (f c)) (q % D) := by
      rw [← hFz]
      congr 1
      have := Int.emod_add_mul_ediv q D
      linarith
    have e2 : F (f c') q' = F ((ρ ^ (q' / D)) (f c')) (q' % D) := by
      rw [← hFz]
      congr 1
      have := Int.emod_add_mul_ediv q' D
      linarith
    rw [e1, e2] at h
    obtain ⟨h1, h2⟩ := hFinj _ _ _ _ (Int.emod_nonneg q hD'.ne') (Int.emod_lt_of_pos q hD')
      (Int.emod_nonneg q' hD'.ne') (Int.emod_lt_of_pos q' hD') h
    have h3 : (ρ ^ (-(q' / D) + q / D)) (f c) = f c' := by
      rw [zpow_add, Equiv.Perm.mul_apply, h1, ← Equiv.Perm.mul_apply, ← zpow_add,
        neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    obtain rfl : c = c' := eq_of_sameCycle_base hf ⟨_, h3⟩
    obtain ⟨t, ht⟩ := minimalPeriod_dvd_of_zpow_apply ρ (f c) h3
    refine ⟨rfl, t, ?_⟩
    have h4 := Int.emod_add_mul_ediv q D
    have h5 := Int.emod_add_mul_ediv q' D
    have h6 : (D : ℤ) * (q / D) - D * (q' / D) = D * (Function.minimalPeriod ρ (f c) * t) := by
      rw [← ht]
      ring
    push_cast
    linarith
  -- the times of the corners
  obtain ⟨τ, hτe, hτo⟩ : ∃ τ : Fin m → ℤ → ℝ,
      (∀ c q, τ c (2 * q) = hi (f c) (q - 1) / Function.minimalPeriod ρ (f c)) ∧
      ∀ c q, τ c (2 * q + 1) = lo (f c) q / Function.minimalPeriod ρ (f c) := by
    refine ⟨fun c i => if i % 2 = 0 then hi (f c) (i / 2 - 1) / Function.minimalPeriod ρ (f c)
      else lo (f c) (i / 2) / Function.minimalPeriod ρ (f c), fun c q => ?_, fun c q => ?_⟩
    · show (if (2 * q) % 2 = 0 then _ else _) = _
      rw [if_pos (by omega), show (2 * q) / 2 = q by omega]
    · show (if (2 * q + 1) % 2 = 0 then _ else _) = _
      rw [if_neg (by omega), show (2 * q + 1) / 2 = q by omega]
  have hτe' : ∀ c q, τ c (2 * q + 2) = hi (f c) q / Function.minimalPeriod ρ (f c) := by
    intro c q
    rw [show (2 : ℤ) * q + 2 = 2 * (q + 1) by ring, hτe, add_sub_cancel_right]
  obtain ⟨n, G, start, L', hn, hGL, hiso⟩ := exists_isGridLink_isotopic_of_rectilinear L
    (fun c => D * Function.minimalPeriod ρ (f c)) τ (fun c => A (f c)) (fun c => B (f c))
    (fun c => Nat.mul_pos hD (hℓ c))
    (fun c => strictMono_int_of_lt_succ fun i => by
      obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' i
      · rw [hτe, hτo]
        have h := hhilo (f c) (q - 1)
        rw [sub_add_cancel] at h
        exact div_lt_div_of_pos_right h (hℓ' c)
      · rw [show (2 : ℤ) * q + 1 + 1 = 2 * q + 2 by ring, hτe', hτo]
        exact div_lt_div_of_pos_right (hlohi (f c) q) (hℓ' c))
    (fun c k => by
      have hne := (hℓ' c).ne'
      obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' k
      · have e : 2 * q + 2 * ((D * Function.minimalPeriod ρ (f c) : ℕ) : ℤ) =
            2 * (q + D * Function.minimalPeriod ρ (f c)) := by
          push_cast
          ring
        rw [e, hτe, hτe, show q + (D : ℤ) * Function.minimalPeriod ρ (f c) - 1 =
          q - 1 + D * Function.minimalPeriod ρ (f c) by ring, hhiz, hpow]
        push_cast
        field_simp
      · have e : 2 * q + 1 + 2 * ((D * Function.minimalPeriod ρ (f c) : ℕ) : ℤ) =
            2 * (q + D * Function.minimalPeriod ρ (f c)) + 1 := by
          push_cast
          ring
        rw [e, hτo, hτo, hloz, hpow]
        push_cast
        field_simp)
    (fun c q => by
      have h := hAz (Function.minimalPeriod ρ (f c)) (f c) q
      rw [hpow] at h
      rw [← h]
      push_cast
      rfl)
    (fun c q => by
      have h := hBz (Function.minimalPeriod ρ (f c)) (f c) q
      rw [hpow] at h
      rw [← h]
      push_cast
      rfl)
    (hred A hAz hAinj) (hred B hBz hBinj)
    (fun c q => by
      have h := hX (f c) (q - 1)
      rw [sub_add_cancel] at h
      simp only [hτe, hL, cyl_apply_zero, cyl_apply_one, cyl_apply_two, hmul]
      exact h)
    (fun c q => by
      simp only [hτo, hL, cyl_apply_zero, cyl_apply_one, cyl_apply_two, hmul]
      exact hO (f c) q)
    (fun c q s hs => by
      rw [hτe, hτo] at hs
      have hθ : (Function.minimalPeriod ρ (f c) : ℝ) * s ∈
          Set.Ioo (hi (f c) (q - 1)) (lo (f c) (q - 1 + 1)) := by
        have h1 := (div_lt_iff₀ (hℓ' c)).1 hs.1
        have h2 := (lt_div_iff₀ (hℓ' c)).1 hs.2
        rw [sub_add_cancel]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨h1, h2, h3⟩ := hV (f c) (q - 1) _ hθ
      rw [sub_add_cancel] at h1 h2
      have hd : DifferentiableAt ℝ (fun t => (P (f c) t).1 * Real.sin t)
          ((Function.minimalPeriod ρ (f c) : ℝ) * s) :=
        differentiableAt_of_deriv_ne_zero fun h0 => by
          rw [h0, mul_zero] at h2
          exact lt_irrefl _ h2
      have hlin : HasDerivAt (fun t : ℝ => (Function.minimalPeriod ρ (f c) : ℝ) * t)
          ((Function.minimalPeriod ρ (f c) : ℝ) * 1) s := (hasDerivAt_id s).const_mul _
      have hcomp := HasDerivAt.comp s hd.hasDerivAt hlin
      have e : (fun t => L c t 1) = (fun t => (P (f c) t).1 * Real.sin t) ∘
          fun t : ℝ => (Function.minimalPeriod ρ (f c) : ℝ) * t := by
        funext t
        rw [hL]
        rfl
      refine ⟨fun c' q' hne => ?_, ?_, ?_⟩
      · simp only [hL, cyl_apply_zero]
        exact h1 (f c') q' hne
      · rw [e, hcomp.deriv, mul_one, ← mul_assoc]
        exact mul_pos h2 (hℓ' c)
      · simp only [hL, cyl_apply_two]
        exact h3)
    (fun c q s hs => by
      rw [hτo, hτe'] at hs
      have hθ : (Function.minimalPeriod ρ (f c) : ℝ) * s ∈
          Set.Ioo (lo (f c) q) (hi (f c) q) := by
        have h1 := (div_lt_iff₀ (hℓ' c)).1 hs.1
        have h2 := (lt_div_iff₀ (hℓ' c)).1 hs.2
        exact ⟨by linarith, by linarith⟩
      obtain ⟨h1, h2, h3⟩ := hH (f c) q _ hθ
      have hd : DifferentiableAt ℝ (fun t => (P (f c) t).1 * Real.cos t)
          ((Function.minimalPeriod ρ (f c) : ℝ) * s) :=
        differentiableAt_of_deriv_ne_zero fun h0 => by
          rw [h0, mul_zero] at h2
          exact lt_irrefl _ h2
      have hlin : HasDerivAt (fun t : ℝ => (Function.minimalPeriod ρ (f c) : ℝ) * t)
          ((Function.minimalPeriod ρ (f c) : ℝ) * 1) s := (hasDerivAt_id s).const_mul _
      have hcomp := HasDerivAt.comp s hd.hasDerivAt hlin
      have e : (fun t => L c t 0) = (fun t => (P (f c) t).1 * Real.cos t) ∘
          fun t : ℝ => (Function.minimalPeriod ρ (f c) : ℝ) * t := by
        funext t
        rw [hL]
        rfl
      refine ⟨fun c' q' hne => ?_, ?_, ?_⟩
      · simp only [hL, cyl_apply_one]
        exact h1 (f c') q' hne
      · rw [e, hcomp.deriv, mul_one, ← mul_assoc]
        exact mul_pos h2 (hℓ' c)
      · simp only [hL, cyl_apply_two]
        exact h3)
  exact ⟨n, G, start, L', hn, hGL, hiso⟩

end Diagram

end Grid

namespace Braid

/-! ### Loops of configurations in grid position -/

/-- The loop of configurations `r`, `z` with monodromy `π` is in grid position, with `M`
horizontal parts in each turn of each strand: the part number `u < M` of the strand `a` takes
the angles from `lo a u` to `hi a u` and lies at the ordinate `row a u`; the vertical part
that precedes it lies at the abscissa `col a u`. Corners are exact and lie in the plane of
height `0`; horizontal parts are below this plane, vertical parts above it; on a horizontal part
the abscissa is strictly monotone and the ordinate is closer to the ordinate of the part than to
any other, and symmetrically on a vertical part. -/
structure IsGridLoop {n : ℕ} (π : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) (M : ℕ)
    (lo hi row col : Fin n → ℕ → ℝ) : Prop where
  /-- There is at least one horizontal part. -/
  pos : 0 < M
  /-- The first horizontal part begins after the beginning of the turn. -/
  lo_pos : ∀ a, 0 < lo a 0
  /-- Horizontal parts take a positive angle. -/
  lo_lt_hi : ∀ a u, u < M → lo a u < hi a u
  /-- Vertical parts take a positive angle. -/
  hi_lt_lo : ∀ a u, u + 1 < M → hi a u < lo a (u + 1)
  /-- The last horizontal part ends before the end of the turn. -/
  hi_lt : ∀ a, hi a (M - 1) < 2 * Real.pi
  /-- Distinct vertical parts have distinct abscissas. -/
  col_inj : ∀ a a' u u', u < M → u' < M → col a u = col a' u' → a = a' ∧ u = u'
  /-- Distinct horizontal parts have distinct ordinates. -/
  row_inj : ∀ a a' u u', u < M → u' < M → row a u = row a' u' → a = a' ∧ u = u'
  /-- The corner at the beginning of a horizontal part. -/
  corner_lo : ∀ a u, u < M → r a (lo a u) * Real.cos (lo a u) = col a u ∧
    r a (lo a u) * Real.sin (lo a u) = row a u ∧ z a (lo a u) = 0
  /-- The corner at the end of a horizontal part that is not the last of its turn. -/
  corner_hi : ∀ a u, u + 1 < M → r a (hi a u) * Real.cos (hi a u) = col a (u + 1) ∧
    r a (hi a u) * Real.sin (hi a u) = row a u ∧ z a (hi a u) = 0
  /-- The corner at the end of the last horizontal part of a turn. -/
  corner_last : ∀ a, r a (hi a (M - 1)) * Real.cos (hi a (M - 1)) = col (π a) 0 ∧
    r a (hi a (M - 1)) * Real.sin (hi a (M - 1)) = row a (M - 1) ∧ z a (hi a (M - 1)) = 0
  /-- A horizontal part that is not the last of its turn. -/
  under : ∀ a u, u + 1 < M → ∀ θ ∈ Set.Ioo (lo a u) (hi a u),
    (∀ a' u', u' < M → row a' u' ≠ row a u →
      |r a θ * Real.sin θ - row a u| < |r a θ * Real.sin θ - row a' u'|) ∧
    0 < (col a (u + 1) - col a u) * deriv (fun t => r a t * Real.cos t) θ ∧ z a θ < 0
  /-- The last horizontal part of a turn. -/
  under_last : ∀ a, ∀ θ ∈ Set.Ioo (lo a (M - 1)) (hi a (M - 1)),
    (∀ a' u', u' < M → row a' u' ≠ row a (M - 1) →
      |r a θ * Real.sin θ - row a (M - 1)| < |r a θ * Real.sin θ - row a' u'|) ∧
    0 < (col (π a) 0 - col a (M - 1)) * deriv (fun t => r a t * Real.cos t) θ ∧ z a θ < 0
  /-- A vertical part between two horizontal parts of a turn. -/
  over : ∀ a u, u + 1 < M → ∀ θ ∈ Set.Ioo (hi a u) (lo a (u + 1)),
    (∀ a' u', u' < M → col a' u' ≠ col a (u + 1) →
      |r a θ * Real.cos θ - col a (u + 1)| < |r a θ * Real.cos θ - col a' u'|) ∧
    0 < (row a (u + 1) - row a u) * deriv (fun t => r a t * Real.sin t) θ ∧ 0 < z a θ
  /-- The beginning of a turn, up to the first horizontal part. -/
  over_first : ∀ a, ∀ θ ∈ Set.Ico 0 (lo a 0),
    (∀ a' u', u' < M → col a' u' ≠ col a 0 →
      |r a θ * Real.cos θ - col a 0| < |r a θ * Real.cos θ - col a' u'|) ∧
    0 < (row a 0 - row (π.symm a) (M - 1)) * deriv (fun t => r a t * Real.sin t) θ ∧ 0 < z a θ
  /-- The end of a turn, after the last horizontal part. -/
  over_last : ∀ a, ∀ θ ∈ Set.Ioo (hi a (M - 1)) (2 * Real.pi),
    (∀ a' u', u' < M → col a' u' ≠ col (π a) 0 →
      |r a θ * Real.cos θ - col (π a) 0| < |r a θ * Real.cos θ - col a' u'|) ∧
    0 < (row (π a) 0 - row a (M - 1)) * deriv (fun t => r a t * Real.sin t) θ ∧ 0 < z a θ

/-- The quotient and the remainder of the division by `M` of the number `M * j + u`, where
`u < M`. -/
theorem ediv_emod_mul_add {M : ℕ} (j : ℤ) {u : ℕ} (hu : u < M) :
    ((M : ℤ) * j + u) / M = j ∧ (((M : ℤ) * j + u) % M).toNat = u := by
  have hM : (0 : ℤ) < M := by exact_mod_cast Nat.zero_lt_of_lt hu
  have h := (Int.ediv_emod_unique hM).2
    ⟨(by ring : (u : ℤ) + M * j = M * j + u), Int.natCast_nonneg u, by exact_mod_cast hu⟩
  exact ⟨h.1, by rw [h.2, Int.toNat_natCast]⟩

/-- Every integer is of the form `M * j + u` with `u < M`. -/
theorem exists_eq_mul_add {M : ℕ} (hM : 0 < M) (q : ℤ) :
    ∃ (j : ℤ) (u : ℕ), u < M ∧ q = M * j + u := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h0 := Int.emod_nonneg q hM'.ne'
  have h1 := Int.emod_lt_of_pos q hM'
  have h2 := Int.emod_add_mul_ediv q M
  refine ⟨q / M, (q % M).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg h0]
  linarith

/-- The value, at the part number `q` counted along the strand `k`, of a quantity `F a u` that
is given for the part number `u` of one turn of each strand `a`: the part number `q` is the part
number `q % M` of the turn number `q / M`, during which the strand `k` runs as the strand
`(π ^ (q / M)) k`. -/
noncomputable def alongStrand {n : ℕ} (π : Equiv.Perm (Fin n)) (M : ℕ) (F : Fin n → ℕ → ℝ)
    (k : Fin n) (q : ℤ) : ℝ :=
  F ((π ^ (q / (M : ℤ))) k) (q % (M : ℤ)).toNat

/-- The value along a strand at the part number `u` of the turn number `j`. -/
theorem alongStrand_mul_add {n : ℕ} (π : Equiv.Perm (Fin n)) {M : ℕ} (F : Fin n → ℕ → ℝ)
    (k : Fin n) (j : ℤ) {u : ℕ} (hu : u < M) :
    alongStrand π M F k (M * j + u) = F ((π ^ j) k) u := by
  rw [alongStrand, (ediv_emod_mul_add j hu).1, (ediv_emod_mul_add j hu).2]

namespace IsGridLoop

open ClosedBraid in
/-- **A link that winds around the axis along a loop of configurations in grid position is
isotopic to the link of a grid diagram.** -/
theorem exists_isGridLink_isotopic {n : ℕ} {π : Equiv.Perm (Fin n)}
    {r z : Fin n → ℝ → ℝ} {M : ℕ} {lo hi row col : Fin n → ℕ → ℝ}
    (hc : IsConfLoop π r z) (hg : IsGridLoop π r z M lo hi row col) {l : ℕ} (f : Fin l → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin l, π.SameCycle (f c) k)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l)
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod π (f c) * t),
      z (f c) (Function.minimalPeriod π (f c) * t)) (Function.minimalPeriod π (f c) * t)) :
    ∃ (m : ℕ) (G : Grid.Diagram m) (start : Fin l → Fin m)
      (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
      (0 < l → 0 < m) ∧ G.IsGridLink L' start ∧ L'.IsotopicB L := by
  have hM := hg.pos
  -- a strand after `j` turns
  have hsz : ∀ (k : Fin n) (j : ℤ) (θ : ℝ), z k (θ + j * (2 * Real.pi)) = z ((π ^ j) k) θ :=
    fun k j θ => hc.shift_z_int j k θ
  have hx : ∀ (k : Fin n) (j : ℤ) (θ : ℝ), r k (θ + j * (2 * Real.pi)) *
      Real.cos (θ + j * (2 * Real.pi)) = r ((π ^ j) k) θ * Real.cos θ := fun k j θ => by
    rw [hc.shift_r_int, Real.cos_add_int_mul_two_pi]
  have hy : ∀ (k : Fin n) (j : ℤ) (θ : ℝ), r k (θ + j * (2 * Real.pi)) *
      Real.sin (θ + j * (2 * Real.pi)) = r ((π ^ j) k) θ * Real.sin θ := fun k j θ => by
    rw [hc.shift_r_int, Real.sin_add_int_mul_two_pi]
  have hdx : ∀ (k : Fin n) (j : ℤ) (θ : ℝ),
      deriv (fun t => r k t * Real.cos t) (θ + j * (2 * Real.pi)) =
        deriv (fun t => r ((π ^ j) k) t * Real.cos t) θ := fun k j θ => by
    have e : (fun t => r ((π ^ j) k) t * Real.cos t) =
        fun t => (fun s => r k s * Real.cos s) (t + j * (2 * Real.pi)) := by
      funext t
      exact (hx k j t).symm
    rw [e]
    exact (deriv_comp_add_const (f := fun s => r k s * Real.cos s) (j * (2 * Real.pi)) θ).symm
  have hdy : ∀ (k : Fin n) (j : ℤ) (θ : ℝ),
      deriv (fun t => r k t * Real.sin t) (θ + j * (2 * Real.pi)) =
        deriv (fun t => r ((π ^ j) k) t * Real.sin t) θ := fun k j θ => by
    have e : (fun t => r ((π ^ j) k) t * Real.sin t) =
        fun t => (fun s => r k s * Real.sin s) (t + j * (2 * Real.pi)) := by
      funext t
      exact (hy k j t).symm
    rw [e]
    exact (deriv_comp_add_const (f := fun s => r k s * Real.sin s) (j * (2 * Real.pi)) θ).symm
  have hstep : ∀ (k : Fin n) (j : ℤ), (π ^ (j + 1)) k = π ((π ^ j) k) := fun k j => by
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have hstep' : ∀ (k : Fin n) (j : ℤ), (π ^ (j + 1)) k = (π ^ j) (π k) := fun k j => by
    rw [zpow_add_one, Equiv.Perm.mul_apply]
  -- the parts that follow the part number `u` of the turn number `j`
  have e1 : ∀ (j : ℤ) (u : ℕ), (M : ℤ) * j + u + 1 = M * j + ((u + 1 : ℕ) : ℤ) := fun j u => by
    push_cast
    ring
  have e2 : ∀ j : ℤ, (M : ℤ) * j + ((M - 1 : ℕ) : ℤ) + 1 = M * (j + 1) + ((0 : ℕ) : ℤ) :=
    fun j => by
      rw [Nat.cast_sub hM]
      push_cast
      ring
  have e3 : ∀ (j : ℤ) (u : ℕ), (M : ℤ) * j + u + M = M * (j + 1) + u := fun j u => by ring
  have hlast : M - 1 < M := Nat.sub_lt hM one_pos
  refine Grid.Diagram.exists_isGridLink_isotopic_of_strands π (fun k θ => (r k θ, z k θ)) f hf
    L hL M hM
    (fun k q => alongStrand π M lo k q + ((q / (M : ℤ) : ℤ) : ℝ) * (2 * Real.pi))
    (fun k q => alongStrand π M hi k q + ((q / (M : ℤ) : ℤ) : ℝ) * (2 * Real.pi))
    (alongStrand π M col) (alongStrand π M row) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- a horizontal part takes a positive angle
    intro k q
    obtain ⟨j, u, hu, rfl⟩ := exists_eq_mul_add hM q
    simp only [alongStrand_mul_add π _ k j hu, (ediv_emod_mul_add j hu).1]
    linarith [hg.lo_lt_hi ((π ^ j) k) u hu]
  · -- a vertical part takes a positive angle
    intro k q
    obtain ⟨j, u, hu, rfl⟩ := exists_eq_mul_add hM q
    rcases Nat.lt_or_ge (u + 1) M with h | h
    · simp only [e1, alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k j h,
        (ediv_emod_mul_add j hu).1, (ediv_emod_mul_add j h).1]
      linarith [hg.hi_lt_lo ((π ^ j) k) u h]
    · obtain rfl : u = M - 1 := by omega
      simp only [e2, alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k (j + 1) hM,
        (ediv_emod_mul_add j hu).1, (ediv_emod_mul_add (j + 1) hM).1, hstep]
      push_cast
      linarith [hg.hi_lt ((π ^ j) k), hg.lo_pos (π ((π ^ j) k)), Real.pi_pos]
  · -- the beginnings of the horizontal parts after a full turn
    intro k q
    obtain ⟨j, u, hu, rfl⟩ := exists_eq_mul_add hM q
    simp only [e3, alongStrand_mul_add π _ _ _ hu, (ediv_emod_mul_add _ hu).1, hstep']
    push_cast
    ring
  · -- the ends of the horizontal parts after a full turn
    intro k q
    obtain ⟨j, u, hu, rfl⟩ := exists_eq_mul_add hM q
    simp only [e3, alongStrand_mul_add π _ _ _ hu, (ediv_emod_mul_add _ hu).1, hstep']
    push_cast
    ring
  · -- the abscissas after a full turn
    intro k q
    obtain ⟨j, u, hu, rfl⟩ := exists_eq_mul_add hM q
    simp only [e3, alongStrand_mul_add π _ _ _ hu, hstep']
  · -- the ordinates after a full turn
    intro k q
    obtain ⟨j, u, hu, rfl⟩ := exists_eq_mul_add hM q
    simp only [e3, alongStrand_mul_add π _ _ _ hu, hstep']
  · -- the abscissas of one turn are different
    intro k k' q q' h0 h1 h0' h1' h
    lift q to ℕ using h0
    lift q' to ℕ using h0'
    have hq : q < M := by exact_mod_cast h1
    have hq' : q' < M := by exact_mod_cast h1'
    have e : ∀ u : ℕ, (u : ℤ) = (M : ℤ) * 0 + u := fun u => by ring
    rw [e q, e q', alongStrand_mul_add π col k 0 hq, alongStrand_mul_add π col k' 0 hq',
      zpow_zero, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at h
    obtain ⟨h2, h3⟩ := hg.col_inj k k' q q' hq hq' h
    exact ⟨h2, by rw [h3]⟩
  · -- the ordinates of one turn are different
    intro k k' q q' h0 h1 h0' h1' h
    lift q to ℕ using h0
    lift q' to ℕ using h0'
    have hq : q < M := by exact_mod_cast h1
    have hq' : q' < M := by exact_mod_cast h1'
    have e : ∀ u : ℕ, (u : ℤ) = (M : ℤ) * 0 + u := fun u => by ring
    rw [e q, e q', alongStrand_mul_add π row k 0 hq, alongStrand_mul_add π row k' 0 hq',
      zpow_zero, Equiv.Perm.one_apply, Equiv.Perm.one_apply] at h
    obtain ⟨h2, h3⟩ := hg.row_inj k k' q q' hq hq' h
    exact ⟨h2, by rw [h3]⟩
  · -- the corner at the beginning of a horizontal part
    intro k q
    obtain ⟨j, u, hu, rfl⟩ := exists_eq_mul_add hM q
    simp only [alongStrand_mul_add π _ k j hu, (ediv_emod_mul_add j hu).1, hx, hy, hsz]
    exact hg.corner_lo _ u hu
  · -- the corner at the end of a horizontal part
    intro k q
    obtain ⟨j, u, hu, rfl⟩ := exists_eq_mul_add hM q
    rcases Nat.lt_or_ge (u + 1) M with h | h
    · simp only [e1, alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k j h,
        (ediv_emod_mul_add j hu).1, hx, hy, hsz]
      exact hg.corner_hi _ u h
    · obtain rfl : u = M - 1 := by omega
      simp only [e2, alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k (j + 1) hM,
        (ediv_emod_mul_add j hu).1, hx, hy, hsz, hstep]
      exact hg.corner_last _
  · -- the horizontal parts
    intro k q θ hθ
    obtain ⟨j, u, hu, rfl⟩ := exists_eq_mul_add hM q
    obtain ⟨θ₀, rfl⟩ : ∃ θ₀, θ = θ₀ + j * (2 * Real.pi) := ⟨θ - j * (2 * Real.pi), by ring⟩
    simp only [alongStrand_mul_add π _ k j hu, (ediv_emod_mul_add j hu).1, Set.mem_Ioo,
      add_lt_add_iff_right] at hθ
    rcases Nat.lt_or_ge (u + 1) M with h | h
    · obtain ⟨g1, g2, g3⟩ := hg.under _ u h θ₀ hθ
      refine ⟨fun k' q' hne => ?_, ?_, ?_⟩
      · obtain ⟨j', u', hu', rfl⟩ := exists_eq_mul_add hM q'
        simp only [alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k' j' hu', hy]
          at hne ⊢
        exact g1 _ u' hu' hne
      · simp only [e1, alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k j h, hdx]
        exact g2
      · simp only [hsz]
        exact g3
    · obtain rfl : u = M - 1 := by omega
      obtain ⟨g1, g2, g3⟩ := hg.under_last _ θ₀ hθ
      refine ⟨fun k' q' hne => ?_, ?_, ?_⟩
      · obtain ⟨j', u', hu', rfl⟩ := exists_eq_mul_add hM q'
        simp only [alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k' j' hu', hy]
          at hne ⊢
        exact g1 _ u' hu' hne
      · simp only [e2, alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k (j + 1) hM,
          hdx, hstep]
        exact g2
      · simp only [hsz]
        exact g3
  · -- the vertical parts
    intro k q θ hθ
    obtain ⟨j, u, hu, rfl⟩ := exists_eq_mul_add hM q
    rcases Nat.lt_or_ge (u + 1) M with h | h
    · obtain ⟨θ₀, rfl⟩ : ∃ θ₀, θ = θ₀ + j * (2 * Real.pi) := ⟨θ - j * (2 * Real.pi), by ring⟩
      simp only [e1, alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k j h,
        (ediv_emod_mul_add j hu).1, (ediv_emod_mul_add j h).1, Set.mem_Ioo,
        add_lt_add_iff_right] at hθ
      obtain ⟨g1, g2, g3⟩ := hg.over _ u h θ₀ hθ
      refine ⟨fun k' q' hne => ?_, ?_, ?_⟩
      · obtain ⟨j', u', hu', rfl⟩ := exists_eq_mul_add hM q'
        simp only [e1, alongStrand_mul_add π _ k j h, alongStrand_mul_add π _ k' j' hu', hx]
          at hne ⊢
        exact g1 _ u' hu' hne
      · simp only [e1, alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k j h, hdy]
        exact g2
      · simp only [hsz]
        exact g3
    · obtain rfl : u = M - 1 := by omega
      simp only [e2, alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k (j + 1) hM,
        (ediv_emod_mul_add j hu).1, (ediv_emod_mul_add (j + 1) hM).1, Set.mem_Ioo, hstep]
        at hθ
      rcases lt_or_ge θ (((j + 1 : ℤ) : ℝ) * (2 * Real.pi)) with hlt | hge
      · -- the end of the turn number `j`
        obtain ⟨θ₀, rfl⟩ : ∃ θ₀, θ = θ₀ + j * (2 * Real.pi) := ⟨θ - j * (2 * Real.pi), by ring⟩
        have hθ₀ : θ₀ ∈ Set.Ioo (hi ((π ^ j) k) (M - 1)) (2 * Real.pi) := by
          push_cast at hlt
          exact ⟨by linarith [hθ.1], by linarith⟩
        obtain ⟨g1, g2, g3⟩ := hg.over_last _ θ₀ hθ₀
        refine ⟨fun k' q' hne => ?_, ?_, ?_⟩
        · obtain ⟨j', u', hu', rfl⟩ := exists_eq_mul_add hM q'
          simp only [e2, alongStrand_mul_add π _ k (j + 1) hM,
            alongStrand_mul_add π _ k' j' hu', hx, hstep] at hne ⊢
          exact g1 _ u' hu' hne
        · simp only [e2, alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k (j + 1) hM,
            hdy, hstep]
          exact g2
        · simp only [hsz]
          exact g3
      · -- the beginning of the turn number `j + 1`
        obtain ⟨θ₁, rfl⟩ : ∃ θ₁, θ = θ₁ + ((j + 1 : ℤ) : ℝ) * (2 * Real.pi) :=
          ⟨θ - ((j + 1 : ℤ) : ℝ) * (2 * Real.pi), by ring⟩
        have hθ₁ : θ₁ ∈ Set.Ico 0 (lo (π ((π ^ j) k)) 0) :=
          ⟨by linarith, by linarith [hθ.2]⟩
        obtain ⟨g1, g2, g3⟩ := hg.over_first _ θ₁ hθ₁
        rw [Equiv.symm_apply_apply] at g2
        refine ⟨fun k' q' hne => ?_, ?_, ?_⟩
        · obtain ⟨j', u', hu', rfl⟩ := exists_eq_mul_add hM q'
          simp only [e2, alongStrand_mul_add π _ k (j + 1) hM,
            alongStrand_mul_add π _ k' j' hu', hx, hstep] at hne ⊢
          exact g1 _ u' hu' hne
        · simp only [e2, alongStrand_mul_add π _ k j hu, alongStrand_mul_add π _ k (j + 1) hM,
            hdy, hstep]
          exact g2
        · simp only [hsz, hstep]
          exact g3

end IsGridLoop

end Braid
