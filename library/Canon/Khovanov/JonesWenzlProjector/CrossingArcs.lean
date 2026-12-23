/-
The planar arc diagram of a crossing of two neighbouring strands among vertical strands.
-/
import Canon.Khovanov.JonesWenzlProjector.Stacking

/-!
# A small disk between two neighbouring strands

An elementary braid has one crossing.  Outside a small disk around it the picture is a planar arc
diagram with one hole, which has four points: the strands in the places `i` and `i + 1` end on
the hole and the other strands run from the bottom to the top.

## Main definitions

* `BarNatan.crossingArcs`: this arc diagram; it can be drawn in the square
  (`BarNatan.isDrawable_crossingArcs`).
-/

namespace BarNatan

variable {n : ℕ}

/-- A marked point of a diagram with one hole in the square as the number of its circle and its
number there. -/
def holeKey : ArcEnd (Fin 1) (fun _ => 4) (n + n) → ℕ × ℕ
  | Sum.inl q => (0, q)
  | Sum.inr ⟨_, p⟩ => (1, p)

theorem holeKey_injective : Function.Injective (holeKey (n := n)) := by
  rintro (q | ⟨i, p⟩) (q' | ⟨i', p'⟩) h <;> simp only [holeKey, Prod.mk.injEq] at h
  · exact congrArg Sum.inl (Fin.ext h.2)
  · omega
  · omega
  · obtain rfl : i = i' := Subsingleton.elim _ _
    exact congrArg _ (congrArg (Sigma.mk i) (Fin.ext h.2))

/-- The end of the arc at a marked point of `crossingArcs i h`.  The points of the hole are
numbered counterclockwise from the lower left one. -/
def crossingPair (i : ℕ) (h : i + 1 < n) :
    ArcEnd (Fin 1) (fun _ => 4) (n + n) → ArcEnd (Fin 1) (fun _ => 4) (n + n)
  | Sum.inl q =>
    if (q : ℕ) = i then Sum.inr ⟨0, 0⟩
    else if (q : ℕ) = i + 1 then Sum.inr ⟨0, 1⟩
    else if (q : ℕ) = n + n - 2 - i then Sum.inr ⟨0, 2⟩
    else if (q : ℕ) = n + n - 1 - i then Sum.inr ⟨0, 3⟩
    else Sum.inl q.rev
  | Sum.inr ⟨_, p⟩ => Sum.inl (![⟨i, by omega⟩, ⟨i + 1, by omega⟩, ⟨n + n - 2 - i, by omega⟩,
      ⟨n + n - 1 - i, by omega⟩] p)

theorem holeKey_crossingPair (i : ℕ) (h : i + 1 < n) (x : ArcEnd (Fin 1) (fun _ => 4) (n + n)) :
    holeKey (crossingPair i h x) =
      if (holeKey x).1 = 0 then
        if (holeKey x).2 = i then (1, 0)
        else if (holeKey x).2 = i + 1 then (1, 1)
        else if (holeKey x).2 = n + n - 2 - i then (1, 2)
        else if (holeKey x).2 = n + n - 1 - i then (1, 3)
        else (0, n + n - 1 - (holeKey x).2)
      else if (holeKey x).2 = 0 then (0, i)
      else if (holeKey x).2 = 1 then (0, i + 1)
      else if (holeKey x).2 = 2 then (0, n + n - 2 - i)
      else (0, n + n - 1 - i) := by
  rcases x with q | ⟨j, p⟩
  · simp only [crossingPair, holeKey]
    split_ifs <;> simp_all [Fin.val_rev]
    omega
  · fin_cases p <;> simp [crossingPair, holeKey]

theorem holeKey_bounds (x : ArcEnd (Fin 1) (fun _ => 4) (n + n)) :
    (holeKey x).1 = 0 ∧ (holeKey x).2 < n + n ∨ (holeKey x).1 = 1 ∧ (holeKey x).2 < 4 := by
  rcases x with q | ⟨i, p⟩
  · exact Or.inl ⟨rfl, q.isLt⟩
  · exact Or.inr ⟨rfl, p.isLt⟩

/-- The arc diagram in a square with `n` bottom and `n` top points and one hole with four points,
in which the hole sits on the strands in the places `i` and `i + 1`, numbered from `0`, its points
being, counterclockwise from its base point, at the lower left, lower right, upper right and
upper left, and every other strand runs straight up. -/
def crossingArcs (i : ℕ) (h : i + 1 < n) : ArcDiagram (Fin 1) (fun _ => 4) (n + n) where
  pair := crossingPair i h
  pair_pair x := by
    refine holeKey_injective ?_
    rw [holeKey_crossingPair, holeKey_crossingPair]
    generalize holeKey x = y, holeKey_bounds x = hy
    obtain ⟨a, p⟩ := y
    rcases hy with ⟨ha, hp⟩ | ⟨ha, hp⟩ <;> simp only at ha hp <;> subst ha
    · simp only [if_true]
      split_ifs <;> simp_all <;> omega
    · simp only [one_ne_zero, if_false]
      interval_cases p <;> simp <;> split_ifs <;> simp_all <;> omega
  pair_ne x hx := by
    have h1 := congrArg holeKey hx
    rw [holeKey_crossingPair] at h1
    generalize holeKey x = y, holeKey_bounds x = hy at h1
    obtain ⟨a, p⟩ := y
    rcases hy with ⟨ha, hp⟩ | ⟨ha, hp⟩ <;> simp only at ha hp <;> subst ha <;>
      simp only [one_ne_zero, if_true, if_false] at h1 <;> split_ifs at h1 <;>
      simp only [Prod.mk.injEq] at h1 <;> omega
  loops := 0

/-- The diagram of a crossing among vertical strands can be drawn in the square. -/
theorem isDrawable_crossingArcs (i : ℕ) (h : i + 1 < n) : (crossingArcs i h).IsDrawable := by
  refine ArcDiagram.isDrawable_of_forall_exists_potential fun z hz hout hin => ?_
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ × ℕ → ℚ, ∀ x, Z (holeKey x) = z x :=
    ⟨Function.extend holeKey (fun x => (z x : ℚ)) 0, fun x =>
      holeKey_injective.extend_apply _ _ x⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℚ, ∀ c p, F c p = ∑ l ∈ Finset.range p, Z (c, l) :=
    ⟨_, fun _ _ => rfl⟩
  have F0 (c : ℕ) : F c 0 = 0 := by rw [hF]; simp
  have Fs (c p : ℕ) : F c (p + 1) = F c p + Z (c, p) := by
    rw [hF, hF, Finset.sum_range_succ]
  have tO : F 0 (n + n) = 0 := by
    rw [hF, Finset.sum_range]
    exact (Finset.sum_congr rfl fun q _ => hZ (Sum.inl q)).trans
      (((Int.cast_sum _ _).symm.trans (congrArg _ hout)).trans Int.cast_zero)
  have tH : F 1 4 = 0 := by
    rw [hF, Finset.sum_range]
    exact (Finset.sum_congr rfl fun p _ => hZ (Sum.inr ⟨0, p⟩)).trans
      (((Int.cast_sum _ _).symm.trans (congrArg _ (hin 0))).trans Int.cast_zero)
  have hS (q : ℕ) (hq : q < n + n) :
      Z (holeKey (crossingPair i h (Sum.inl ⟨q, hq⟩))) = -Z (0, q) := by
    rw [hZ, show z (crossingPair i h _) = _ from hz _, Int.cast_neg, ← hZ]
    rfl
  have hV (q : ℕ) (hq : q < i ∨ i + 1 < q ∧ q < n) :
      Z (0, n + n - 1 - q) = -Z (0, q) := by
    have h1 := hS q (by omega)
    rw [holeKey_crossingPair] at h1
    simpa [holeKey, show q ≠ i by omega, show q ≠ i + 1 by omega,
      show q ≠ n + n - 2 - i by omega, show q ≠ n + n - 1 - i by omega] using h1
  have h0 : Z (1, 0) = -Z (0, i) := by
    have h1 := hS i (by omega)
    rw [holeKey_crossingPair] at h1
    simpa [holeKey] using h1
  have h1' : Z (1, 1) = -Z (0, i + 1) := by
    have h1 := hS (i + 1) (by omega)
    rw [holeKey_crossingPair] at h1
    simpa [holeKey] using h1
  have h2 : Z (1, 2) = -Z (0, n + n - 2 - i) := by
    have h1 := hS (n + n - 2 - i) (by omega)
    rw [holeKey_crossingPair] at h1
    simpa [holeKey, show n + n - 2 - i ≠ i by omega,
      show n + n - 2 - i ≠ i + 1 by omega] using h1
  have h3 : Z (1, 3) = -Z (0, n + n - 1 - i) := by
    have h1 := hS (n + n - 1 - i) (by omega)
    rw [holeKey_crossingPair] at h1
    simpa [holeKey, show n + n - 1 - i ≠ i by omega, show n + n - 1 - i ≠ i + 1 by omega,
      show n + n - 1 - i ≠ n + n - 2 - i by omega] using h1
  have f2 : F 1 2 = Z (1, 0) + Z (1, 1) := by rw [Fs, Fs, F0]; ring
  have f3 : F 1 3 = Z (1, 0) + Z (1, 1) + Z (1, 2) := by rw [Fs, f2]
  have f4 : Z (1, 0) + Z (1, 1) + Z (1, 2) + Z (1, 3) = 0 := by
    rw [Fs, f3] at tH
    exact tH
  -- the partial sums are symmetrical beside the hole
  have eL : ∀ q ≤ i, F 0 (n + n - q) = F 0 q := fun q hq => by
    induction q with
    | zero => simp [tO, F0]
    | succ q ih =>
      have e := Fs 0 (n + n - (q + 1))
      rw [show n + n - (q + 1) + 1 = n + n - q by omega,
        show n + n - (q + 1) = n + n - 1 - q by omega] at e
      rw [show n + n - (q + 1) = n + n - 1 - q by omega, Fs 0 q]
      have := hV q (Or.inl (by omega))
      have := ih (by omega)
      linarith
  have eR : ∀ t ≤ n - (i + 2), F 0 (n + t) = F 0 (n - t) := fun t ht => by
    induction t with
    | zero => simp
    | succ t ih =>
      have h4 := hV (n - 1 - t) (Or.inr (by omega))
      rw [show n + n - 1 - (n - 1 - t) = n + t by omega] at h4
      have e := Fs 0 (n - 1 - t)
      rw [show n - 1 - t + 1 = n - t by omega] at e
      rw [← add_assoc, Fs, ih (by omega), h4, show n - (t + 1) = n - 1 - t by omega, e]
      ring
  let G : ℕ × ℕ → ℚ := fun y => if y.1 = 0 then F 0 (y.2 + 1) else F 0 i - F 1 y.2
  have hval : ∀ {k : ℕ} (p : Fin k),
      (finRotate k p : ℕ) = if (p : ℕ) + 1 = k then 0 else (p : ℕ) + 1 := by
    intro k p
    rcases k with - | k
    · exact p.elim0
    · rw [coe_finRotate]
      simp [Fin.ext_iff]
  have hrot : ∀ y, G (holeKey (ArcDiagram.rotPerm _ _ _ y)) = G (holeKey y) - z y := by
    rintro (q | ⟨j, p⟩)
    · obtain ⟨q', rfl⟩ : ∃ q', finRotate (n + n) q' = q := (finRotate _).surjective q
      rw [← hZ, show ArcDiagram.rotPerm (Fin 1) (fun _ => 4) (n + n)
        (Sum.inl (finRotate (n + n) q')) = Sum.inl q' from
          congrArg Sum.inl ((finRotate (n + n)).symm_apply_apply q')]
      simp only [G, holeKey, hval, if_true]
      split_ifs with hw
      · rw [hw, tO, Fs, F0]; ring
      · rw [Fs 0 ((q' : ℕ) + 1)]; ring
    · rw [← hZ]
      change G (1, (finRotate 4 p : ℕ)) = G (1, p) - Z (1, p)
      simp only [G, hval, one_ne_zero, if_false]
      have e := Fs 1 p
      split_ifs with hw
      · rw [hw, tH] at e
        rw [F0]
        linarith
      · rw [e]; ring
  have hpot : ∀ y, (z y : ℚ) = G (holeKey y) - G (holeKey ((crossingArcs i h).pair y)) := by
    intro y
    change _ = _ - G (holeKey (crossingPair i h y))
    rw [← hZ y, holeKey_crossingPair]
    generalize holeKey y = w, holeKey_bounds y = hw
    obtain ⟨a, p⟩ := w
    have e2 : F 0 (n + n - 2 - i) = F 0 (i + 2) := by
      have h4 := eR (n - (i + 2)) le_rfl
      rwa [show n + (n - (i + 2)) = n + n - 2 - i by omega,
        show n - (n - (i + 2)) = i + 2 by omega] at h4
    have e3 : F 0 (n + n - 1 - i) = F 0 (i + 2) + Z (0, n + n - 2 - i) := by
      rw [show n + n - 1 - i = n + n - 2 - i + 1 by omega, Fs, e2]
    have e4 : F 0 (n + n - 2 - i + 1) = F 0 (n + n - 1 - i) := by
      rw [show n + n - 2 - i + 1 = n + n - 1 - i by omega]
    have e5 : F 0 (n + n - 1 - i + 1) = F 0 i := by
      rw [show n + n - 1 - i + 1 = n + n - i by omega, eL i le_rfl]
    have ei := Fs 0 i
    have ei' := Fs 0 (i + 1)
    have f1 : F 1 1 = Z (1, 0) := by rw [Fs, F0]; ring
    rcases hw with ⟨ha, hp⟩ | ⟨ha, hp⟩ <;> simp only at ha hp <;> subst ha
    · simp only [if_true]
      by_cases c0 : p = i
      · subst c0; simp only [G, if_true, one_ne_zero, if_false, F0]; linarith
      by_cases c1 : p = i + 1
      · subst c1; simp only [G, if_neg c0, if_true, one_ne_zero, if_false]; linarith
      by_cases c2 : p = n + n - 2 - i
      · subst c2; simp only [G, if_neg c0, if_neg c1, if_true, one_ne_zero, if_false]; linarith
      by_cases c3 : p = n + n - 1 - i
      · subst c3
        simp only [G, if_neg c0, if_neg c1, if_neg c2, if_true, one_ne_zero, if_false]
        linarith
      · simp only [G, if_neg c0, if_neg c1, if_neg c2, if_neg c3, if_true]
        have e := Fs 0 p
        rw [show n + n - 1 - p + 1 = n + n - p by omega]
        by_cases hL : p < i
        · rw [eL p hL.le]; linarith
        by_cases hM : p < n
        · have h4 := eR (n - p) (by omega)
          rw [show n + (n - p) = n + n - p by omega, show n - (n - p) = p by omega] at h4
          linarith
        by_cases hR : p < n + n - 2 - i
        · have h4 := eR (p - n) (by omega)
          rw [show n + (p - n) = p by omega, show n - (p - n) = n + n - p by omega] at h4
          linarith
        · have h4 := eL (n + n - 1 - p) (by omega)
          rw [show n + n - (n + n - 1 - p) = p + 1 by omega] at h4
          have h5 := Fs 0 (n + n - 1 - p)
          rw [show n + n - 1 - p + 1 = n + n - p by omega] at h5
          have h6 := hV (n + n - 1 - p) (Or.inl (by omega))
          rw [show n + n - 1 - (n + n - 1 - p) = p by omega] at h6
          linarith
    · simp only [G, one_ne_zero, if_false]
      interval_cases p
      · rw [F0]; simp only [if_true]; linarith
      · simp only [one_ne_zero, if_true, if_false]; linarith
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_true, if_false]; linarith
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_true, if_false,
          show (3 : ℕ) ≠ 2 by omega]
        linarith
  refine ⟨fun x => G (holeKey x), fun x => ?_, hpot⟩
  beta_reduce
  rw [hrot, hz x]
  push_cast
  linarith [hpot x]

end BarNatan
