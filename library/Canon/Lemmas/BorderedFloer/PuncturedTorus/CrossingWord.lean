/-
The word that a closed curve writes while it crosses the two axes of the torus.
-/
import Canon.Lemmas.BorderedFloer.PuncturedTorus.FewestCrossings
import Canon.Lemmas.Skein.Punctured.Equispaced
import Mathlib.Data.List.ReduceOption

/-!
# The word of the crossings of a closed curve

At each of its crossings with `α` and `β` a closed curve in the punctured torus passes to an
adjacent square or returns to the square it came from.  It is freely homotopic to the polygon
through the centres of these squares.  If no freely homotopic curve has fewer crossings, then it
never returns, and the steps from square to square form a reduced word.

## Main results

* `BorderedFloer.PuncturedTorus.isFreelyHomotopic_polygon`: the polygon of the squares.
* `BorderedFloer.PuncturedTorus.exists_isReducedWord_of_encard_le`: the reduced word of a curve in
  minimal position.
-/

open Set

noncomputable section

namespace BorderedFloer.PuncturedTorus

open CurveClassification

variable {k : ℕ} {γ : ℝ → ℝ × ℝ}

/-- A number strictly between two consecutive integers is no integer. -/
theorem ne_intCast_of_mem_Ioo {n : ℤ} {x : ℝ} (h : x ∈ Ioo (n : ℝ) (n + 1)) (m : ℤ) : x ≠ m := by
  rintro rfl
  have h1 : n < m := by exact_mod_cast h.1
  have h2 : m < n + 1 := by exact_mod_cast h.2
  omega

/-- Less than half a step from the centre one is in the open square. -/
theorem centre_add_smul_mem (p : ℤ × ℤ) (s : Option (Fin 2 × Bool)) {r : ℝ} (h : |r| < 1 / 2) :
    centre p + r • latticePoint (stepOf s) ∈ (Chart.square p).domain := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  obtain _ | ⟨i, e⟩ := s
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [centre, stepOf, latticePoint] <;> norm_num
  · fin_cases i <;> cases e <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [centre, stepOf, latticePoint] <;> linarith

/-- The closure of an open square. -/
theorem mem_Icc_of_mem_closure {p : ℤ × ℤ} {x : ℝ × ℝ} (hx : x ∈ closure (Chart.square p).domain) :
    x.1 ∈ Icc (p.1 : ℝ) (p.1 + 1) ∧ x.2 ∈ Icc (p.2 : ℝ) (p.2 + 1) := by
  have hsub : (Chart.square p).domain ⊆ Icc (p.1 : ℝ) (p.1 + 1) ×ˢ Icc (p.2 : ℝ) (p.2 + 1) :=
    fun y hy => ⟨⟨hy.1.le, hy.2.1.le⟩, hy.2.2.1.le, hy.2.2.2.le⟩
  exact closure_minimal hsub (isClosed_Icc.prod isClosed_Icc) hx

/-- Squares with a common limit point off the lattice are equal or adjacent. -/
theorem exists_stepOf_of_mem_closure {p p' : ℤ × ℤ} {x : ℝ × ℝ} (hx : ∀ q, x ≠ latticePoint q)
    (h : x ∈ closure (Chart.square p).domain) (h' : x ∈ closure (Chart.square p').domain) :
    ∃ s, p' = p + stepOf s := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_Icc_of_mem_closure h
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := mem_Icc_of_mem_closure h'
  have key : ∀ {m n : ℤ} {y : ℝ}, (m : ℝ) ≤ y → y ≤ m + 1 → (n : ℝ) ≤ y → y ≤ n + 1 →
      n = m ∨ (n = m + 1 ∧ y = n) ∨ (n = m - 1 ∧ y = m) := by
    intro m n y h1 h2 h3 h4
    have i1 : m ≤ n + 1 := by exact_mod_cast h1.trans h4
    have i2 : n ≤ m + 1 := by exact_mod_cast h3.trans h2
    rcases (by omega : n = m ∨ n = m + 1 ∨ n = m - 1) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, le_antisymm (by push_cast; exact h2) h3⟩)
    · refine Or.inr (Or.inr ⟨rfl, le_antisymm (h4.trans ?_) h1⟩)
      push_cast
      linarith
  have hlat : ∀ m n : ℤ, x.1 = m → x.2 = n → False := fun m n h1 h2 => hx (m, n) (Prod.ext h1 h2)
  rcases key a1 a2 b1 b2 with h1 | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rcases key a3 a4 b3 b4 with h2 | ⟨h2, e2⟩ | ⟨h2, e2⟩
  · exact ⟨none, by simp [stepOf, Prod.ext_iff, h1, h2]⟩
  · exact ⟨some (1, true), by simp [stepOf, Prod.ext_iff, h1, h2]⟩
  · exact ⟨some (1, false), by simp [stepOf, Prod.ext_iff, h1, h2, sub_eq_add_neg]⟩
  · exact ⟨some (0, true), by simp [stepOf, Prod.ext_iff, h1, h2]⟩
  · exact (hlat _ _ e1 e2).elim
  · exact (hlat _ _ e1 e2).elim
  · exact ⟨some (0, false), by simp [stepOf, Prod.ext_iff, h1, h2, sub_eq_add_neg]⟩
  · exact (hlat _ _ e1 e2).elim
  · exact (hlat _ _ e1 e2).elim

/-- A point off the lattice that is a limit of points of two squares which are equal or adjacent is
joined to the middle between their centres without meeting the lattice. -/
theorem segment_ne_latticePoint {p : ℤ × ℤ} {s : Option (Fin 2 × Bool)} {x : ℝ × ℝ}
    (hx : ∀ q, x ≠ latticePoint q) (h : x ∈ closure (Chart.square p).domain)
    (h' : x ∈ closure (Chart.square (p + stepOf s)).domain) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (q : ℤ × ℤ) :
    (1 - u) • x + u • (centre p + (1 / 2 : ℝ) • latticePoint (stepOf s)) ≠ latticePoint q := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_Icc_of_mem_closure h
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := mem_Icc_of_mem_closure h'
  have hlat : ∀ m n : ℤ, x.1 = m → x.2 = n → False := fun m n h1 h2 => hx (m, n) (Prod.ext h1 h2)
  -- a coordinate that is strictly between two integers stays there
  have key : ∀ {n : ℤ} {y : ℝ}, (n : ℝ) ≤ y → y ≤ n + 1 → (0 < u ∨ y ≠ n ∧ y ≠ ((n + 1 : ℤ) : ℝ)) →
      ∀ m : ℤ, (1 - u) * y + u * (n + 1 / 2) ≠ m := by
    intro n y h1 h2 h3
    refine ne_intCast_of_mem_Ioo (n := n) ?_
    rcases h3 with h3 | ⟨h3, h4⟩
    · constructor <;> nlinarith [hu.1, hu.2]
    · have h5 := lt_of_le_of_ne h1 h3.symm
      have h6 : y < n + 1 := lt_of_le_of_ne h2 (by push_cast at h4; exact h4)
      constructor <;> nlinarith [hu.1, hu.2]
  intro hq
  have q1 := congrArg Prod.fst hq
  have q2 := congrArg Prod.snd hq
  obtain _ | ⟨i, e⟩ := s
  · rcases hu.1.eq_or_lt with rfl | h0
    · exact hx q (by simpa using hq)
    · refine key a1 a2 (Or.inl h0) q.1 (Eq.trans ?_ q1)
      simp [centre, stepOf, latticePoint]
  · fin_cases i
    · -- a step to the left or to the right
      have hx1 : ∃ m : ℤ, x.1 = m := by
        cases e <;> simp [stepOf] at b1 b2
        · exact ⟨p.1, by linarith⟩
        · exact ⟨p.1 + 1, by push_cast; linarith⟩
      obtain ⟨m, hm⟩ := hx1
      refine key a3 a4 (Or.inr ⟨fun h => hlat _ _ hm h, fun h => hlat _ _ hm h⟩) q.2
        (Eq.trans ?_ q2)
      cases e <;> simp [centre, stepOf, latticePoint]
    · -- a step up or down
      have hx2 : ∃ m : ℤ, x.2 = m := by
        cases e <;> simp [stepOf] at b3 b4
        · exact ⟨p.2, by linarith⟩
        · exact ⟨p.2 + 1, by push_cast; linarith⟩
      obtain ⟨m, hm⟩ := hx2
      refine key a1 a2 (Or.inr ⟨fun h => hlat _ _ h hm, fun h => hlat _ _ h hm⟩) q.1
        (Eq.trans ?_ q1)
      cases e <;> simp [centre, stepOf, latticePoint]

/-- **The polygon of the crossings**: let `γ` be in the open square `p j` between the times
`τ (j - 1)` and `τ j`, and let the squares follow each other by the steps of the list `l`.  Then `γ`
is freely homotopic to the polygon of `l`. -/
theorem isFreelyHomotopic_polygon (hγ : IsClosedCurve γ) {l : List (Option (Fin 2 × Bool))}
    (hl : l ≠ []) {τ : ℤ → ℝ} (hτ : StrictMono τ) (hper : ∀ j, τ (j + l.length) = τ j + 1)
    {p : ℤ → ℤ × ℤ} (hp : ∀ j, ∀ s ∈ Ioo (τ (j - 1)) (τ j), γ s ∈ (Chart.square (p j)).domain)
    (hstep : ∀ j, p (j + 1) = p j + stepOf (stepAt hl j)) : IsFreelyHomotopic γ (polygon l) := by
  have hv : ∀ j, p j = corner l j + p 0 := by
    refine congrFun (eq_of_succ_sub_eq (by simp) fun j => ?_)
    simp only [hstep, corner_succ hl]
    abel
  -- the times between the crossings, interpolated
  let θ : ℝ → ℝ := fun x => (interp (fun j => (τ j, (0 : ℝ))) x).1
  have hθ : ∀ (n : ℤ) (x : ℝ), (n : ℝ) ≤ x → x ≤ n + 1 →
      θ x = τ n + (x - n) * (τ (n + 1) - τ n) := fun n x h1 h2 => by
    simp [θ, interp_eq h1 h2]
  have hθc : Continuous θ := continuous_fst.comp (continuous_interp _)
  have hθp : ∀ x, θ (x + l.length) = θ x + 1 := by
    intro x
    have h1 := Int.floor_le x
    have h2 := (Int.lt_floor_add_one x).le
    rw [hθ _ x h1 h2, hθ (⌊x⌋ + l.length) (x + l.length) (by push_cast; linarith)
      (by push_cast; linarith), hper, add_right_comm ⌊x⌋ (l.length : ℤ) 1, hper]
    push_cast
    ring
  let φ : ℝ → ℝ := fun t => θ (l.length * t - 1 / 2)
  have hφ : ∀ t, φ (t + 1) = φ t + 1 := fun t => by
    simp only [φ]
    rw [← hθp]
    congr 1
    ring
  have hφc : Continuous φ := hθc.comp ((continuous_const.mul continuous_id).sub continuous_const)
  obtain ⟨D, hD⟩ := hγ.2.1
  have hcw := isClosedCurve_polygon hl
  have hcr : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q,
      (1 - u) • γ (φ t) + u • (polygon l t + latticePoint (p 0)) ≠ latticePoint q := by
    intro t u hu q
    -- the last crossing up to the time `t`, and the position between it and the next one
    set x := l.length * t - 1 / 2 with hx
    set j := ⌊x⌋ with hj
    have hj1 := Int.floor_le x
    have hj2 := Int.lt_floor_add_one x
    rw [← hj] at hj1 hj2
    have hcurve : ∀ (n : ℤ), (n : ℝ) ≤ x + 1 / 2 → x + 1 / 2 ≤ n + 1 →
        polygon l t + latticePoint (p 0) =
          centre (p n) + (x + 1 / 2 - n) • latticePoint (stepOf (stepAt hl n)) := by
      intro n h1 h2
      rw [polygon, show l.length * t = x + 1 / 2 by ring, interp_eq h1 h2, corner_succ hl,
        centre_add, add_sub_cancel_left, hv n, centre_add]
      abel
    rcases hj1.eq_or_lt with h0 | h0
    · -- at a crossing
      have e1 : γ (φ t) = γ (τ j) := by
        congr 1
        exact (hθ j x hj1 hj2.le).trans (by rw [h0]; ring)
      have e2 := hcurve j (by linarith) (by linarith)
      rw [← h0, add_sub_cancel_left] at e2
      rw [e1, e2]
      have l1 : τ (j - 1) < τ j := hτ (by omega)
      have l2 : τ j < τ (j + 1) := hτ (by omega)
      refine segment_ne_latticePoint (hγ.2.2 _) (map_mem_closure hγ.1 ?_ (hp j))
        (hstep j ▸ map_mem_closure hγ.1 ?_ (hp (j + 1))) hu q
      · rw [closure_Ioo l1.ne]
        exact right_mem_Icc.2 l1.le
      · rw [add_sub_cancel_right, closure_Ioo l2.ne]
        exact left_mem_Icc.2 l2.le
    · -- between two crossings
      have l2 : τ j < τ (j + 1) := hτ (by omega)
      have e1 : γ (φ t) ∈ (Chart.square (p (j + 1))).domain := by
        refine hp (j + 1) (φ t) ?_
        rw [add_sub_cancel_right, show φ t = τ j + (x - j) * (τ (j + 1) - τ j) from
          hθ j x hj1 hj2.le]
        constructor <;> nlinarith
      have e2 : polygon l t + latticePoint (p 0) ∈ (Chart.square (p (j + 1))).domain := by
        rcases lt_or_ge (x + 1 / 2) (j + 1) with h1 | h1
        · rw [hcurve j (by linarith) h1.le, show centre (p j) +
            (x + 1 / 2 - j) • latticePoint (stepOf (stepAt hl j)) = centre (p (j + 1)) +
              (x + 1 / 2 - j - 1) • latticePoint (stepOf (stepAt hl j)) by
            rw [hstep, centre_add]; module]
          exact centre_add_smul_mem _ _ (abs_lt.2 ⟨by linarith, by linarith⟩)
        · rw [hcurve (j + 1) (by push_cast; linarith) (by push_cast; linarith)]
          exact centre_add_smul_mem _ _ (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
      exact Chart.ne_latticePoint_of_mem_hull (Chart.convex_hull (Chart.square (p (j + 1)))
        (Chart.domain_subset_hull _ e1) (Chart.domain_subset_hull _ e2) (by linarith [hu.2]) hu.1
        (by ring)) q
  have hDl : totalStep l = D := by
    have h0 : τ (0 - 1) < τ 0 := hτ (by omega)
    obtain ⟨s, hs⟩ := exists_between h0
    have e0 := hper (0 - 1)
    have e1 := hper 0
    rw [zero_add] at e1
    have h1 := hp l.length (s + 1) ⟨by
      rw [show (l.length : ℤ) - 1 = 0 - 1 + l.length by ring, e0]
      linarith [hs.1], by rw [e1]; linarith [hs.2]⟩
    rw [hD] at h1
    have h2 := Chart.eq_of_mem_domain h1 (Chart.mem_domain_translate.2 (hp 0 s hs)) rfl
    have h3 := hv l.length
    rw [← zero_add (l.length : ℤ), corner_add_length hl, corner_zero, zero_add, zero_add,
      Chart.square.inj h2, add_comm (p 0)] at h3
    exact (add_right_cancel h3).symm
  refine isFreelyHomotopic_trans (isFreelyHomotopic_comp hγ hφc hφ) (isFreelyHomotopic_trans
    (isFreelyHomotopic_of_segment (p := D) (hγ.1.comp hφc) (hcw.1.add continuous_const)
      (fun t => ?_) (fun t => ?_) hcr) (isFreelyHomotopic_symm (isFreelyHomotopic_add hcw (p 0))))
  · exact (congrArg γ (hφ t)).trans (hD _)
  · rw [Pi.add_apply, Pi.add_apply, polygon_add_one hl, hDl]
    abel

/-- A curve that meets no axis between two times stays in one open square. -/
theorem exists_square_of_forall_notMem (hc : Continuous γ) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, γ t ∉ axes) : ∃ p, ∀ t ∈ Ioo a b, γ t ∈ (Chart.square p).domain := by
  obtain ⟨s, hs⟩ := exists_between hab
  obtain ⟨p, hp⟩ := exists_mem_square (h s hs)
  have hsub := (isPreconnected_Ioo.image γ hc.continuousOn).subset_left_of_subset_union
    (Chart.isOpen_domain (.square p))
    (isOpen_biUnion (s := {q | q ≠ p}) fun q _ => Chart.isOpen_domain (.square q)) ?_ ?_
    ⟨γ s, mem_image_of_mem γ hs, hp⟩
  · exact ⟨p, fun t ht => hsub (mem_image_of_mem γ ht)⟩
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx'
    exact hq (Chart.square.inj (Chart.eq_of_mem_domain hxq hx rfl))
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨q, hq⟩ := exists_mem_square (h t ht)
    by_cases hqp : q = p
    · exact Or.inl (hqp ▸ hq)
    · exact Or.inr (mem_iUnion₂.2 ⟨q, hqp, hq⟩)

/-- **The reduced word of a curve in minimal position**: let the closed curve `γ` meet the axes just
at the times `τ j`, `k + 1` of them in a period, and let no freely homotopic curve meet them more
rarely.  Then it is in one open square `p j` between the times `τ (j - 1)` and `τ j`, these squares
follow each other by the steps of a reduced word, and `γ` is freely homotopic to its curve. -/
theorem exists_isReducedWord_of_encard_le (hγ : IsClosedCurve γ)
    (hmin : ∀ γ', IsFreelyHomotopic γ γ' → (axisCrossings γ).encard ≤ (axisCrossings γ').encard)
    {τ : ℤ → ℝ} (hτ : StrictMono τ) (hper : ∀ j, τ (j + (k + 1)) = τ j + 1)
    (haxes : ∀ t, γ t ∈ axes ↔ t ∈ range τ) :
    ∃ (w : Fin (k + 1) → ZMod 4) (p : ℤ → ℤ × ℤ), IsReducedWord w ∧
      IsFreelyHomotopic γ (wordCurve w) ∧
      (∀ j, ∀ s ∈ Ioo (τ (j - 1)) (τ j), γ s ∈ (Chart.square (p j)).domain) ∧
      ∀ j, centre (p (j + 1)) = centre (p j) + wordStep w j := by
  -- the squares
  have hsq : ∀ j, ∃ p, ∀ s ∈ Ioo (τ (j - 1)) (τ j), γ s ∈ (Chart.square p).domain := by
    refine fun j => exists_square_of_forall_notMem hγ.1 (hτ (by omega)) fun t ht h => ?_
    obtain ⟨i, rfl⟩ := (haxes t).1 h
    have h1 := hτ.lt_iff_lt.1 ht.1
    have h2 := hτ.lt_iff_lt.1 ht.2
    omega
  choose p hp using hsq
  have hstep : ∀ j, ∃ s, p (j + 1) = p j + stepOf s := by
    intro j
    have l1 : τ (j - 1) < τ j := hτ (by omega)
    have l2 : τ j < τ (j + 1) := hτ (by omega)
    refine exists_stepOf_of_mem_closure (hγ.2.2 (τ j)) (map_mem_closure hγ.1 ?_ (hp j))
      (map_mem_closure hγ.1 ?_ (hp (j + 1)))
    · rw [closure_Ioo l1.ne]
      exact right_mem_Icc.2 l1.le
    · rw [add_sub_cancel_right, closure_Ioo l2.ne]
      exact left_mem_Icc.2 l2.le
  choose σ hσ using hstep
  obtain ⟨D, hD⟩ := hγ.2.1
  have hpD : ∀ j, p (j + (k + 1)) = p j + D := by
    intro j
    obtain ⟨s, hs⟩ := exists_between (hτ (show j - 1 < j by omega))
    have h1 := hp (j + (k + 1)) (s + 1) ⟨by
      rw [show j + (k + 1 : ℤ) - 1 = j - 1 + (k + 1) by ring, hper]
      linarith [hs.1], by rw [hper]; linarith [hs.2]⟩
    rw [hD] at h1
    exact Chart.square.inj
      (Chart.eq_of_mem_domain h1 (Chart.mem_domain_translate.2 (hp j s hs)) rfl)
  -- the list of steps in a period
  let l : List (Option (Fin 2 × Bool)) := List.ofFn fun i : Fin (k + 1) => σ (i : ℕ)
  have hlen : l.length = k + 1 := List.length_ofFn
  have hl : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlstep : ∀ j, p (j + 1) = p j + stepOf (stepAt hl j) := by
    have hdiff : ∀ j, p (j + (k + 1) + 1) - p (j + (k + 1)) = p (j + 1) - p j := fun j => by
      rw [add_right_comm, hpD, hpD]
      abel
    have hdiff' : ∀ j, p (j + 1) - p j = p (j % (k + 1) + 1) - p (j % (k + 1)) := fun j => by
      have := Function.Periodic.int_mul (f := fun j => p (j + 1) - p j) (c := (k + 1 : ℤ)) hdiff
        (j / (k + 1)) (j % (k + 1))
      rwa [Int.cast_id, mul_comm, Int.emod_add_mul_ediv] at this
    intro j
    have h0 := Int.emod_nonneg j (show (k + 1 : ℤ) ≠ 0 by omega)
    have hs : stepAt hl j = σ (j % (k + 1)) := by
      simp only [stepAt, l, List.getElem_ofFn]
      congr 1
      rw [Int.toNat_of_nonneg (by rw [hlen]; push_cast; exact h0), hlen]
      push_cast
      rfl
    rw [hs, ← sub_eq_iff_eq_add', hdiff', hσ, add_sub_cancel_left]
  have hpoly : IsFreelyHomotopic γ (polygon l) :=
    isFreelyHomotopic_polygon hγ hl hτ (by rw [hlen]; push_cast; exact hper) hp hlstep
  -- there are `k + 1` crossings in a period
  have hperz : ∀ j z : ℤ, τ (j + z * (k + 1)) = τ j + z := fun j z => by
    induction z using Int.induction_on with
    | zero => simp
    | succ z ih => rw [add_mul, one_mul, ← add_assoc, hper, ih]; push_cast; ring
    | pred z ih =>
      have h := hper (j + (-z - 1) * (k + 1))
      rw [show j + (-z - 1) * (k + 1) + (k + 1) = j + -z * (k + 1 : ℤ) by ring, ih] at h
      push_cast at h ⊢
      linarith
  have hcard : ((k + 1 : ℕ) : ℕ∞) ≤ (axisCrossings γ).encard := by
    have hfr : ∀ i : ℕ, Int.fract (τ i) = τ (i + -⌊τ i⌋ * (k + 1)) := fun i => by
      rw [hperz, Int.fract]
      push_cast
      ring
    rw [← Finset.card_range (k + 1), ← encard_coe_eq_coe_finsetCard]
    refine encard_le_encard_of_injOn (f := fun i : ℕ => Int.fract (τ i))
      (fun i _ => ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (haxes _).2 ⟨_, (hfr i).symm⟩⟩)
      fun i hi i' hi' h => ?_
    simp only [Finset.coe_range, mem_Iio] at hi hi'
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 h
    have e := hτ.injective ((sub_eq_iff_eq_add'.1 hz).trans (hperz i' z).symm)
    rcases lt_trichotomy z 0 with h0 | rfl | h0
    · nlinarith
    · omega
    · nlinarith
  -- no step is a rest, as the class of the curve has as many letters as the curve has crossings
  have hall : ∀ x ∈ l, x.isSome := by
    have hol := holonomy_eq_of_isFreelyHomotopic hpoly
    rw [holonomy_polygon hl] at hol
    by_cases hnull : ∃ x, IsFreelyHomotopic γ fun _ => x
    · have hsq : centre 0 ∈ (Chart.square 0).domain := by
        simp [centre, Chart.domain]
        norm_num
      have hc : IsClosedCurve fun _ : ℝ => centre 0 :=
        ⟨continuous_const, ⟨0, fun _ => by simp⟩, fun _ q =>
          Chart.ne_latticePoint_of_mem_hull (Chart.domain_subset_hull _ hsq) q⟩
      have h0 := hcard.trans (hmin _ ((isFreelyHomotopic_iff_holonomy_eq hγ hc).2
        (((isNullHomotopic_iff hγ).1 hnull).trans (holonomy_const hc).symm)))
      rw [encard_eq_zero.2 (eq_empty_of_forall_notMem fun t ht =>
        (notMem_axes_of_mem_square hsq).1 ht.2)] at h0
      simp at h0
    · push Not at hnull
      obtain ⟨k', w', hw', hγw'⟩ := exists_isReducedWord hγ hnull
      have h1 := hcard.trans (hmin _ hγw')
      rw [encard_axisCrossings_wordCurve] at h1
      have h1' : k + 1 ≤ k' + 1 := by exact_mod_cast h1
      have hconj := (holonomy_eq_of_isFreelyHomotopic hγw').symm.trans hol
      rw [holonomy_wordCurve, ConjClasses.mk_eq_mk_iff_isConj] at hconj
      have h2 := FreeGroup.cyclicLength_eq_length (isReducedWord_iff.1 hw') hconj
      have h3 := (FreeGroup.cyclicLength_le_norm _).trans
        (FreeGroup.norm_mk_le (L₁ := l.reduceOption))
      have h4 : (wordLetters w').length = k' + 1 := by simp [wordLetters]
      exact List.reduceOption_length_eq_iff.1
        (le_antisymm (List.reduceOption_length_le l) (by omega))
  choose w hw using fun i : Fin (k + 1) => show ∃ d, σ (i : ℕ) = some (dirLetter d) from by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hall (σ (i : ℕ)) (List.mem_ofFn.2 ⟨i, rfl⟩))
    obtain ⟨d, rfl⟩ := dirLetter_surjective a
    exact ⟨d, ha⟩
  have hlw : l = (wordLetters w).map some := by
    simp only [l, hw, wordLetters, List.map_ofFn]
    rfl
  have hγw : IsFreelyHomotopic γ (wordCurve w) := by rwa [wordCurve_eq_polygon, ← hlw]
  refine ⟨w, p, (isReducedWord_iff_encard_le w).2 fun γ' h => ?_, hγw, hp, fun j => ?_⟩
  · rw [encard_axisCrossings_wordCurve]
    exact_mod_cast hcard.trans (hmin γ' (isFreelyHomotopic_trans hγw h))
  · rw [hlstep, centre_add, wordStep, ← latticePoint_stepOf_dirLetter, ← hw]
    simp only [stepAt, l, List.getElem_ofFn, List.length_ofFn]
    have h0 := Int.emod_nonneg j (show (k + 1 : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos j (show (0 : ℤ) < k + 1 by omega)
    congr 4
    simp only [Fin.ofNat, Nat.cast_add, Nat.cast_one]
    rw [Nat.mod_eq_of_lt (by omega)]

end BorderedFloer.PuncturedTorus
