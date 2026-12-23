/-
The order of the chords of a simple curve on a cusp.
-/
import Canon.Lemmas.KnotResurgence.SimpleLoops

/-!
# The order of the chords of a simple curve

A simple curve of a cusp loop crosses the truncation triangles along chords that do not meet.  So
the chords around one corner are nested, whatever their directions, and on the side between two
corners the chords around the first come before those around the second.

## Main definitions

* `ComparisonTheorems.PeripheralEquation.meet`: where a chord meets a side, measured from its corner.

## Main results

* `ComparisonTheorems.PeripheralEquation.meet_lt_meet`: chords around one corner are nested.
* `ComparisonTheorems.PeripheralEquation.meet_add_meet_lt`: chords around two corners stay apart.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop

namespace ComparisonTheorems.PeripheralEquation

/-- The point of the truncation triangle at `σ 0` with the coordinates `x` towards `σ 2` and `y`
towards `σ 3`, seen from the corner on `σ 1`. -/
def trianglePoint (σ : Perm (Fin 4)) (x y : ℝ) : Fin 4 → ℝ :=
  ![2 / 3, (1 - x - y) / 3, x / 3, y / 3] ∘ σ.symm

/-- A chord in these coordinates. -/
theorem chordPoint_eq (π : Perm (Fin 4)) (a b : Set.Ioo (0 : ℝ) 1) (s : unitInterval) :
    chordPoint π a b s = trianglePoint π (s * b) ((1 - s) * a) := by
  funext c
  obtain ⟨k, rfl⟩ := π.surjective c
  fin_cases k <;> (simp [chordPoint, trianglePoint]; try ring)

/-- Exchanging the last two vertices exchanges the coordinates. -/
theorem trianglePoint_swap (σ : Perm (Fin 4)) (x y : ℝ) :
    trianglePoint (σ * swap 2 3) x y = trianglePoint σ y x := by
  funext c
  obtain ⟨k, rfl⟩ := σ.surjective c
  have e : (σ * swap 2 3).symm (σ k) = swap 2 3 k := by
    rw [Equiv.symm_apply_eq, Perm.mul_apply, swap_apply_self]
  simp only [trianglePoint, Function.comp_apply, e, Equiv.symm_apply_apply]
  fin_cases k <;> simp [swap_apply_def, sub_right_comm]

/-- The coordinates seen from the next corner. -/
theorem trianglePoint_swap_one (σ : Perm (Fin 4)) (x y : ℝ) :
    trianglePoint (σ * swap 1 2) x y = trianglePoint σ (1 - x - y) y := by
  funext c
  obtain ⟨k, rfl⟩ := σ.surjective c
  have e : (σ * swap 1 2).symm (σ k) = swap 1 2 k := by
    rw [Equiv.symm_apply_eq, Perm.mul_apply, swap_apply_self]
  simp only [trianglePoint, Function.comp_apply, e, Equiv.symm_apply_apply]
  fin_cases k <;> simp [swap_apply_def]
  ring

/-- Two orderings with the same first two vertices agree up to the last two. -/
theorem eq_or_eq_mul_swap : ∀ π σ : Perm (Fin 4), π 0 = σ 0 → π 1 = σ 1 →
    π = σ ∨ π = σ * swap 2 3 := by
  decide +kernel

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {L : T.CuspLoop}
  (C : L.SimpleCurve)

/-- Where the chord of a step meets the side opposite to `b`, measured from the corner that it cuts
off. -/
def meet (i : Fin (L.n + 1)) (b : Fin 4) : ℝ :=
  if (L.step i).2 2 = b then C.entry i else C.exit i

/-- The time at which the chord of a step meets the side opposite to `b`. -/
def meetTime (i : Fin (L.n + 1)) (b : Fin 4) : unitInterval :=
  if (L.step i).2 2 = b then 0 else 1

/-- The chord of a step meets the sides strictly between their corners. -/
theorem meet_mem (i : Fin (L.n + 1)) (b : Fin 4) : meet C i b ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold meet
  split_ifs
  exacts [(C.entry i).2, (C.exit i).2]

/-- The chord of a step, run from one side to the other whatever its direction. -/
theorem exists_chordPoint_eq {i : Fin (L.n + 1)} {σ : Perm (Fin 4)} (h0 : (L.step i).2 0 = σ 0)
    (h1 : (L.step i).2 1 = σ 1) (u : unitInterval) :
    ∃ s : unitInterval, ((u : ℝ) ∈ Set.Ioo (0 : ℝ) 1 → (s : ℝ) < 1) ∧
      ((u : ℝ) = 0 → s = meetTime i (σ 3)) ∧
      chordPoint (L.step i).2 (C.entry i) (C.exit i) s =
        trianglePoint σ ((1 - u) * meet C i (σ 3)) (u * meet C i (σ 2)) := by
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  rcases eq_or_eq_mul_swap _ _ h0 h1 with h | h
  · refine ⟨unitInterval.symm u, fun hu => by simpa using hu.1, fun hu => ?_, ?_⟩
    · obtain rfl : u = 0 := Subtype.ext hu
      simp [meetTime, h, h23]
    · rw [chordPoint_eq]
      simp [meet, h, h23]
  · have e2 : (L.step i).2 2 = σ 3 := by simp [h, Perm.mul_apply]
    refine ⟨u, fun hu => hu.2, fun hu => ?_, ?_⟩
    · obtain rfl : u = 0 := Subtype.ext hu
      simp [meetTime, e2]
    · rw [chordPoint_eq]
      nth_rewrite 1 [h]
      rw [trianglePoint_swap]
      simp [meet, e2, h23.symm]

/-- Two steps that meet one side of a triangle meet it in different points. -/
theorem eq_of_point_meetTime_eq {i j : Fin (L.n + 1)} {b : Fin 4}
    (ht : (L.step i).1 = (L.step j).1) (hi : (L.step i).2 2 = b ∨ (L.step i).2 3 = b)
    (hj : (L.step j).2 2 = b ∨ (L.step j).2 3 = b)
    (h : C.point i (meetTime i b) = C.point j (meetTime j b)) : i = j := by
  have key : ∀ {i j : Fin (L.n + 1)}, (L.step i).1 = (L.step j).1 → (L.step i).2 3 = b →
      (L.step j).2 2 = b → C.point i 1 ≠ C.point j 0 := by
    intro i j ht hi hj h
    rw [C.point_one] at h
    obtain rfl : i + 1 = j := (C.point_inj (by simp) (by simp) h).1
    refine T.neighbourSide_ne (L.step i).1 ((L.step i).2 3) ?_
    rw [← L.tet_step_succ i, hi, hj, ht]
  have h23 : ∀ i, (L.step i).2 2 ≠ (L.step i).2 3 := fun i =>
    (L.step i).2.injective.ne (by decide)
  unfold meetTime at h
  by_cases h2 : (L.step i).2 2 = b <;> by_cases h2' : (L.step j).2 2 = b
  · rw [if_pos h2, if_pos h2'] at h
    exact (C.point_inj (by simp) (by simp) h).1
  · rw [if_pos h2, if_neg h2'] at h
    exact absurd h.symm (key ht.symm (hj.resolve_left h2') h2)
  · rw [if_neg h2, if_pos h2'] at h
    exact absurd h (key ht (hi.resolve_left h2) h2')
  · rw [if_neg h2, if_neg h2', C.point_one, C.point_one] at h
    exact add_right_cancel (C.point_inj (by simp) (by simp) h).1

/-- Chords around one corner meet its sides in different points. -/
theorem meet_ne_meet {i j : Fin (L.n + 1)} (hij : i ≠ j) (ht : (L.step i).1 = (L.step j).1)
    {σ : Perm (Fin 4)} (hi : (L.step i).2 0 = σ 0 ∧ (L.step i).2 1 = σ 1)
    (hj : (L.step j).2 0 = σ 0 ∧ (L.step j).2 1 = σ 1) : meet C i (σ 3) ≠ meet C j (σ 3) := by
  intro h
  obtain ⟨s, -, hs, e⟩ := exists_chordPoint_eq C hi.1 hi.2 0
  obtain ⟨s', -, hs', e'⟩ := exists_chordPoint_eq C hj.1 hj.2 0
  have side : ∀ {i : Fin (L.n + 1)}, (L.step i).2 0 = σ 0 ∧ (L.step i).2 1 = σ 1 →
      (L.step i).2 2 = σ 3 ∨ (L.step i).2 3 = σ 3 := by
    rintro i ⟨h0, h1⟩
    rcases eq_or_eq_mul_swap _ _ h0 h1 with h | h <;> simp [h, Perm.mul_apply]
  refine hij (eq_of_point_meetTime_eq C ht (side hi) (side hj) ?_)
  rw [← hs rfl, ← hs' rfl]
  exact C.point_eq ht (by rw [e, e']; simp [h])

/-- **Chords around one corner are nested.** -/
theorem meet_lt_meet {i j : Fin (L.n + 1)} (ht : (L.step i).1 = (L.step j).1)
    {σ : Perm (Fin 4)} (hi : (L.step i).2 0 = σ 0 ∧ (L.step i).2 1 = σ 1)
    (hj : (L.step j).2 0 = σ 0 ∧ (L.step j).2 1 = σ 1) (h : meet C i (σ 3) < meet C j (σ 3)) :
    meet C i (σ 2) < meet C j (σ 2) := by
  have hij : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ h
  have hne : meet C i (σ 2) ≠ meet C j (σ 2) := by
    have h := meet_ne_meet C hij ht (σ := σ * swap 2 3)
      (by simpa [Perm.mul_apply, swap_apply_def] using hi)
      (by simpa [Perm.mul_apply, swap_apply_def] using hj)
    rwa [show (σ * swap 2 3 : Perm (Fin 4)) 3 = σ 2 by simp [Perm.mul_apply]] at h
  by_contra hlt
  have hgt := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
  set p := meet C i (σ 3)
  set q := meet C i (σ 2)
  set p' := meet C j (σ 3)
  set q' := meet C j (σ 2)
  obtain ⟨p0, p1⟩ : p ∈ Set.Ioo (0 : ℝ) 1 := meet_mem C i _
  obtain ⟨q0, q1⟩ : q ∈ Set.Ioo (0 : ℝ) 1 := meet_mem C i _
  obtain ⟨r0, r1⟩ : p' ∈ Set.Ioo (0 : ℝ) 1 := meet_mem C j _
  obtain ⟨t0, t1⟩ : q' ∈ Set.Ioo (0 : ℝ) 1 := meet_mem C j _
  have hD : 0 < q * p' - p * q' := by nlinarith
  have hu : (p' - p) * q' / (q * p' - p * q') ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (mul_pos (by linarith) t0) hD, by rw [div_lt_one hD]; nlinarith⟩
  have hu' : (p' - p) * q / (q * p' - p * q') ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (mul_pos (by linarith) q0) hD, by rw [div_lt_one hD]; nlinarith⟩
  obtain ⟨s, hs, -, e⟩ := exists_chordPoint_eq C hi.1 hi.2 ⟨_, hu.1.le, hu.2.le⟩
  obtain ⟨s', hs', -, e'⟩ := exists_chordPoint_eq C hj.1 hj.2 ⟨_, hu'.1.le, hu'.2.le⟩
  refine hij (C.point_inj (hs hu) (hs' hu') (C.point_eq ht ?_)).1
  rw [e, e']
  congr 1
  · show (1 - (p' - p) * q' / (q * p' - p * q')) * p = (1 - (p' - p) * q / (q * p' - p * q')) * p'
    rw [one_sub_div hD.ne', one_sub_div hD.ne', div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    ring
  · show (p' - p) * q' / (q * p' - p * q') * q = (p' - p) * q / (q * p' - p * q') * q'
    ring

/-- An estimate for numbers between zero and one. -/
theorem mul_sub_pos {p q q' : ℝ} (p0 : 0 < p) (p1 : p < 1) (q0 : 0 < q) (q1 : q < 1) (t0 : 0 < q')
    (t1 : q' < 1) : 0 < q * (1 - q') - p * (q - q') := by
  rcases le_or_gt q q' with h | h
  · nlinarith [mul_pos q0 (sub_pos.2 t1)]
  · nlinarith [mul_pos t0 (sub_pos.2 q1)]

/-- **Chords around two corners stay apart** on the side between these corners. -/
theorem meet_add_meet_lt {i j : Fin (L.n + 1)} (ht : (L.step i).1 = (L.step j).1)
    {σ : Perm (Fin 4)} (hi : (L.step i).2 0 = σ 0 ∧ (L.step i).2 1 = σ 1)
    (hj : (L.step j).2 0 = σ 0 ∧ (L.step j).2 1 = σ 2) : meet C i (σ 3) + meet C j (σ 3) < 1 := by
  have hij : i ≠ j := by
    rintro rfl
    exact absurd (σ.injective (hi.2.symm.trans hj.2)) (by decide)
  set τ := σ * swap 1 2 with hτ
  have τ0 : τ 0 = σ 0 := by simp [hτ, Perm.mul_apply, swap_apply_def]
  have τ1 : τ 1 = σ 2 := by simp [hτ, Perm.mul_apply]
  have τ2 : τ 2 = σ 1 := by simp [hτ, Perm.mul_apply]
  have τ3 : τ 3 = σ 3 := by simp [hτ, Perm.mul_apply, swap_apply_def]
  have hj' : (L.step j).2 0 = τ 0 ∧ (L.step j).2 1 = τ 1 := by rwa [τ0, τ1]
  rw [← τ3]
  nth_rewrite 1 [τ3]
  set p := meet C i (σ 3)
  set q := meet C i (σ 2)
  set p' := meet C j (τ 3)
  set q' := meet C j (τ 2)
  obtain ⟨p0, p1⟩ : p ∈ Set.Ioo (0 : ℝ) 1 := meet_mem C i _
  obtain ⟨q0, q1⟩ : q ∈ Set.Ioo (0 : ℝ) 1 := meet_mem C i _
  obtain ⟨r0, r1⟩ : p' ∈ Set.Ioo (0 : ℝ) 1 := meet_mem C j _
  obtain ⟨t0, t1⟩ : q' ∈ Set.Ioo (0 : ℝ) 1 := meet_mem C j _
  by_contra hlt
  rcases (not_lt.1 hlt).eq_or_lt with h | h
  · obtain ⟨s, -, hs, e⟩ := exists_chordPoint_eq C hi.1 hi.2 0
    obtain ⟨s', -, hs', e'⟩ := exists_chordPoint_eq C hj'.1 hj'.2 0
    have side : ∀ {i : Fin (L.n + 1)} {σ : Perm (Fin 4)},
        (L.step i).2 0 = σ 0 ∧ (L.step i).2 1 = σ 1 →
          (L.step i).2 2 = σ 3 ∨ (L.step i).2 3 = σ 3 := by
      rintro i σ ⟨h0, h1⟩
      rcases eq_or_eq_mul_swap _ _ h0 h1 with h | h <;> simp [h, Perm.mul_apply]
    refine hij (eq_of_point_meetTime_eq C ht (side hi) (τ3 ▸ side hj') ?_)
    rw [← hs rfl, ← τ3, ← hs' rfl]
    refine C.point_eq ht (e.trans (Eq.trans ?_ e'.symm))
    refine Eq.trans ?_ (trianglePoint_swap_one σ _ _).symm
    congr 1
    · show (1 - (0 : ℝ)) * p = 1 - (1 - (0 : ℝ)) * p' - (0 : ℝ) * q'
      linarith
    · show (0 : ℝ) * q = (0 : ℝ) * q'
      rw [zero_mul, zero_mul]
  · have h1 := mul_sub_pos p0 p1 q0 q1 t0 t1
    have h2 := mul_sub_pos r0 r1 t0 t1 q0 q1
    have hc : 0 < p + p' - 1 := by linarith
    set d := p * q' - q * q' + p' * q with hd
    have hd1 : (p + p' - 1) * q' < d := by rw [hd]; linarith
    have hd2 : (p + p' - 1) * q < d := by rw [hd]; linarith
    have hd0 : 0 < d := (mul_pos hc t0).trans hd1
    have hu : (p + p' - 1) * q' / d ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (mul_pos hc t0) hd0, (div_lt_one hd0).2 hd1⟩
    have hu' : (p + p' - 1) * q / d ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (mul_pos hc q0) hd0, (div_lt_one hd0).2 hd2⟩
    obtain ⟨s, hs, -, e⟩ := exists_chordPoint_eq C hi.1 hi.2 ⟨_, hu.1.le, hu.2.le⟩
    obtain ⟨s', hs', -, e'⟩ := exists_chordPoint_eq C hj'.1 hj'.2 ⟨_, hu'.1.le, hu'.2.le⟩
    refine hij (C.point_inj (hs hu) (hs' hu') (C.point_eq ht (e.trans (Eq.trans ?_ e'.symm)))).1
    refine Eq.trans ?_ (trianglePoint_swap_one σ _ _).symm
    congr 1
    · show (1 - (p + p' - 1) * q' / d) * p =
        1 - (1 - (p + p' - 1) * q / d) * p' - (p + p' - 1) * q / d * q'
      field_simp
      rw [hd]
      ring
    · show (p + p' - 1) * q' / d * q = (p + p' - 1) * q / d * q'
      ring

end ComparisonTheorems.PeripheralEquation

end
