/-
The arcs of a circle sphere between its walls.
-/
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.SmallSpheres

/-!
# The arcs of the circle around a line

The circle around a line with `n` walls consists of the walls and of `n` open arcs, the arc `i`
running from the wall `i` over the vertices `3 i + 1` and `3 i + 2` to the next wall.  Each arc
has a coordinate with values between `0` and `3`.

## Main results

* `DefectTQFT.arcPoint n i θ`: the point of the arc `i` with coordinate `θ`.
* `DefectTQFT.arcParam n i y`: the coordinate.
* `DefectTQFT.exists_inArc`: outside of the walls every point is on one arc.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

/-- The coordinate on the arc `i` of a circle of `n` walls. -/
def arcParam (n : ℕ) (i : Fin n) (y : ℕ → ℝ) : ℝ :=
  y (3 * i + 1) + 2 * y (3 * i + 2) +
    3 * y (3 * ((i + 1) % n)) * (y (3 * i + 2) / (y (3 * i + 1) + y (3 * i + 2)))

/-- The coordinates lie on the arc `i`. -/
def InArc (n : ℕ) (i : Fin n) (y : ℕ → ℝ) : Prop :=
  0 < y (3 * i + 1) + y (3 * i + 2)

/-- The point of the arc `i` with coordinate `θ`. -/
def arcPoint (n : ℕ) (i : Fin n) (θ : ℝ) : ℕ → ℝ :=
  Pi.single (3 * (i : ℕ)) (max 0 (1 - θ)) + Pi.single (3 * (i : ℕ) + 1) (max 0 (1 - |θ - 1|)) +
    Pi.single (3 * (i : ℕ) + 2) (max 0 (1 - |θ - 2|)) +
    Pi.single (3 * ((i + 1) % n : ℕ)) (max 0 (θ - 2))

variable {n : ℕ} {L : Fin 4 → Type u} {wall : Fin n → L 2 × ℤˣ} {region : ℕ → L 3}

theorem circleSize_eq (h : 0 < n) : circleSize n = 3 * n := by
  simp [circleSize, max_eq_left (Nat.one_le_of_lt h)]

theorem three_mul_add_one_mod (h : 0 < n) (i : Fin n) :
    (3 * (i : ℕ) + 2 + 1) % circleSize n = 3 * ((i + 1) % n) := by
  rw [circleSize_eq h, show 3 * (i : ℕ) + 2 + 1 = 3 * (i + 1) by ring, Nat.mul_mod_mul_left]

theorem isOpen_setOf_inArc (i : Fin n) : IsOpen {y : ℕ → ℝ | InArc n i y} :=
  isOpen_lt continuous_const ((continuous_apply _).add (continuous_apply _))

theorem continuousOn_arcParam (i : Fin n) :
    ContinuousOn (arcParam n i) {y | InArc n i y} := by
  refine ContinuousOn.add (by fun_prop) (ContinuousOn.mul (by fun_prop)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ne_of_gt hy))

theorem continuous_arcPoint (i : Fin n) : Continuous (arcPoint n i) := by
  refine continuous_pi fun v => ?_
  simp only [arcPoint, Pi.add_apply, Pi.single_apply]
  refine ((Continuous.add ?_ ?_).add ?_).add ?_ <;> split_ifs <;> fun_prop

/-- Between `0` and `1`. -/
theorem arcPoint_of_le_one {i : Fin n} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    arcPoint n i θ = Pi.single (3 * (i : ℕ)) (1 - θ) + Pi.single (3 * (i : ℕ) + 1) θ := by
  rw [arcPoint, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    max_eq_right (show (0 : ℝ) ≤ 1 - θ by linarith),
    max_eq_right (show (0 : ℝ) ≤ 1 - -(θ - 1) by linarith),
    max_eq_left (show 1 - -(θ - 2) ≤ (0 : ℝ) by linarith),
    max_eq_left (show θ - 2 ≤ (0 : ℝ) by linarith)]
  simp

/-- Between `1` and `2`. -/
theorem arcPoint_of_mid {i : Fin n} {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 2) :
    arcPoint n i θ =
      Pi.single (3 * (i : ℕ) + 1) (2 - θ) + Pi.single (3 * (i : ℕ) + 2) (θ - 1) := by
  rw [arcPoint, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
    max_eq_left (show 1 - θ ≤ (0 : ℝ) by linarith),
    max_eq_right (show (0 : ℝ) ≤ 1 - (θ - 1) by linarith),
    max_eq_right (show (0 : ℝ) ≤ 1 - -(θ - 2) by linarith),
    max_eq_left (show θ - 2 ≤ (0 : ℝ) by linarith)]
  simp only [Pi.single_zero, zero_add, add_zero]
  ring_nf

/-- Between `2` and `3`. -/
theorem arcPoint_of_two_le {i : Fin n} {θ : ℝ} (h2 : 2 ≤ θ) (h3 : θ ≤ 3) :
    arcPoint n i θ =
      Pi.single (3 * (i : ℕ) + 2) (3 - θ) + Pi.single (3 * ((i + 1) % n : ℕ)) (θ - 2) := by
  rw [arcPoint, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    max_eq_left (show 1 - θ ≤ (0 : ℝ) by linarith),
    max_eq_left (show 1 - (θ - 1) ≤ (0 : ℝ) by linarith),
    max_eq_right (show (0 : ℝ) ≤ 1 - (θ - 2) by linarith),
    max_eq_right (show (0 : ℝ) ≤ θ - 2 by linarith)]
  simp only [Pi.single_zero, zero_add]
  ring_nf

/-- The coordinates on the arc of its points. -/
theorem arcParam_arcPoint {i : Fin n} {θ : ℝ} (h0 : 0 < θ) (h3 : θ < 3) :
    InArc n i (arcPoint n i θ) ∧ arcParam n i (arcPoint n i θ) = θ := by
  rcases le_total θ 1 with h | h
  · rw [arcPoint_of_le_one h0.le h]
    constructor
    · simp [InArc, h0]
    · simp [arcParam]
  rcases le_total θ 2 with h' | h'
  · rw [arcPoint_of_mid h h']
    constructor
    · simp [InArc]
    · simp [arcParam, show 3 * ((↑i + 1) % n) ≠ 3 * (i : ℕ) + 1 by omega,
        show 3 * ((↑i + 1) % n) ≠ 3 * (i : ℕ) + 2 by omega]
      linarith
  · rw [arcPoint_of_two_le h' h3.le]
    have hne : 3 * (i : ℕ) + 2 ≠ 3 * ((↑i + 1) % n) := by omega
    have hne' : 3 * (i : ℕ) + 1 ≠ 3 * ((↑i + 1) % n) := by omega
    constructor
    · simp [InArc, hne, hne']
      linarith
    · simp [arcParam, hne, hne', hne.symm]
      rw [div_self (by linarith)]
      ring

/-- A point of the circle lies on one of its edges. -/
theorem exists_edge_circle (y : (circleSphere wall region).Space) :
    ∃ j < circleSize n, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      y.1 = Pi.single j (1 - t) + Pi.single ((j + 1) % circleSize n) t := by
  obtain ⟨j, hj, hs | hs⟩ := (isSome_circleLabel wall region _).1 y.2.2.2.1
  · refine ⟨j, hj, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [StratifiedComplex.eq_single_of_support_subset_singleton y hs.le]
    simp
  · set j' := (j + 1) % circleSize n
    have h := three_le_circleSize n
    have hne : j ≠ j' := by
      intro hjj
      rcases lt_or_ge (j + 1) (circleSize n) with hlt | hge
      · simp only [j', Nat.mod_eq_of_lt hlt] at hjj; omega
      · simp only [j', show j + 1 = circleSize n by omega, Nat.mod_self] at hjj; omega
    have hsum := StratifiedComplex.sum_eq_one _ y
      (StratifiedComplex.subset_vertexFinset
        (StratifiedComplex.mem_faces.2 ((isSome_circleLabel wall region _).2
          ⟨j, hj, Or.inr rfl⟩))) hs.le
    rw [sum_pair hne] at hsum
    refine ⟨j, hj, y.1 j', ⟨y.2.1 _, by linarith [y.2.1 j]⟩, funext fun v => ?_⟩
    by_cases hv : v = j
    · rw [hv]
      simp [show j ≠ (j + 1) % circleSize n from hne, ← hsum, j']
    by_cases hv' : v = j'
    · subst hv'; simp [hne.symm, j']
    · rw [StratifiedComplex.eq_zero_of_support_subset y hs.le (by simp [hv, hv', j'])]
      simp [hv, hv', j']

/-- A point is on the arc `i` exactly if it is one of the points of that arc. -/
theorem exists_arcPoint_eq {i : Fin n} (y : (circleSphere wall region).Space)
    (hy : InArc n i y.1) : ∃ θ, 0 < θ ∧ θ < 3 ∧ y.1 = arcPoint n i θ := by
  have hn : 0 < n := i.pos
  obtain ⟨j, hj, t, ⟨ht0, ht1⟩, hyt⟩ := exists_edge_circle y
  rw [circleSize_eq hn] at hj
  have hm : (j + 1) % circleSize n = if j + 1 = 3 * n then 0 else j + 1 := by
    rw [circleSize_eq hn]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  unfold InArc at hy
  rw [hyt, hm] at hy
  have hi := i.isLt
  rcases (show j = 3 * i ∨ j = 3 * i + 1 ∨ j = 3 * i + 2 ∨
      (j + 1 < 3 * (i : ℕ) + 1 ∨ 3 * (i : ℕ) + 2 < j) by omega) with rfl | rfl | rfl | h
  · rw [if_neg (by omega)] at hy hm
    simp at hy
    refine ⟨t, by linarith, by linarith, ?_⟩
    rw [arcPoint_of_le_one ht0 ht1, hyt, hm]
  · rw [if_neg (by omega)] at hy hm
    refine ⟨1 + t, by linarith, by linarith, ?_⟩
    rw [arcPoint_of_mid (by linarith) (by linarith), hyt, hm]
    ring_nf
  · have ht : t < 1 := by
      by_contra ht
      have : t = 1 := le_antisymm ht1 (not_lt.1 ht)
      subst this
      split_ifs at hy <;> simp at hy
    refine ⟨2 + t, by linarith, by linarith, ?_⟩
    rw [arcPoint_of_two_le (by linarith) (by linarith), hyt, three_mul_add_one_mod hn]
    ring_nf
  · exfalso
    simp only [Pi.add_apply, Pi.single_apply] at hy
    split_ifs at hy <;> first | omega | linarith

theorem arcPoint_arcParam {i : Fin n} (y : (circleSphere wall region).Space)
    (hy : InArc n i y.1) :
    0 < arcParam n i y.1 ∧ arcParam n i y.1 < 3 ∧ arcPoint n i (arcParam n i y.1) = y.1 := by
  obtain ⟨θ, h0, h3, h⟩ := exists_arcPoint_eq y hy
  rw [h, (arcParam_arcPoint h0 h3).2]
  exact ⟨h0, h3, rfl⟩

theorem eq_of_arcParam_eq {i : Fin n} {y y' : (circleSphere wall region).Space}
    (hy : InArc n i y.1) (hy' : InArc n i y'.1) (h : arcParam n i y.1 = arcParam n i y'.1) :
    y = y' :=
  Subtype.ext (by
    rw [← (arcPoint_arcParam y hy).2.2, h, (arcPoint_arcParam y' hy').2.2])

theorem arcPoint_mem_points (i : Fin n) {θ : ℝ} (h0 : 0 ≤ θ) (h3 : θ ≤ 3) :
    arcPoint n i θ ∈ (circleSphere wall region).points := by
  have hn : 0 < n := i.pos
  have hi := i.isLt
  have key : ∀ j < circleSize n, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      Pi.single j (1 - a) + Pi.single ((j + 1) % circleSize n) a ∈
        (circleSphere wall region).points := by
    intro j hj a ha0 ha1
    have h := three_le_circleSize n
    have hne : j ≠ (j + 1) % circleSize n := by
      rcases lt_or_ge (j + 1) (circleSize n) with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show j + 1 = circleSize n by omega, Nat.mod_self]; omega
    refine StratifiedComplex.mem_points_of_mem_faces
      (StratifiedComplex.mem_faces.2 ((isSome_circleLabel wall region _).2 ⟨j, hj, Or.inr rfl⟩))
      (fun v => ?_) (fun v hv => ?_) ?_
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith
    · simp only [mem_insert, mem_singleton, not_or] at hv
      simp [hv.1, hv.2]
    · simp [sum_pair hne, hne, hne.symm]
  have hs := circleSize_eq hn
  rcases le_total θ 1 with h | h
  · have := key (3 * i) (by omega) θ h0 h
    rwa [Nat.mod_eq_of_lt (by omega), ← arcPoint_of_le_one h0 h] at this
  rcases le_total θ 2 with h' | h'
  · have := key (3 * i + 1) (by omega) (θ - 1) (by linarith) (by linarith)
    rwa [Nat.mod_eq_of_lt (by omega), show (1 : ℝ) - (θ - 1) = 2 - θ by ring,
      ← arcPoint_of_mid h h'] at this
  · have := key (3 * i + 2) (by omega) (θ - 2) (by linarith) (by linarith)
    rwa [three_mul_add_one_mod hn, show (1 : ℝ) - (θ - 2) = 3 - θ by ring,
      ← arcPoint_of_two_le h' h3] at this

theorem arcPoint_zero (i : Fin n) : arcPoint n i 0 = Pi.single (3 * (i : ℕ)) 1 := by
  rw [arcPoint_of_le_one le_rfl zero_le_one]
  simp

/-- The arcs are disjoint. -/
theorem eq_of_inArc {i j : Fin n} (y : (circleSphere wall region).Space) (hi : InArc n i y.1)
    (hj : InArc n j y.1) : i = j := by
  obtain ⟨θ, h0, h3, h⟩ := exists_arcPoint_eq y hi
  by_contra hne
  unfold InArc at hj
  have hne' : (i : ℕ) ≠ j := fun h' => hne (Fin.ext h')
  rw [h] at hj
  simp only [arcPoint, Pi.add_apply, Pi.single_apply] at hj
  split_ifs at hj <;> first | omega | (simp at hj)

/-- A point at which the coordinate of a wall is not zero is next to it. -/
theorem arcParam_near_wall {i l : Fin n} (y : (circleSphere wall region).Space)
    (hy : InArc n i y.1) (hl : 0 < y.1 (3 * l)) :
    (l = i ∧ arcParam n i y.1 = 1 - y.1 (3 * l)) ∨
      (l = finRotate n i ∧ arcParam n i y.1 = 2 + y.1 (3 * l)) := by
  obtain ⟨θ, h0, h3, h⟩ := exists_arcPoint_eq y hy
  rw [h, (arcParam_arcPoint h0 h3).2]
  rw [h] at hl
  rcases le_total θ 1 with h1 | h1
  · left
    rw [arcPoint_of_le_one h0.le h1] at hl ⊢
    have : l = i := by
      by_contra hne
      have hne' : (l : ℕ) ≠ i := fun h' => hne (Fin.ext h')
      simp [hne', show 3 * (l : ℕ) ≠ 3 * i + 1 by omega] at hl
    subst this
    simp
  rcases le_total θ 2 with h2 | h2
  · rw [arcPoint_of_mid h1 h2] at hl
    simp [show 3 * (l : ℕ) ≠ 3 * i + 1 by omega,
      show 3 * (l : ℕ) ≠ 3 * i + 2 by omega] at hl
  · right
    rw [arcPoint_of_two_le h2 h3.le] at hl ⊢
    have hval : (l : ℕ) = (i + 1) % n := by
      by_contra hne
      simp [show 3 * (l : ℕ) ≠ 3 * i + 2 by omega,
        show 3 * (l : ℕ) ≠ 3 * ((↑i + 1) % n) by omega] at hl
    have : l = finRotate n i := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
      refine Fin.ext ?_
      rw [hval, coe_finRotate]
      split_ifs with he
      · simp [he]
      · exact Nat.mod_eq_of_lt (by have := Fin.val_lt_last he; omega)
    refine ⟨this, ?_⟩
    simp [hval, show 3 * ((↑i + 1) % n) ≠ 3 * (i : ℕ) + 2 by omega]

/-- The label of a wall. -/
theorem labelAt_single_wall (i : Fin n) (y : (circleSphere wall region).Space)
    (hy : y.1 = Pi.single (3 * (i : ℕ)) 1) :
    (circleSphere wall region).labelAt y = some ⟨2, (wall i).1⟩ := by
  have hs : (circleSphere wall region).support y.1 = {3 * (i : ℕ)} := by
    ext v
    rw [← StratifiedComplex.ne_zero_iff_mem_support y v, hy]
    simp [Pi.single_apply]
  show circleLabel wall region _ = _
  have := i.isLt
  rw [hs, circleLabel_singleton wall region (by rw [circleSize_eq i.pos]; omega)]
  simp [circleVertexLabel]

/-- Outside of the walls every point is on an arc. -/
theorem exists_inArc (hn : 0 < n) (y : (circleSphere wall region).Space)
    (hy : ∀ i : Fin n, y.1 ≠ Pi.single (3 * (i : ℕ)) 1) : ∃ i : Fin n, InArc n i y.1 := by
  obtain ⟨j, hj, t, ⟨ht0, ht1⟩, hyt⟩ := exists_edge_circle y
  rw [circleSize_eq hn] at hj hyt
  refine ⟨⟨j / 3, by omega⟩, ?_⟩
  unfold InArc
  dsimp only
  rw [hyt]
  rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with h | h | h
  · rw [Nat.mod_eq_of_lt (show j + 1 < 3 * n by omega)] at hyt ⊢
    have : t ≠ 0 := fun h0 => hy ⟨j / 3, by omega⟩ (by
      rw [hyt, h0]; simp [show 3 * (j / 3) = j by omega])
    simp [show 3 * (j / 3) = j by omega]
    exact lt_of_le_of_ne ht0 (Ne.symm this)
  · rw [Nat.mod_eq_of_lt (show j + 1 < 3 * n by omega)] at hyt ⊢
    simp [show 3 * (j / 3) + 1 = j by omega, show 3 * (j / 3) + 2 = j + 1 by omega]
  · have hm : (j + 1) % (3 * n) = 3 * ((j / 3 + 1) % n) := by
      rw [show j + 1 = 3 * (j / 3 + 1) by omega, Nat.mul_mod_mul_left]
    rw [hm] at hyt ⊢
    have : t ≠ 1 := fun h1 => hy ⟨(j / 3 + 1) % n, Nat.mod_lt _ hn⟩ (by rw [hyt, h1]; simp)
    simp [show 3 * (j / 3) + 2 = j by omega,
      show 3 * (j / 3) + 1 ≠ 3 * ((j / 3 + 1) % n) by omega,
      show j ≠ 3 * ((j / 3 + 1) % n) by omega, show 3 * (j / 3) + 1 ≠ j by omega]
    exact lt_of_le_of_ne ht1 this

end DefectTQFT
