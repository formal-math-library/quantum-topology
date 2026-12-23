import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.FlipStrands

/-!
# Monodromy along a passage through a flipped edge

For each of the passages through the two triangles at an edge the matrices in the two charts of
the `X`-space differ by a scalar and a change of frame at the two ends.

## Main results

* `pathMatrix_flipPass`: the matrix of a passage.
-/

namespace ConjectureProofs.FGDuality.IA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section FlipMatrices

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E) {K : Type*} [Field K]

/-- The factor by which the flip at `k` multiplies the coordinate of an edge on account of its
end `d`: `1 + x k` when `d` follows an end of `k` counterclockwise, `(1 + (x k)⁻¹)⁻¹` when it
precedes one, and `1` for all other ends. -/
def flipFactor (x : E → K) (d : E × Bool) : K :=
  if d = Γ.rot (k, false) ∨ d = Γ.rot (k, true) then 1 + x k
  else if d = Γ.rot (Γ.rot (k, false)) ∨ d = Γ.rot (Γ.rot (k, true)) then (1 + (x k)⁻¹)⁻¹
  else 1

/-- The diagonal matrix that relates the monodromies before and after the flip at `k` at the
oriented edge `d`. -/
def flipGauge (x : E → K) (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; 0, (flipFactor Γ k x d)⁻¹]

/-- The scalar by which the flip at `k` multiplies the monodromy of a path from `d` that runs
along `k` before and after the flip: such a path crosses the quadrilateral. -/
def flipScalar (x : E → K) (d : E × Bool) (ρ ρ' : List (E × Bool)) : K :=
  if ρ.length = 3 ∧ ρ'.length = 3 then
    if otherEnd d = Γ.rot (k, false) ∨ otherEnd d = Γ.rot (k, true) then (1 + (x k)⁻¹)⁻¹
    else 1 + x k
  else 1

/-- A factor counted once for an end on the edge of `d` is the product of the factors counted
for `d` and for its other end. -/
theorem ite_fst_eq_mul (c d : E × Bool) (u : K) :
    (if c.1 = d.1 then u else 1) =
      (if d = c then u else 1) * (if otherEnd d = c then u else 1) := by
  obtain ⟨e, b⟩ := d
  obtain ⟨e', b'⟩ := c
  by_cases he : e' = e
  · subst he
    cases b <;> cases b' <;> simp [otherEnd]
  · have he' : e ≠ e' := fun h => he h.symm
    simp [otherEnd, he, he']

/-- The factor of an edge end is the product of one factor for each of the four ends next to
the two ends of `k`. -/
theorem flipFactor_eq_mul (hk : ¬ Γ.IsLoop k) (x : E → K) (d : E × Bool) :
    flipFactor Γ k x d =
      ((if d = Γ.rot (k, false) then 1 + x k else 1) *
        (if d = Γ.rot (k, true) then 1 + x k else 1)) *
      ((if d = Γ.rot (Γ.rot (k, false)) then (1 + (x k)⁻¹)⁻¹ else 1) *
        (if d = Γ.rot (Γ.rot (k, true)) then (1 + (x k)⁻¹)⁻¹ else 1)) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k hk
  unfold flipFactor
  by_cases h1 : d = Γ.rot (k, false)
  · subst h1
    simp [hpq, hpr, hps]
  by_cases h2 : d = Γ.rot (k, true)
  · subst h2
    simp [hpr.symm, hqr.symm, hrs]
  by_cases h3 : d = Γ.rot (Γ.rot (k, false))
  · subst h3
    simp [hpq.symm, hqr, hqs]
  by_cases h4 : d = Γ.rot (Γ.rot (k, true))
  · subst h4
    simp [hps.symm, hqs.symm, hrs.symm]
  simp [h1, h2, h3, h4]

/-- The flip multiplies the coordinate of an edge other than `k` by one
factor for each of its two ends. -/
theorem xFlip_fst (hk : ¬ Γ.IsLoop k) (x : E → K) (d : E × Bool) (hd : d.1 ≠ k) :
    xFlip Γ k x d.1 = x d.1 * flipFactor Γ k x d * flipFactor Γ k x (otherEnd d) := by
  rw [flipFactor_eq_mul Γ k hk, flipFactor_eq_mul Γ k hk]
  simp only [xFlip, if_neg hk, if_neg hd]
  rw [ite_fst_eq_mul (Γ.rot (k, false)) d, ite_fst_eq_mul (Γ.rot (k, true)) d,
    ite_fst_eq_mul (Γ.rot (Γ.rot (k, false))) d, ite_fst_eq_mul (Γ.rot (Γ.rot (k, true))) d]
  ring

/-- The factor of an edge end is not zero when `x k` and `1 + x k` are not zero. -/
theorem flipFactor_ne_zero (x : E → K) (hx : x k ≠ 0) (hx1 : 1 + x k ≠ 0) (d : E × Bool) :
    flipFactor Γ k x d ≠ 0 := by
  have h2 : 1 + (x k)⁻¹ ≠ 0 := by
    intro h
    apply hx1
    have h' : (1 + (x k)⁻¹) * x k = 0 := by rw [h, zero_mul]
    rw [add_mul, one_mul, inv_mul_cancel₀ hx] at h'
    rw [add_comm]
    exact h'
  unfold flipFactor
  split_ifs
  · exact hx1
  · exact inv_ne_zero h2
  · exact one_ne_zero

/-- The inverse of the diagonal matrix of an edge end. -/
theorem flipGauge_inv (x : E → K) (hx : x k ≠ 0) (hx1 : 1 + x k ≠ 0) (d : E × Bool) :
    (flipGauge Γ k x d)⁻¹ = !![1, 0; 0, flipFactor Γ k x d] := by
  apply Matrix.inv_eq_right_inv
  have h := flipFactor_ne_zero Γ k x hx hx1 d
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipGauge, Matrix.mul_apply, Fin.sum_univ_two, h]

/-- Two `2 × 2` matrices with the same entries are equal. -/
theorem matrix_fin_two_congr {α : Type*} {a b c d a' b' c' d' : α} (h₁ : a = a') (h₂ : b = b')
    (h₃ : c = c') (h₄ : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [h₁, h₂, h₃, h₄]

/-- A left turn away from the flipped edge: the step matrix in the flipped coordinates is the
conjugate of the step matrix. -/
theorem flipMatrix_left (T gi : K) :
    !![1, 1; 0, T * gi] = !![1, 0; 0, gi] * !![1, 1; 0, T] * !![1, 0; 0, 1] := by
  simp only [Matrix.mul_fin_two]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_ <;> ring

/-- A right turn away from the flipped edge: the step matrix in the flipped coordinates is the
conjugate of the step matrix. -/
theorem flipMatrix_right (T gi : K) :
    !![1, 0; T * gi, T * gi] = !![1, 0; 0, gi] * !![1, 0; T, T] * !![1, 0; 0, 1] := by
  simp only [Matrix.mul_fin_two]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_ <;> ring

/-- Two right turns along the new edge after the flip against one right turn before it. -/
theorem flipMatrix_pq (T gi X : K) (hX : X ≠ 0) (hX1 : 1 + X ≠ 0) :
    !![1, 0; T * gi * (1 + X)⁻¹, T * gi * (1 + X)⁻¹] * !![1, 0; X, X] =
      !![1, 0; 0, gi] * !![1, 0; T, T] * !![1, 0; 0, (1 + X⁻¹)⁻¹] := by
  have hX1' : X + 1 ≠ 0 := by rwa [add_comm]
  simp only [Matrix.mul_fin_two]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_
  · ring
  · ring
  · field_simp
    ring
  · field_simp
    ring

/-- One left turn after the flip against two left turns along the old edge before it. -/
theorem flipMatrix_ps (T gi X : K) (hX : X ≠ 0) (hX1 : 1 + X ≠ 0) :
    !![1, 1; 0, T * gi * (1 + X)⁻¹] =
      !![1, 0; 0, gi] * (!![1, 1; 0, T] * !![1, 1; 0, X⁻¹]) * !![1, 0; 0, (1 + X⁻¹)⁻¹] := by
  have hX1' : X + 1 ≠ 0 := by rwa [add_comm]
  simp only [Matrix.mul_fin_two]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_
  · ring
  · field_simp
    ring
  · ring
  · field_simp
    ring

/-- A right and a left turn along the new edge after the flip against a left and a right turn
along the old edge before it. -/
theorem flipMatrix_pr (T gi X : K) (hX : X ≠ 0) (hX1 : 1 + X ≠ 0) :
    !![1, 0; T * gi * (1 + X)⁻¹, T * gi * (1 + X)⁻¹] * !![1, 1; 0, X] =
      (1 + X⁻¹)⁻¹ • (!![1, 0; 0, gi] * (!![1, 1; 0, T] * !![1, 0; X⁻¹, X⁻¹]) *
        !![1, 0; 0, 1 + X]) := by
  have hX1' : X + 1 ≠ 0 := by rwa [add_comm]
  simp only [Matrix.mul_fin_two, Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty,
    smul_eq_mul]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- Two left turns along the new edge after the flip against one left turn before it. -/
theorem flipMatrix_qp (T gi X : K) (hX : X ≠ 0) :
    !![1, 1; 0, T * gi * (1 + X⁻¹)] * !![1, 1; 0, X] =
      !![1, 0; 0, gi] * !![1, 1; 0, T] * !![1, 0; 0, 1 + X] := by
  simp only [Matrix.mul_fin_two]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · field_simp
    ring

/-- A left and a right turn along the new edge after the flip against a right and a left turn
along the old edge before it. -/
theorem flipMatrix_qs (T gi X : K) (hX : X ≠ 0) (hX1 : 1 + X ≠ 0) :
    !![1, 1; 0, T * gi * (1 + X⁻¹)] * !![1, 0; X, X] =
      (1 + X) • (!![1, 0; 0, gi] * (!![1, 0; T, T] * !![1, 1; 0, X⁻¹]) *
        !![1, 0; 0, (1 + X⁻¹)⁻¹]) := by
  have hX1' : X + 1 ≠ 0 := by rwa [add_comm]
  simp only [Matrix.mul_fin_two, Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty,
    smul_eq_mul]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_
  · ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- One right turn after the flip against two right turns along the old edge before it. -/
theorem flipMatrix_qr (T gi X : K) (hX : X ≠ 0) :
    !![1, 0; T * gi * (1 + X⁻¹), T * gi * (1 + X⁻¹)] =
      !![1, 0; 0, gi] * (!![1, 0; T, T] * !![1, 0; X⁻¹, X⁻¹]) * !![1, 0; 0, 1 + X] := by
  simp only [Matrix.mul_fin_two]
  refine matrix_fin_two_congr ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · field_simp
    ring

/-- **The monodromies along corresponding paths before and after a flip.**
For an edge `k` that is not a loop and coordinates `x` with `x k` and `1 + x k` not zero, the
monodromy in the flipped coordinates along the path `ρ'` of the flipped graph is the monodromy
along the corresponding path `ρ`, conjugated by the diagonal matrices of its first and last
oriented edge and multiplied by a scalar, which is `1` unless the path crosses the
quadrilateral. -/
theorem pathMatrix_flipPass (hk : ¬ Γ.IsLoop k) (x : E → K) (hx : x k ≠ 0) (hx1 : 1 + x k ≠ 0)
    {d e : E × Bool} {ρ ρ' : List (E × Bool)} (h : FlipPass Γ k d e ρ ρ') :
    pathMatrix (Γ.flip k) (xLeftStep (xFlip Γ k x)) (xRightStep (xFlip Γ k x)) ρ' =
      flipScalar Γ k x d ρ ρ' • (flipGauge Γ k x d *
        pathMatrix Γ (xLeftStep x) (xRightStep x) ρ * (flipGauge Γ k x e)⁻¹) := by
  obtain ⟨⟨hpq, -, hps, hqr, -, hrs⟩, ⟨hap, haq, har, -⟩, ⟨hbp, -, hbr, hbs⟩⟩ := ends_ne Γ k hk
  obtain ⟨f1, f2, -, f4, f5, -⟩ := flip_rot Γ k hk
  obtain ⟨la, lb⟩ := left_ends Γ k
  obtain ⟨la', lb'⟩ := flip_left_ends Γ k hk
  obtain ⟨kp, kq, kr, ks⟩ := fst_ne_of_not_isLoop Γ k hk
  have hX := xFlip_self Γ k hk x
  have fp : flipFactor Γ k x (Γ.rot (k, false)) = 1 + x k := if_pos (Or.inl rfl)
  have fr : flipFactor Γ k x (Γ.rot (k, true)) = 1 + x k := if_pos (Or.inr rfl)
  have fq : flipFactor Γ k x (Γ.rot (Γ.rot (k, false))) = (1 + (x k)⁻¹)⁻¹ := by
    simp [flipFactor, hpq.symm, hqr]
  have fs : flipFactor Γ k x (Γ.rot (Γ.rot (k, true))) = (1 + (x k)⁻¹)⁻¹ := by
    simp [flipFactor, hps.symm, hrs.symm]
  rw [flipGauge_inv Γ k x hx hx1]
  cases h
  case away d e hd hp hq hr hs he =>
    obtain ⟨e1, -, -, -⟩ := flip_left_of_ne Γ k d hd hp hq hr hs
    have hsc : flipScalar Γ k x d [d, e] [d, e] = 1 := if_neg (by simp)
    have fo : flipFactor Γ k x (otherEnd d) = 1 := by simp [flipFactor, hp, hq, hr, hs]
    have hda : otherEnd d ≠ (k, false) := fun h => hd (congrArg Prod.fst h)
    have hdb : otherEnd d ≠ (k, true) := fun h => hd (congrArg Prod.fst h)
    rw [hsc]
    rcases he with rfl | rfl
    · have hy := rot_left Γ d
      have fe : flipFactor Γ k x (Γ.left d) = 1 := by
        have n1 : Γ.left d ≠ Γ.rot (k, false) := fun h => hq (by rw [← hy, h])
        have n2 : Γ.left d ≠ Γ.rot (Γ.rot (k, false)) := fun h =>
          hda (by rw [← hy, h, Γ.rot_rot_rot])
        have n3 : Γ.left d ≠ Γ.rot (k, true) := fun h => hs (by rw [← hy, h])
        have n4 : Γ.left d ≠ Γ.rot (Γ.rot (k, true)) := fun h =>
          hdb (by rw [← hy, h, Γ.rot_rot_rot])
        simp [flipFactor, n1, n2, n3, n4]
      simp only [pathMatrix, e1, if_true, mul_one, one_smul, xLeftStep, flipGauge,
        xFlip_fst Γ k hk x d hd, fo, fe, mul_inv]
      exact flipMatrix_left _ _
    · have hlr : Γ.right d ≠ Γ.left d := (left_ne_right Γ d).symm
      have fe : flipFactor Γ k x (Γ.right d) = 1 := by
        have n1 : Γ.right d ≠ Γ.rot (k, false) := fun h => hda (Γ.rot.injective h)
        have n2 : Γ.right d ≠ Γ.rot (Γ.rot (k, false)) := fun h => hp (Γ.rot.injective h)
        have n3 : Γ.right d ≠ Γ.rot (k, true) := fun h => hdb (Γ.rot.injective h)
        have n4 : Γ.right d ≠ Γ.rot (Γ.rot (k, true)) := fun h => hr (Γ.rot.injective h)
        simp [flipFactor, n1, n2, n3, n4]
      simp only [pathMatrix, e1, hlr, if_false, mul_one, one_smul, xRightStep, flipGauge,
        xFlip_fst Γ k hk x d hd, fo, fe, mul_inv]
      exact flipMatrix_right _ _
  case pq d h =>
    have hd : d.1 ≠ k := fun e => kp (by rw [← h]; exact e)
    have hl : Γ.left d = (k, false) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = Γ.rot (Γ.rot (k, true)) :=
      (left_eq_iff _ _ _).2 (f5.trans h.symm)
    have hsc : flipScalar Γ k x d [d, Γ.rot (Γ.rot (k, false))]
        [d, (k, true), Γ.rot (Γ.rot (k, false))] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', lb', haq.symm, hbs, hqr, if_false, mul_one, one_smul,
      xRightStep, flipGauge, xFlip_fst Γ k hk x d hd, h, fp, fq, hX, mul_inv, inv_inv]
    exact flipMatrix_pq _ _ _ hx hx1
  case ps d h =>
    have hd : d.1 ≠ k := fun e => kp (by rw [← h]; exact e)
    have hl : Γ.left d = (k, false) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = Γ.rot (Γ.rot (k, true)) :=
      (left_eq_iff _ _ _).2 (f5.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, false), Γ.rot (Γ.rot (k, true))]
        [d, Γ.rot (Γ.rot (k, true))] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', la, if_true, mul_one, one_smul, xLeftStep, flipGauge,
      xFlip_fst Γ k hk x d hd, h, fp, fs, mul_inv]
    exact flipMatrix_ps _ _ _ hx hx1
  case pr d h =>
    have hd : d.1 ≠ k := fun e => kp (by rw [← h]; exact e)
    have hl : Γ.left d = (k, false) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = Γ.rot (Γ.rot (k, true)) :=
      (left_eq_iff _ _ _).2 (f5.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, false), Γ.rot (k, true)]
        [d, (k, true), Γ.rot (k, true)] = (1 + (x k)⁻¹)⁻¹ := by
      rw [flipScalar, if_pos ⟨rfl, rfl⟩, if_pos (Or.inl h)]
    rw [hsc]
    simp only [pathMatrix, hl, hl', la, lb', hrs, hbs, if_true, if_false, mul_one, xLeftStep,
      xRightStep, flipGauge, xFlip_fst Γ k hk x d hd, h, fp, fr, hX, mul_inv, inv_inv]
    exact flipMatrix_pr _ _ _ hx hx1
  case qp d h =>
    have hd : d.1 ≠ k := fun e => kq (by rw [← h]; exact e)
    have hl : Γ.left d = Γ.rot (k, false) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = (k, false) :=
      (left_eq_iff _ _ _).2 (f1.trans h.symm)
    have hsc : flipScalar Γ k x d [d, Γ.rot (k, false)]
        [d, (k, false), Γ.rot (k, false)] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', la', if_true, mul_one, one_smul, xLeftStep, flipGauge,
      xFlip_fst Γ k hk x d hd, h, fq, fp, hX, mul_inv, inv_inv]
    exact flipMatrix_qp _ _ _ hx
  case qs d h =>
    have hd : d.1 ≠ k := fun e => kq (by rw [← h]; exact e)
    have hl : Γ.left d = Γ.rot (k, false) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = (k, false) :=
      (left_eq_iff _ _ _).2 (f1.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, false), Γ.rot (Γ.rot (k, true))]
        [d, (k, false), Γ.rot (Γ.rot (k, true))] = 1 + x k := by
      rw [flipScalar, if_pos ⟨rfl, rfl⟩, if_neg (by rw [h]; simp [hpq.symm, hqr])]
    rw [hsc]
    simp only [pathMatrix, hl, hl', la, la', hap, hps.symm, if_true, if_false, mul_one, xLeftStep,
      xRightStep, flipGauge, xFlip_fst Γ k hk x d hd, h, fq, fs, hX, mul_inv, inv_inv]
    exact flipMatrix_qs _ _ _ hx hx1
  case qr d h =>
    have hd : d.1 ≠ k := fun e => kq (by rw [← h]; exact e)
    have hl : Γ.left d = Γ.rot (k, false) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = (k, false) :=
      (left_eq_iff _ _ _).2 (f1.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, false), Γ.rot (k, true)]
        [d, Γ.rot (k, true)] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', la, hap, hrs, har.symm, if_false, mul_one, one_smul, xRightStep,
      flipGauge, xFlip_fst Γ k hk x d hd, h, fq, fr, mul_inv, inv_inv]
    exact flipMatrix_qr _ _ _ hx
  case rs d h =>
    have hd : d.1 ≠ k := fun e => kr (by rw [← h]; exact e)
    have hl : Γ.left d = (k, true) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = Γ.rot (Γ.rot (k, false)) :=
      (left_eq_iff _ _ _).2 (f2.trans h.symm)
    have hsc : flipScalar Γ k x d [d, Γ.rot (Γ.rot (k, true))]
        [d, (k, false), Γ.rot (Γ.rot (k, true))] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', la', hbs.symm, haq, hps.symm, if_false, mul_one, one_smul,
      xRightStep, flipGauge, xFlip_fst Γ k hk x d hd, h, fr, fs, hX, mul_inv, inv_inv]
    exact flipMatrix_pq _ _ _ hx hx1
  case rq d h =>
    have hd : d.1 ≠ k := fun e => kr (by rw [← h]; exact e)
    have hl : Γ.left d = (k, true) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = Γ.rot (Γ.rot (k, false)) :=
      (left_eq_iff _ _ _).2 (f2.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, true), Γ.rot (Γ.rot (k, false))]
        [d, Γ.rot (Γ.rot (k, false))] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', lb, if_true, mul_one, one_smul, xLeftStep, flipGauge,
      xFlip_fst Γ k hk x d hd, h, fr, fq, mul_inv]
    exact flipMatrix_ps _ _ _ hx hx1
  case rp d h =>
    have hd : d.1 ≠ k := fun e => kr (by rw [← h]; exact e)
    have hl : Γ.left d = (k, true) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = Γ.rot (Γ.rot (k, false)) :=
      (left_eq_iff _ _ _).2 (f2.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, true), Γ.rot (k, false)]
        [d, (k, false), Γ.rot (k, false)] = (1 + (x k)⁻¹)⁻¹ := by
      rw [flipScalar, if_pos ⟨rfl, rfl⟩, if_pos (Or.inr h)]
    rw [hsc]
    simp only [pathMatrix, hl, hl', lb, la', hpq, haq, if_true, if_false, mul_one, xLeftStep,
      xRightStep, flipGauge, xFlip_fst Γ k hk x d hd, h, fr, fp, hX, mul_inv, inv_inv]
    exact flipMatrix_pr _ _ _ hx hx1
  case sr d h =>
    have hd : d.1 ≠ k := fun e => ks (by rw [← h]; exact e)
    have hl : Γ.left d = Γ.rot (k, true) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = (k, true) :=
      (left_eq_iff _ _ _).2 (f4.trans h.symm)
    have hsc : flipScalar Γ k x d [d, Γ.rot (k, true)]
        [d, (k, true), Γ.rot (k, true)] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', lb', if_true, mul_one, one_smul, xLeftStep, flipGauge,
      xFlip_fst Γ k hk x d hd, h, fs, fr, hX, mul_inv, inv_inv]
    exact flipMatrix_qp _ _ _ hx
  case sq d h =>
    have hd : d.1 ≠ k := fun e => ks (by rw [← h]; exact e)
    have hl : Γ.left d = Γ.rot (k, true) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = (k, true) :=
      (left_eq_iff _ _ _).2 (f4.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, true), Γ.rot (Γ.rot (k, false))]
        [d, (k, true), Γ.rot (Γ.rot (k, false))] = 1 + x k := by
      rw [flipScalar, if_pos ⟨rfl, rfl⟩, if_neg (by rw [h]; simp [hps.symm, hrs.symm])]
    rw [hsc]
    simp only [pathMatrix, hl, hl', lb, lb', hbr, hqr, if_true, if_false, mul_one, xLeftStep,
      xRightStep, flipGauge, xFlip_fst Γ k hk x d hd, h, fs, fq, hX, mul_inv, inv_inv]
    exact flipMatrix_qs _ _ _ hx hx1
  case sp d h =>
    have hd : d.1 ≠ k := fun e => ks (by rw [← h]; exact e)
    have hl : Γ.left d = Γ.rot (k, true) := (left_eq_iff Γ _ _).2 h.symm
    have hl' : (Γ.flip k).left d = (k, true) :=
      (left_eq_iff _ _ _).2 (f4.trans h.symm)
    have hsc : flipScalar Γ k x d [d, (k, true), Γ.rot (k, false)]
        [d, Γ.rot (k, false)] = 1 := if_neg (by simp)
    rw [hsc]
    simp only [pathMatrix, hl, hl', lb, hbr, hpq, hbp.symm, if_false, mul_one, one_smul, xRightStep,
      flipGauge, xFlip_fst Γ k hk x d hd, h, fs, fp, mul_inv, inv_inv]
    exact flipMatrix_qr _ _ _ hx

end FlipMatrices

end ConjectureProofs.FGDuality.IA
