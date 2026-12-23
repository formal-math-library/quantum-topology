/-
Carrying a change of a complex structure of the plane to another complex structure.
-/
import Canon.Lemmas.BorderedFloer.Invariance.DiagramEquiv.Generic
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath

/-!
# Transferring changes of structures of the plane

The positive complex structures of the plane are the conjugates of `i` by positive maps, and
`A + i` conjugates `i` to `A`.  So for structures `B`, `A` and `L` one may read `L` from `A`,
scale it towards `i` and read the result from `B`.  The outcome is smooth in all of them, is `B`
for the factor zero and for `L = A`, and is `L` for the factor one and `A = B`.

## Main definitions

* `BorderedFloer.IsPositiveStructure`: the positive complex structures of the plane.
* `BorderedFloer.transferStructure`: the transfer.

## Main results

* `BorderedFloer.IsPositiveStructure.transferStructure`: the transfer is such a structure.
* `BorderedFloer.contDiffAt_transferStructure`: it is smooth.
-/

open scoped ContDiff
open Set

noncomputable section

namespace BorderedFloer

open FloerAnalysis.Scaling

/-- A complex structure of the plane that induces its orientation. -/
def IsPositiveStructure (L : ℂ →L[ℝ] ℂ) : Prop :=
  L * L = -1 ∧ ∀ v : ℂ, v ≠ 0 → 0 < ((starRingEnd ℂ) v * L v).im

/-- The inner product of the plane read through `Im (v̄ · w)`. -/
theorem innerSL_smul_I (v w : ℂ) :
    innerSL ℝ (Complex.I • v) w = ((starRingEnd ℂ) v * w).im := by
  simp only [innerSL_apply_apply, Complex.inner, smul_eq_mul, map_mul, Complex.conj_I]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- The inner product of the plane is positive, symmetric and invariant under `i`. -/
theorem innerSL_properties : (∀ a b : ℂ, innerSL ℝ a b = innerSL ℝ b a) ∧
    (∀ a b : ℂ, innerSL ℝ (Complex.I • a) (Complex.I • b) = innerSL ℝ a b) ∧
    ∀ a : ℂ, a ≠ 0 → 0 < innerSL ℝ a a := by
  refine ⟨fun a b => real_inner_comm b a, fun a b => ?_, fun a ha => ?_⟩
  · rw [innerSL_smul_I]
    simp [Complex.inner, Complex.mul_im, Complex.mul_re]
    ring
  · simpa using real_inner_self_pos.2 ha

/-- A positive map that commutes with `i` has positive determinant. -/
theorem det_pos_of_commute (u : (ℂ →L[ℝ] ℂ)ˣ)
    (hu : (u : ℂ →L[ℝ] ℂ) * mulI ℂ = mulI ℂ * u) : 0 < (u : ℂ →L[ℝ] ℂ).det := by
  have h1 : (u : ℂ →L[ℝ] ℂ) 1 ≠ 0 := fun h => one_ne_zero <| by
    have := ContinuousLinearMap.ext_iff.1 u.inv_mul 1
    rw [mul_apply_eq_comp, h, map_zero, one_apply_eq_self] at this
    exact this.symm
  have hI := ContinuousLinearMap.ext_iff.1 hu 1
  have hI' : (u : ℂ →L[ℝ] ℂ) Complex.I = Complex.I * (u : ℂ →L[ℝ] ℂ) 1 := by
    simpa [mulI] using hI
  rw [DomainCount.det_eq_im, hI', mul_left_comm, Complex.conj_mul']
  simpa [← Complex.ofReal_pow] using pow_pos (norm_pos_iff.2 h1) 2

/-- Multiplication by `i` is positive. -/
theorem isPositiveStructure_mulI : IsPositiveStructure (mulI ℂ) := by
  refine ⟨mulI_mul_mulI, fun v hv => ?_⟩
  show 0 < ((starRingEnd ℂ) v * (Complex.I * v)).im
  rw [mul_left_comm, Complex.conj_mul']
  simpa [← Complex.ofReal_pow] using pow_pos (norm_pos_iff.2 hv) 2

namespace IsPositiveStructure

variable {A B L : ℂ →L[ℝ] ℂ} {t : ℝ}

/-- A conjugate by a positive map is positive. -/
theorem conj (hL : IsPositiveStructure L) {P Q : ℂ →L[ℝ] ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hP : 0 < P.det) : IsPositiveStructure (P * L * Q) := by
  refine ⟨?_, fun w hw => ?_⟩
  · calc P * L * Q * (P * L * Q) = P * L * (Q * P) * L * Q := by noncomm_ring
      _ = P * (L * L) * Q := by rw [hQP, mul_one, mul_assoc P L L]
      _ = -1 := by
        rw [hL.1]
        refine ContinuousLinearMap.ext fun v => ?_
        show P (-(Q v)) = -v
        rw [map_neg]
        exact congrArg Neg.neg (ContinuousLinearMap.ext_iff.1 hPQ v)
  · have hw' : P (Q w) = w := ContinuousLinearMap.ext_iff.1 hPQ w
    have hne : Q w ≠ 0 := fun h => hw (by rw [← hw', h, map_zero])
    show 0 < ((starRingEnd ℂ) w * P (L (Q w))).im
    nth_rw 1 [← hw']
    rw [DiagramEquiv.im_conj_mul_map]
    exact mul_pos hP (hL.2 _ hne)

/-- The structure tames the inner product. -/
theorem tames (hL : IsPositiveStructure L) (v : ℂ) (hv : v ≠ 0) :
    0 < innerSL ℝ (Complex.I • v) (L v) := by
  rw [innerSL_smul_I]
  exact hL.2 v hv

/-- With `i` it sums to an invertible map. -/
theorem isUnit_add (hL : IsPositiveStructure L) : IsUnit (L + mulI ℂ) :=
  isUnit_add_mulI_of_pos (innerSL ℝ) innerSL_properties.2.2 hL.tames

/-- The scaled deviation leaves `1 + t μ` invertible. -/
theorem isUnit_scale (hL : IsPositiveStructure L) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (1 + t • deviation L) :=
  isUnit_one_add_smul_deviation (innerSL ℝ) innerSL_properties.1 innerSL_properties.2.1
    innerSL_properties.2.2 hL.1 hL.tames ht

/-- Scaling keeps positivity. -/
theorem scale (hL : IsPositiveStructure L) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsPositiveStructure (scaleToI t L) := by
  refine ⟨scaleToI_mul_self (hL.isUnit_scale ht), fun v hv => ?_⟩
  rw [← innerSL_smul_I]
  exact scaleToI_pos (innerSL ℝ) innerSL_properties.1 innerSL_properties.2.1
    innerSL_properties.2.2 hL.1 hL.tames ht hv

/-- It is the conjugate of `i` by its sum with `i`. -/
theorem add_mul_mulI (hL : IsPositiveStructure L) :
    (L + mulI ℂ) * mulI ℂ * Ring.inverse (L + mulI ℂ) = L := by
  rw [mul_assoc, ← inverse_add_mul hL.1 hL.isUnit_add, ← mul_assoc,
    Ring.mul_inverse_cancel _ hL.isUnit_add, one_mul]

/-- The sum with `i` is a positive map. -/
theorem det_add_pos (hL : IsPositiveStructure L) : 0 < (L + mulI ℂ).det := by
  set g := L + mulI ℂ with hg
  have hgi : g * mulI ℂ = L * g := by
    rw [hg, add_mul, mul_add, mulI_mul_mulI, hL.1, add_comm]
  have h1 : g 1 ≠ 0 := fun h => one_ne_zero <| by
    have := ContinuousLinearMap.ext_iff.1 (Ring.inverse_mul_cancel _ hL.isUnit_add) 1
    rw [mul_apply_eq_comp, h, map_zero, one_apply_eq_self] at this
    exact this.symm
  have h2 : g Complex.I = L (g 1) := by
    have := ContinuousLinearMap.ext_iff.1 hgi 1
    simpa [mulI] using this
  rw [DomainCount.det_eq_im, h2]
  exact hL.2 _ h1

/-- So is its inverse. -/
theorem det_inverse_pos (hL : IsPositiveStructure L) :
    0 < (Ring.inverse (L + mulI ℂ)).det := by
  have h : (L + mulI ℂ).det * (Ring.inverse (L + mulI ℂ)).det = 1 := by
    show LinearMap.det _ * LinearMap.det _ = 1
    rw [← map_mul]
    exact (congrArg (fun f : ℂ →L[ℝ] ℂ => LinearMap.det (f : ℂ →ₗ[ℝ] ℂ))
      (Ring.mul_inverse_cancel _ hL.isUnit_add)).trans (map_one LinearMap.det)
  exact pos_of_mul_pos_right (h ▸ one_pos) hL.det_add_pos.le

/-- Read from another structure it stays positive. -/
theorem read (hA : IsPositiveStructure A) (hL : IsPositiveStructure L) :
    IsPositiveStructure (Ring.inverse (A + mulI ℂ) * L * (A + mulI ℂ)) :=
  hL.conj (Ring.inverse_mul_cancel _ hA.isUnit_add) (Ring.mul_inverse_cancel _ hA.isUnit_add)
    hA.det_inverse_pos

end IsPositiveStructure

/-- The structure `L` read from `A`, scaled towards `i` by the factor `t` and read from `B`. -/
def transferStructure (t : ℝ) (B A L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  (B + mulI ℂ) * scaleToI t (Ring.inverse (A + mulI ℂ) * L * (A + mulI ℂ)) *
    Ring.inverse (B + mulI ℂ)

variable {A B L : ℂ →L[ℝ] ℂ} {t : ℝ}

/-- The transfer is a positive structure. -/
theorem IsPositiveStructure.transfer (hB : IsPositiveStructure B) (hA : IsPositiveStructure A)
    (hL : IsPositiveStructure L) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsPositiveStructure (transferStructure t B A L) :=
  ((hA.read hL).scale ht).conj (Ring.mul_inverse_cancel _ hB.isUnit_add)
    (Ring.inverse_mul_cancel _ hB.isUnit_add) hB.det_add_pos

/-- The factor zero gives the second structure back. -/
theorem transferStructure_zero (hB : IsPositiveStructure B) :
    transferStructure 0 B A L = B := by
  rw [transferStructure, scaleToI_zero, hB.add_mul_mulI]

/-- The structure that is read from gives the second one. -/
theorem transferStructure_self (hB : IsPositiveStructure B) (hA : IsPositiveStructure A) :
    transferStructure t B A A = B := by
  have h : Ring.inverse (A + mulI ℂ) * A * (A + mulI ℂ) = mulI ℂ := by
    rw [inverse_add_mul hA.1 hA.isUnit_add, mul_assoc,
      Ring.inverse_mul_cancel _ hA.isUnit_add, mul_one]
  rw [transferStructure, h, scaleToI_mulI, hB.add_mul_mulI]

/-- The factor one between equal structures changes nothing. -/
theorem transferStructure_one (hA : IsPositiveStructure A) (hL : IsPositiveStructure L) :
    transferStructure 1 A A L = L := by
  rw [transferStructure, scaleToI_one (hA.read hL).1 (hA.read hL).isUnit_add]
  calc (A + mulI ℂ) * (Ring.inverse (A + mulI ℂ) * L * (A + mulI ℂ)) * Ring.inverse (A + mulI ℂ)
      = ((A + mulI ℂ) * Ring.inverse (A + mulI ℂ)) * L *
          ((A + mulI ℂ) * Ring.inverse (A + mulI ℂ)) := by noncomm_ring
    _ = L := by rw [Ring.mul_inverse_cancel _ hA.isUnit_add, one_mul, mul_one]

/-- The transfer commutes with conjugation by a map that commutes with `i`. -/
theorem transferStructure_conj (u : (ℂ →L[ℝ] ℂ)ˣ)
    (hu : (u : ℂ →L[ℝ] ℂ) * mulI ℂ = mulI ℂ * u) (hB : IsPositiveStructure B)
    (hA : IsPositiveStructure A) (hL : IsPositiveStructure L) (ht : t ∈ Icc (0 : ℝ) 1) :
    transferStructure t ((u : ℂ →L[ℝ] ℂ) * B * (↑u⁻¹ : ℂ →L[ℝ] ℂ))
        ((u : ℂ →L[ℝ] ℂ) * A * (↑u⁻¹ : ℂ →L[ℝ] ℂ)) ((u : ℂ →L[ℝ] ℂ) * L * (↑u⁻¹ : ℂ →L[ℝ] ℂ)) =
      (u : ℂ →L[ℝ] ℂ) * transferStructure t B A L * (↑u⁻¹ : ℂ →L[ℝ] ℂ) := by
  have hadd : ∀ C : ℂ →L[ℝ] ℂ, (u : ℂ →L[ℝ] ℂ) * C * (↑u⁻¹ : ℂ →L[ℝ] ℂ) + mulI ℂ =
      (u : ℂ →L[ℝ] ℂ) * (C + mulI ℂ) * (↑u⁻¹ : ℂ →L[ℝ] ℂ) := fun C => by
    rw [mul_add, add_mul, conj_mulI u hu]
  have hmul : ∀ C D : ℂ →L[ℝ] ℂ, (u : ℂ →L[ℝ] ℂ) * C * (↑u⁻¹ : ℂ →L[ℝ] ℂ) *
      ((u : ℂ →L[ℝ] ℂ) * D * (↑u⁻¹ : ℂ →L[ℝ] ℂ)) =
        (u : ℂ →L[ℝ] ℂ) * (C * D) * (↑u⁻¹ : ℂ →L[ℝ] ℂ) := fun C D => by
    simp [mul_assoc]
  rw [transferStructure, transferStructure, hadd, hadd, inverse_conj u hA.isUnit_add,
    inverse_conj u hB.isUnit_add, hmul, hmul,
    scaleToI_conj u hu t (hA.read hL).isUnit_add ((hA.read hL).isUnit_scale ht), hmul, hmul]

/-- The arguments at which the transfer is smooth. -/
def transferDomain : Set (ℝ × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ)) :=
  {p | IsUnit (p.2.1 + mulI ℂ) ∧ IsUnit (p.2.2.1 + mulI ℂ) ∧
    IsUnit (Ring.inverse (p.2.2.1 + mulI ℂ) * p.2.2.2 * (p.2.2.1 + mulI ℂ) + mulI ℂ) ∧
    IsUnit (1 + p.1 • deviation
      (Ring.inverse (p.2.2.1 + mulI ℂ) * p.2.2.2 * (p.2.2.1 + mulI ℂ)))}

/-- Positive structures and factors in `[0, 1]` are arguments of this kind. -/
theorem mem_transferDomain (hB : IsPositiveStructure B) (hA : IsPositiveStructure A)
    (hL : IsPositiveStructure L) (ht : t ∈ Icc (0 : ℝ) 1) :
    (t, B, A, L) ∈ transferDomain :=
  ⟨hB.isUnit_add, hA.isUnit_add, (hA.read hL).isUnit_add, (hA.read hL).isUnit_scale ht⟩

/-- The structure read from another is smooth in both. -/
theorem contDiffAt_read {n : WithTop ℕ∞} {p : ℝ × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ)}
    (hp : IsUnit (p.2.2.1 + mulI ℂ)) :
    ContDiffAt ℝ n (fun q : ℝ × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) =>
      Ring.inverse (q.2.2.1 + mulI ℂ) * q.2.2.2 * (q.2.2.1 + mulI ℂ)) p := by
  obtain ⟨a, ha⟩ := hp
  have hinv : ContDiffAt ℝ n (Ring.inverse (M₀ := ℂ →L[ℝ] ℂ)) (p.2.2.1 + mulI ℂ) :=
    ha ▸ contDiffAt_ringInverse ℝ a
  have hA : ContDiffAt ℝ n (fun q : ℝ × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) =>
      q.2.2.1 + mulI ℂ) p :=
    (contDiffAt_snd.snd.fst).add contDiffAt_const
  have hAi := ContDiffAt.comp p (g := Ring.inverse (M₀ := ℂ →L[ℝ] ℂ)) hinv hA
  exact (hAi.mul contDiffAt_snd.snd.snd).mul hA

/-- **The transfer is smooth.** -/
theorem contDiffAt_transferStructure {n : WithTop ℕ∞}
    {p : ℝ × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ)} (hp : p ∈ transferDomain) :
    ContDiffAt ℝ n (fun q : ℝ × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) =>
      transferStructure q.1 q.2.1 q.2.2.1 q.2.2.2) p := by
  obtain ⟨hB, hA, hW, hs⟩ := hp
  obtain ⟨b, hb⟩ := hB
  have hinv : ContDiffAt ℝ n (Ring.inverse (M₀ := ℂ →L[ℝ] ℂ)) (p.2.1 + mulI ℂ) :=
    hb ▸ contDiffAt_ringInverse ℝ b
  have hB' : ContDiffAt ℝ n (fun q : ℝ × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) =>
      q.2.1 + mulI ℂ) p :=
    (contDiffAt_snd.fst).add contDiffAt_const
  have hBi := ContDiffAt.comp p (g := Ring.inverse (M₀ := ℂ →L[ℝ] ℂ)) hinv hB'
  have hpair := contDiffAt_fst.prodMk (contDiffAt_read (n := n) hA)
  have hsc := ContDiffAt.comp p (g := fun w : ℝ × (ℂ →L[ℝ] ℂ) => scaleToI w.1 w.2)
    (contDiffAt_scaleToI hW hs) hpair
  exact (hB'.mul hsc).mul hBi

/-- The arguments at which it is smooth form an open set. -/
theorem isOpen_transferDomain : IsOpen transferDomain := by
  set W := fun q : ℝ × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) =>
    Ring.inverse (q.2.2.1 + mulI ℂ) * q.2.2.2 * (q.2.2.1 + mulI ℂ)
  set O₁ := {q : ℝ × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) |
    IsUnit (q.2.1 + mulI ℂ) ∧ IsUnit (q.2.2.1 + mulI ℂ)}
  have h₁ : IsOpen O₁ :=
    (Units.isOpen.preimage (continuous_snd.fst.add continuous_const)).inter
      (Units.isOpen.preimage (continuous_snd.snd.fst.add continuous_const))
  have hW : ContinuousOn W O₁ := fun q hq =>
    (contDiffAt_read (n := 0) hq.2).continuousAt.continuousWithinAt
  have h₂ := (hW.add continuousOn_const (g := fun _ => mulI ℂ)).isOpen_inter_preimage h₁
    Units.isOpen
  set O₂ := O₁ ∩ (fun q => W q + mulI ℂ) ⁻¹' {x | IsUnit x}
  have hD : ContinuousOn (fun q => 1 + q.1 • deviation (W q)) O₂ := fun q hq =>
    (continuousAt_const.add (continuous_fst.continuousAt.smul
      ((contDiffAt_deviation (n := 0) hq.2).continuousAt.comp
        (contDiffAt_read (n := 0) hq.1.2).continuousAt))).continuousWithinAt
  convert hD.isOpen_inter_preimage h₂ Units.isOpen using 1
  ext q
  exact ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩,
    fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩

end BorderedFloer
