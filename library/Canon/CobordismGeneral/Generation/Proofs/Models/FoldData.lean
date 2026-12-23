import Canon.CobordismGeneral.Generation.Proofs.Classes.Disjoint
import Canon.CobordismGeneral.Generation.Proofs.Classes.NegativeSubspace
import Canon.CobordismGeneral.Generation.Proofs.Models.Framing

/-!
# The data of a point on the axis of a fold

Let `i + 1` vectors frame the coordinates, let the last of them be timed by the time before the
last and the profile of a fold have second derivative `c` there.  The Hessian is then `c` times
the square of the value of the last vector, plus twice the form with the other vectors negative.
So the point is a Morse point of index `i + 1` when `c < 0` and of index `i` when `0 < c`; when
`c = 0` the part of the last vector orthogonal to the others spans the kernel, and the point is a
birth of the indices `i` and `i + 1` when the cubic term is positive there.

## Main definitions

* `CobordismGeneral.Generation.IsFoldData B c J`: the data of such a point.

## Main results

* `IsFoldData.isMorse_of_neg`, `isMorse_of_pos`, `isBirth`: the three cases.
* `IsFoldData.not_isInFiltration`, `not_isBeforeBirths`: the first two excluded from the classes.
-/

open Matrix

noncomputable section

namespace CobordismGeneral

open Generation (Coord)

namespace Generation

variable {n k i : ℕ}

/-- Data at a point of the axis of a fold with second derivative `c`: the Hessian is `c` times the
square of the value of the last vector plus twice the form with the others negative, and the
labels begin with the vectors. -/
structure IsFoldData (B : Fin (i + 1) → Coord n) (c : ℝ) (J : CriticalData n) : Prop where
  /-- The vectors are independent. -/
  indep : LinearIndependent ℝ B
  /-- The Hessian. -/
  hessian_eq : ∀ u v, J.hessian u v =
    c * (B (Fin.last i) ⬝ᵥ u) * (B (Fin.last i) ⬝ᵥ v) + 2 * modelBilin i B u v
  /-- The labels begin with the vectors. -/
  label_eq : ∀ (a : Fin (i + 1)) (h : (a : ℕ) < n), J.label ⟨a, h⟩ = B a

namespace IsFoldData

variable {B : Fin (i + 1) → Coord n} {c : ℝ} {J : CriticalData n} (h : IsFoldData B c J)
include h

/-- There are no more vectors than coordinates. -/
theorem succ_le : i + 1 ≤ n := by simpa using h.indep.fintype_card_le_finrank

/-- The Hessian in values: the square of the last, less those of the others, plus that of the
part orthogonal to all. -/
theorem hessian_apply (u v : Coord n) : J.hessian u v =
    c * (B (Fin.last i) ⬝ᵥ u) * (B (Fin.last i) ⬝ᵥ v) +
      2 * ((u - frameProjection B u) ⬝ᵥ v -
        ∑ a : Fin i, (B a.castSucc ⬝ᵥ u) * (B a.castSucc ⬝ᵥ v)) := by
  rw [h.hessian_eq, modelBilin_apply, Fin.sum_univ_castSucc]
  simp

/-- The Hessian is symmetric. -/
theorem symm (u v : Coord n) : J.hessian u v = J.hessian v u := by
  rw [h.hessian_eq, h.hessian_eq, modelBilin_comm, mul_right_comm]

/-- The Hessian on a vector of the span. -/
theorem hessian_self_of_fixed {u : Coord n} (hu : frameProjection B u = u) :
    J.hessian u u =
      c * (B (Fin.last i) ⬝ᵥ u) ^ 2 - 2 * ∑ a : Fin i, (B a.castSucc ⬝ᵥ u) ^ 2 := by
  rw [h.hessian_apply, hu, sub_self, zero_dotProduct]
  simp only [← sq]
  ring

omit h in
/-- A vector of the span with zero values is zero. -/
theorem eq_zero_of_fixed {u : Coord n} (hu : frameProjection B u = u)
    (hz : B (Fin.last i) ⬝ᵥ u = 0) (hl : ∀ a : Fin i, B a.castSucc ⬝ᵥ u = 0) : u = 0 := by
  rw [← hu, frameProjection_eq_zero_of_rows]
  exact funext fun a ↦ by
    cases a using Fin.lastCases with
    | last => exact hz
    | cast a => exact hl a

/-- On what is orthogonal to the first vectors the Hessian is `c` times the square of the value of
the last plus twice the square of the part orthogonal to all. -/
theorem hessian_self_of_init {u : Coord n} (hl : ∀ a : Fin i, B a.castSucc ⬝ᵥ u = 0) :
    J.hessian u u = c * (B (Fin.last i) ⬝ᵥ u) ^ 2 +
      2 * ((u - frameProjection B u) ⬝ᵥ (u - frameProjection B u)) := by
  have : (u - frameProjection B u) ⬝ᵥ u =
      (u - frameProjection B u) ⬝ᵥ (u - frameProjection B u) := by
    rw [dotProduct_sub _ u, sub_dotProduct u (frameProjection B u) (frameProjection B u),
      dotProduct_frameProjection, frameProjection_idempotent h.indep, sub_self, sub_zero]
  rw [h.hessian_apply, this, Finset.sum_eq_zero fun a _ ↦ by rw [hl a, zero_mul], sub_zero]
  ring

/-- **A point with negative second derivative is a Morse point of the upper index.** -/
theorem isMorse_of_neg (hc : c < 0) : J.IsMorse (i + 1) := by
  have horth : ∀ u w, J.hessian (frameProjection B u) (w - frameProjection B w) = 0 := fun u w ↦ by
    simp [h.hessian_apply, dotProduct_sub_frameProjection h.indep,
      frameProjection_idempotent h.indep u]
  refine ⟨h.succ_le, frameProjection B,
    ⟨frameProjection_idempotent h.indep, dotProduct_frameProjection B,
      finrank_range_frameProjection h.indep, fun u w ↦ ⟨horth u w, h.symm _ _ ▸ horth u w⟩,
      fun u hu ↦ ?_⟩, fun u hu hu0 ↦ ?_, ?_⟩
  · rw [h.hessian_self_of_fixed (frameProjection_idempotent h.indep u)]
    have hs : 0 ≤ ∑ a : Fin i, (B a.castSucc ⬝ᵥ frameProjection B u) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ sq_nonneg _
    have hq := mul_nonpos_of_nonpos_of_nonneg hc.le
      (sq_nonneg (B (Fin.last i) ⬝ᵥ frameProjection B u))
    by_contra! hge
    refine hu (eq_zero_of_fixed (frameProjection_idempotent h.indep u) ?_ fun a ↦ ?_)
    · simpa [hc.ne] using le_antisymm hq (by linarith)
    · exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
        fun b _ ↦ sq_nonneg _).1 (le_antisymm (by linarith) hs) a (Finset.mem_univ a))
  · have hrows : ∀ a, B a ⬝ᵥ u = 0 := fun a ↦
      congrFun ((frameProjection_eq_zero_iff h.indep).1 hu) a
    rw [h.hessian_self_of_init fun a ↦ hrows _, hrows, hu, sub_zero]
    simp [CriticalData.dotProduct_self_pos hu0]
  · convert h.indep with a
    rw [← frameProjection_framing h.indep a]
    congr 1
    exact h.label_eq a _

/-- The first vectors are independent. -/
theorem indep_init : LinearIndependent ℝ fun a : Fin i ↦ B a.castSucc :=
  h.indep.comp _ (Fin.castSucc_injective i)

/-- The projection on the first vectors lies in that on all. -/
theorem frameProjection_init (u : Coord n) :
    frameProjection B (frameProjection (fun a : Fin i ↦ B a.castSucc) u) =
      frameProjection (fun a : Fin i ↦ B a.castSucc) u := by
  set B' : Fin i → Coord n := fun a ↦ B a.castSucc
  have h' : ∀ w, frameProjection B' (frameProjection B w) = frameProjection B' w := fun w ↦ by
    rw [← sub_eq_zero, ← map_sub]
    refine frameProjection_eq_zero_of_rows (funext fun a ↦ ?_)
    rw [framingRows_apply, Pi.zero_apply, ← neg_sub, dotProduct_neg,
      dotProduct_sub_frameProjection h.indep a.castSucc w, neg_zero]
  refine dotProduct_eq _ _ fun w ↦ ?_
  rw [dotProduct_frameProjection, dotProduct_frameProjection, h',
    dotProduct_frameProjection B' u w]

/-- A kernel vector: in the span, zero on the first vectors and positive on the last. -/
theorem exists_kernelVector :
    ∃ v, frameProjection B v = v ∧ (∀ a : Fin i, B a.castSucc ⬝ᵥ v = 0) ∧
      B (Fin.last i) ⬝ᵥ v = v ⬝ᵥ v ∧ v ≠ 0 ∧
      frameProjection (fun a : Fin i ↦ B a.castSucc) v = 0 ∧
      B (Fin.last i) = v + frameProjection (fun a : Fin i ↦ B a.castSucc) (B (Fin.last i)) := by
  set B' : Fin i → Coord n := fun a ↦ B a.castSucc with hB'
  set z := B (Fin.last i) with hz
  have hrow : ∀ a, B' a ⬝ᵥ (z - frameProjection B' z) = 0 := fun a ↦
    dotProduct_sub_frameProjection h.indep_init a z
  have hP' : frameProjection B' (z - frameProjection B' z) = 0 :=
    frameProjection_eq_zero_of_rows (funext hrow)
  refine ⟨z - frameProjection B' z, ?_, hrow, ?_, ?_, hP', (sub_add_cancel _ _).symm⟩
  · rw [map_sub, h.frameProjection_init, hz, frameProjection_framing h.indep]
  · rw [sub_dotProduct z _ (z - frameProjection B' z), dotProduct_frameProjection, hP',
      dotProduct_zero, sub_zero]
  · intro e
    obtain ⟨f, hf⟩ := exists_framingSection h.indep
    have hl : B' = fun a : Fin i ↦ B a.castSucc := rfl
    obtain ⟨hv, hw⟩ := hf (Pi.single (Fin.last i) 1)
    set w := f (Pi.single (Fin.last i) 1)
    have hw' : frameProjection B' w = 0 := frameProjection_eq_zero_of_rows
      (funext fun a ↦ (hv a.castSucc).trans (Pi.single_eq_of_ne (Fin.castSucc_ne_last a) 1))
    have := hv (Fin.last i)
    rw [Pi.single_eq_same, ← hz, sub_eq_zero.1 e, dotProduct_frameProjection, hw',
      dotProduct_zero] at this
    exact zero_ne_one this

/-- At zero second derivative a kernel vector is orthogonal for the Hessian to all vectors. -/
theorem hessian_eq_zero (hc : c = 0) {v : Coord n} (hv : frameProjection B v = v)
    (hl : ∀ a : Fin i, B a.castSucc ⬝ᵥ v = 0) (w : Coord n) : J.hessian v w = 0 := by
  simp [h.hessian_apply, hc, hv, hl]

/-- **A point with vanishing second derivative and positive cubic term is a birth.** -/
theorem isBirth (hc : c = 0)
    (hcub : ∀ v, frameProjection B v = v → (∀ a : Fin i, B a.castSucc ⬝ᵥ v = 0) →
      0 < B (Fin.last i) ⬝ᵥ v → 0 < J.cubic v) : J.IsBirth i := by
  obtain ⟨v, hv, hl, hvv, hv0, hPv, hz⟩ := h.exists_kernelVector
  have hpos := CriticalData.dotProduct_self_pos hv0
  set B' : Fin i → Coord n := fun a ↦ B a.castSucc with hB'
  have hi' := h.indep_init
  have horth : ∀ u w, J.hessian (frameProjection B' u) (w - frameProjection B' w) = 0 := fun u w ↦
      by
    have hrow : ∀ a : Fin i, B a.castSucc ⬝ᵥ (w - frameProjection B' w) = 0 := fun a ↦
      dotProduct_sub_frameProjection hi' a w
    have hfix : frameProjection B (frameProjection B' u) = frameProjection B' u :=
      h.frameProjection_init u
    simp [h.hessian_apply, hc, hrow, hfix]
  refine ⟨h.succ_le, frameProjection B', v, (v ⬝ᵥ v)⁻¹ • v,
    ⟨frameProjection_idempotent hi', dotProduct_frameProjection B',
      finrank_range_frameProjection hi', fun u w ↦ ⟨horth u w, h.symm _ _ ▸ horth u w⟩,
      fun u hu ↦ ?_⟩, hPv, hv0, h.hessian_eq_zero hc hv hl, fun u hu huv hu0 ↦ ?_, ?_,
    ⟨(v ⬝ᵥ v)⁻¹, by rw [map_smul, hPv, smul_zero, sub_zero]⟩, fun a ↦ ?_, ?_, ?_⟩
  · rw [h.hessian_self_of_fixed (h.frameProjection_init u), hc, zero_mul, zero_sub, neg_lt_zero]
    refine mul_pos two_pos ((Finset.sum_nonneg fun a _ ↦ sq_nonneg _).lt_of_ne' fun e ↦ hu ?_)
    have hrow : framingRows B' (frameProjection B' u) = 0 := funext fun a ↦
      pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).1
        e a (Finset.mem_univ a))
    rw [← frameProjection_idempotent hi' u]
    exact frameProjection_eq_zero_of_rows hrow
  · have hr : ∀ a : Fin i, B a.castSucc ⬝ᵥ u = 0 := fun a ↦
      congrFun ((frameProjection_eq_zero_iff hi').1 hu) a
    have hru : B (Fin.last i) ⬝ᵥ u = 0 := by
      rw [hz, add_dotProduct, dotProduct_frameProjection, hu, dotProduct_zero, add_zero,
        dotProduct_comm, huv]
    have hPu : frameProjection B u = 0 := frameProjection_eq_zero_of_rows (funext fun a ↦ by
      cases a using Fin.lastCases with
      | last => exact hru
      | cast a => exact hr a)
    rw [h.hessian_self_of_init hr, hru, hPu, sub_zero]
    simp [CriticalData.dotProduct_self_pos hu0]
  · convert hi' with a
    rw [hB', show J.label (a.castLE _) = B a.castSucc from h.label_eq a.castSucc _]
    exact frameProjection_framing hi' a
  · rw [show J.label (a.castLE _) = B a.castSucc from h.label_eq a.castSucc _, dotProduct_smul,
      hl, smul_zero]
  · rw [show J.label ⟨i, _⟩ = B (Fin.last i) from h.label_eq (Fin.last i) _, dotProduct_smul,
      hvv, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
  · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hpos.ne', one_mul]
    exact hcub v hv hl (hvv ▸ hpos)

/-- A subspace of the dimension of the first vectors on which the Hessian is negative. -/
theorem exists_negative :
    ∃ f : (Fin i → ℝ) →ₗ[ℝ] Coord n, Function.Injective f ∧
      (∀ x, x ≠ 0 → J.hessian (f x) (f x) < 0) := by
  obtain ⟨f, hf⟩ := exists_framingSection h.indep
  let e : (Fin i → ℝ) →ₗ[ℝ] (Fin (i + 1) → ℝ) :=
    LinearMap.pi (Fin.snoc (α := fun _ ↦ (Fin i → ℝ) →ₗ[ℝ] ℝ) (fun a ↦ LinearMap.proj a) 0)
  have he : ∀ x, (∀ a : Fin i, B a.castSucc ⬝ᵥ f (e x) = x a) ∧ B (Fin.last i) ⬝ᵥ f (e x) = 0 :=
    fun x ↦ ⟨fun a ↦ by rw [(hf _).1]; simp [e], by rw [(hf _).1]; simp [e]⟩
  refine ⟨f ∘ₗ e, (injective_iff_map_eq_zero _).2 fun x hx ↦ funext fun a ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← (he x).1 a, show f (e x) = 0 from hx, dotProduct_zero]; rfl
  · rw [LinearMap.comp_apply, h.hessian_self_of_fixed (hf _).2, (he x).2]
    have hs : 0 < ∑ a, x a * x a := CriticalData.dotProduct_self_pos hx
    simp only [(he x).1, sq]
    linarith

/-- **A point with negative second derivative is outside the filtration at the upper index.** -/
theorem not_isInFiltration (hc : c < 0) : ¬ CriticalData.IsInFiltration (i + 1) J := by
  obtain ⟨f, hf⟩ := exists_framingSection h.indep
  refine CriticalData.not_isInFiltration_of_neg (f := f)
    ((injective_iff_map_eq_zero _).2 fun x hx ↦ funext fun a ↦ ?_) fun x hx ↦ ?_
  · rw [← (hf x).1 a, hx, dotProduct_zero]; rfl
  · rw [h.hessian_self_of_fixed (hf x).2]
    simp only [(hf x).1]
    have hs : 0 ≤ ∑ a : Fin i, x a.castSucc ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
    have hq := mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg (x (Fin.last i)))
    by_contra! hge
    refine hx (funext fun a ↦ ?_)
    cases a using Fin.lastCases with
    | last => simpa [hc.ne] using le_antisymm hq (by linarith)
    | cast a =>
      exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
        fun b _ ↦ sq_nonneg _).1 (le_antisymm (by linarith) hs) a (Finset.mem_univ a))

/-- **A point with vanishing second derivative is outside the middle of the step of the upper
index**, whatever its cubic term. -/
theorem not_isBeforeBirths (hc : c = 0) : ¬ J.IsBeforeBirths (i + 1) := by
  obtain ⟨v, hv, hl, -, hv0, -, -⟩ := h.exists_kernelVector
  rintro (⟨a, -, -, P, hP, hpos, -⟩ | ⟨a, ha, hb⟩)
  · refine hv0 (by_contra fun hne ↦ ?_)
    have hPv : P v = 0 := by_contra fun hPv ↦ by
      have hPP := hP.neg v hPv
      have hadd : J.hessian (P v) (P v) =
          J.hessian v (P v) - J.hessian (v - P v) (P v) := by
        simp only [h.hessian_eq, map_sub, _root_.sub_apply, dotProduct_sub]
        ring
      rw [hadd, h.hessian_eq_zero hc hv hl, (hP.orth v v).2, sub_zero] at hPP
      exact lt_irrefl _ hPP
    exact (hpos v hPv hne).ne' (h.hessian_eq_zero hc hv hl v)
  · obtain ⟨f, hf⟩ := exists_framingSection h.indep
    have := hb.le_succ_of_nonpos (f := f)
      ((injective_iff_map_eq_zero _).2 fun x hx ↦ funext fun b ↦ by
        rw [← (hf x).1 b, hx, dotProduct_zero]; rfl) fun x ↦ by
      rw [h.hessian_self_of_fixed (hf x).2, hc, zero_mul, zero_sub, Left.neg_nonpos_iff]
      positivity
    omega

/-- With no cubic term the data are regular. -/
theorem isRegular_zero_cubic : ({ J with cubic := fun _ ↦ 0 } : CriticalData n).IsRegular := by
  let φ : Coord n →ₗ[ℝ] Coord n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v ↦ J.hessian u v)
    (fun u u' v ↦ by simp only [h.hessian_eq, dotProduct_add, map_add, _root_.add_apply]; ring)
    (fun r u v ↦ by
      simp only [h.hessian_eq, dotProduct_smul, map_smul, _root_.smul_apply, smul_eq_mul]; ring)
    (fun u v v' ↦ by simp only [h.hessian_eq, dotProduct_add, map_add]; ring)
    (fun r u v ↦ by simp only [h.hessian_eq, dotProduct_smul, map_smul, smul_eq_mul]; ring)
  exact
    { hessian_eq := fun u w ↦ by
        change φ u w = _
        rw [show CriticalData.hessianMatrix { J with cubic := fun _ ↦ 0 } =
            LinearMap.toMatrix₂' ℝ φ from Matrix.ext fun a b ↦ by
          rw [LinearMap.toMatrix₂'_apply]; rfl,
          ← Matrix.toLinearMap₂'_apply' (LinearMap.toMatrix₂' ℝ φ) u w,
          Matrix.toLinearMap₂'_toMatrix']
      transpose_eq := Matrix.ext fun a b ↦ h.symm _ _
      cubic_smul := fun t u ↦ (mul_zero _).symm }

/-- With nonzero second derivative the Hessian is nondegenerate. -/
theorem eq_zero_of_forall_hessian (hc : c ≠ 0) {u : Coord n} (hu : ∀ w, J.hessian u w = 0) :
    u = 0 := by
  have hrow : ∀ a, B a ⬝ᵥ (u - frameProjection B u) = 0 := fun a ↦
    dotProduct_sub_frameProjection h.indep a u
  have hu' : frameProjection B u = u := by
    have e := hu (u - frameProjection B u)
    rw [h.hessian_apply, hrow, mul_zero, zero_add,
      Finset.sum_eq_zero fun a _ ↦ by rw [hrow, mul_zero], sub_zero, mul_eq_zero,
      or_iff_right two_ne_zero, dotProduct_self_eq_zero] at e
    exact (sub_eq_zero.1 e).symm
  obtain ⟨f, hf⟩ := exists_framingSection h.indep
  refine eq_zero_of_fixed hu' ?_ fun a ↦ ?_
  · have e := hu (f (Pi.single (Fin.last i) 1))
    simpa [h.hessian_apply, hu', (hf _).1, hc, Fin.castSucc_ne_last] using e
  · have e := hu (f (Pi.single a.castSucc 1))
    simpa [h.hessian_apply, hu', (hf _).1, Pi.single_apply, (Fin.castSucc_ne_last a).symm]
      using e

/-- With nonnegative second derivative the Hessian is nonnegative on what is orthogonal to the
first vectors. -/
theorem hessian_self_nonneg (hc : 0 ≤ c) {u : Coord n} (hl : ∀ a : Fin i, B a.castSucc ⬝ᵥ u = 0) :
    0 ≤ J.hessian u u := by
  rw [h.hessian_self_of_init hl]
  exact add_nonneg (mul_nonneg hc (sq_nonneg _))
    (mul_nonneg two_pos.le (Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _))

/-- **A point with positive second derivative is a Morse point of the lower index.** -/
theorem isMorse_of_pos (hc : 0 < c) : J.IsMorse i := by
  let J₀ : CriticalData n := { J with cubic := fun _ ↦ 0 }
  have hreg : J₀.IsRegular := h.isRegular_zero_cubic
  have hH := hreg.isHermitian
  obtain ⟨M, hM, hpos, hneg⟩ := exists_isNegativeProjection hH
    (Finset.univ.filter fun l ↦ hH.eigenvalues l < 0) (fun l hl ↦ (Finset.mem_filter.1 hl).2.le)
    fun l hl ↦ not_lt.1 fun e ↦ hl (Finset.mem_filter.2 ⟨Finset.mem_univ l, e⟩)
  replace hneg := hneg fun l hl ↦ (Finset.mem_filter.1 hl).2
  replace hpos := hpos fun l hl ↦ (not_lt.1 fun e ↦ hl
    (Finset.mem_filter.2 ⟨Finset.mem_univ l, e⟩)).lt_of_ne' fun e ↦ by
      refine hH.eigenvectorBasis.orthonormal.ne_zero l
        (WithLp.ofLp_injective 2 (h.eq_zero_of_forall_hessian hc.ne' fun w ↦ ?_))
      change J₀.hessian _ w = 0
      rw [hreg.symm, hreg.hessian_eq, hH.mulVec_eigenvectorBasis, e, zero_smul, dotProduct_zero]
  generalize hr : (Finset.univ.filter fun l ↦ hH.eigenvalues l < 0).card = r at hM
  set P := Matrix.toLin' M
  have hS : J₀.IsSplitting r P := CriticalData.isSplitting_toLin' hreg hM hneg
  -- the values of the first vectors are coordinates of the negative directions
  let g : LinearMap.range P →ₗ[ℝ] (Fin i → ℝ) :=
    { toFun := fun u a ↦ B a.castSucc ⬝ᵥ (u : Coord n)
      map_add' := fun u v ↦ funext fun a ↦ dotProduct_add _ _ _
      map_smul' := fun t u ↦ funext fun a ↦ dotProduct_smul t _ _ }
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun u hu ↦ by
    obtain ⟨u', hu'⟩ := u.2
    by_contra h0
    have hlt : J.hessian (P u') (P u') < 0 :=
      hS.neg u' fun e ↦ h0 (Subtype.ext (hu'.symm.trans e))
    exact hlt.not_ge (hu'.symm ▸ h.hessian_self_nonneg hc.le fun a ↦ congrFun hu a)
  obtain ⟨f, hf, hfneg⟩ := h.exists_negative
  have hle : i ≤ r := by
    have hinj : Function.Injective (P.rangeRestrict ∘ₗ f) :=
      (injective_iff_map_eq_zero _).2 fun x hx ↦ by_contra fun hx0 ↦ by
        have hge : 0 < f x ⬝ᵥ J₀.hessianMatrix *ᵥ f x :=
          hpos _ (congrArg Subtype.val hx) ((map_ne_zero_iff f hf).2 hx0)
        rw [← hreg.hessian_eq] at hge
        exact (hfneg x hx0).not_gt hge
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [hS.finrank_range, Module.finrank_fin_fun] at this
  obtain rfl : r = i := by
    have := LinearMap.finrank_le_finrank_of_injective hg
    rw [hS.finrank_range, Module.finrank_fin_fun] at this
    omega
  refine ⟨(Nat.le_succ _).trans h.succ_le, P,
    ⟨hS.idempotent, hS.symm, hS.finrank_range, hS.orth, hS.neg⟩, fun u hu hu0 ↦ ?_, ?_⟩
  · change 0 < J₀.hessian u u
    rw [hreg.hessian_eq]
    exact hpos u hu hu0
  · refine Fintype.linearIndependent_iff.2 fun t ht ↦ ?_
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hS.finrank_range, Module.finrank_fin_fun])).1 hg t
    obtain ⟨u', hu'⟩ := u.2
    have hfix : P (u : Coord n) = u := by rw [← hu', hS.idempotent]
    have e := congrArg (· ⬝ᵥ (u : Coord n)) ht
    simp only [zero_dotProduct, sum_dotProduct, smul_dotProduct, hS.symm, hfix, smul_eq_mul] at e
    have hrn : r ≤ n := (Nat.le_succ r).trans h.succ_le
    have he : ∀ a : Fin r, J.label (a.castLE hrn) ⬝ᵥ (u : Coord n) = t a := fun a ↦ by
      rw [show J.label (a.castLE hrn) = B a.castSucc from h.label_eq a.castSucc _]
      exact congrFun hu a
    simp only [he] at e
    exact fun a ↦ mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_self_nonneg (t b)).1 e a
        (Finset.mem_univ a))

end IsFoldData

end Generation

end CobordismGeneral
