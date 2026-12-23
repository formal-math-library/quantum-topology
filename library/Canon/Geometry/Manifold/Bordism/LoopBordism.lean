import Canon.Geometry.Manifold.Bordism.NormallyFramed
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Surface bordisms in the plane and the loop bordism

A 2-framed surface bordism that embeds in the plane is drawn there as a compact region with smooth
boundary, apart from cuspidal corners at which the incoming and the outgoing boundary meet. Two such
bordisms are the disc `u1 : ∅ → S¹` and the surface `v1` with four cusps. The loop bordism `S` and
its inverse are intervals whose framing makes one full turn.

## Main definitions

* `Bordism.PlanarSurfaceBordism`: surface bordisms in the plane.
* `Bordism.PlanarSurfaceBordism.disc`, `Bordism.PlanarSurfaceBordism.cuspedStrip`: `u1` and `v1`.
* `Bordism.OrthoFramedArcs.loopBordism`, `Bordism.OrthoFramedArcs.inverseLoopBordism`: `S` and
  `S⁻¹`.

## See more

* [C. Douglas, C. Schommer-Pries, N. Snyder, *Dualizable tensor
  categories*][douglasschommerpriessnyder2020]
-/

open Set Matrix unitInterval Real Filter Topology
open scoped ContDiff

noncomputable section

namespace Bordism

/-- Near `p` the region `W` is the side `h ≥ 0` of the smooth arc `A`, which is `h = 0`, where the
differential of `h` at `p` is not zero. -/
def IsSmoothBoundaryAt (W A : Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ) : Prop :=
  ∃ h : (Fin 2 → ℝ) → ℝ, ContDiffAt ℝ ∞ h p ∧ fderiv ℝ h p ≠ 0 ∧
    ∀ᶠ q in 𝓝 p, (q ∈ W ↔ 0 ≤ h q) ∧ (q ∈ A ↔ h q = 0)

/-- The region `W` has a cuspidal corner at `p`, at which the arcs `A` and `B` of its boundary end:
in suitable linear coordinates `(s, t)` about `p` it is the region `f(s) ≤ t ≤ g(s)`, `0 ≤ s`,
between the graphs of two smooth functions that are tangent to the `s`-axis at `0`. -/
def IsCuspAt (W A B : Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ) : Prop :=
  ∃ (e : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ)) (f g : ℝ → ℝ), ContDiffAt ℝ ∞ f 0 ∧ ContDiffAt ℝ ∞ g 0 ∧
    f 0 = 0 ∧ g 0 = 0 ∧ deriv f 0 = 0 ∧ deriv g 0 = 0 ∧ (∀ᶠ s in 𝓝[>] 0, f s < g s) ∧
    ∀ᶠ x in 𝓝 0, (p + e x ∈ W ↔ 0 ≤ x.1 ∧ x.2 ∈ Icc (f x.1) (g x.1)) ∧
      (p + e x ∈ A ↔ 0 ≤ x.1 ∧ x.2 = f x.1) ∧ (p + e x ∈ B ↔ 0 ≤ x.1 ∧ x.2 = g x.1)

/-- A 2-framed surface bordism embedded in the plane: a compact surface `W ⊆ ℝ²` with cuspidal
corners, framed by the standard frame of `ℝ²` (no normal vectors). Its boundary is divided into an
incoming and an outgoing part, framed by `±l` (`Bordism.BoundarySide.arrowSign`: inward if incoming,
outward if outgoing). Each part is a smooth curve, and the two meet at the corners, which are the
ends of both.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Examples 1.1.6 and 1.1.7.
Catalogue: qt-con-the-bordism-u1. -/
structure PlanarSurfaceBordism where
  /-- The surface `W`. -/
  support : Set (Fin 2 → ℝ)
  /-- The incoming boundary (the source). -/
  incoming : Set (Fin 2 → ℝ)
  /-- The outgoing boundary (the target). -/
  outgoing : Set (Fin 2 → ℝ)
  /-- `W` is compact. -/
  isCompact_support : IsCompact support
  /-- The incoming boundary is closed. -/
  isClosed_incoming : IsClosed incoming
  /-- The outgoing boundary is closed. -/
  isClosed_outgoing : IsClosed outgoing
  /-- `∂W` is the union of the incoming and the outgoing boundary. -/
  frontier_support : frontier support = incoming ∪ outgoing
  /-- Away from the corners the incoming boundary is smooth. -/
  isSmoothBoundaryAt_incoming : ∀ p ∈ incoming \ outgoing, IsSmoothBoundaryAt support incoming p
  /-- Away from the corners the outgoing boundary is smooth. -/
  isSmoothBoundaryAt_outgoing : ∀ p ∈ outgoing \ incoming, IsSmoothBoundaryAt support outgoing p
  /-- Where the incoming and the outgoing boundary meet, `W` has a cusp. -/
  isCuspAt : ∀ p ∈ incoming ∩ outgoing, IsCuspAt support incoming outgoing p

namespace PlanarSurfaceBordism

/-- The bordism `u1 : ∅ → S¹`: the closed unit disc `x² + y² ≤ 1`, with no incoming boundary and
the unit circle outgoing, framed by the outward normal (the corona of the picture).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Example 1.1.6.
Catalogue: qt-con-the-bordism-u1. -/
def disc : PlanarSurfaceBordism where
  support := {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1}
  incoming := ∅
  outgoing := {p | p 0 ^ 2 + p 1 ^ 2 = 1}
  isCompact_support := by
    refine (isCompact_Icc (a := (-1 : Fin 2 → ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun p hp => ?_
    have hp : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := hp
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.neg_apply, Pi.one_apply]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  isClosed_incoming := isClosed_empty
  isClosed_outgoing := isClosed_eq (by fun_prop) continuous_const
  frontier_support := by
    rw [empty_union]
    ext p
    refine ⟨fun hp => frontier_le_subset_eq (f := fun p : Fin 2 → ℝ => p 0 ^ 2 + p 1 ^ 2)
      (g := fun _ => 1) (by fun_prop) continuous_const hp, fun hp => ?_⟩
    have hp' : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hp'.le, mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (f := fun t : ℝ => (1 + t) • p) ?_ (eventually_nhdsWithin_of_forall fun t ht => ?_)⟩
    · have hc : Continuous fun t : ℝ => (1 + t) • p := by fun_prop
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [add_zero, one_smul] at h
      exact h
    · have ht : (0 : ℝ) < t := ht
      simp only [mem_compl_iff, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, not_le]
      rw [show ((1 + t) * p 0) ^ 2 + ((1 + t) * p 1) ^ 2 = (1 + t) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) by
        ring, hp']
      nlinarith
  isSmoothBoundaryAt_incoming _ hp := hp.1.elim
  isSmoothBoundaryAt_outgoing p hp := by
    have hp' : p 0 ^ 2 + p 1 ^ 2 = 1 := hp.1
    refine ⟨fun q => 1 - (q 0 ^ 2 + q 1 ^ 2), by fun_prop, fun h => ?_, .of_forall fun q =>
      ⟨(sub_nonneg (a := (1 : ℝ))).symm, eq_comm.trans (sub_eq_zero (a := (1 : ℝ))).symm⟩⟩
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 p
    have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 p
    have hd := ((h0.pow 2).fun_add (h1.pow 2)).const_sub 1
    have h1 := congrArg (fun L => L p) (hd.fderiv.symm.trans h)
    simp at h1
    nlinarith
  isCuspAt _ hp := hp.1.elim

/-- The bordism `v1`, a 2-morphism between two pairs of intervals with four cuspidal corners: the
region `0 ≤ x ≤ 1`, `|y| ≤ 1 - √(x(1 - x))`. Its incoming boundary is the cap
`y = -1 + √(x(1 - x))` and the cup `y = 1 - √(x(1 - x))` (semicircles of diameter `[0, 1]`), its
outgoing boundary the segments `x = 0`, `x = 1`; the corners `(0, ±1)`, `(1, ±1)` are cusps.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Example 1.1.7.
Catalogue: qt-con-the-bordism-v1. -/
def cuspedStrip : PlanarSurfaceBordism where
  support := {p | p 0 ∈ Icc 0 1 ∧ |p 1| ≤ 1 - √(p 0 * (1 - p 0))}
  incoming := {p | p 0 ∈ Icc 0 1 ∧ |p 1| = 1 - √(p 0 * (1 - p 0))}
  outgoing := {p | (p 0 = 0 ∨ p 0 = 1) ∧ |p 1| ≤ 1}
  isCompact_support := by
    refine (isCompact_Icc (a := ![0, -1]) (b := 1)).of_isClosed_subset
      ((isClosed_Icc.preimage (continuous_apply 0)).inter
        (isClosed_le (f := fun p : Fin 2 → ℝ => |p 1|) (by fun_prop) (by fun_prop)))
      fun p hp => ?_
    have hy := abs_le.1 (hp.2.trans (sub_le_self _ (Real.sqrt_nonneg _)))
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨⟨hp.1.1, hy.1⟩, hp.1.2, hy.2⟩
  isClosed_incoming := (isClosed_Icc.preimage (continuous_apply 0)).inter
    (isClosed_eq (f := fun p : Fin 2 → ℝ => |p 1|) (by fun_prop) (by fun_prop))
  isClosed_outgoing := ((isClosed_eq (continuous_apply 0) continuous_const).union
    (isClosed_eq (continuous_apply 0) continuous_const)).inter
    (isClosed_le (continuous_apply 1).abs continuous_const)
  frontier_support := by
    set R : Set (Fin 2 → ℝ) := {p | p 0 ∈ Icc 0 1 ∧ |p 1| ≤ 1 - √(p 0 * (1 - p 0))}
    have hcl : IsClosed R := (isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_le (f := fun p : Fin 2 → ℝ => |p 1|) (by fun_prop) (by fun_prop))
    have hint : {p : Fin 2 → ℝ | p 0 ∈ Ioo 0 1} ∩ {p | |p 1| < 1 - √(p 0 * (1 - p 0))} ⊆
        interior R :=
      interior_maximal (fun p hp => ⟨Ioo_subset_Icc_self hp.1, le_of_lt hp.2⟩)
        ((isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
    have hout : ∀ p v, (∀ t : ℝ, 0 < t → p + t • v ∉ R) → p ∈ closure Rᶜ := by
      intro p v hv
      have hc : Continuous fun t : ℝ => p + t • v := by fun_prop
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [zero_smul, add_zero] at h
      exact mem_closure_of_tendsto h (eventually_nhdsWithin_of_forall hv)
    have hend : ∀ p : Fin 2 → ℝ, p 0 = 0 ∨ p 0 = 1 → √(p 0 * (1 - p 0)) = 0 := by
      rintro p (h | h) <;> simp [h]
    ext p
    constructor
    · intro hp
      have hs := hcl.frontier_subset hp
      by_cases hx : p 0 = 0 ∨ p 0 = 1
      · exact .inr ⟨hx, hs.2.trans (by simp [hend p hx])⟩
      · rcases hs.2.eq_or_lt with h | h
        · exact .inl ⟨hs.1, h⟩
        · rw [not_or] at hx
          exact absurd (hint ⟨⟨lt_of_le_of_ne hs.1.1 (Ne.symm hx.1),
            lt_of_le_of_ne hs.1.2 hx.2⟩, h⟩) hp.2
    · intro hp
      rw [frontier_eq_closure_inter_closure, hcl.closure_eq]
      rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · refine ⟨⟨hx, hy.le⟩, hout p ![0, p 1] fun t ht h => ?_⟩
        have h := h.2
        have hs1 : √(p 0 * (1 - p 0)) ≤ 1 / 2 :=
          Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (2 * p 0 - 1)]⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, add_zero] at h
        rw [← hy, ← one_add_mul, abs_mul, abs_of_pos (by linarith)] at h
        nlinarith
      · refine ⟨⟨by rcases hx with h | h <;> simp [h], by simpa [hend p hx] using hy⟩,
          hout p ![2 * p 0 - 1, 0] fun t ht h => ?_⟩
        have h := h.1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h
        rcases hx with h0 | h0 <;> rw [h0] at h <;> linarith [h.1, h.2]
  isSmoothBoundaryAt_incoming p hp := by
    have hy1 : |p 1| ≤ 1 := hp.1.2.trans_le (sub_le_self _ (Real.sqrt_nonneg _))
    have hx : p 0 ∈ Ioo 0 1 := by
      have hx := not_or.1 fun h => hp.2 ⟨h, hy1⟩
      exact ⟨lt_of_le_of_ne hp.1.1.1 (Ne.symm hx.1), lt_of_le_of_ne hp.1.1.2 hx.2⟩
    have hx0 := mul_pos hx.1 (sub_pos.2 hx.2)
    have hs := Real.sqrt_pos.2 hx0
    have hs1 : √(p 0 * (1 - p 0)) ≤ 1 / 2 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (2 * p 0 - 1)]⟩
    have hy : p 1 ≠ 0 := fun h => by
      have := hp.1.2
      rw [h, abs_zero] at this
      linarith
    obtain ⟨a, ha, hev⟩ : ∃ a : ℝ, a ^ 2 = 1 ∧ ∀ᶠ q : Fin 2 → ℝ in 𝓝 p, |q 1| = a * q 1 := by
      rcases hy.lt_or_gt with h | h
      · refine ⟨-1, by norm_num, ?_⟩
        filter_upwards [(isOpen_lt (continuous_apply 1) continuous_const).mem_nhds h] with q hq
        rw [abs_of_neg hq, neg_one_mul]
      · refine ⟨1, by norm_num, ?_⟩
        filter_upwards [(isOpen_lt continuous_const (continuous_apply 1)).mem_nhds h] with q hq
        rw [abs_of_pos hq, one_mul]
    refine ⟨fun q => (1 - a * q 1) ^ 2 - q 0 * (1 - q 0), by fun_prop, fun h => ?_, ?_⟩
    · have h1 := ((hasFDerivAt_apply (𝕜 := ℝ) 1 p).const_mul a).const_sub 1
      have h0 := hasFDerivAt_apply (𝕜 := ℝ) 0 p
      have hd := (h1.pow 2).fun_sub (h0.mul (h0.const_sub 1))
      have h2 := congrArg (fun L => L ![0, 1]) (hd.fderiv.symm.trans h)
      have h3 := hp.1.2
      rw [hev.self_of_nhds] at h3
      simp [h3] at h2
      exact h2.elim hs.ne' fun h2 => by simp [h2] at ha
    · filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hx.1 hx.2),
        hev, (isOpen_lt (continuous_apply 1).abs continuous_const).mem_nhds
          (show |p 1| < 1 by rw [hp.1.2]; linarith)] with q hq hq1 hq2
      have hq := Ioo_subset_Icc_self hq
      have hq2 : |q 1| < 1 := hq2
      have hq3 : 0 ≤ q 0 * (1 - q 0) := mul_nonneg hq.1 (sub_nonneg.2 hq.2)
      rw [← hq1]
      refine ⟨?_, ?_⟩
      · rw [sub_nonneg, ← Real.sqrt_le_left (by linarith)]
        exact ⟨fun h => le_sub_comm.1 h.2, fun h => ⟨hq, le_sub_comm.1 h⟩⟩
      · rw [sub_eq_zero, eq_comm (a := _ ^ 2), ← Real.sqrt_eq_iff_eq_sq hq3 (by linarith)]
        exact ⟨fun h => by rw [h.2]; ring, fun h => ⟨hq, by rw [h]; ring⟩⟩
  isSmoothBoundaryAt_outgoing p hp := by
    have hz : p 0 * (1 - p 0) = 0 := by rcases hp.1.1 with h | h <;> simp [h]
    have hI : p 0 ∈ Icc 0 1 := by rcases hp.1.1 with h | h <;> simp [h]
    have hy : |p 1| < 1 - √(p 0 * (1 - p 0)) := by
      refine lt_of_le_of_ne (by simpa [hz] using hp.1.2) fun h => hp.2 ⟨hI, h⟩
    refine ⟨fun q => q 0 * (1 - q 0), by fun_prop, fun h => ?_, ?_⟩
    · have h0 := hasFDerivAt_apply (𝕜 := ℝ) 0 p
      have h2 := congrArg (fun L => L ![1, 0]) ((h0.mul (h0.const_sub 1)).fderiv.symm.trans h)
      simp at h2
      rcases hp.1.1 with h | h <;> rw [h] at h2 <;> norm_num at h2
    · filter_upwards [(isOpen_lt (f := fun q : Fin 2 → ℝ => |q 1|)
        (g := fun q => 1 - √(q 0 * (1 - q 0))) (by fun_prop) (by fun_prop)).mem_nhds hy] with q hq
      have hq : |q 1| < 1 - √(q 0 * (1 - q 0)) := hq
      refine ⟨⟨fun h => mul_nonneg h.1.1 (sub_nonneg.2 h.1.2), fun h => ⟨?_, hq.le⟩⟩, ?_⟩
      · constructor <;> nlinarith
      · rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
        exact ⟨fun h => h.1, fun h => ⟨h, hq.le.trans (sub_le_self _ (Real.sqrt_nonneg _))⟩⟩
  isCuspAt p hp := by
    obtain ⟨⟨-, hy⟩, hx, -⟩ := hp
    replace hy : |p 1| = 1 := by rcases hx with h | h <;> simpa [h] using hy
    have hc : p 1 ^ 2 = 1 := by rw [← sq_abs, hy, one_pow]
    have hb : (2 * p 0 - 1) ^ 2 = 1 := by rcases hx with h | h <;> rw [h] <;> norm_num
    let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun x := ![(2 * p 0 - 1) * x.2, -(p 1 * x.1)]
        map_add' x y := by ext i; fin_cases i <;> simp <;> ring
        map_smul' a x := by ext i; fin_cases i <;> simp <;> ring
        invFun v := (-(p 1 * v 1), (2 * p 0 - 1) * v 0)
        left_inv x := by
          refine Prod.ext ?_ ?_ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          · linear_combination x.1 * hc
          · linear_combination x.2 * hb
        right_inv v := by
          ext i
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
          · linear_combination v 0 * hb
          · linear_combination v 1 * hc }
    have hf : ∀ s : ℝ, √(1 / 4 - s ^ 2) ≤ 1 / 2 := fun s =>
      Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg s]⟩
    have hf0 : √(1 / 4 - (0 : ℝ) ^ 2) = 1 / 2 := by
      rw [show (1 / 4 - (0 : ℝ) ^ 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨e.toContinuousLinearEquiv, fun s => √(1 / 4 - s ^ 2) - 1 / 2, fun _ => 0,
      ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by norm_num)).sub contDiffAt_const,
      contDiffAt_const, sub_eq_zero.2 hf0, rfl, IsLocalMax.deriv_eq_zero (.of_forall fun s => ?_),
      deriv_const 0 0, eventually_nhdsWithin_of_forall fun s hs => ?_, ?_⟩
    · exact sub_le_sub_right ((hf s).trans_eq hf0.symm) _
    · have hs : 0 < s := hs
      exact sub_neg.2 ((Real.sqrt_lt' (by norm_num)).2 (by nlinarith))
    · have hn : Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [prod_mem_nhds hn hn] with x hx'
      obtain ⟨⟨hs0, hs1⟩, ht0, ht1⟩ := hx'
      have h0 : (p + e x) 0 = p 0 + (2 * p 0 - 1) * x.2 := rfl
      have h1 : |(p + e x) 1| = 1 - x.1 := by
        rw [show (p + e x) 1 = p 1 * (1 - x.1) by
          change p 1 + -(p 1 * x.1) = _
          ring, abs_mul, hy, one_mul, abs_of_pos (by linarith)]
      have hu : (p + e x) 0 * (1 - (p + e x) 0) = -(x.2 * (1 + x.2)) := by
        rw [h0]
        linear_combination (-(1 / 4) - x.2 - x.2 ^ 2) * hb
      have hI : (p + e x) 0 ∈ Icc 0 1 ↔ x.2 ≤ 0 := by
        rw [h0]
        rcases hx with h | h <;> rw [h] <;>
          exact ⟨fun h => by linarith [h.1, h.2], fun h => ⟨by linarith, by linarith⟩⟩
      have hE : (p + e x) 0 = 0 ∨ (p + e x) 0 = 1 ↔ x.2 = 0 := by
        rw [h0]
        rcases hx with h | h <;> rw [h] <;>
          refine ⟨fun h => h.elim (fun h => by linarith) fun h => by linarith, fun h => ?_⟩ <;>
          simp [h]
      change ((p + e x) 0 ∈ Icc 0 1 ∧ |(p + e x) 1| ≤ 1 - √((p + e x) 0 * (1 - (p + e x) 0)) ↔ _) ∧
        ((p + e x) 0 ∈ Icc 0 1 ∧ |(p + e x) 1| = 1 - √((p + e x) 0 * (1 - (p + e x) 0)) ↔ _) ∧
        (((p + e x) 0 = 0 ∨ (p + e x) 0 = 1) ∧ |(p + e x) 1| ≤ 1 ↔ _)
      rw [hI, hE, h1, hu]
      refine ⟨?_, ?_, ?_⟩
      · rw [sub_le_sub_iff_left, Real.sqrt_le_iff, mem_Icc, sub_le_iff_le_add, Real.sqrt_le_iff]
        constructor
        · rintro ⟨ht, hs, h⟩
          exact ⟨hs, ⟨by linarith, by nlinarith⟩, ht⟩
        · rintro ⟨hs, ⟨-, h⟩, ht⟩
          exact ⟨ht, hs, by nlinarith⟩
      · rw [sub_right_inj, eq_sub_iff_add_eq]
        constructor
        · rintro ⟨ht, h⟩
          have hq := Real.sq_sqrt (show 0 ≤ -(x.2 * (1 + x.2)) by nlinarith)
          rw [← h] at hq
          refine ⟨h ▸ Real.sqrt_nonneg _, ?_⟩
          rw [show 1 / 4 - x.1 ^ 2 = (x.2 + 1 / 2) ^ 2 by rw [hq]; ring, Real.sqrt_sq (by linarith)]
        · rintro ⟨hs, h⟩
          have hq := Real.sq_sqrt (show 0 ≤ 1 / 4 - x.1 ^ 2 by nlinarith)
          rw [← h] at hq
          refine ⟨by linarith [hf x.1], ?_⟩
          rw [show -(x.2 * (1 + x.2)) = x.1 ^ 2 by linarith, Real.sqrt_sq hs]
      · rw [sub_le_self_iff, and_comm]

end PlanarSurfaceBordism

namespace OrthoFramedArcs

/-- The stabilization of a 2-framed arc family to a `(k + 2)`-framed one: each framing path
`F(t) ∈ O(2)` becomes `1_k ⊕ F(t) ∈ O(k + 2)`, the `k` new normal directions first and fixed (for
`k = 1`, `OrthoFramedArcs.inflate`). The `(k + 2)`-framed loop bordism is `loopBordism.stabilize k`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §1.3, unnumbered.
Catalogue: qt-con-the-loop-bordism-s-serre-bordism. -/
def stabilize (k : ℕ) (A : OrthoFramedArcs (Fin 2)) : OrthoFramedArcs (Fin k ⊕ Fin 2) :=
  ⟨A.ι, fun i => ⟨fun s => ⟨fromBlocks 1 0 0 (A.frame i s), (mem_orthogonalGroup_iff _ _).2 (by
    rw [fromBlocks_transpose, fromBlocks_multiply, (mem_orthogonalGroup_iff _ _).1 (A.frame i s).2]
    simp only [transpose_one, mul_one, transpose_zero, Matrix.mul_zero, add_zero,
      Matrix.zero_mul, Matrix.mul_one, zero_add, fromBlocks_one])⟩,
    continuous_induced_rng.2 (continuous_const.matrix_fromBlocks continuous_const continuous_const
      (continuous_subtype_val.comp (A.frame i).continuous))⟩, A.kind⟩

/-- The loop (Serre) bordism `S : pt₊ → pt₊`: one interval, incoming at `t = 0` and outgoing at
`t = 1`, framed by one full clockwise turn, `-1 ∈ π₁(SO(2)) = ℤ` (counterclockwise positive).
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §1.3, unnumbered.
Catalogue: qt-con-the-loop-bordism-s-serre-bordism. -/
def loopBordism : OrthoFramedArcs (Fin 2) :=
  ⟨Unit, fun _ => rotationPath (-1), fun _ b => if b then .outgoing else .incoming⟩

/-- The inverse loop bordism `S⁻¹ : pt₊ → pt₊`: the framing of the interval rel its ends given by
`+1 ∈ π₁(SO(2)) = ℤ`, one full counterclockwise turn.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Remark 1.3.1.
Catalogue: qt-def-the-inverse-loop-bordism-s-1. -/
def inverseLoopBordism : OrthoFramedArcs (Fin 2) :=
  ⟨Unit, fun _ => rotationPath 1, fun _ b => if b then .outgoing else .incoming⟩

end OrthoFramedArcs

end Bordism
