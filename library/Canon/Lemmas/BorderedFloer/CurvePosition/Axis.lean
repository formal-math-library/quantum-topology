/-
Axes of primitive elements of the free group of the punctured torus.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Lorentz
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Group.Torsion
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Axes

A primitive element of the free group is either conjugate to the commutator of the generators or
its inverse, the loop round the puncture, or it moves a line of the Klein model along itself.  The
line is described by its unit normal, a multiple of an integral vector.  Integrality makes the
stabiliser of an axis cyclic and separates any two axes.

## Main definitions

* `BorderedFloer.CurvePosition.IsPrimitive`: no proper powers.
* `BorderedFloer.CurvePosition.IsPeripheral`: the loop round the puncture.
* `BorderedFloer.CurvePosition.Axis`: an axis with its parametrisation.

## Main results

* `BorderedFloer.CurvePosition.isPeripheral_or_nonempty_axis`: the dichotomy.
* `BorderedFloer.CurvePosition.Axis.eq_zpow_of_fix`: the stabiliser of an axis.
* `BorderedFloer.CurvePosition.Axis.one_le_gap`: two axes are apart.
-/

open Set Real

noncomputable section

namespace BorderedFloer.CurvePosition

/-- An element that is no proper power. -/
def IsPrimitive (W : FreeGroup (Fin 2)) : Prop :=
  ∀ g : FreeGroup (Fin 2), ∀ n : ℕ, 2 ≤ n → W ≠ g ^ n

/-- A primitive element is not neutral. -/
theorem IsPrimitive.ne_one {W : FreeGroup (Fin 2)} (h : IsPrimitive W) : W ≠ 1 := fun e =>
  h 1 2 le_rfl (by simp [e])

/-- Primitivity is invariant under conjugation. -/
theorem IsPrimitive.conj {W : FreeGroup (Fin 2)} (h : IsPrimitive W) (g : FreeGroup (Fin 2)) :
    IsPrimitive (g * W * g⁻¹) := fun a n hn e => h (g⁻¹ * a * g) n hn (by
  rw [show g⁻¹ * a * g = g⁻¹ * a * g⁻¹⁻¹ by rw [inv_inv], conj_pow, ← e]
  group)

/-- A primitive element is only a trivial power. -/
theorem IsPrimitive.natAbs_eq_one {W g : FreeGroup (Fin 2)} (h : IsPrimitive W) {n : ℤ}
    (e : W = g ^ n) : n.natAbs = 1 := by
  rcases n.natAbs_eq with hn | hn
  · rw [hn, zpow_natCast] at e
    by_contra hne
    rcases Nat.lt_or_ge n.natAbs 2 with h2 | h2
    · exact h.ne_one (by rw [e, show n.natAbs = 0 by omega, pow_zero])
    · exact h g _ h2 e
  · rw [hn, zpow_neg, zpow_natCast, ← inv_pow] at e
    by_contra hne
    rcases Nat.lt_or_ge n.natAbs 2 with h2 | h2
    · exact h.ne_one (by rw [e, show n.natAbs = 0 by omega, pow_zero])
    · exact h g⁻¹ _ h2 e

/-- The loop round the puncture. -/
def commutator₀ : FreeGroup (Fin 2) :=
  FreeGroup.mk [(0, true), (1, true), (0, false), (1, false)]

/-- The elements conjugate to the loop round the puncture or its inverse. -/
def IsPeripheral (W : FreeGroup (Fin 2)) : Prop :=
  ∃ g, W = g * commutator₀ * g⁻¹ ∨ W = g * commutator₀⁻¹ * g⁻¹

/-- The vertex of the square fixed by the loop round the puncture. -/
def corner₀ : Space :=
  (1, 1, 1)

/-- An axis of `W`: orthonormal vectors of which the normal is a multiple of an integral vector,
and the translation length. -/
structure Axis (W : FreeGroup (Fin 2)) where
  /-- The unit normal. -/
  e : Space
  /-- A unit timelike vector on the axis. -/
  f : Space
  /-- The unit direction of the axis at that vector. -/
  h : Space
  /-- The translation length. -/
  ℓ : ℝ
  /-- The integral normal. -/
  N : Space
  /-- The size of the integral normal. -/
  size : ℝ
  form_ee : form e e = -1
  form_ff : form f f = 1
  form_hh : form h h = -1
  form_ef : form e f = 0
  form_eh : form e h = 0
  form_fh : form f h = 0
  timelike_f : Timelike f
  cr_ef : cr e f = √2 • h
  ℓ_ne : ℓ ≠ 0
  boost_e : boost W e = e
  boost_f : boost W f = cosh ℓ • f + sinh ℓ • h
  boost_h : boost W h = sinh ℓ • f + cosh ℓ • h
  integral : IsIntegral N
  size_pos : 0 < size
  N_eq : N = size • e

/-! ### Identities of the cross product -/

/-- The cross product of a vector with a cross product. -/
theorem cr_cr (x y z : Space) :
    cr (cr x y) z = (2 * form x z) • y - (2 * form y z) • x := by
  simp [cr, form, Prod.ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The cross product is orthogonal to its first factor. -/
theorem form_cr_left (x y : Space) : form (cr x y) x = 0 := by simp [cr, form]; ring

/-- The cross product is orthogonal to its second factor. -/
theorem form_cr_right (x y : Space) : form (cr x y) y = 0 := by simp [cr, form]; ring

/-- The square of a cross product. -/
theorem form_cr_self (x y : Space) :
    form (cr x y) (cr x y) = 2 * (form x x * form y y - form x y ^ 2) := by
  simp [cr, form]; ring

/-- The cross product is linear in the second factor. -/
theorem cr_add_smul (x y z : Space) (a b : ℝ) :
    cr x (a • y + b • z) = a • cr x y + b • cr x z := by
  simp [cr, Prod.ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The cross product is antisymmetric. -/
theorem cr_comm (x y : Space) : cr x y = -cr y x := by
  simp [cr, Prod.ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The cross product is linear in the first factor. -/
theorem cr_smul_left (a : ℝ) (x y : Space) : cr (a • x) y = a • cr x y := by
  simp [cr, Prod.ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The cross product respects differences in the first factor. -/
theorem cr_sub_left (x y z : Space) : cr (x - y) z = cr x z - cr y z := by
  simp [cr, Prod.ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Only zero has zero cross product with every vector. -/
theorem eq_zero_of_cr_eq_zero {x : Space} (h : ∀ z, cr x z = 0) : x = 0 := by
  have h1 := h (1, 0, 0)
  have h2 := h (0, 1, 0)
  simp [cr] at h1 h2
  exact Prod.ext h2.2 (Prod.ext h1.2 h1.1)

/-! ### Frames -/

namespace Axis

variable {W : FreeGroup (Fin 2)} (A : Axis W)

/-- A vector orthogonal to the frame is zero. -/
theorem eq_zero {z : Space} (he : form A.e z = 0) (hf : form A.f z = 0) (hh : form A.h z = 0) :
    z = 0 := by
  have h1 : cr (cr A.e A.f) z = 0 := by simp [cr_cr, he, hf]
  rw [A.cr_ef, cr_smul_left, smul_eq_zero] at h1
  have h1 := h1.resolve_left (by positivity)
  have h2 := cr_cr A.h z A.h
  rw [h1, form_comm z A.h, hh, A.form_hh] at h2
  simp [cr] at h2
  exact (smul_eq_zero.1 (neg_eq_zero.1 (show -((2 : ℝ) • z) = 0 from h2.symm))).resolve_left
    two_ne_zero

/-- The coordinates of a vector in the frame. -/
theorem decompose (x : Space) :
    x = form x A.f • A.f - form x A.h • A.h - form x A.e • A.e := by
  refine eq_of_sub_eq_zero (A.eq_zero ?_ ?_ ?_) <;>
    simp [form_sub_right, form_smul_right, A.form_ee, A.form_ff, A.form_hh, A.form_ef, A.form_eh,
      A.form_fh, form_comm A.f A.e, form_comm A.h A.e, form_comm A.h A.f, form_comm x]

/-- The coordinates compute the form. -/
theorem form_eq (x y : Space) :
    form x y = form x A.f * form y A.f - form x A.h * form y A.h - form x A.e * form y A.e := by
  conv_lhs => rw [A.decompose x]
  simp [form_sub_left, form_smul_left, form_comm A.f y, form_comm A.h y, form_comm A.e y]

/-- A transformation is determined by the frame. -/
theorem boost_eq {g g' : FreeGroup (Fin 2)} (he : boost g A.e = boost g' A.e)
    (hf : boost g A.f = boost g' A.f) (hh : boost g A.h = boost g' A.h) : g = g' :=
  boost_injective (LinearEquiv.ext fun x => by
    rw [A.decompose x]
    simp only [map_sub, map_smul, he, hf, hh])

/-- The point of the axis at the time `t`. -/
def pt (t : ℝ) : Space :=
  cosh (A.ℓ * t) • A.f + sinh (A.ℓ * t) • A.h

/-- The point at time zero. -/
theorem pt_zero : A.pt 0 = A.f := by simp [pt]

/-- The axis is orthogonal to its normal. -/
theorem form_pt_e (t : ℝ) : form (A.pt t) A.e = 0 := by
  simp [pt, form_add_left, form_smul_left, form_comm A.f A.e, form_comm A.h A.e, A.form_ef,
    A.form_eh]

/-- The points of the axis are unit vectors. -/
theorem form_pt_pt (t : ℝ) : form (A.pt t) (A.pt t) = 1 := by
  simp [pt, form_add_left, form_smul_left, form_add_right, form_smul_right, A.form_ff, A.form_hh,
    A.form_fh, form_comm A.h A.f]
  nlinarith [cosh_sq_sub_sinh_sq (A.ℓ * t)]

/-- `W` moves the axis one period along itself. -/
theorem boost_pt (t : ℝ) : boost W (A.pt t) = A.pt (t + 1) := by
  simp only [pt, map_add, map_smul, A.boost_f, A.boost_h, mul_add, mul_one, cosh_add, sinh_add]
  module

/-- The powers of `W` fix the normal and move the axis by whole periods. -/
theorem boost_zpow (n : ℤ) :
    boost (W ^ n) A.e = A.e ∧ ∀ t, boost (W ^ n) (A.pt t) = A.pt (t + n) := by
  have hinv : boost W⁻¹ A.e = A.e := by conv_lhs => rw [← A.boost_e, boost_inv_boost]
  have hinv' : ∀ t, boost W⁻¹ (A.pt t) = A.pt (t - 1) := fun t => by
    conv_lhs => rw [show t = t - 1 + 1 by ring, ← A.boost_pt, boost_inv_boost]
  induction n with
  | zero => simp
  | succ k ih =>
    refine ⟨by rw [zpow_add_one, boost_mul_apply, A.boost_e, ih.1], fun t => ?_⟩
    rw [zpow_add_one, boost_mul_apply, A.boost_pt, ih.2]
    push_cast
    congr 1
    ring
  | pred k ih =>
    refine ⟨by rw [zpow_sub_one, boost_mul_apply, hinv, ih.1], fun t => ?_⟩
    rw [zpow_sub_one, boost_mul_apply, hinv', ih.2]
    push_cast
    congr 1
    ring

/-- The axis meets every time once. -/
theorem pt_injective : Function.Injective A.pt := fun s t e => by
  have h1 := congrArg (fun x => form x A.h) e
  simp [pt, form_add_left, form_smul_left, A.form_fh, A.form_hh, A.ℓ_ne] at h1
  exact h1

/-- The points of the axis are timelike. -/
theorem timelike_pt (t : ℝ) : Timelike (A.pt t) := by
  refine ⟨?_, by rw [A.form_pt_pt]; exact one_pos⟩
  have hf := A.timelike_f.1
  have h2 := A.form_hh
  have h1 := A.form_ff
  have h0 := A.form_fh
  simp only [form] at h0 h1 h2
  have hlt : A.h.1 ^ 2 < A.f.1 ^ 2 := by
    have key : (2 * A.f.1 * A.h.1) ^ 2 ≤
        (2 * A.f.1 ^ 2 - 1) * (2 * A.h.1 ^ 2 + 1) := by
      rw [show 2 * A.f.1 * A.h.1 = A.f.2.1 * A.h.2.1 + A.f.2.2 * A.h.2.2 by linarith,
        show 2 * A.f.1 ^ 2 - 1 = A.f.2.1 ^ 2 + A.f.2.2 ^ 2 by linarith,
        show 2 * A.h.1 ^ 2 + 1 = A.h.2.1 ^ 2 + A.h.2.2 ^ 2 by linarith]
      nlinarith [sq_nonneg (A.f.2.1 * A.h.2.2 - A.f.2.2 * A.h.2.1)]
    linarith
  have habs : |A.h.1| < A.f.1 := abs_lt_of_sq_lt_sq hlt hf.le
  have hs : |sinh (A.ℓ * t)| < cosh (A.ℓ * t) := by
    rw [abs_sinh]
    exact lt_of_lt_of_eq (sinh_lt_cosh _) (cosh_abs _)
  simp [pt]
  nlinarith [abs_mul (sinh (A.ℓ * t)) A.h.1, neg_abs_le (sinh (A.ℓ * t) * A.h.1),
    abs_nonneg A.h.1, abs_nonneg (sinh (A.ℓ * t)), cosh_pos (A.ℓ * t)]

/-- A transformation that fixes or reverses the normal acts on the axis by a shift or by a
reflection. -/
theorem exists_boost {g : FreeGroup (Fin 2)} {σ : ℝ} (hσ : σ * σ = 1)
    (hg : boost g A.e = σ • A.e) :
    ∃ a b : ℝ, a = √(1 + b ^ 2) ∧ boost g A.f = a • A.f + b • A.h ∧
      boost g A.h = (σ * b) • A.f + (σ * a) • A.h := by
  set F := boost g A.f
  have hFe : form F A.e = 0 := by
    have h0 := form_boost g A.f A.e
    rw [hg, form_smul_right, form_comm A.f A.e, A.form_ef] at h0
    exact (mul_eq_zero.1 h0).resolve_left fun hc => by simp [hc] at hσ
  have hF := A.decompose F
  rw [hFe, zero_smul, sub_zero] at hF
  have ht := timelike_boost g A.timelike_f
  have ha : 0 < form F A.f := by
    obtain ⟨c, hc, hle⟩ := exists_pos_mul_fst_le A.timelike_f
    exact lt_of_lt_of_le (mul_pos hc ht.1) (hle F ⟨ht.1, ht.2.le⟩)
  have h1 := A.form_eq F F
  rw [form_boost, A.form_ff, hFe] at h1
  refine ⟨form F A.f, -form F A.h, ?_, ?_, ?_⟩
  · rw [eq_comm, sqrt_eq_iff_eq_sq (by positivity) ha.le]
    linarith
  · rw [neg_smul, ← sub_eq_add_neg]
    exact hF
  · have h2 := cr_boost g A.e A.f
    rw [A.cr_ef, map_smul, hg, cr_smul_left] at h2
    change σ • cr A.e F = √2 • boost g A.h at h2
    rw [hF, sub_eq_add_neg, ← neg_smul, cr_add_smul, A.cr_ef] at h2
    have h3 : cr A.e A.h = √2 • A.f := by
      have h4 := cr_cr A.e A.f A.e
      rw [A.cr_ef, A.form_ee, form_comm A.f A.e, A.form_ef, cr_smul_left, cr_comm] at h4
      simp only [mul_zero, zero_smul, sub_zero, smul_neg] at h4
      have h5 : √2 • cr A.e A.h = (2 : ℝ) • A.f := by
        calc √2 • cr A.e A.h = -((2 * -1 : ℝ) • A.f) := by rw [← h4, neg_neg]
          _ = (2 : ℝ) • A.f := by rw [← neg_smul]; norm_num
      have h6 := congrArg (fun z => (√2)⁻¹ • z) h5
      simp only [smul_smul, inv_mul_cancel₀ (show √2 ≠ 0 by positivity), one_smul] at h6
      rw [h6]
      congr 1
      field_simp
      norm_num
    rw [h3] at h2
    refine smul_right_injective Space (show √2 ≠ 0 by positivity) ?_
    simp only
    rw [← h2]
    module

/-- A shift along the axis moves the direction accordingly. -/
theorem boost_h_of_shift {g : FreeGroup (Fin 2)} {τ : ℝ}
    (hτ : ∀ t, boost g (A.pt t) = A.pt (t + τ)) :
    boost g A.h = sinh (A.ℓ * τ) • A.f + cosh (A.ℓ * τ) • A.h := by
  have hf : boost g A.f = A.pt τ := by rw [← A.pt_zero, hτ, zero_add]
  have h1 := hτ (1 / A.ℓ)
  simp only [pt, map_add, map_smul, hf, mul_add, mul_one_div_cancel A.ℓ_ne, cosh_add,
    sinh_add] at h1
  refine smul_right_injective Space (sinh_ne_zero.2 (one_ne_zero' ℝ)) ?_
  simp only
  linear_combination (norm := module) h1

/-- A transformation fixing the normal shifts the axis. -/
theorem exists_shift {g : FreeGroup (Fin 2)} (hg : boost g A.e = A.e) :
    ∃ τ : ℝ, ∀ t, boost g (A.pt t) = A.pt (t + τ) := by
  obtain ⟨a, b, ha, hf, hh⟩ := A.exists_boost (σ := 1) (by norm_num) (by rw [hg, one_smul])
  refine ⟨arsinh b / A.ℓ, fun t => ?_⟩
  rw [one_mul, one_mul] at hh
  simp only [pt, map_add, map_smul, hf, hh, mul_add, mul_div_cancel₀ _ A.ℓ_ne, cosh_add, sinh_add,
    cosh_arsinh, sinh_arsinh, ← ha]
  module

/-- Transformations fixing the normal with the same shift agree. -/
theorem eq_of_shift {g g' : FreeGroup (Fin 2)} (hg : boost g A.e = A.e) (hg' : boost g' A.e = A.e)
    {τ : ℝ} (h : ∀ t, boost g (A.pt t) = A.pt (t + τ))
    (h' : ∀ t, boost g' (A.pt t) = A.pt (t + τ)) : g = g' := by
  refine A.boost_eq (hg.trans hg'.symm) ?_ ?_
  · rw [← A.pt_zero, h, h']
  · have h1 := (h (1 / A.ℓ)).trans (h' (1 / A.ℓ)).symm
    have h0 := (h 0).trans (h' 0).symm
    rw [A.pt_zero] at h0
    simp only [pt, map_add, map_smul, h0, mul_one_div_cancel A.ℓ_ne, add_right_inj] at h1
    exact smul_right_injective Space (sinh_ne_zero.2 one_ne_zero) h1

/-- A transformation does not reverse the normal. -/
theorem boost_e_ne_neg (g : FreeGroup (Fin 2)) : boost g A.e ≠ -A.e := by
  intro hg
  obtain ⟨a, b, ha, hf, hh⟩ := A.exists_boost (σ := -1) (by norm_num) (by rw [hg, neg_one_smul])
  have hab : a * a = 1 + b ^ 2 := by rw [ha, mul_self_sqrt (by positivity)]
  have h2 : g * g = 1 := by
    refine A.boost_eq ?_ ?_ ?_ <;> rw [boost_mul_apply, boost_one_apply]
    · rw [hg, map_neg, hg, neg_neg]
    · rw [hf, map_add, map_smul, map_smul, hf, hh]
      simp only [smul_add, smul_smul]
      match_scalars <;> nlinarith
    · rw [hh, map_add, map_smul, map_smul, hf, hh]
      simp only [smul_add, smul_smul]
      match_scalars <;> nlinarith
  have hg1 : g = 1 := (pow_eq_one_iff_left (two_ne_zero (α := ℕ))).1 (by rw [pow_two, h2])
  rw [hg1, boost_one_apply] at hg
  have := congrArg (fun x => form x A.e) hg
  rw [show -A.e = (-1 : ℝ) • A.e by simp, form_smul_left, A.form_ee] at this
  norm_num at this

/-- The stabiliser of the axis of a primitive element consists of its powers. -/
theorem eq_zpow_of_fix (hW : IsPrimitive W) {g : FreeGroup (Fin 2)}
    (hg : boost g A.e = A.e ∨ boost g A.e = -A.e) : ∃ n : ℤ, g = W ^ n := by
  have hg := hg.resolve_right (A.boost_e_ne_neg g)
  choose τ hτ using fun (g : {g : FreeGroup (Fin 2) // boost g A.e = A.e}) => A.exists_shift g.2
  have hτeq : ∀ g s, (∀ t, boost g.1 (A.pt t) = A.pt (t + s)) → τ g = s := fun g s hs => by
    have := A.pt_injective ((hτ g 0).symm.trans (hs 0))
    linarith
  let Wf : {g : FreeGroup (Fin 2) // boost g A.e = A.e} := ⟨W, A.boost_e⟩
  have hτW : τ Wf = 1 := hτeq Wf 1 A.boost_pt
  set S : Set {g : FreeGroup (Fin 2) // boost g A.e = A.e} := {g | 0 < τ g ∧ τ g ≤ 1}
  have hS : S.Finite := by
    set C := |form origin A.f| * cosh A.ℓ * (|A.f.1| + |A.h.1|) +
      |form origin A.h| * cosh A.ℓ * (|A.f.1| + |A.h.1|) + |form origin A.e| * |A.e.1|
    refine Set.Finite.of_finite_image ((finite_fst_le C).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨g, ⟨hg0, hg1⟩, rfl⟩
    have hfg : boost g.1 A.f = A.pt (τ g) := by rw [← A.pt_zero, hτ, zero_add]
    have hhg : boost g.1 A.h = sinh (A.ℓ * τ g) • A.f + cosh (A.ℓ * τ g) • A.h := by
      exact A.boost_h_of_shift (hτ g)
    have hgo : boost g.1 origin = form origin A.f • boost g.1 A.f -
        form origin A.h • boost g.1 A.h - form origin A.e • A.e := by
      conv_lhs => rw [A.decompose origin]
      simp [g.2]
    show (boost g.1 origin).1 ≤ C
    rw [hgo, hfg, hhg]
    have hc : cosh (A.ℓ * τ g) ≤ cosh A.ℓ := by
      rw [cosh_le_cosh, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_pos hg0]; exact hg1)
    have hs : |sinh (A.ℓ * τ g)| ≤ cosh A.ℓ := by
      rw [abs_sinh]
      exact ((sinh_lt_cosh _).le.trans_eq (cosh_abs _)).trans hc
    have hc' : |cosh (A.ℓ * τ g)| ≤ cosh A.ℓ := by rwa [abs_of_pos (cosh_pos _)]
    simp only [pt, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    refine (le_abs_self _).trans ?_
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, mul_assoc |form origin A.f|]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      rw [abs_mul, abs_mul, mul_add]
      gcongr
    · rw [abs_mul, mul_assoc |form origin A.h|]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      rw [abs_mul, abs_mul, mul_add]
      gcongr
    · rw [abs_mul]
  obtain ⟨g₀, ⟨h0pos, h0le⟩, hmin⟩ :=
    Set.exists_min_image S τ hS ⟨Wf, ⟨hτW.symm ▸ one_pos, hτW.le⟩⟩
  have hfix : ∀ n : ℤ, boost (g₀.1 ^ n) A.e = A.e ∧
      ∀ t, boost (g₀.1 ^ n) (A.pt t) = A.pt (t + n * τ g₀) := by
    have hi : boost g₀.1⁻¹ A.e = A.e := by
      have := congrArg (boost g₀.1⁻¹) g₀.2
      rwa [boost_inv_boost, eq_comm] at this
    have hi' : ∀ t, boost g₀.1⁻¹ (A.pt t) = A.pt (t - τ g₀) := fun t => by
      conv_lhs => rw [show t = t - τ g₀ + τ g₀ by ring, ← hτ g₀, boost_inv_boost]
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      refine ⟨by rw [zpow_add_one, boost_mul_apply, g₀.2, ih.1], fun t => ?_⟩
      rw [zpow_add_one, boost_mul_apply, hτ, ih.2]
      push_cast
      congr 1
      ring
    | pred k ih =>
      refine ⟨by rw [zpow_sub_one, boost_mul_apply, hi, ih.1], fun t => ?_⟩
      rw [zpow_sub_one, boost_mul_apply, hi', ih.2]
      push_cast
      congr 1
      ring
  have hall : ∀ g : {g : FreeGroup (Fin 2) // boost g A.e = A.e}, ∃ n : ℤ, g.1 = g₀.1 ^ n := by
    intro g
    set n := ⌊τ g / τ g₀⌋
    have hge : boost (g₀.1 ^ (-n) * g.1) A.e = A.e := by
      rw [boost_mul_apply, g.2, (hfix (-n)).1]
    set k : {g : FreeGroup (Fin 2) // boost g A.e = A.e} := ⟨_, hge⟩
    have hk : τ k = τ g - n * τ g₀ := hτeq k _ fun t => by
      show boost (g₀.1 ^ (-n) * g.1) (A.pt t) = _
      rw [boost_mul_apply, hτ, (hfix (-n)).2]
      push_cast
      congr 1
      ring
    have h1 : 0 ≤ τ k := by
      rw [hk, sub_nonneg, ← le_div_iff₀ h0pos]
      exact Int.floor_le _
    have h2 : τ k < τ g₀ := by
      rw [hk, sub_lt_iff_lt_add, ← one_add_mul, ← div_lt_iff₀ h0pos, add_comm]
      exact Int.lt_floor_add_one _
    have h3 : τ k = 0 := le_antisymm (not_lt.1 fun hc =>
      (hmin k ⟨hc, h2.le.trans h0le⟩).not_gt h2) h1
    have h4 : k.1 = 1 := A.eq_of_shift hge (by simp) (τ := 0) (h3 ▸ hτ k) (by simp)
    exact ⟨n, by rwa [show k.1 = g₀.1 ^ (-n) * g.1 from rfl, zpow_neg, inv_mul_eq_one,
      eq_comm] at h4⟩
  obtain ⟨m, hm⟩ := hall Wf
  obtain ⟨n, hn⟩ := hall ⟨g, hg⟩
  rcases Int.natAbs_eq_iff.1 (hW.natAbs_eq_one hm) with h | h <;> subst h
  · exact ⟨n, by rw [show W = g₀.1 from hm.trans (zpow_one _)]; exact hn⟩
  · refine ⟨-n, ?_⟩
    rw [show W = g₀.1⁻¹ from hm.trans (zpow_neg_one _), inv_zpow, ← zpow_neg, neg_neg]
    exact hn

/-- An integral null vector orthogonal to the normal vanishes. -/
theorem eq_zero_of_null {v : Space} (hv : IsIntegral v) (he : form v A.e = 0)
    (h0 : form v v = 0) : v = 0 := by
  have hd := A.decompose v
  rw [he, zero_smul, sub_zero] at hd
  have h1 := A.form_eq v v
  rw [he, h0] at h1
  set x := form v A.f
  set y := form v A.h
  by_contra hne
  have hx : x ≠ 0 := fun hc => by
    have hy : y = 0 := by rw [hc] at h1; nlinarith
    exact hne (by rw [hd, hc, hy]; simp)
  obtain ⟨σ, hσ, hyx⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ y = σ * x := by
    rcases mul_self_eq_mul_self_iff.1 (show y * y = x * x by nlinarith) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  have hn : ∀ n : ℤ, boost (W ^ n) v = exp (-σ * A.ℓ * n) • v := by
    intro n
    obtain ⟨-, hn⟩ := A.boost_zpow n
    have hf : boost (W ^ n) A.f = A.pt n := by rw [← A.pt_zero, hn, zero_add]
    have hh : boost (W ^ n) A.h = sinh (A.ℓ * n) • A.f + cosh (A.ℓ * n) • A.h := by
      exact A.boost_h_of_shift hn
    rw [hd, hyx, map_sub, map_smul, map_smul, hf, hh, pt,
      show -σ * A.ℓ * n = -σ * (A.ℓ * n) by ring]
    rcases hσ with rfl | rfl
    · rw [neg_one_mul, ← cosh_sub_sinh]
      module
    · rw [neg_neg, one_mul, ← cosh_add_sinh]
      module
  have hv1 : v.1 ≠ 0 := fun hc => by
    simp only [form, hc] at h0
    exact hne (Prod.ext hc (Prod.ext (mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg v.2.2]))
      (mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg v.2.1]))))
  obtain ⟨n, hn'⟩ : ∃ n : ℤ, exp (-σ * A.ℓ * n) * |v.1| < 1 := by
    have hc : -σ * A.ℓ ≠ 0 := by rcases hσ with rfl | rfl <;> simp [A.ℓ_ne]
    obtain ⟨N, hN⟩ := exists_nat_gt (|(log |v.1|)| / |(-σ * A.ℓ)|)
    have hN' : |(log |v.1|)| < |(-σ * A.ℓ)| * N := by
      rwa [div_lt_iff₀ (abs_pos.2 hc), mul_comm] at hN
    have key : ∀ n : ℤ, (-σ * A.ℓ) * n = -(|(-σ * A.ℓ)| * N) →
        exp (-σ * A.ℓ * n) * |v.1| < 1 := fun n hn => by
      rw [← exp_log (abs_pos.2 hv1), ← exp_add, exp_lt_one_iff, hn]
      linarith [le_abs_self (log |v.1|)]
    rcases lt_or_gt_of_ne hc with h | h
    · exact ⟨N, key N (by rw [abs_of_neg h]; push_cast; ring)⟩
    · exact ⟨-N, key (-N) (by rw [abs_of_pos h]; push_cast; ring)⟩
  obtain ⟨a, b, c, habc⟩ := isIntegral_boost (W ^ n) hv
  rw [hn] at habc
  have ha : exp (-σ * A.ℓ * n) * v.1 = a := congrArg Prod.fst habc
  rw [← abs_of_pos (exp_pos (-σ * A.ℓ * n)), ← abs_mul, ha] at hn'
  have ha0 : a = 0 := by
    have : |a| < 1 := by exact_mod_cast hn'
    exact Int.abs_lt_one_iff.1 this
  rw [ha0, Int.cast_zero, mul_eq_zero] at ha
  exact hv1 (ha.resolve_left (exp_ne_zero _))

/-- The form of two integral vectors is an integer. -/
theorem _root_.BorderedFloer.CurvePosition.IsIntegral.exists_form {x y : Space}
    (hx : IsIntegral x) (hy : IsIntegral y) : ∃ K : ℤ, form x y = K := by
  obtain ⟨a, b, c, rfl⟩ := hx
  obtain ⟨a', b', c', rfl⟩ := hy
  exact ⟨2 * a * a' - b * b' - c * c', by simp [form]⟩

/-- A translate of another axis is equal to the axis or has product with it apart from one. -/
theorem one_le_gap {W' : FreeGroup (Fin 2)} (A' : Axis W') (g : FreeGroup (Fin 2)) :
    (boost g A'.e = A.e ∨ boost g A'.e = -A.e) ∨
      1 ≤ (A.size * A'.size) ^ 2 * |form A.e (boost g A'.e) ^ 2 - 1| := by
  set m := boost g A'.e
  set K := A.size * A'.size * form A.e m
  have hK : form A.N (boost g A'.N) = K := by
    rw [A.N_eq, A'.N_eq, map_smul, form_smul_left, form_smul_right]
    ring
  have hD : form A.N A.N = -A.size ^ 2 := by
    rw [A.N_eq, form_smul_left, form_smul_right, A.form_ee]
    ring
  have hD' : form A'.N A'.N = -A'.size ^ 2 := by
    rw [A'.N_eq, form_smul_left, form_smul_right, A'.form_ee]
    ring
  obtain ⟨k, hk⟩ := A.integral.exists_form (isIntegral_boost g A'.integral)
  obtain ⟨d, hd⟩ := A.integral.exists_form A.integral
  obtain ⟨d', hd'⟩ := A'.integral.exists_form A'.integral
  by_cases hz : k ^ 2 - d * d' = 0
  · left
    have hγ : form A.e m ^ 2 = 1 := by
      have h1 : K ^ 2 = A.size ^ 2 * A'.size ^ 2 := by
        have : (k : ℝ) ^ 2 - d * d' = 0 := by exact_mod_cast hz
        rw [← hk, ← hd, ← hd', hK, hD, hD'] at this
        linarith
      have h2 : (A.size * A'.size) ^ 2 * form A.e m ^ 2 = (A.size * A'.size) ^ 2 * 1 := by
        rw [← mul_pow, mul_one, h1]
        ring
      exact mul_left_cancel₀ (pow_ne_zero 2 (mul_pos A.size_pos A'.size_pos).ne') h2
    set v := (k : ℝ) • A.N + (A.size ^ 2) • boost g A'.N
    have hmm : form m m = -1 := (form_boost g _ _).trans A'.form_ee
    have hv0 : v = 0 := by
      refine A.eq_zero_of_null ?_ ?_ ?_
      · obtain ⟨a, b, c, h1⟩ := A.integral
        obtain ⟨a', b', c', h2⟩ := isIntegral_boost g A'.integral
        have hs : A.size ^ 2 = ((-d : ℤ) : ℝ) := by push_cast; rw [← hd, hD, neg_neg]
        exact ⟨k * a - d * a', k * b - d * b', k * c - d * c', by
          simp [v, h1, h2, hs]; ring_nf; trivial⟩
      · have : form v (A.size • A.e) = 0 := by
          rw [← A.N_eq, form_add_left, form_smul_left, form_smul_left, hD, form_comm _ A.N, hk]
          ring
        rw [form_smul_right] at this
        exact (mul_eq_zero.1 this).resolve_left A.size_pos.ne'
      · simp only [v, form_add_left, form_add_right, form_smul_left, form_smul_right, hD,
          form_boost, hD', form_comm _ A.N, hk]
        have : (k : ℝ) ^ 2 = A.size ^ 2 * A'.size ^ 2 := by
          rw [← hk, hK, mul_pow, mul_pow, hγ, mul_one]
        linear_combination A.size ^ 2 * this
    have hm : m = (-form A.e m) • A.e := by
      have h1 : v = (A.size ^ 2 * A'.size) • (form A.e m • A.e + m) := by
        show (k : ℝ) • A.N + (A.size ^ 2) • boost g A'.N = _
        rw [show (k : ℝ) = K from hk.symm.trans hK]
        simp only [K, m, A.N_eq, A'.N_eq, map_smul]
        module
      rw [hv0, eq_comm, smul_eq_zero] at h1
      have h2 := h1.resolve_left (mul_pos (pow_pos A.size_pos 2) A'.size_pos).ne'
      rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
      exact h2
    rcases sq_eq_one_iff.1 hγ with h | h
    · exact Or.inr (by rw [hm, h, neg_one_smul])
    · exact Or.inl (by rw [hm, h, neg_neg, one_smul])
  · right
    have h1 : (1 : ℝ) ≤ |(k : ℝ) ^ 2 - d * d'| := by exact_mod_cast Int.one_le_abs hz
    rw [← hk, ← hd, ← hd', hK, hD, hD'] at h1
    calc (1 : ℝ) ≤ |K ^ 2 - -A.size ^ 2 * -A'.size ^ 2| := h1
      _ = |(A.size * A'.size) ^ 2 * (form A.e m ^ 2 - 1)| := by congr 1; ring
      _ = _ := by rw [abs_mul, abs_of_nonneg (sq_nonneg (A.size * A'.size))]

/-- Axes in common come from conjugate elements, one possibly inverted. -/
theorem eq_conj_of_boost_e {W' : FreeGroup (Fin 2)} (A' : Axis W') (hW : IsPrimitive W)
    (hW' : IsPrimitive W') {g : FreeGroup (Fin 2)}
    (h : boost g A'.e = A.e ∨ boost g A'.e = -A.e) :
    W = g * W' * g⁻¹ ∨ W = g * W'⁻¹ * g⁻¹ := by
  obtain ⟨σ, hσ, hge⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ boost g A'.e = σ • A.e := by
    rcases h with h | h
    · exact ⟨1, by norm_num, by rw [h, one_smul]⟩
    · exact ⟨-1, by norm_num, by rw [h, neg_one_smul]⟩
  have hge' : boost g⁻¹ A.e = σ • A'.e := by
    have := congrArg (boost g⁻¹) hge
    rw [boost_inv_boost, map_smul] at this
    rw [this, smul_smul, hσ, one_smul]
  obtain ⟨n, hn⟩ := A.eq_zpow_of_fix hW (g := g * W' * g⁻¹) (Or.inl (by
    rw [boost_mul_apply, boost_mul_apply, hge', map_smul, map_smul, A'.boost_e, hge, smul_smul, hσ,
      one_smul]))
  rcases Int.natAbs_eq_iff.1 ((hW'.conj g).natAbs_eq_one hn) with h | h <;> subst h
  · exact Or.inl (by rw [hn]; simp)
  · refine Or.inr ?_
    have h2 := congrArg (·⁻¹) hn
    simp [mul_assoc] at h2
    rw [← h2, mul_assoc]

/-- A vector fixed by a nontrivial power of `W` lies along the normal. -/
theorem eq_smul_of_fix {n : ℤ} (hn : n ≠ 0) {v : Space} (hv : boost (W ^ n) v = v) :
    v = (-form v A.e) • A.e := by
  obtain ⟨he, hp⟩ := A.boost_zpow n
  have hf : boost (W ^ n) A.f = A.pt n := by rw [← A.pt_zero, hp, zero_add]
  have hh : boost (W ^ n) A.h = sinh (A.ℓ * n) • A.f + cosh (A.ℓ * n) • A.h := by
    exact A.boost_h_of_shift hp
  have hc : 1 < cosh (A.ℓ * n) := one_lt_cosh.2 (mul_ne_zero A.ℓ_ne (Int.cast_ne_zero.2 hn))
  have e1 := form_boost (W ^ n) v A.f
  rw [hv, hf] at e1
  have e2 := form_boost (W ^ n) v A.h
  rw [hv, hh] at e2
  simp only [pt, form_add_right, form_smul_right] at e1 e2
  have hz := cosh_sq_sub_sinh_sq (A.ℓ * n)
  set x := form v A.f
  set y := form v A.h
  set c := cosh (A.ℓ * n)
  set s := sinh (A.ℓ * n)
  have hy : y * (c - 1) = 0 := by
    linear_combination (-(1 / 2) * (c - 1)) * e2 + (1 / 2) * s * e1 + (1 / 2) * y * hz
  have hy' : y = 0 := (mul_eq_zero.1 hy).resolve_right (by linarith)
  rw [hy'] at e1
  have hx' : x = 0 := (mul_eq_zero.1 (show x * (c - 1) = 0 by linarith)).resolve_right (by linarith)
  conv_lhs => rw [A.decompose v]
  simp [x, y, hx', hy', neg_smul, sub_eq_add_neg]

end Axis

/-! ### The dichotomy -/

/-- A causal vector of the closed square is sent beyond the side of the first letter. -/
theorem sideForm_boost_nonneg_of_causal {x : Space} (hx : Causal x)
    (hsq : ∀ s, sideForm s x ≤ 0) : ∀ (L : List (Fin 2 × Bool)) (s : Fin 2 × Bool),
      FreeGroup.IsReduced (s :: L) → 0 ≤ sideForm s (boost (FreeGroup.mk (s :: L)) x)
  | [], s, _ => by
    rw [boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply, sideForm_letterBoost]
    exact neg_nonneg.2 (hsq _)
  | s' :: L, s, hr => by
    have hred := FreeGroup.isReduced_cons_cons.1 hr
    have h1 := sideForm_boost_nonneg_of_causal hx hsq L s' hred.2
    have hne : s' ≠ (s.1, !s.2) := fun e => by
      have := hred.1 (by rw [e])
      rw [e] at this
      simp at this
    rw [boost_mk_cons, sideForm_letterBoost, neg_nonneg]
    by_contra hc
    rw [not_le] at hc
    exact hc.ne'
      (vertex_of_sideForm_nonneg (causal_boost _ hx) hne h1 hc.le).2.1

/-- The stabiliser of a vertex of the square consists of powers of the commutator. -/
theorem eq_zpow_of_fix_corner (g : FreeGroup (Fin 2)) (hg : boost g corner₀ = corner₀) :
    ∃ n : ℤ, g = commutator₀ ^ n := by
  suffices h : ∀ (k : ℕ) (L : List (Fin 2 × Bool)), L.length ≤ k → FreeGroup.IsReduced L →
      boost (FreeGroup.mk L) corner₀ = corner₀ → ∃ n : ℤ, FreeGroup.mk L = commutator₀ ^ n by
    obtain ⟨n, hn⟩ := h _ g.toWord le_rfl FreeGroup.isReduced_toWord (by rwa [FreeGroup.mk_toWord])
    exact ⟨n, by rwa [FreeGroup.mk_toWord] at hn⟩
  have hc : Causal corner₀ := by norm_num [Causal, corner₀, form]
  have hsq : ∀ s, sideForm s corner₀ ≤ 0 := fun s => by
    rcases letter_cases s with rfl | rfl | rfl | rfl <;> norm_num [sideForm, corner₀]
  have step : ∀ (p s : Fin 2 × Bool) (y : Space) (L : List (Fin 2 × Bool)),
      FreeGroup.IsReduced (p :: L) → boost (FreeGroup.mk L) corner₀ = y → y ≠ corner₀ →
      (∀ q, 0 ≤ sideForm q y → q = s ∨ q = (p.1, !p.2)) →
      ∃ L', L = s :: L' ∧ boost (FreeGroup.mk L') corner₀ = (letterBoost s)⁻¹ y := by
    intro p s y L hr hy hne hq
    cases L with
    | nil =>
      rw [← FreeGroup.one_eq_mk, boost_one_apply] at hy
      exact absurd hy.symm hne
    | cons a L' =>
      have hred := FreeGroup.isReduced_cons_cons.1 hr
      have ha := sideForm_boost_nonneg_of_causal hc hsq L' a hred.2
      rw [hy] at ha
      rcases hq a ha with rfl | rfl
      · refine ⟨L', rfl, ?_⟩
        rw [← hy, boost_mk_cons]
        exact ((letterBoost a).symm_apply_apply _).symm
      · simp at hred
  intro k
  induction k with
  | zero =>
    intro L hL _ _
    exact ⟨0, by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hL), zpow_zero, FreeGroup.one_eq_mk]⟩
  | succ k ih =>
    intro L hL hr hfix
    cases L with
    | nil => exact ⟨0, by rw [zpow_zero, FreeGroup.one_eq_mk]⟩
    | cons a L₁ =>
      have ha := sideForm_boost_nonneg_of_causal hc hsq L₁ a hr
      rw [hfix] at ha
      have h1 : boost (FreeGroup.mk L₁) corner₀ = (letterBoost a)⁻¹ corner₀ := by
        conv_rhs => rw [← hfix, boost_mk_cons]
        exact ((letterBoost a).symm_apply_apply _).symm
      rcases letter_cases a with rfl | rfl | rfl | rfl
      · obtain ⟨L₂, rfl, h2⟩ := step _ (1, true) (1, -1, 1) L₁ hr
          (h1.trans (by norm_num [letterBoost, corner₀, gen_zero_inv_apply]))
          (by norm_num [corner₀, Prod.ext_iff]) (fun q hq => by
            revert hq
            rcases letter_cases q with rfl | rfl | rfl | rfl <;> norm_num [sideForm])
        have hr2 := (FreeGroup.isReduced_cons_cons.1 hr).2
        obtain ⟨L₃, rfl, h3⟩ := step _ (0, false) (1, -1, -1) L₂ hr2
          (h2.trans (by norm_num [letterBoost, gen_one_inv_apply]))
          (by norm_num [corner₀, Prod.ext_iff]) (fun q hq => by
            revert hq
            rcases letter_cases q with rfl | rfl | rfl | rfl <;> norm_num [sideForm])
        have hr3 := (FreeGroup.isReduced_cons_cons.1 hr2).2
        obtain ⟨L₄, rfl, h4⟩ := step _ (1, false) (1, 1, -1) L₃ hr3
          (h3.trans (by norm_num [letterBoost, gen_zero_apply]))
          (by norm_num [corner₀, Prod.ext_iff]) (fun q hq => by
            revert hq
            rcases letter_cases q with rfl | rfl | rfl | rfl <;> norm_num [sideForm])
        have hr4 : FreeGroup.IsReduced L₄ :=
          List.IsChain.tail (FreeGroup.isReduced_cons_cons.1 hr3).2
        obtain ⟨n, hn⟩ := ih L₄ (by simp at hL; omega) hr4
          (h4.trans (by norm_num [letterBoost, gen_one_apply, corner₀]))
        exact ⟨1 + n, by rw [zpow_add, zpow_one, ← hn, commutator₀, FreeGroup.mul_mk]; rfl⟩
      · norm_num [sideForm, corner₀] at ha
      · obtain ⟨L₂, rfl, h2⟩ := step _ (0, true) (1, 1, -1) L₁ hr
          (h1.trans (by norm_num [letterBoost, corner₀, gen_one_inv_apply]))
          (by norm_num [corner₀, Prod.ext_iff]) (fun q hq => by
            revert hq
            rcases letter_cases q with rfl | rfl | rfl | rfl <;> norm_num [sideForm])
        have hr2 := (FreeGroup.isReduced_cons_cons.1 hr).2
        obtain ⟨L₃, rfl, h3⟩ := step _ (1, false) (1, -1, -1) L₂ hr2
          (h2.trans (by norm_num [letterBoost, gen_zero_inv_apply]))
          (by norm_num [corner₀, Prod.ext_iff]) (fun q hq => by
            revert hq
            rcases letter_cases q with rfl | rfl | rfl | rfl <;> norm_num [sideForm])
        have hr3 := (FreeGroup.isReduced_cons_cons.1 hr2).2
        obtain ⟨L₄, rfl, h4⟩ := step _ (0, false) (1, -1, 1) L₃ hr3
          (h3.trans (by norm_num [letterBoost, gen_one_apply]))
          (by norm_num [corner₀, Prod.ext_iff]) (fun q hq => by
            revert hq
            rcases letter_cases q with rfl | rfl | rfl | rfl <;> norm_num [sideForm])
        have hr4 : FreeGroup.IsReduced L₄ :=
          List.IsChain.tail (FreeGroup.isReduced_cons_cons.1 hr3).2
        obtain ⟨n, hn⟩ := ih L₄ (by simp at hL; omega) hr4
          (h4.trans (by norm_num [letterBoost, gen_zero_apply, corner₀]))
        exact ⟨-1 + n, by rw [zpow_add, zpow_neg_one, ← hn, commutator₀, FreeGroup.inv_mk,
          FreeGroup.mul_mk]; rfl⟩
      · norm_num [sideForm, corner₀] at ha

/-- A vector fixed by a nontrivial element is not timelike. -/
theorem not_timelike_of_fix {W : FreeGroup (Fin 2)} (hW : W ≠ 1) {v : Space}
    (hv : boost W v = v) : ¬ Timelike v := by
  intro hvt
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_fst_le hvt
  have hp : ∀ n : ℕ, boost (W ^ n) v = v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, boost_mul_apply, hv, ih]
  have hfin : (Set.range fun n : ℕ => W ^ n).Finite := by
    refine (finite_fst_le (form origin v / c)).subset ?_
    rintro _ ⟨n, rfl⟩
    show (boost (W ^ n) origin).1 ≤ _
    rw [le_div_iff₀ hc, ← form_boost (W ^ n) origin v, hp]
    have := hle _ (causal_boost (W ^ n) ⟨timelike_origin.1, timelike_origin.2.le⟩)
    linarith
  have hinf : (Set.range fun n : ℕ => W ^ n).Infinite :=
    Set.infinite_range_of_injective fun a b e => IsMulTorsionFree.pow_right_injective hW e
  exact hinf hfin

/-- A nonneutral element fixes a nonzero integral vector. -/
theorem exists_integral_fix {W : FreeGroup (Fin 2)} (hW : W ≠ 1) :
    ∃ N : Space, N ≠ 0 ∧ IsIntegral N ∧ boost W N = N := by
  set M : Space → Space := fun x => boost W x - boost W⁻¹ x with hM
  have hskew : ∀ x y, form (M x) y = -form x (M y) := fun x y => by
    simp only [hM, form_sub_left, form_sub_right]
    rw [← form_boost W (boost W⁻¹ x) y, ← form_boost W x (boost W⁻¹ y), boost_boost_inv,
      boost_boost_inv]
    ring
  set N : Space := (-(M (0, 1, 0)).2.2, (M (1, 0, 0)).2.2, -(M (1, 0, 0)).2.1)
  have hlin : ∀ y : Space, M y = y.1 • M (1, 0, 0) + y.2.1 • M (0, 1, 0) + y.2.2 • M (0, 0, 1) := by
    intro y
    simp only [hM, smul_sub, ← map_smul]
    rw [sub_add_sub_comm, sub_add_sub_comm, ← map_add, ← map_add, ← map_add, ← map_add]
    simp
  have s1 := hskew (1, 0, 0) (1, 0, 0)
  have s2 := hskew (0, 1, 0) (0, 1, 0)
  have s3 := hskew (0, 0, 1) (0, 0, 1)
  have s4 := hskew (1, 0, 0) (0, 1, 0)
  have s5 := hskew (1, 0, 0) (0, 0, 1)
  have s6 := hskew (0, 1, 0) (0, 0, 1)
  simp [form] at s1 s2 s3 s4 s5 s6
  have hcr : ∀ y, cr N y = (2 : ℝ) • M y := fun y => by
    have t1 : (M (1, 0, 0)).1 = 0 := by linarith
    have t2 : (M (0, 1, 0)).2.1 = 0 := by linarith
    have t3 : (M (0, 0, 1)).2.2 = 0 := by linarith
    rw [hlin y]
    simp [cr, N, Prod.ext_iff, t1, t2, t3, s4, s5, ← s6]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  refine ⟨N, fun hN => hW ?_, ?_, ?_⟩
  · have h0 : ∀ y, boost W y = boost W⁻¹ y := fun y => by
      have h0 : M y = 0 :=
        (smul_eq_zero.1 ((hcr y).symm.trans (by simp [hN, cr]))).resolve_left (by norm_num)
      exact sub_eq_zero.1 h0
    have h2 : W = W⁻¹ := boost_injective (LinearEquiv.ext h0)
    exact (pow_eq_one_iff_left (two_ne_zero (α := ℕ))).1
      (by rw [pow_two]; nth_rw 2 [h2]; exact mul_inv_cancel W)
  · have hi : ∀ x, IsIntegral x → IsIntegral (M x) := fun x hx => by
      obtain ⟨a, b, c, h1⟩ := isIntegral_boost W hx
      obtain ⟨a', b', c', h2⟩ := isIntegral_boost W⁻¹ hx
      exact ⟨a - a', b - b', c - c', by simp only [hM]; rw [h1, h2]; simp⟩
    obtain ⟨a, b, c, h1⟩ := hi (1, 0, 0) ⟨1, 0, 0, by simp⟩
    obtain ⟨a', b', c', h2⟩ := hi (0, 1, 0) ⟨0, 1, 0, by simp⟩
    exact ⟨-c', c, -b, by simp [N, h1, h2]⟩
  · refine eq_of_sub_eq_zero (eq_zero_of_cr_eq_zero fun z => ?_)
    obtain ⟨y, rfl⟩ := (boost W).surjective z
    rw [cr_sub_left, cr_boost, hcr, hcr, map_smul, sub_eq_zero]
    congr 1
    simp only [hM, map_sub, boost_boost_inv, boost_inv_boost]

/-- A spacelike fixed integral vector gives an axis. -/
theorem nonempty_axis_of_spacelike {W : FreeGroup (Fin 2)} (hW : W ≠ 1) {N : Space}
    (hN : IsIntegral N) (hfix : boost W N = N) (hneg : form N N < 0) : Nonempty (Axis W) := by
  set s := √(-form N N)
  have hs : 0 < s := sqrt_pos.2 (neg_pos.2 hneg)
  have hs2 : s ^ 2 = -form N N := sq_sqrt (neg_nonneg.2 hneg.le)
  obtain ⟨e, he⟩ : ∃ e, e = s⁻¹ • N := ⟨_, rfl⟩
  have hee : form e e = -1 := by
    rw [he, form_smul_left, form_smul_right]
    field_simp
    linarith
  obtain ⟨f, hff, hef, hf1⟩ : ∃ f : Space, form f f = 1 ∧ form e f = 0 ∧ 0 < f.1 := by
    set F := origin + form origin e • e
    have hFe : form F e = 0 := by
      rw [form_add_left, form_smul_left, hee]; ring
    have hFF : form F F = 2 + (form origin e) ^ 2 := by
      simp only [F, form_add_left, form_add_right, form_smul_left, form_smul_right, hee,
        form_comm e origin]
      simp [form, origin]
      ring
    have hF1 : 0 < F.1 := by
      simp [F, form, origin]
      nlinarith [sq_nonneg e.1]
    set c := √(form F F)
    have hc : 0 < c := sqrt_pos.2 (by rw [hFF]; positivity)
    have hc2 : c ^ 2 = form F F := sq_sqrt (by rw [hFF]; positivity)
    refine ⟨c⁻¹ • F, ?_, by rw [form_smul_right, form_comm, hFe, mul_zero],
      by simpa using mul_pos (inv_pos.2 hc) hF1⟩
    rw [form_smul_left, form_smul_right]
    field_simp
    linarith
  obtain ⟨h, hh⟩ : ∃ h, h = (√2)⁻¹ • cr e f := ⟨_, rfl⟩
  have hhh : form h h = -1 := by
    rw [hh, form_smul_left, form_smul_right, form_cr_self, hee, hff, hef]
    field_simp
    norm_num
  have heh : form e h = 0 := by rw [hh, form_smul_right, form_comm, form_cr_left, mul_zero]
  have hfh : form f h = 0 := by rw [hh, form_smul_right, form_comm, form_cr_right, mul_zero]
  have hcref : cr e f = √2 • h := by
    rw [hh, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hft : Timelike f := ⟨hf1, hff ▸ one_pos⟩
  have hWe : boost W e = e := by rw [he, map_smul, hfix]
  let A₀ : ∀ z, form e z = 0 → form f z = 0 → form h z = 0 → z = 0 := fun z he hf hh => by
    have h1 : cr (cr e f) z = 0 := by simp [cr_cr, he, hf]
    rw [hcref, cr_smul_left, smul_eq_zero] at h1
    have h1 := h1.resolve_left (by positivity)
    have h2 := cr_cr h z h
    rw [h1, form_comm z h, hh, hhh] at h2
    simp [cr] at h2
    exact (smul_eq_zero.1 (neg_eq_zero.1 (show -((2 : ℝ) • z) = 0 from h2.symm))).resolve_left
      two_ne_zero
  set a := form (boost W f) f
  set b := -form (boost W f) h
  have hWfe : form (boost W f) e = 0 := by rw [← hWe, form_boost, form_comm, hef]
  have hWf : boost W f = a • f + b • h := by
    refine eq_of_sub_eq_zero (A₀ _ ?_ ?_ ?_)
    · simp [form_sub_right, form_add_right, form_smul_right, form_comm e (boost W f), hWfe, hef,
        heh]
    · simp [form_sub_right, form_add_right, form_smul_right, form_comm f (boost W f), hff, hfh, a]
    · simp [form_sub_right, form_add_right, form_smul_right, form_comm h (boost W f),
        form_comm h f, hfh, b]
      rw [← neg_smul, form_smul_right, hhh]
      ring
  have hcreh : cr e h = √2 • f := by
    have h1 := cr_cr e f e
    rw [hee, form_comm f e, hef, cr_comm (cr e f) e, hcref] at h1
    have h2 : cr e (√2 • h) = √2 • cr e h := by
      simpa using cr_add_smul e h h √2 0
    rw [h2] at h1
    refine smul_right_injective Space (show √2 ≠ 0 by positivity) ?_
    simp only
    rw [smul_smul, mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← neg_inj, h1]
    simp
  have hWh : boost W h = b • f + a • h := by
    have h1 := cr_boost W e f
    rw [hWe, hcref, map_smul, hWf, cr_add_smul, hcref, hcreh] at h1
    refine smul_right_injective Space (show √2 ≠ 0 by positivity) ?_
    simp only
    rw [← h1]
    module
  have hab : a ^ 2 = 1 + b ^ 2 := by
    have := form_boost W f f
    rw [hWf] at this
    simp [form_add_left, form_add_right, form_smul_left, form_smul_right, hff, hhh, hfh,
      form_comm h f] at this
    linarith
  have ha : 0 < a := by
    obtain ⟨c, hc, hle⟩ := exists_pos_mul_fst_le hft
    exact lt_of_lt_of_le (mul_pos hc (timelike_boost W hft).1)
      (hle _ (causal_boost W ⟨hft.1, hft.2.le⟩))
  have hcosh : cosh (arsinh b) = a := by
    rw [cosh_arsinh, sqrt_eq_iff_eq_sq (by positivity) ha.le, hab]
  have hb : b ≠ 0 := fun hb0 => hW (boost_injective (LinearEquiv.ext fun x => by
    have ha1 : a = 1 := by rw [hb0] at hab; nlinarith
    rw [map_one]
    show boost W x = x
    set z := x - (form x f • f - form x h • h - form x e • e)
    have hz : z = 0 := by
      refine A₀ z ?_ ?_ ?_ <;>
        simp [z, form_sub_right, form_smul_right, hee, hff, hhh, hef, heh, hfh, form_comm f e,
          form_comm h e, form_comm h f, form_comm x]
    rw [sub_eq_zero.1 hz, map_sub, map_sub, map_smul, map_smul, map_smul, hWe, hWf, hWh, ha1, hb0]
    simp))
  refine ⟨⟨e, f, h, arsinh b, N, s, hee, hff, hhh, hef, heh, hfh, hft, hcref,
    fun hc => hb (arsinh_eq_zero_iff.1 hc), hWe, ?_, ?_, hN, hs, ?_⟩⟩
  · rw [hcosh, sinh_arsinh, hWf]
  · rw [hcosh, sinh_arsinh, hWh]
  · rw [he, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- An integral null vector with positive time is a multiple of a translate of the vertex. -/
theorem exists_boost_corner {N : Space} (hN : IsIntegral N) (h0 : 0 < N.1)
    (hnull : form N N = 0) : ∃ (g : FreeGroup (Fin 2)) (r : ℝ), 0 < r ∧ N = r • boost g corner₀ := by
  classical
  have hc : ∀ g, Causal (boost g N) := fun g => causal_boost g ⟨h0, hnull.ge⟩
  have hne : ∃ n : ℕ, ∃ g : FreeGroup (Fin 2), (boost g⁻¹ N).1 = n := by
    obtain ⟨a, b, c, h⟩ := hN
    have : (0 : ℝ) < a := by simpa [h] using h0
    refine ⟨a.toNat, 1, ?_⟩
    have ha : (0 : ℤ) ≤ a := le_of_lt (Int.cast_pos.1 this)
    simp [h]
    exact_mod_cast (Int.toNat_of_nonneg ha).symm
  obtain ⟨g, hg⟩ := Nat.find_spec hne
  set y := boost g⁻¹ N with hy
  have hmin : ∀ s, y.1 ≤ (letterBoost s y).1 := fun s => by
    obtain ⟨a, b, c, h⟩ := isIntegral_boost (FreeGroup.mk [s] * g⁻¹) hN
    have hpos : (0 : ℝ) < a := by
      have := (hc (FreeGroup.mk [s] * g⁻¹)).1
      rwa [h] at this
    have ha : (0 : ℤ) ≤ a := le_of_lt (Int.cast_pos.1 hpos)
    have he : boost (FreeGroup.mk [s] * g⁻¹) N = letterBoost s y := by
      rw [boost_mul_apply, boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply]
    have := Nat.find_min' hne (m := a.toNat)
      ⟨(FreeGroup.mk [s] * g⁻¹)⁻¹, by
        rw [inv_inv, h]; simp; exact_mod_cast (Int.toNat_of_nonneg ha).symm⟩
    rw [← he, h, hg]
    refine le_trans (Nat.cast_le.2 this) (le_of_eq ?_)
    show ((a.toNat : ℕ) : ℝ) = (a : ℝ)
    exact_mod_cast Int.toNat_of_nonneg ha
  have m1 := hmin (0, true)
  have m2 := hmin (0, false)
  have m3 := hmin (1, true)
  have m4 := hmin (1, false)
  simp [letterBoost, gen_zero_apply, gen_one_apply, gen_zero_inv_apply, gen_one_inv_apply]
    at m1 m2 m3 m4
  have hy0 : form y y = 0 := by rw [hy, form_boost, hnull]
  have hy1 : 0 < y.1 := (hc g⁻¹).1
  simp only [form] at hy0
  have hu : y.2.1 = y.1 ∨ y.2.1 = -y.1 := mul_self_eq_mul_self_iff.1 (by nlinarith)
  have hv : y.2.2 = y.1 ∨ y.2.2 = -y.1 := mul_self_eq_mul_self_iff.1 (by nlinarith)
  obtain ⟨k, hk⟩ : ∃ k : FreeGroup (Fin 2), y = y.1 • boost k corner₀ := by
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact ⟨1, by simp [corner₀, Prod.ext_iff, hu, hv]⟩
    · exact ⟨FreeGroup.mk [(1, false)], by
        rw [boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply]
        simp [letterBoost, gen_one_inv_apply, corner₀, Prod.ext_iff, hu, hv]
        norm_num⟩
    · exact ⟨FreeGroup.mk [(0, false)], by
        rw [boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply]
        simp [letterBoost, gen_zero_inv_apply, corner₀, Prod.ext_iff, hu, hv]
        norm_num⟩
    · exact ⟨FreeGroup.mk [(0, false), (1, false)], by
        rw [boost_mk_cons, boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply]
        simp [letterBoost, gen_zero_inv_apply, gen_one_inv_apply, corner₀, Prod.ext_iff, hu, hv]
        norm_num⟩
  refine ⟨g * k, y.1, hy1, ?_⟩
  rw [boost_mul_apply, ← map_smul, ← hk, hy, boost_boost_inv]

/-- A primitive element is peripheral or has an axis. -/
theorem isPeripheral_or_nonempty_axis {W : FreeGroup (Fin 2)} (hW : IsPrimitive W) :
    IsPeripheral W ∨ Nonempty (Axis W) := by
  obtain ⟨N, hN0, hN, hfix⟩ := exists_integral_fix hW.ne_one
  rcases lt_trichotomy (form N N) 0 with h | h | h
  · exact Or.inr (nonempty_axis_of_spacelike hW.ne_one hN hfix h)
  · left
    obtain ⟨N, hN, hfix, hnull, hpos⟩ : ∃ N, IsIntegral N ∧ boost W N = N ∧ form N N = 0 ∧
        0 < N.1 := by
      rcases lt_trichotomy N.1 0 with h1 | h1 | h1
      · obtain ⟨a, b, c, hc⟩ := hN
        exact ⟨-N, ⟨-a, -b, -c, by simp [hc]⟩, by rw [map_neg, hfix],
          by rw [← h]; simp [form], by simpa using h1⟩
      · simp only [form, h1] at h
        exact absurd (Prod.ext h1 (Prod.ext (mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg N.2.2]))
          (mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg N.2.1])))) hN0
      · exact ⟨N, hN, hfix, h, h1⟩
    obtain ⟨g, r, hr, hNg⟩ := exists_boost_corner hN hpos hnull
    obtain ⟨n, hn⟩ := eq_zpow_of_fix_corner (g⁻¹ * W * g) (by
      rw [boost_mul_apply, boost_mul_apply]
      refine smul_right_injective Space hr.ne' ?_
      simp only
      rw [← map_smul, ← map_smul, ← hNg, hfix, hNg, map_smul, boost_inv_boost])
    have hW' : g⁻¹ * W * g = g⁻¹ * W * g⁻¹⁻¹ := by rw [inv_inv]
    rcases Int.natAbs_eq_iff.1 ((hW.conj g⁻¹).natAbs_eq_one (hW' ▸ hn)) with h' | h' <;> subst h'
    · have e : g⁻¹ * W * g = commutator₀ := by simpa using hn
      exact ⟨g, Or.inl (by rw [← e]; group)⟩
    · have e : g⁻¹ * W * g = commutator₀⁻¹ := by simpa using hn
      exact ⟨g, Or.inr (by rw [← e]; group)⟩
  · exfalso
    rcases lt_trichotomy N.1 0 with h1 | h1 | h1
    · refine not_timelike_of_fix hW.ne_one (v := -N) (by rw [map_neg, hfix]) ⟨by simpa using h1, ?_⟩
      have : form (-N) (-N) = form N N := by simp [form]
      linarith
    · simp only [form, h1] at h
      nlinarith
    · exact not_timelike_of_fix hW.ne_one hfix ⟨h1, h⟩

/-- An element conjugate to the loop round the puncture has no axis. -/
theorem not_isPeripheral_of_axis {W : FreeGroup (Fin 2)} (A : Axis W) : ¬ IsPeripheral W := by
  rintro ⟨g, hg⟩
  have hcr : boost commutator₀ corner₀ = corner₀ := by
    simp only [commutator₀, boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply]
    norm_num [letterBoost, gen_zero_apply, gen_one_apply, gen_zero_inv_apply, gen_one_inv_apply,
      corner₀]
  have hci : boost commutator₀⁻¹ corner₀ = corner₀ := by
    conv_lhs => rw [← hcr, boost_inv_boost]
  have hfix : boost (W ^ (1 : ℤ)) (boost g corner₀) = boost g corner₀ := by
    rw [zpow_one]
    rcases hg with rfl | rfl <;> rw [boost_mul_apply, boost_mul_apply, boost_inv_boost]
    · rw [hcr]
    · rw [hci]
  have h1 := A.eq_smul_of_fix one_ne_zero hfix
  set c := boost g corner₀
  have h2 : form c c = 0 := by rw [form_boost]; norm_num [corner₀, form]
  have h3 : 0 < c.1 := (causal_boost g (by norm_num [Causal, corner₀, form])).1
  have h4 : form c c = -(form c A.e) ^ 2 := by
    nth_rw 1 2 [h1]
    rw [form_smul_left, form_smul_right, A.form_ee]
    ring
  rw [h2] at h4
  have h5 : form c A.e = 0 := by nlinarith
  rw [h5, neg_zero, zero_smul] at h1
  simp [h1] at h3

end BorderedFloer.CurvePosition
