/-
Algebraic intersection numbers of paths with a two-sided subset.
-/
import Canon.Lemmas.Surface.PlanarMatching.PathValue
import Canon.Lemmas.Topology.CircleClass
import Canon.Topology.FibersOverCircle

/-!
# Paths that cross a two-sided subset

Let `S` be a subset of a space `N` with a two-sided collar, an open embedding `c` of `S × ℝ` that
is the inclusion of `S` at `0`.  A path crosses `S` algebraically `n` times when it is put together
from paths off `S` and from paths that run through the collar once from one side to the other,
`n` being the number of passages from the negative to the positive side less the number of those
in the other direction.

## Main results

* `Checks.DualSurface.exists_crosses_of_legs`: every path, continued at its ends by paths that lead
  off `S`, is homotopic to one that crosses `S` in this way.
* `Checks.DualSurface.Crosses.isTurn`: under a map to the circle that takes the value `exp a` on
  `S` alone and increases across `S`, the angle along such a path is read off its ends and the
  number of crossings.
-/

open Topology unitInterval Set

namespace Checks.DualSurface

/-! ### The angle along a path -/

section Turn

variable {N : Type*} [TopologicalSpace N]

/-- Along the path `p` the angle of the map `f` to the circle grows by `d`. -/
def IsTurn (f : C(N, Circle)) {x y : N} (p : Path x y) (d : ℝ) : Prop :=
  ∃ Γ : C(I, ℝ), (∀ t, Circle.exp (Γ t) = f (p t)) ∧ Γ 1 - Γ 0 = d

/-- Two lifts of one path in the circle grow by the same amount. -/
theorem sub_eq_sub_of_exp_eq {Γ Δ : C(I, ℝ)} (h : ∀ t, Circle.exp (Γ t) = Circle.exp (Δ t)) :
    Γ 1 - Γ 0 = Δ 1 - Δ 0 := by
  have key := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := Γ)
    (g₂ := fun t => Δ t + (Γ 0 - Δ 0)) Γ.continuous (by fun_prop) (funext fun t => by
      simp only [Function.comp_apply]
      rw [Circle.exp_add, Circle.exp_sub, h 0, div_self', mul_one, h t]) 0 (by ring)
  have h1 : Γ 1 = Δ 1 + (Γ 0 - Δ 0) := congrFun key 1
  linarith

/-- The angle along a path grows by some amount. -/
theorem exists_isTurn (f : C(N, Circle)) {x y : N} (p : Path x y) : ∃ d, IsTurn f p d := by
  obtain ⟨Γ, hΓ⟩ := Circle.exists_lift_exp (p.map f.continuous)
  exact ⟨_, Γ, hΓ, rfl⟩

/-- The growth of the angle along a path is a number. -/
theorem IsTurn.eq {f : C(N, Circle)} {x y : N} {p : Path x y} {d e : ℝ} (hd : IsTurn f p d)
    (he : IsTurn f p e) : d = e := by
  obtain ⟨Γ, hΓ, rfl⟩ := hd
  obtain ⟨Δ, hΔ, rfl⟩ := he
  exact sub_eq_sub_of_exp_eq fun t => (hΓ t).trans (hΔ t).symm

/-- The angles along two paths that follow each other add up. -/
theorem IsTurn.trans {f : C(N, Circle)} {x y z : N} {p : Path x y} {q : Path y z} {d e : ℝ}
    (hd : IsTurn f p d) (he : IsTurn f q e) : IsTurn f (p.trans q) (d + e) := by
  obtain ⟨_, Γ, hΓ, rfl⟩ := exists_isTurn f (p.trans q)
  have hp : IsTurn f p (Γ ⟨1 / 2, by norm_num, by norm_num⟩ - Γ 0) := by
    refine ⟨⟨fun t => Γ ⟨t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩, by fun_prop⟩,
      fun t => ?_, ?_⟩
    · refine (hΓ _).trans (congrArg f ?_)
      rw [Path.trans_apply, dif_pos (by show (t : ℝ) / 2 ≤ 1 / 2; linarith [t.2.2])]
      exact congrArg p (Subtype.ext (by show 2 * ((t : ℝ) / 2) = t; ring))
    · simp
  have hq : IsTurn f q (Γ 1 - Γ ⟨1 / 2, by norm_num, by norm_num⟩) := by
    refine ⟨⟨fun t => Γ ⟨(t + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩, by fun_prop⟩,
      fun t => ?_, ?_⟩
    · refine (hΓ _).trans (congrArg f ?_)
      rw [Path.trans_apply]
      split_ifs with h
      · have h0 : (t : ℝ) = 0 := by
          have h' : ((t : ℝ) + 1) / 2 ≤ 1 / 2 := h
          linarith [t.2.1]
        have h0' : t = 0 := Subtype.ext h0
        subst h0'
        rw [q.source]
        refine (congrArg p (Subtype.ext ?_)).trans p.target
        norm_num
      · exact congrArg q (Subtype.ext (by show 2 * (((t : ℝ) + 1) / 2) - 1 = t; ring))
    · have e1 : (⟨(((1 : I) : ℝ) + 1) / 2, by norm_num, by norm_num⟩ : I) = 1 :=
        Subtype.ext (by norm_num)
      have e0 : (⟨(((0 : I) : ℝ) + 1) / 2, by norm_num, by norm_num⟩ : I) =
          ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext (by norm_num)
      show Γ _ - Γ _ = _
      rw [e1, e0]
  rw [hd.eq hp, he.eq hq]
  exact ⟨Γ, hΓ, by ring⟩

/-- Along the reversed path the angle grows by the opposite amount. -/
theorem IsTurn.symm {f : C(N, Circle)} {x y : N} {p : Path x y} {d : ℝ} (hd : IsTurn f p d) :
    IsTurn f p.symm (-d) := by
  obtain ⟨Γ, hΓ, rfl⟩ := hd
  exact ⟨⟨fun t => Γ (σ t), by fun_prop⟩, fun t => hΓ (σ t), by simp⟩

/-- A loop along which the angle grows by `n` full turns has winding number `n`. -/
theorem IsTurn.windingNumber_eq {f : C(N, Circle)} {x : N} {p : Path x x} {n : ℤ}
    (h : IsTurn f p (n * (2 * Real.pi))) :
    Circle.windingNumber (f x) (FundamentalGroup.map f x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) = Multiplicative.ofAdd n := by
  obtain ⟨Γ, hΓ, hn⟩ := h
  refine (Circle.ofAdd_round_monodromy_exp _ _).trans
    ((Circle.fundamentalGroupEquiv_apply_eq_iff (p.map f.continuous) Γ hΓ n).2 ?_)
  linarith

end Turn

/-! ### The angle from a point of the circle -/

/-- The angle from `exp a` counterclockwise to `z`, in `(0, 2π]`. -/
noncomputable def angleFrom (a : ℝ) (z : Circle) : ℝ :=
  Complex.arg (Circle.exp (-(a + Real.pi)) * z : Circle) + Real.pi

/-- Turning from `exp a` by the angle from `exp a` to `z` leads to `z`. -/
theorem exp_angleFrom (a : ℝ) (z : Circle) : Circle.exp (a + angleFrom a z) = z := by
  rw [angleFrom, add_comm (Complex.arg _), ← add_assoc, Circle.exp_add, Circle.exp_arg,
    ← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul]

/-- The angle from `exp a` to `exp (a + θ)` is `θ`, for `0 < θ ≤ 2π`. -/
theorem angleFrom_exp (a : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 2 * Real.pi) :
    angleFrom a (Circle.exp (a + θ)) = θ := by
  rw [angleFrom, ← Circle.exp_add, show -(a + Real.pi) + (a + θ) = θ - Real.pi by ring,
    Circle.arg_exp (by linarith) (by linarith)]
  ring

/-- The angle from `exp a` is continuous at the other points of the circle. -/
theorem continuousAt_angleFrom {a : ℝ} {z : Circle} (hz : z ≠ Circle.exp a) :
    ContinuousAt (angleFrom a) z := by
  have h : ((Circle.exp (-(a + Real.pi)) * z : Circle) : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hz ?_, Circle.coe_ne_zero _⟩
    rw [← exp_angleFrom a z, angleFrom, h, show a + (Real.pi + Real.pi) = a + 2 * Real.pi by ring,
      Circle.exp_add, Circle.exp_two_pi, mul_one]
  have h2 : ContinuousAt (fun w : Circle => ((Circle.exp (-(a + Real.pi)) * w : Circle) : ℂ)) z :=
    by fun_prop
  exact (ContinuousAt.comp (g := Complex.arg)
    (f := fun w : Circle => ((Circle.exp (-(a + Real.pi)) * w : Circle) : ℂ))
    (Complex.continuousAt_arg h) h2).add continuousAt_const

/-! ### Crossings -/

section Crossing

variable {N : Type*} [TopologicalSpace N] {S : Set N}

/-- A two-sided collar of the subset `S`: an open embedding of `S × ℝ` that is the inclusion of `S`
at `0`. -/
structure IsTwoSidedCollar (c : ↥S × ℝ → N) : Prop where
  isOpenEmbedding : IsOpenEmbedding c
  apply_zero : ∀ s : ↥S, c (s, 0) = s

/-- The path crosses `S` algebraically `n` times: it is put together from paths off `S`, which count
`0`, and from paths that run through the collar `c` once from one side of `S` to the other, which
count `1` from the negative to the positive side and `-1` in the other direction. -/
inductive Crosses (c : ↥S × ℝ → N) : ∀ {x y : N}, Path x y → ℤ → Prop
  | off {x y : N} (p : Path x y) : (∀ t, p t ∉ S) → Crosses c p 0
  | up {x y : N} (p : Path x y) (s : C(I, ↥S)) (r : C(I, ℝ)) : StrictMono r → r 0 < 0 → 0 < r 1 →
      (∀ t, p t = c (s t, r t)) → Crosses c p 1
  | down {x y : N} (p : Path x y) (s : C(I, ↥S)) (r : C(I, ℝ)) : StrictAnti r → 0 < r 0 → r 1 < 0 →
      (∀ t, p t = c (s t, r t)) → Crosses c p (-1)
  | trans {x y z : N} (p : Path x y) (q : Path y z) (m n : ℤ) : Crosses c p m → Crosses c q n →
      Crosses c (p.trans q) (m + n)

/-- Let the map `f` to the circle take the value `exp a` on `S` alone, and let its angle `a + ψ r`
at `c (s, r)` increase through `a` across `S`.  Along a path that crosses `S` algebraically `n`
times the angle grows by the difference of the angles from `exp a` at its ends and `n` full
turns. -/
theorem Crosses.isTurn {c : ↥S × ℝ → N} {f : C(N, Circle)} {a : ℝ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hpos : ∀ r, 0 < r → ψ r ∈ Ioo 0 Real.pi)
    (hneg : ∀ r, r < 0 → ψ r ∈ Ioo (-Real.pi) 0) (hf : ∀ x, x ∉ S → f x ≠ Circle.exp a)
    (hc : ∀ s r, f (c (s, r)) = Circle.exp (a + ψ r)) {x y : N} {p : Path x y} {n : ℤ}
    (h : Crosses c p n) :
    IsTurn f p (angleFrom a (f y) - angleFrom a (f x) + n * (2 * Real.pi)) := by
  have above : ∀ r, 0 < r → angleFrom a (Circle.exp (a + ψ r)) = ψ r := fun r hr =>
    angleFrom_exp a (hpos r hr).1 (by linarith [(hpos r hr).2, Real.pi_pos])
  have below : ∀ r, r < 0 → angleFrom a (Circle.exp (a + ψ r)) = ψ r + 2 * Real.pi := fun r hr => by
    rw [show Circle.exp (a + ψ r) = Circle.exp (a + (ψ r + 2 * Real.pi)) by
      rw [← add_assoc, Circle.exp_add, Circle.exp_add, Circle.exp_add, Circle.exp_two_pi, mul_one]]
    exact angleFrom_exp a (by linarith [(hneg r hr).1, Real.pi_pos]) (by linarith [(hneg r hr).2])
  induction h with
  | @off x y p h =>
    refine ⟨⟨fun t => a + angleFrom a (f (p t)), ?_⟩, fun t => exp_angleFrom a _, ?_⟩
    · exact continuous_const.add (continuous_iff_continuousAt.2 fun t =>
        (continuousAt_angleFrom (hf _ (h t))).comp (f := fun t => f (p t)) (by fun_prop))
    · simp
  | @up x y p s r _ h0 h1 h =>
    refine ⟨⟨fun t => a + ψ (r t), by fun_prop⟩, fun t => ?_, ?_⟩
    · rw [h t, hc]
      rfl
    · have hx : f x = Circle.exp (a + ψ (r 0)) := by rw [← hc (s 0), ← h 0, p.source]
      have hy : f y = Circle.exp (a + ψ (r 1)) := by rw [← hc (s 1), ← h 1, p.target]
      rw [hx, hy, above _ h1, below _ h0]
      simp only [ContinuousMap.coe_mk, Int.cast_one]
      ring
  | @down x y p s r _ h0 h1 h =>
    refine ⟨⟨fun t => a + ψ (r t), by fun_prop⟩, fun t => ?_, ?_⟩
    · rw [h t, hc]
      rfl
    · have hx : f x = Circle.exp (a + ψ (r 0)) := by rw [← hc (s 0), ← h 0, p.source]
      have hy : f y = Circle.exp (a + ψ (r 1)) := by rw [← hc (s 1), ← h 1, p.target]
      rw [hx, hy, above _ h0, below _ h1]
      simp only [ContinuousMap.coe_mk, Int.cast_neg, Int.cast_one]
      ring
  | @trans x y z p q m n _ _ hp hq =>
    convert hp.trans hq using 1
    push_cast
    ring

/-- The image of a point of the collar lies on `S` only at height `0`. -/
theorem IsTwoSidedCollar.apply_mem_iff {c : ↥S × ℝ → N} (hc : IsTwoSidedCollar c) {s : ↥S} {r : ℝ} :
    c (s, r) ∈ S ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := hc.isOpenEmbedding.injective ((hc.apply_zero ⟨_, h⟩).symm : c (s, r) = c (_, 0))
    exact congrArg Prod.snd h1
  · rw [h, hc.apply_zero]
    exact s.2

/-- A path in the collar with ends off `S` is homotopic to one that runs through the collar with
constant speed, and this one crosses `S` at most once. -/
theorem exists_crosses_of_range_subset {c : ↥S × ℝ → N} (hc : IsTwoSidedCollar c) {x y : N}
    (p : Path x y) (hx : x ∉ S) (hy : y ∉ S) (hp : range p ⊆ range c) :
    ∃ (q : Path x y) (n : ℤ), Crosses c q n ∧ p.Homotopic q := by
  have hmem : ∀ t, p t ∈ range c := fun t => hp ⟨t, rfl⟩
  let e := hc.isOpenEmbedding.isEmbedding.toHomeomorph
  let u : C(I, ↥S × ℝ) := ⟨fun t => e.symm ⟨p t, hmem t⟩, by fun_prop⟩
  have hu : ∀ t, c (u t) = p t := fun t => congrArg Subtype.val (e.apply_symm_apply ⟨p t, hmem t⟩)
  have hx0 : c ((u 0).1, (u 0).2) = x := (hu 0).trans p.source
  have hy1 : c ((u 1).1, (u 1).2) = y := (hu 1).trans p.target
  have hr0 : (u 0).2 ≠ 0 := fun h => hx (by rw [← hx0]; exact hc.apply_mem_iff.2 h)
  have hr1 : (u 1).2 ≠ 0 := fun h => hy (by rw [← hy1]; exact hc.apply_mem_iff.2 h)
  let s : C(I, ↥S) := ⟨fun t => (u t).1, by fun_prop⟩
  let r : C(I, ℝ) := ⟨fun t => (1 - t) * (u 0).2 + t * (u 1).2, by fun_prop⟩
  have r0 : r 0 = (u 0).2 := by simp [r]
  have r1 : r 1 = (u 1).2 := by simp [r]
  have hcc := hc.isOpenEmbedding.continuous
  let q : Path x y := ⟨⟨fun t => c (s t, r t), by fun_prop⟩,
    by show c (s 0, r 0) = x; rw [r0]; exact hx0, by show c (s 1, r 1) = y; rw [r1]; exact hy1⟩
  have hq : ∀ t, q t = c (s t, r t) := fun t => rfl
  have hom : p.Homotopic q := by
    refine ⟨⟨⟨⟨fun z => c (s z.2, (1 - z.1) * (u z.2).2 + z.1 * r z.2), by fun_prop⟩, fun t => ?_,
      fun t => ?_⟩, fun z t ht => ?_⟩⟩
    · simp only [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      exact hu t
    · simp only [Icc.coe_one, sub_self, one_mul, zero_mul, zero_add]
      exact (hq t).symm
    · have e : (1 - (z : ℝ)) * (u t).2 + z * r t = (u t).2 := by
        rcases ht with rfl | ht
        · rw [r0]
          ring
        · rw [Set.mem_singleton_iff.1 ht, r1]
          ring
      show c (s t, (1 - (z : ℝ)) * (u t).2 + z * r t) = p t
      rw [e]
      exact hu t
  have hr : ∀ t : I, r t = (u 0).2 + t * ((u 1).2 - (u 0).2) := fun t => by
    show (1 - (t : ℝ)) * (u 0).2 + t * (u 1).2 = _
    ring
  rcases lt_or_gt_of_ne hr0 with h0 | h0 <;> rcases lt_or_gt_of_ne hr1 with h1 | h1
  · refine ⟨q, 0, .off q fun t ht => ?_, hom⟩
    have h := hc.apply_mem_iff.1 (hq t ▸ ht)
    have h' : (1 - (t : ℝ)) * (u 0).2 + t * (u 1).2 = 0 := h
    nlinarith [t.2.1, t.2.2, mul_nonneg t.2.1 (neg_nonneg.2 h1.le),
      mul_nonneg (sub_nonneg.2 t.2.2) (neg_nonneg.2 h0.le)]
  · refine ⟨q, 1, .up q s r (fun a b hab => ?_) (r0 ▸ h0) (r1 ▸ h1) hq, hom⟩
    rw [hr, hr]
    have hab' : (a : ℝ) < b := hab
    nlinarith
  · refine ⟨q, -1, .down q s r (fun a b hab => ?_) (r0 ▸ h0) (r1 ▸ h1) hq, hom⟩
    rw [hr, hr]
    have hab' : (a : ℝ) < b := hab
    nlinarith
  · refine ⟨q, 0, .off q fun t ht => ?_, hom⟩
    have h := hc.apply_mem_iff.1 (hq t ▸ ht)
    have h' : (1 - (t : ℝ)) * (u 0).2 + t * (u 1).2 = 0 := h
    nlinarith [t.2.1, t.2.2, mul_nonneg t.2.1 h1.le, mul_nonneg (sub_nonneg.2 t.2.2) h0.le]

/-- From every point a path leads to a point off `S`: the constant path, or a path along the
collar. -/
theorem exists_leg {c : ↥S × ℝ → N} (hc : IsTwoSidedCollar c) (a : N) :
    ∃ (b : N) (d : Path a b), b ∉ S ∧ (a ∉ S → ∀ t, d t = a) ∧
      (a ∈ range c → range d ⊆ range c) := by
  by_cases ha : a ∈ S
  · have hcc := hc.isOpenEmbedding.continuous
    refine ⟨c (⟨a, ha⟩, 1), ⟨⟨fun t => c (⟨a, ha⟩, t), by fun_prop⟩, hc.apply_zero _, rfl⟩,
      fun h => one_ne_zero (hc.apply_mem_iff.1 h), fun h => (h ha).elim, fun _ => ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · refine ⟨a, Path.refl a, ha, fun _ _ => rfl, fun h => ?_⟩
    rintro _ ⟨t, rfl⟩
    exact h

/-- Every path becomes, after legs are added at its ends that lead off `S`, homotopic to a path that
crosses `S`. -/
theorem exists_crosses_of_legs {c : ↥S × ℝ → N} (hc : IsTwoSidedCollar c) (hS : IsClosed S)
    {b : N → N} (d : ∀ a, Path a (b a)) (hb : ∀ a, b a ∉ S) (hd : ∀ a, a ∉ S → ∀ t, d a t = a)
    (hd' : ∀ a, a ∈ range c → range (d a) ⊆ range c) {x y : N}
    (p : Path.Homotopic.Quotient x y) :
    ∃ (q : Path (b x) (b y)) (n : ℤ), Crosses c q n ∧ Path.Homotopic.Quotient.mk q =
      ((Path.Homotopic.Quotient.mk (d x)).symm.trans p).trans
        (Path.Homotopic.Quotient.mk (d y)) := by
  refine PlanarMatching.PathClass.induction_of_local
    (U := fun i : Bool => if i then range c else Sᶜ)
    (R := fun x y p => ∃ (q : Path (b x) (b y)) (n : ℤ), Crosses c q n ∧
      Path.Homotopic.Quotient.mk q = ((Path.Homotopic.Quotient.mk (d x)).symm.trans p).trans
        (Path.Homotopic.Quotient.mk (d y))) (fun i => ?_) (fun z => ?_) ?_ ?_ p
  · cases i
    · exact hS.isOpen_compl
    · exact hc.isOpenEmbedding.isOpen_range
  · by_cases hz : z ∈ S
    · exact ⟨true, (⟨z, hz⟩, 0), hc.apply_zero _⟩
    · exact ⟨false, hz⟩
  · rintro x y z p p' ⟨q, n, hq, e⟩ ⟨q', n', hq', e'⟩
    refine ⟨q.trans q', n + n', .trans q q' n n' hq hq', ?_⟩
    rw [Path.Homotopic.Quotient.mk_trans, e, e']
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (d y)),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  · rintro (_ | _) x y p hp
    · have hp' : ∀ t, p t ∉ S := fun t => hp ⟨t, rfl⟩
      have hx : x ∉ S := p.source ▸ hp' 0
      have hy : y ∉ S := p.target ▸ hp' 1
      refine ⟨((d x).symm.trans p).trans (d y), 0, .off _ fun t ht => ?_, rfl⟩
      have hr : range (((d x).symm.trans p).trans (d y)) ⊆ Sᶜ := by
        rw [Path.trans_range, Path.trans_range, Path.symm_range]
        refine union_subset (union_subset ?_ hp) ?_
        · rintro _ ⟨t, rfl⟩
          rwa [hd x hx]
        · rintro _ ⟨t, rfl⟩
          rwa [hd y hy]
      exact hr ⟨t, rfl⟩ ht
    · have hx : x ∈ range c := hp ⟨0, p.source⟩
      have hy : y ∈ range c := hp ⟨1, p.target⟩
      obtain ⟨q, n, hq, h⟩ := exists_crosses_of_range_subset hc (((d x).symm.trans p).trans (d y))
        (hb x) (hb y) (by
          rw [Path.trans_range, Path.trans_range, Path.symm_range]
          exact union_subset (union_subset (hd' x hx) hp) (hd' y hy))
      exact ⟨q, n, hq, (Path.Homotopic.Quotient.eq.2 h).symm⟩

end Crossing

end Checks.DualSurface
