/-
Tests for connections on the trivial bundle over a domain in a Euclidean space.
-/
import Canon.Gauge.DomainConnection
import Canon.Gauge.GaugeEquivalence
import Canon.Lemmas.Gauge.RotationGroup
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Gauge.VectorSpace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests for connections on a domain in Euclidean space

Connections: constant and affine forms give examples on balls, for `SU(2)` and for `SO(3)`; a
value outside the Lie algebra, a form that is only continuous, or a domain that is a single point
gives none; over the whole space they are the connections of `Gauge.Connection`, with the same
curvature, and gauge equivalence there is `Gauge.GaugeEquivalent`.

Gauge equivalence: restriction, symmetry, transitivity, the rule for a constant gauge, pure
gauges `X df`, the conjugation of the curvature, and a pair that is not equivalent.

Coulomb gauge: independence of the orthonormal basis, linear forms with and without it, the
Laplace equation for `X df`, and its failure to be gauge invariant.

For real matrices, as for `SO(3)`, the norms are again independent of the basis, with a value on
the unit ball of `ℝ⁴`.

Coordinate forms: `(P + y P Q) dx + Q dy` comes from the trivial connection by
`(1 + x P) (1 + y Q)`, and the norms of `x₀ X dx₁` and of `X dx₀` are computed.

Norms: independence of the orthonormal basis, exact values on the unit ball of `ℝ⁴` and on the
unit interval, finiteness on compact domains, definiteness, the comparison of the Sobolev norm with
the sum of two `L²` norms, and gauge invariance of the norm of the curvature for unitary groups.
-/

noncomputable section

namespace Gauge.DomainConnectionSanity

set_option maxSynthPendingDepth 3

open Set Metric MeasureTheory Filter
open scoped ContDiff ENNReal Topology Manifold Matrix.Norms.L2Operator

open DomainConnection

/-! ### Connections -/

section Examples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {s t : Set E}

/-- A connection is determined by its form on the domain. -/
theorem connection_ext {A B : DomainConnection G s} (h : ∀ x ∈ s, A.form x = B.form x) :
    A = B := by
  obtain ⟨a, _, _, _, ha⟩ := A
  obtain ⟨b, _, _, _, hb⟩ := B
  obtain rfl : a = b := funext fun x => (em (x ∈ s)).elim (h x) fun hx => by rw [ha x hx, hb x hx]
  rfl

/-- Every form that is smooth on the domain, with values in the Lie algebra, is the form of
exactly one connection, whatever it is outside the domain. -/
theorem existsUnique_form_eq (hs : UniqueDiffOn ℝ s) {a : E → E →L[ℝ] 𝔸}
    (ha : ContDiffOn ℝ ∞ a s) (h : ∀ x ∈ s, ∀ v, a x v ∈ lieAlgebra G) :
    ∃! A : DomainConnection G s, ∀ x ∈ s, A.form x = a x :=
  ⟨⟨s.indicator a, hs, ha.congr fun _ hx => indicator_of_mem hx a,
    fun x hx v => by rw [indicator_of_mem hx]; exact h x hx v,
    fun _ hx => indicator_of_notMem hx a⟩, fun _ hx => indicator_of_mem hx a,
    fun B hB => connection_ext fun x hx => (hB x hx).trans (indicator_of_mem hx a).symm⟩

/-- A form with affine coefficients and values in the Lie algebra is a connection, and its
partial derivatives are the coefficients of the linear part. -/
theorem exists_affine (hs : UniqueDiffOn ℝ s) (L : E →L[ℝ] 𝔸) (T : E →L[ℝ] E →L[ℝ] 𝔸)
    (h : ∀ x ∈ s, ∀ v, L v + T x v ∈ lieAlgebra G) :
    ∃ A : DomainConnection G s, (∀ x ∈ s, ∀ v, A.form x v = L v + T x v) ∧
      ∀ x ∈ s, ∀ u v, A.partialDeriv x u v = T u v := by
  have hd : ∀ x, HasFDerivAt (fun y => L + T y) T x := fun x => T.hasFDerivAt.const_add L
  obtain ⟨A, hA, -⟩ := existsUnique_form_eq (G := G) hs (a := fun y => L + T y)
    (contDiff_const.add T.contDiff).contDiffOn fun x hx v => by simpa using h x hx v
  refine ⟨A, fun x hx v => by simp [hA x hx], fun x hx u v => ?_⟩
  simp only [partialDeriv]
  rw [fderivWithin_congr hA (hA x hx), (hd x).hasFDerivWithinAt.fderivWithin (hs x hx)]

/-- A constant form with values in the Lie algebra is a connection on every closed ball. -/
theorem exists_const_closedBall {c : E} {r : ℝ} (hr : 0 < r) (L : E →L[ℝ] 𝔸)
    (h : ∀ v, L v ∈ lieAlgebra G) :
    ∃ A : DomainConnection G (closedBall c r), ∀ x ∈ closedBall c r, A.form x = L := by
  obtain ⟨A, hA, -⟩ := exists_affine (G := G)
    (uniqueDiffOn_convex (convex_closedBall c r)
      ((nonempty_ball.2 hr).mono (ball_subset_interior_closedBall))) L 0
    (fun x _ v => by simpa using h v)
  exact ⟨A, fun x hx => ContinuousLinearMap.ext fun v => by simpa using hA x hx v⟩

/-- There is no connection over a single point of a nontrivial space: derivatives there are not
unique. -/
theorem isEmpty_singleton [Nontrivial E] (x : E) : IsEmpty (DomainConnection G ({x} : Set E)) := by
  refine ⟨fun A => ?_⟩
  obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.1 (A.uniqueDiffOn x rfl).accPt univ univ_mem
  exact hne hy.2

/-- No `SU(2)`-connection takes the value `1`, which is not skew-Hermitian. -/
theorem not_exists_apply_eq_one :
    ¬ ∃ A : DomainConnection (Matrix.specialUnitaryGroup (Fin 2) ℂ) (Icc (0 : ℝ) 1),
      A.form 0 1 = 1 := by
  rintro ⟨A, hA⟩
  have h := (mem_lieAlgebra_specialUnitaryGroup_iff _).1
    (A.mem_lieAlgebra 0 (left_mem_Icc.2 zero_le_one) 1)
  rw [hA] at h
  simpa using h.2

/-- No connection on an interval has the form `|t| dt`, which is not smooth. -/
theorem not_exists_abs :
    ¬ ∃ A : DomainConnection (⊤ : Submonoid ℝ) (Icc (-1 : ℝ) 1),
      ∀ t ∈ Icc (-1 : ℝ) 1, A.form t 1 = |t| := by
  rintro ⟨A, hA⟩
  have h1 : DifferentiableWithinAt ℝ (fun t => A.form t 1) (Icc (-1 : ℝ) 1) 0 :=
    ((A.smoothOn 0 (by constructor <;> norm_num)).differentiableWithinAt (by simp)).clm_apply
      (differentiableWithinAt_const _)
  have hmem : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have h2 : (fun t => A.form t 1) =ᶠ[𝓝 0] fun t : ℝ => |t| :=
    eventually_of_mem hmem hA
  exact not_differentiableAt_abs_zero (h2.differentiableAt_iff.1 (h1.differentiableAt hmem))

/-- The curvature is skew in its two vectors. -/
theorem curvature_swap (A : DomainConnection G s) (x u v : E) :
    A.curvature x v u = -A.curvature x u v := by
  simp only [curvature]
  abel

/-- The curvature of a form with affine coefficients. -/
theorem curvature_of_affine {L : E →L[ℝ] 𝔸} {T : E →L[ℝ] E →L[ℝ] 𝔸} (A : DomainConnection G s)
    (hA : ∀ x ∈ s, A.form x = L + T x) {x : E} (hx : x ∈ s) (u v : E) :
    A.curvature x u v = T u v - T v u + ((L u + T x u) * (L v + T x v) -
      (L v + T x v) * (L u + T x u)) := by
  have hd : fderivWithin ℝ A.form s x = T := by
    rw [fderivWithin_congr hA (hA x hx)]
    exact (T.hasFDerivAt.const_add L).hasFDerivWithinAt.fderivWithin (A.uniqueDiffOn x hx)
  simp [curvature, partialDeriv, hd, hA x hx]

/-- A connection on the trivial bundle over the whole space restricts to every domain, with the
same curvature at interior points. -/
theorem exists_restrict (hs : UniqueDiffOn ℝ s) (A : Connection 𝓘(ℝ, E) E G) :
    ∃ B : DomainConnection G s, (∀ x ∈ s, ∀ v, B.form x v = A x ![v]) ∧
      ∀ x ∈ s, ∀ u v, B.curvature x u v = A.curvature x ![u, v] := by
  have hsm : ContDiff ℝ ∞ fun y : E => (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := 𝔸) (0 : Fin 1)).symm (A y) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸)
      (0 : Fin 1)).symm.contDiff.comp
        ((Manifold.isSmoothForm_self_iff (E := E) (V := 𝔸) (k := 1) A.toFun).1 A.smooth')
  have hv : ∀ (y v : E), (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := 𝔸) (0 : Fin 1)).symm (A y) v = A y ![v] := fun y v => by
    refine congrArg (A y) ?_
    funext j
    fin_cases j
    rfl
  obtain ⟨B, hB, -⟩ := existsUnique_form_eq (G := G) hs hsm.contDiffOn
    fun x _ v => by rw [hv]; exact A.mem_lieAlgebra' x ![v]
  refine ⟨B, fun x hx v => by rw [hB x hx, hv], fun x hx u v => ?_⟩
  have hd := (hsm.differentiable (by simp)).differentiableAt (x := x)
  simp only [curvature, partialDeriv, fderivWithin_congr hB (hB x hx), hB x hx,
    hd.fderivWithin (hs x hx), hv]
  have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
    funext j
    fin_cases j
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    funext j
    fin_cases j
    rfl
  have hA : DifferentiableAt ℝ (fun y : E => (show E [⋀^Fin 1]→L[ℝ] 𝔸 from A y)) x :=
    (((Manifold.isSmoothForm_self_iff (E := E) (V := 𝔸) (k := 1) A.toFun).1
      A.smooth').differentiable (by simp)).differentiableAt
  have hext : Manifold.extDeriv 𝓘(ℝ, E) A x ![u, v] =
      fderiv ℝ (fun y : E => A y ![v]) x u - fderiv ℝ (fun y : E => A y ![u]) x v := by
    refine (congrArg (fun ζ : E [⋀^Fin 2]→L[ℝ] 𝔸 => ζ ![u, v])
      (congrFun (Manifold.extDeriv_self (E := E) (V := 𝔸) (k := 1) A.toFun) x)).trans ?_
    rw [extDeriv_apply hA, Fin.sum_univ_two, h0, h1]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg]
    rfl
  have hc : ∀ w z : E, fderiv ℝ (fun y => (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := 𝔸) (0 : Fin 1)).symm (A y)) x z w =
      fderiv ℝ (fun y : E => A y ![w]) x z := fun w z => by
    rw [← funext fun y => hv y w, fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [hc, hc, ← hext]
  exact (congrArg (Manifold.extDeriv 𝓘(ℝ, E) A.toFun x ![u, v] + ·)
    (Manifold.wedgeOne_apply_one (ContinuousLinearMap.mul ℝ 𝔸) A.toFun A.toFun x u v)).symm

/-- Over the whole space the connections are those of `Gauge.Connection`. -/
theorem exists_connection_of_univ (B : DomainConnection G (univ : Set E)) :
    ∃ A : Connection 𝓘(ℝ, E) E G, ∀ x v, A x ![v] = B.form x v :=
  ⟨Connection.ofContDiff B.form (contDiffOn_univ.1 B.smoothOn)
    fun x v => B.mem_lieAlgebra x (mem_univ x) v, fun _ _ => rfl⟩

/-- Over the whole space gauge equivalence is that of `Gauge.GaugeEquivalent`. -/
theorem gaugeEquivalentOn_univ_iff (A A' : Connection 𝓘(ℝ, E) E G)
    (B B' : DomainConnection G (univ : Set E)) (hB : ∀ x v, B.form x v = A x ![v])
    (hB' : ∀ x v, B'.form x v = A' x ![v]) :
    B.GaugeEquivalentOn B' ↔ GaugeEquivalent A A' := by
  constructor
  · rintro ⟨-, g, hg, hmem, h⟩
    refine ⟨⟨g, (contDiffOn_univ.1 hg).contMDiff, fun x => (hmem x (mem_univ x)).1,
      fun x => (hmem x (mem_univ x)).2.1, fun x => (hmem x (mem_univ x)).2.2⟩, fun x v => ?_⟩
    rw [mfderiv_eq_fderiv]
    have := h x (mem_univ x) v
    rw [fderivWithin_univ] at this
    exact ((hB' x v).symm.trans this).trans (congrArg
      (fun X => Ring.inverse (g x) * X * g x + Ring.inverse (g x) * fderiv ℝ g x v) (hB x v))
  · rintro ⟨g, hg⟩
    refine ⟨subset_rfl, g, g.smooth'.contDiff.contDiffOn, fun x _ => ⟨g.mem' x, g.isUnit' x,
      g.inverse_mem' x⟩, fun x _ v => ?_⟩
    rw [hB, hB', fderivWithin_univ]
    have := hg x v
    rw [mfderiv_eq_fderiv] at this
    exact this

end Examples

/-! ### Gauge equivalence -/

section Equivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {s t r : Set E}

/-- A connection restricts to every smaller domain with unique derivatives, as a gauge
equivalent connection with the same partial derivatives; with `t = s` this is reflexivity. -/
theorem gaugeEquivalentOn_restrict (A : DomainConnection G s) (hts : t ⊆ s)
    (ht : UniqueDiffOn ℝ t) :
    ∃ B : DomainConnection G t, (∀ x ∈ t, B.form x = A.form x) ∧ A.GaugeEquivalentOn B ∧
      ∀ x ∈ t, ∀ u v, B.partialDeriv x u v = A.partialDeriv x u v := by
  obtain ⟨B, hB, -⟩ := existsUnique_form_eq (G := G) ht (A.smoothOn.mono hts)
    fun x hx => A.mem_lieAlgebra x (hts hx)
  refine ⟨B, hB, ⟨hts, fun _ => 1, contDiffOn_const, fun x _ => ⟨G.one_mem, isUnit_one,
      by rw [Ring.inverse_one]; exact G.one_mem⟩, fun x hx v => ?_⟩, fun x hx u v => ?_⟩
  · simp [hB x hx]
  · simp only [partialDeriv]
    rw [fderivWithin_congr hB (hB x hx), fderivWithin_subset hts (ht x hx)
      ((A.smoothOn x (hts hx)).differentiableWithinAt (by simp))]

/-- Gauge equivalence only relates a connection to connections on parts of its domain. -/
theorem not_gaugeEquivalentOn_of_not_subset (A : DomainConnection G s) (B : DomainConnection G t)
    (h : ¬ t ⊆ s) : ¬ A.GaugeEquivalentOn B := fun hAB => h hAB.1

/-- On one domain gauge equivalence is symmetric. -/
theorem gaugeEquivalentOn_symm [CompleteSpace 𝔸] {A B : DomainConnection G s}
    (h : A.GaugeEquivalentOn B) : B.GaugeEquivalentOn A := by
  obtain ⟨-, g, hg, hmem, h⟩ := h
  have hinv : ContDiffOn ℝ ∞ (fun x => Ring.inverse (g x)) s := fun x hx => by
    obtain ⟨u, hu⟩ := (hmem x hx).2.1
    exact (hu ▸ contDiffAt_ringInverse ℝ u).comp_contDiffWithinAt x (hg x hx)
  refine ⟨subset_rfl, fun x => Ring.inverse (g x), hinv, fun x hx => ?_, fun x hx v => ?_⟩
  · obtain ⟨u, hu⟩ := (hmem x hx).2.1
    refine ⟨(hmem x hx).2.2, (hmem x hx).2.1.ringInverse, ?_⟩
    simp only [← hu, Ring.inverse_unit, inv_inv]
    simpa [hu] using (hmem x hx).1
  · obtain ⟨u, hu⟩ := (hmem x hx).2.1
    have hd := (A.uniqueDiffOn x hx).eq
      (((hg x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt.mul'
        ((hinv x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt)
      ((hasFDerivWithinAt_const (1 : 𝔸) x s).congr (fun y hy => by
        obtain ⟨w, hw⟩ := (hmem y hy).2.1
        simp [← hw]) (by simp [← hu]))
    have hdv := congrArg (fun L : E →L[ℝ] 𝔸 => L v) hd
    simp [← hu] at hdv
    have e := h x hx v
    simp only [← hu, Ring.inverse_unit, inv_inv] at e ⊢
    generalize fderivWithin ℝ (fun x => Ring.inverse (g x)) s x v = d at hdv ⊢
    generalize fderivWithin ℝ g s x v = c at hdv e
    rw [e]
    have h1 : (u : 𝔸) * d = -(c * ↑u⁻¹) := eq_neg_of_add_eq_zero_left hdv
    rw [h1]
    simp [mul_add, add_mul, ← mul_assoc, add_assoc]

/-- Gauge equivalences compose. -/
theorem gaugeEquivalentOn_trans {A : DomainConnection G s} {B : DomainConnection G t}
    {C : DomainConnection G r} (h : A.GaugeEquivalentOn B) (h' : B.GaugeEquivalentOn C) :
    A.GaugeEquivalentOn C := by
  obtain ⟨hts, g, hg, hmem, h⟩ := h
  obtain ⟨hrt, k, hk, hmem', h'⟩ := h'
  refine ⟨hrt.trans hts, fun x => g x * k x, (hg.mono hrt).mul hk, fun x hx => ?_,
    fun x hx v => ?_⟩
  · obtain ⟨u, hu⟩ := (hmem x (hrt hx)).2.1
    obtain ⟨w, hw⟩ := (hmem' x hx).2.1
    refine ⟨G.mul_mem (hmem x (hrt hx)).1 (hmem' x hx).1,
      (hmem x (hrt hx)).2.1.mul (hmem' x hx).2.1, ?_⟩
    have e1 := (hmem x (hrt hx)).2.2
    have e2 := (hmem' x hx).2.2
    simp only [← hu, ← hw, Ring.inverse_unit, ← Units.val_mul, mul_inv_rev] at e1 e2 ⊢
    rw [Units.val_mul]
    exact G.mul_mem e2 e1
  · obtain ⟨u, hu⟩ := (hmem x (hrt hx)).2.1
    obtain ⟨w, hw⟩ := (hmem' x hx).2.1
    have hu' := C.uniqueDiffOn x hx
    have hgd : DifferentiableWithinAt ℝ g t x := (hg x (hrt hx)).differentiableWithinAt (by simp)
    have hd := ((hgd.hasFDerivWithinAt.mono hrt).mul'
      (((hk x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt)).fderivWithin hu'
    have hdv : fderivWithin ℝ (fun y => g y * k y) r x v =
        g x * fderivWithin ℝ k r x v + fderivWithin ℝ g t x v * k x := by
      rw [show (fun y => g y * k y) = g * k from rfl, hd]
      simp
    have e := h x (hrt hx) v
    have e' := h' x hx v
    rw [hdv, e', e]
    simp only [← hu, ← hw, Ring.inverse_unit, ← Units.val_mul, mul_inv_rev]
    simp only [Units.val_mul]
    simp [mul_add, add_mul, ← mul_assoc, add_assoc, add_comm]

/-- A constant gauge `c` carries the constant form `L` to `c⁻¹ L c`. -/
theorem gaugeEquivalentOn_const {A B : DomainConnection G s} {L : E →L[ℝ] 𝔸} {c : 𝔸ˣ}
    (hc : (c : 𝔸) ∈ G) (hc' : (↑c⁻¹ : 𝔸) ∈ G) (hA : ∀ x ∈ s, ∀ v, A.form x v = L v)
    (hB : ∀ x ∈ s, ∀ v, B.form x v = ↑c⁻¹ * L v * ↑c) : A.GaugeEquivalentOn B :=
  ⟨subset_rfl, fun _ => c, contDiffOn_const, fun _ _ => ⟨hc, c.isUnit,
    by rw [Ring.inverse_unit]; exact hc'⟩, fun x hx v => by
    rw [hA x hx, hB x hx]; simp⟩

/-- The gauge transformation `exp (f X)` carries the zero form to `X df`. -/
theorem gaugeEquivalentOn_pure [CompleteSpace 𝔸] {A B : DomainConnection G s} {f : E → ℝ} {X : 𝔸}
    (hX : X ∈ lieAlgebra G) (hf : ContDiff ℝ ∞ f) (hA : ∀ x ∈ s, ∀ v, A.form x v = 0)
    (hB : ∀ x ∈ s, ∀ v, B.form x v = fderiv ℝ f x v • X) : A.GaugeEquivalentOn B := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  refine ⟨subset_rfl, fun x => NormedSpace.exp (f x • X),
    (contDiff_iff_contDiffAt.2 fun x =>
      ((NormedSpace.exp_analytic (𝕂 := ℝ) (f x • X)).contDiffAt).comp (f := fun y => f y • X) x
        (hf.smul contDiff_const).contDiffAt).contDiffOn, fun x _ => ⟨hX (f x),
        NormedSpace.isUnit_exp _, ?_⟩, fun x hx v => ?_⟩
  · rw [Ring.inverse_exp, ← neg_smul]
    exact hX (-f x)
  · have hd : HasFDerivAt (fun y => NormedSpace.exp (f y • X))
        ((fderiv ℝ f x).smulRight (NormedSpace.exp (f x • X) * X)) x := by
      have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (f x)).hasFDerivAt.comp x
        ((hf.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
      refine h1.congr_fderiv ?_
      ext w
      simp
    rw [hd.hasFDerivWithinAt.fderivWithin (A.uniqueDiffOn x hx), hA x hx, hB x hx]
    simp [← mul_assoc, Ring.inverse_mul_cancel _ (NormedSpace.isUnit_exp (f x • X))]

/-- The curvature is conjugated by a gauge transformation, at the interior points and at the
limits of interior points: `g F' = F g`. -/
theorem exists_mul_curvature_eq {A : DomainConnection G s} {B : DomainConnection G t}
    (h : A.GaugeEquivalentOn B) :
    ∃ g : E → 𝔸, (∀ x ∈ t, g x ∈ G ∧ IsUnit (g x)) ∧
      ∀ x ∈ t, x ∈ closure (interior t) → ∀ u v,
        g x * B.curvature x u v = A.curvature x u v * g x := by
  obtain ⟨hts, g, hg, hmem, h⟩ := h
  refine ⟨g, fun x hx => ⟨(hmem x hx).1, (hmem x hx).2.1⟩, fun x hx hx' u v => ?_⟩
  have ht := B.uniqueDiffOn
  have hrel : ∀ y ∈ t, ∀ w, g y * B.form y w = A.form y w * g y + fderivWithin ℝ g t y w := by
    intro y hy w
    rw [h y hy w, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      Ring.mul_inverse_cancel _ (hmem y hy).2.1, one_mul, one_mul]
  have hγ : ContDiffWithinAt ℝ 2 g t x := (hg x hx).of_le (by decide)
  have hgd : DifferentiableWithinAt ℝ g t x := hγ.differentiableWithinAt (by norm_num)
  have hγ2 : DifferentiableWithinAt ℝ (fderivWithin ℝ g t) t x :=
    (hγ.fderivWithin_right ht (by norm_num) hx).differentiableWithinAt one_ne_zero
  have hsymm : fderivWithin ℝ (fderivWithin ℝ g t) t x u v =
      fderivWithin ℝ (fderivWithin ℝ g t) t x v u :=
    hγ.isSymmSndFDerivWithinAt (by simp) ht hx' hx u v
  have hBd : DifferentiableWithinAt ℝ B.form t x :=
    (B.smoothOn x hx).differentiableWithinAt (by simp)
  have hAd : DifferentiableWithinAt ℝ A.form s x :=
    (A.smoothOn x (hts hx)).differentiableWithinAt (by simp)
  have key : ∀ w z : E, g x * B.partialDeriv x z w + fderivWithin ℝ g t x z * B.form x w =
      A.form x w * fderivWithin ℝ g t x z + A.partialDeriv x z w * g x +
        fderivWithin ℝ (fderivWithin ℝ g t) t x z w := by
    intro w z
    have e1 := hgd.hasFDerivWithinAt.mul'
      (hBd.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const w x t))
    have e2 := (((hAd.hasFDerivWithinAt.mono hts).clm_apply (hasFDerivWithinAt_const w x t)).mul'
      hgd.hasFDerivWithinAt).add (hγ2.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const w x t))
    have e4 := (ht x hx).eq e1 (e2.congr (fun y hy => hrel y hy w) (hrel x hx w))
    have e5 := congrArg (fun L : E →L[ℝ] 𝔸 => L z) e4
    simpa [partialDeriv] using e5
  have K1 := key v u
  have K2 := key u v
  have hu0 := hrel x hx u
  have hv0 := hrel x hx v
  rw [hsymm] at K1
  simp only [curvature]
  generalize fderivWithin ℝ (fderivWithin ℝ g t) t x v u = c at K1 K2
  generalize B.partialDeriv x u v = P at K1 ⊢
  generalize B.partialDeriv x v u = Q at K2 ⊢
  generalize A.partialDeriv x u v = R at K1 ⊢
  generalize A.partialDeriv x v u = S at K2 ⊢
  generalize fderivWithin ℝ g t x u = m at K1 K2 hu0 hv0
  generalize fderivWithin ℝ g t x v = n at K1 K2 hu0 hv0
  generalize B.form x u = p at K1 K2 hu0 hv0 ⊢
  generalize B.form x v = q at K1 K2 hu0 hv0 ⊢
  generalize A.form x u = a at K1 K2 hu0 hv0 ⊢
  generalize A.form x v = b at K1 K2 hu0 hv0 ⊢
  generalize g x = γ at K1 K2 hu0 hv0 ⊢
  have K1' : γ * P = b * m + R * γ + c - m * q := eq_sub_of_add_eq K1
  have K2' : γ * Q = a * n + S * γ + c - n * p := eq_sub_of_add_eq K2
  calc γ * (P - Q + (p * q - q * p)) = γ * P - γ * Q + (γ * p) * q - (γ * q) * p := by noncomm_ring
    _ = (b * m + R * γ + c - m * q) - (a * n + S * γ + c - n * p) + (a * γ + m) * q -
          (b * γ + n) * p := by rw [K1', K2', hu0, hv0]
    _ = b * m + R * γ - a * n - S * γ + a * (γ * q) - b * (γ * p) := by noncomm_ring
    _ = b * m + R * γ - a * n - S * γ + a * (b * γ + n) - b * (a * γ + m) := by rw [hu0, hv0]
    _ = (R - S + (a * b - b * a)) * γ := by noncomm_ring

/-- On an open set, a connection with nonzero curvature is not gauge equivalent to a flat one. -/
theorem not_gaugeEquivalentOn_flat {A B : DomainConnection G s} (hs : IsOpen s) {x : E}
    (hx : x ∈ s) {u v : E} (hA : A.curvature x u v ≠ 0) (hB : B.curvature x u v = 0) :
    ¬ A.GaugeEquivalentOn B := by
  intro h
  obtain ⟨g, hg, hF⟩ := exists_mul_curvature_eq h
  have := hF x hx (subset_closure (hs.interior_eq.symm ▸ hx)) u v
  rw [hB, mul_zero] at this
  obtain ⟨c, hc⟩ := (hg x hx).2
  rw [← hc] at this
  exact hA ((Units.mul_left_eq_zero c).1 this.symm)

end Equivalence

/-- In the algebra of real `2 × 2` matrices the constant gauge `g = (1 1; 0 1)` carries the form
`X dt`, `X = (0 0; 1 0)`, to `g⁻¹ X g dt = (-1 -1; 1 1) dt`, not to `g X g⁻¹ dt`. -/
theorem exists_gaugeEquivalentOn_shear :
    ∃ A B : DomainConnection (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ)) (Icc (0 : ℝ) 1),
      A.form 0 1 = !![0, 0; 1, 0] ∧ B.form 0 1 = !![-1, -1; 1, 1] ∧ A.GaugeEquivalentOn B := by
  let g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
      by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  obtain ⟨A, hA, -⟩ := exists_affine (G := (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ)))
    (uniqueDiffOn_Icc (zero_lt_one' ℝ))
    (ContinuousLinearMap.toSpanSingleton ℝ (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)) 0
    (fun _ _ _ => mem_lieAlgebra_top _)
  obtain ⟨B, hB, -⟩ := exists_affine (G := (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ)))
    (uniqueDiffOn_Icc (zero_lt_one' ℝ))
    (ContinuousLinearMap.toSpanSingleton ℝ (!![-1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)) 0
    (fun _ _ _ => mem_lieAlgebra_top _)
  refine ⟨A, B, by simp [hA 0 (left_mem_Icc.2 zero_le_one)],
    by simp [hB 0 (left_mem_Icc.2 zero_le_one)], gaugeEquivalentOn_const (c := g)
    (L := ContinuousLinearMap.toSpanSingleton ℝ (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ))
    trivial trivial (fun x hx v => by simp [hA x hx]) (fun x hx v => ?_)⟩
  simp [hB x hx, g]

/-- In `SU(2)` the connection `J dt` on the unit interval is gauge equivalent to the trivial
one. -/
theorem exists_gaugeEquivalentOn_zero_specialUnitaryGroup :
    ∃ A B : DomainConnection (Matrix.specialUnitaryGroup (Fin 2) ℂ) (Icc (0 : ℝ) 1),
      A.form 0 1 = 0 ∧ B.form 0 1 = !![Complex.I, 0; 0, -Complex.I] ∧ A.GaugeEquivalentOn B := by
  have hJ : (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
    rw [mem_lieAlgebra_specialUnitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp [Matrix.trace_fin_two]
  obtain ⟨A, hA, -⟩ := exists_affine (G := Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (uniqueDiffOn_Icc (zero_lt_one' ℝ)) 0 0
    (fun _ _ _ t => by simp [NormedSpace.exp_zero])
  obtain ⟨B, hB, -⟩ := exists_affine (G := Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (uniqueDiffOn_Icc (zero_lt_one' ℝ))
    (ContinuousLinearMap.toSpanSingleton ℝ (!![Complex.I, 0; 0, -Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ)) 0
    (fun _ _ v => by simpa using smul_mem_lieAlgebra hJ v)
  exact ⟨A, B, by simp [hA 0 (left_mem_Icc.2 zero_le_one)],
    by simp [hB 0 (left_mem_Icc.2 zero_le_one)],
    gaugeEquivalentOn_pure (f := fun t => t) hJ contDiff_id (fun x hx v => by simp [hA x hx])
      (fun x hx v => by simp [hB x hx])⟩

/-! ### Coulomb gauge -/

section Coulomb

/-- The squares of the values of a linear function on the vectors of an orthonormal basis have
the same sum for every orthonormal basis. -/
theorem sum_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (ψ : E →ₗ[ℝ] ℝ) :
    ∑ i, ψ (b i) ^ 2 = ∑ i, ψ (stdOrthonormalBasis ℝ E i) ^ 2 := by
  let w := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap ψ)
  have hw : ∀ v, ψ v = inner ℝ w v := fun v => by
    simp [w]
  simp_rw [hw, OrthonormalBasis.sum_sq_inner_left]

/-- The trace of a bilinear map is the same in every orthonormal basis. -/
theorem sum_diagonal_eq {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] V) :
    ∑ i, B (b i) (b i) = ∑ i, B (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
  set e := stdOrthonormalBasis ℝ E
  have h : ∀ i, B (b i) (b i) =
      ∑ j, ∑ k, (inner ℝ (e j) (b i) * inner ℝ (b i) (e k) : ℝ) • B (e j) (e k) := by
    intro i
    conv_lhs => rw [← e.sum_repr' (b i)]
    simp [map_sum, map_smul, Finset.smul_sum, smul_smul, real_inner_comm (b i)]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [mul_comm])
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · rw [← Finset.sum_smul, b.sum_inner_mul_inner]
    simp
  · intro k _ hk
    rw [← Finset.sum_smul, b.sum_inner_mul_inner, e.orthonormal.inner_eq_zero (Ne.symm hk)]
    simp
  · simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {s : Set E}

/-- The partial derivatives of a connection, as a bilinear map. -/
def partialBilin (A : DomainConnection G s) (x : E) : E →ₗ[ℝ] E →ₗ[ℝ] 𝔸 :=
  LinearMap.mk₂ ℝ (A.partialDeriv x) (by simp [partialDeriv]) (by simp [partialDeriv])
    (by simp [partialDeriv]) (by simp [partialDeriv])

/-- The Coulomb condition says the same in every orthonormal basis. -/
theorem isCoulombGauge_iff {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : DomainConnection G s) :
    A.IsCoulombGauge ↔ ∀ x ∈ s, ∑ i, A.partialDeriv x (b i) (b i) = 0 :=
  forall_congr' fun x => imp_congr Iff.rfl (by
    rw [show (∑ i, A.partialDeriv x (b i) (b i)) = _ from sum_diagonal_eq b (partialBilin A x)]
    exact Iff.rfl)

/-- The linear form `⟪a, x⟫ ⟪b, dx⟫ X` is in Coulomb gauge exactly when `a` and `b` are
orthogonal or `X` vanishes: `x₁ dx₀ X` is, and `x₀ dx₀ X` is not. -/
theorem isCoulombGauge_linear_iff {a b : E} {X : 𝔸} (A : DomainConnection G s) (hs : s.Nonempty)
    (hA : ∀ x ∈ s, ∀ u v, A.partialDeriv x u v = (inner ℝ a u * inner ℝ b v : ℝ) • X) :
    A.IsCoulombGauge ↔ (inner ℝ a b : ℝ) • X = 0 := by
  have h : ∀ x ∈ s, ∑ i, A.partialDeriv x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) =
      (inner ℝ a b : ℝ) • X := fun x hx => by
    simp_rw [hA x hx, ← Finset.sum_smul, real_inner_comm _ b]
    rw [OrthonormalBasis.sum_inner_mul_inner]
  exact ⟨fun hc => (h _ hs.some_mem).symm.trans (hc _ hs.some_mem),
    fun h0 x hx => (h x hx).trans h0⟩

/-- A constant form is in Coulomb gauge. -/
theorem isCoulombGauge_const {A : DomainConnection G s} {L : E →L[ℝ] 𝔸}
    (hA : ∀ x ∈ s, A.form x = L) : A.IsCoulombGauge := fun x hx => by
  simp [partialDeriv, fderivWithin_congr hA (hA x hx)]

/-- The Coulomb condition only asks the sum to vanish: `x₀ dx₀ - x₁ dx₁` satisfies it. -/
theorem exists_isCoulombGauge_hyperbolic :
    ∃ A : DomainConnection (⊤ : Submonoid ℝ) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      A.IsCoulombGauge ∧ A.partialDeriv 0 (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) = 1 := by
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj
  obtain ⟨A, -, hA⟩ := exists_affine (G := (⊤ : Submonoid ℝ))
    (s := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (uniqueDiffOn_convex (convex_closedBall _ _)
      ((nonempty_ball.2 one_pos).mono ball_subset_interior_closedBall)) 0
    ((p 0).smulRight (p 0) - (p 1).smulRight (p 1)) (fun _ _ _ => mem_lieAlgebra_top _)
  refine ⟨A, (isCoulombGauge_iff (EuclideanSpace.basisFun (Fin 2) ℝ) A).2 fun x hx => ?_, ?_⟩
  · simp [Fin.sum_univ_two, hA x hx, p]
  · simp [hA 0 (by simp), p]

/-- The form `X df` is in Coulomb gauge on an open set exactly when `(Δ f) X` vanishes there. -/
theorem isCoulombGauge_fderiv_iff {A : DomainConnection G s} (hs : IsOpen s) {f : E → ℝ} {X : 𝔸}
    (hf : ContDiff ℝ ∞ f) (hA : ∀ x ∈ s, ∀ v, A.form x v = fderiv ℝ f x v • X) :
    A.IsCoulombGauge ↔ ∀ x ∈ s, (Laplacian.laplacian f x) • X = 0 := by
  refine forall_congr' fun x => imp_congr_right fun hx => ?_
  have h : fderivWithin ℝ A.form s x =
      fderivWithin ℝ (fun y => (fderiv ℝ f y).smulRight X) s x :=
    fderivWithin_congr (fun y hy => ContinuousLinearMap.ext fun v => by simp [hA y hy])
      (ContinuousLinearMap.ext fun v => by simp [hA x hx])
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have h2 : ∀ u v, A.partialDeriv x u v = (fderiv ℝ (fderiv ℝ f) x u v) • X := by
    intro u v
    simp only [partialDeriv, h]
    rw [fderivWithin_of_isOpen hs hx]
    have := (((ContinuousLinearMap.smulRightL ℝ E 𝔸).flip X).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] E →L[ℝ] 𝔸 => L u v) this
  simp_rw [h2, ← Finset.sum_smul, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_two_apply]
  simp

/-- The Coulomb condition is not gauge invariant: on the line `t dt` is gauge equivalent to zero
and is not in Coulomb gauge. -/
theorem exists_gaugeEquivalentOn_not_isCoulombGauge :
    ∃ A B : DomainConnection (⊤ : Submonoid ℝ) (Icc (0 : ℝ) 1),
      A.IsCoulombGauge ∧ ¬ B.IsCoulombGauge ∧ A.GaugeEquivalentOn B := by
  obtain ⟨A, hA, -⟩ := exists_affine (G := (⊤ : Submonoid ℝ)) (uniqueDiffOn_Icc (zero_lt_one' ℝ))
    0 0 (fun _ _ _ => mem_lieAlgebra_top _)
  obtain ⟨B, hB, hB'⟩ := exists_affine (G := (⊤ : Submonoid ℝ)) (uniqueDiffOn_Icc (zero_lt_one' ℝ))
    0 (ContinuousLinearMap.mul ℝ ℝ) (fun _ _ _ => mem_lieAlgebra_top _)
  refine ⟨A, B, isCoulombGauge_const (L := 0) (fun x hx => ContinuousLinearMap.ext fun v => by
    simpa using hA x hx v), fun hc => ?_, gaugeEquivalentOn_pure (f := fun t => t ^ 2 / 2)
    (mem_lieAlgebra_top (1 : ℝ)) ((contDiff_id.pow 2).div_const 2)
    (fun x hx v => by simp [hA x hx]) (fun x hx v => ?_)⟩
  · have := (isCoulombGauge_iff (OrthonormalBasis.singleton (Fin 1) ℝ) B).1 hc 0
      (left_mem_Icc.2 zero_le_one)
    simp [hB' 0 (left_mem_Icc.2 zero_le_one)] at this
  · have hd : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    simp [hB x hx, hd.hasFDerivAt.fderiv, mul_comm]

end Coulomb

/-! ### The norms -/

section Norms

variable {N : ℕ}

/-- The sum of the squared absolute values of the entries. -/
def entrySq (X : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ p, ∑ q, ‖X p q‖ ^ 2

theorem entrySq_nonneg (X : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ entrySq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem entrySq_eq_zero {X : Matrix (Fin N) (Fin N) ℂ} : entrySq X = 0 ↔ X = 0 := by
  simp only [entrySq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _, Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    sq_nonneg (‖_‖ : ℝ), Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h => Matrix.ext h, fun h => by simp [h]⟩

theorem entrySq_eq_trace (X : Matrix (Fin N) (Fin N) ℂ) :
    entrySq X = RCLike.re (X.conjTranspose * X).trace := by
  simp only [entrySq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, RCLike.re_to_complex]
  rw [Finset.sum_comm]
  simp [Complex.sq_norm, Complex.normSq_apply]

theorem entrySq_smul (c : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) :
    entrySq (c • X) = c ^ 2 * entrySq X := by
  simp [entrySq, mul_pow, Finset.mul_sum]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The squared entries of a linear map have the same sum in every orthonormal basis. -/
theorem sum_entrySq_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (L : E →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    ∑ i, entrySq (L (b i)) = ∑ i, entrySq (L (stdOrthonormalBasis ℝ E i)) := by
  have h : ∀ p q, ∑ i, ‖L (b i) p q‖ ^ 2 =
      ∑ i, ‖L (stdOrthonormalBasis ℝ E i) p q‖ ^ 2 := by
    intro p q
    let re' : E →ₗ[ℝ] ℝ :=
      { toFun := fun v => (L v p q).re
        map_add' := fun u v => by simp
        map_smul' := fun c v => by simp }
    let im' : E →ₗ[ℝ] ℝ :=
      { toFun := fun v => (L v p q).im
        map_add' := fun u v => by simp
        map_smul' := fun c v => by simp }
    have e : ∀ v, ‖L v p q‖ ^ 2 = re' v ^ 2 + im' v ^ 2 := fun v => by
      show ‖L v p q‖ ^ 2 = (L v p q).re ^ 2 + (L v p q).im ^ 2
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp_rw [e, Finset.sum_add_distrib, sum_sq_eq b]
  simp only [entrySq]
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin (Module.finrank ℝ E))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin (Module.finrank ℝ E))]
  exact Finset.sum_congr rfl fun q _ => h p q

/-- The squared entries of a bilinear map have the same sum in every orthonormal basis. -/
theorem sum_sum_entrySq_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    ∑ i, ∑ j, entrySq (B (b i) (b j)) =
      ∑ i, ∑ j, entrySq (B (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)) := by
  simp_rw [sum_entrySq_eq b (B _)]
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun j _ =>
    sum_entrySq_eq b (B.flip (stdOrthonormalBasis ℝ E j))).trans Finset.sum_comm

variable {G : Submonoid (Matrix (Fin N) (Fin N) ℂ)} {s t : Set E}

/-- The curvature, as a bilinear map. -/
def curvatureBilin (A : DomainConnection G s) (x : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.mk₂ ℝ (A.curvature x)
    (fun _ _ _ => by simp [curvature, partialDeriv, add_mul, mul_add]; abel)
    (fun c _ _ => by simp [curvature, partialDeriv, smul_sub, smul_add])
    (fun _ _ _ => by simp [curvature, partialDeriv, add_mul, mul_add]; abel)
    (fun c _ _ => by simp [curvature, partialDeriv, smul_sub, smul_add])

variable [MeasurableSpace E] [BorelSpace E]

/-- The norm of the curvature is the same in every orthonormal basis. -/
theorem curvatureL2Norm_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : DomainConnection G s) :
    A.curvatureL2Norm = (∫⁻ x in s, ENNReal.ofReal
      (2⁻¹ * ∑ i, ∑ j, entrySq (A.curvature x (b i) (b j)))) ^ (1 / 2 : ℝ) := by
  have h : ∀ x, ∑ i, ∑ j, entrySq (A.curvature x (b i) (b j)) = _ :=
    fun x => sum_sum_entrySq_eq b (curvatureBilin A x)
  simp_rw [h]
  rfl

/-- The Sobolev norm is the same in every orthonormal basis. -/
theorem sobolevNorm_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : DomainConnection G s) :
    A.sobolevNorm = (∫⁻ x in s, ENNReal.ofReal ((∑ i, entrySq (A.form x (b i))) +
      ∑ i, ∑ j, entrySq (A.partialDeriv x (b i) (b j)))) ^ (1 / 2 : ℝ) := by
  have h : ∀ x, ∑ i, entrySq (A.form x (b i)) = _ :=
    fun x => sum_entrySq_eq b (A.form x).toLinearMap
  have h' : ∀ x, ∑ i, ∑ j, entrySq (A.partialDeriv x (b i) (b j)) = _ :=
    fun x => sum_sum_entrySq_eq b (partialBilin A x)
  simp_rw [h, h']
  rfl

/-- For curvature with skew-Hermitian values, `|F|²` is the invariant norm `-tr F²`. -/
theorem curvatureL2Norm_eq_trace (hs : MeasurableSet s) (A : DomainConnection G s)
    (hF : ∀ x ∈ s, ∀ u v, (A.curvature x u v).conjTranspose = -A.curvature x u v) :
    A.curvatureL2Norm = (∫⁻ x in s, ENNReal.ofReal (-(2⁻¹ * ∑ i, ∑ j, RCLike.re
      (A.curvature x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j) *
        A.curvature x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)).trace))) ^
          (1 / 2 : ℝ) := by
  refine congrArg (fun r => r ^ (1 / 2 : ℝ)) (setLIntegral_congr_fun hs fun x hx => ?_)
  show ENNReal.ofReal (2⁻¹ * ∑ i, ∑ j, entrySq (A.curvature x _ _)) = _
  simp only [entrySq_eq_trace, hF x hx, neg_mul, Matrix.trace_neg, Complex.neg_re,
    RCLike.re_to_complex, Finset.sum_neg_distrib, mul_neg]

/-- The norm of a constant form. -/
theorem sobolevNorm_const (hs : MeasurableSet s) {A : DomainConnection G s}
    {L : E →L[ℝ] Matrix (Fin N) (Fin N) ℂ} (hA : ∀ x ∈ s, A.form x = L) :
    A.sobolevNorm =
      (ENNReal.ofReal (∑ i, entrySq (L (stdOrthonormalBasis ℝ E i))) * volume s) ^
        (1 / 2 : ℝ) := by
  refine congrArg (fun r => r ^ (1 / 2 : ℝ))
    ((setLIntegral_congr_fun hs fun x hx => ?_).trans (setLIntegral_const _ _))
  simp [partialDeriv, entrySq, fderivWithin_congr hA (hA x hx), hA x hx]

/-- The norm of the curvature of a constant form comes from the commutators of its values. -/
theorem curvatureL2Norm_const (hs : MeasurableSet s) {A : DomainConnection G s}
    {L : E →L[ℝ] Matrix (Fin N) (Fin N) ℂ} (hA : ∀ x ∈ s, A.form x = L) :
    A.curvatureL2Norm = (ENNReal.ofReal (2⁻¹ * ∑ i, ∑ j, entrySq
      (L (stdOrthonormalBasis ℝ E i) * L (stdOrthonormalBasis ℝ E j) -
        L (stdOrthonormalBasis ℝ E j) * L (stdOrthonormalBasis ℝ E i))) * volume s) ^
          (1 / 2 : ℝ) := by
  refine congrArg (fun r => r ^ (1 / 2 : ℝ))
    ((setLIntegral_congr_fun hs fun x hx => ?_).trans (setLIntegral_const _ _))
  simp [curvature, partialDeriv, entrySq, fderivWithin_congr hA (hA x hx), hA x hx]

/-- The form `⟪a, x⟫ ⟪b, dx⟫ X`, for orthonormal `a` and `b`, has curvature of constant size
`|X|`. -/
theorem curvatureL2Norm_linear (hs : MeasurableSet s) {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = (0 : ℝ)) {X : Matrix (Fin N) (Fin N) ℂ} (A : DomainConnection G s)
    (hA : ∀ x ∈ s, A.form x =
      (0 : E →L[ℝ] Matrix (Fin N) (Fin N) ℂ) +
        (innerSL ℝ a).smulRight ((innerSL ℝ b).smulRight X) x) :
    A.curvatureL2Norm = (ENNReal.ofReal (entrySq X) * volume s) ^ (1 / 2 : ℝ) := by
  refine congrArg (fun r => r ^ (1 / 2 : ℝ))
    ((setLIntegral_congr_fun hs fun x hx => ?_).trans (setLIntegral_const _ _))
  set e := stdOrthonormalBasis ℝ E
  have h : ∀ i j, entrySq (A.curvature x (e i) (e j)) =
      (inner ℝ a (e i) * inner ℝ b (e j) - inner ℝ a (e j) * inner ℝ b (e i)) ^ 2 * entrySq X := by
    intro i j
    rw [curvature_of_affine A hA hx, ← entrySq_smul]
    simp [sub_smul, smul_smul, mul_comm, mul_left_comm]
  show ENNReal.ofReal (2⁻¹ * ∑ i, ∑ j, entrySq (A.curvature x (e i) (e j))) = _
  have h2 : ∀ i j, (inner ℝ a (e i) * inner ℝ b (e j) - inner ℝ a (e j) * inner ℝ b (e i)) ^ 2 =
      (inner ℝ a (e i) ^ 2 * inner ℝ b (e j) ^ 2 + inner ℝ b (e i) ^ 2 * inner ℝ a (e j) ^ 2 -
        2 * (inner ℝ a (e i) * inner ℝ b (e i)) * (inner ℝ a (e j) * inner ℝ b (e j)) : ℝ) :=
    fun i j => by ring
  have h3 : ∑ i, inner ℝ a (e i) * inner ℝ b (e i) = (0 : ℝ) := by
    rw [← hab, ← e.sum_inner_mul_inner a b]
    simp_rw [real_inner_comm b]
  simp_rw [h, ← Finset.sum_mul, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, h3, e.sum_sq_inner_left, ha, hb]
  refine congrArg ENNReal.ofReal ?_
  ring

/-- On a ball of radius `r` the form `⟪a, x⟫ ⟪b, dx⟫ X`, for unit vectors `a` and `b`, has squared
Sobolev norm between `|X|²` and `(1 + r²) |X|²` times the volume. -/
theorem sobolevNorm_linear_bounds {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {r : ℝ}
    {X : Matrix (Fin N) (Fin N) ℂ} (A : DomainConnection G (closedBall (0 : E) r))
    (hA : ∀ x ∈ closedBall (0 : E) r, A.form x =
      (0 : E →L[ℝ] Matrix (Fin N) (Fin N) ℂ) +
        (innerSL ℝ a).smulRight ((innerSL ℝ b).smulRight X) x) :
    (ENNReal.ofReal (entrySq X) * volume (closedBall (0 : E) r)) ^ (1 / 2 : ℝ) ≤ A.sobolevNorm ∧
      A.sobolevNorm ≤ (ENNReal.ofReal ((1 + r ^ 2) * entrySq X) *
        volume (closedBall (0 : E) r)) ^ (1 / 2 : ℝ) := by
  set e := stdOrthonormalBasis ℝ E
  have h : ∀ x ∈ closedBall (0 : E) r, (∑ i, entrySq (A.form x (e i))) +
      ∑ i, ∑ j, entrySq (A.partialDeriv x (e i) (e j)) =
        (inner ℝ a x ^ 2 + 1) * entrySq X := by
    intro x hx
    have hd : fderivWithin ℝ A.form (closedBall 0 r) x =
        (innerSL ℝ a).smulRight ((innerSL ℝ b).smulRight X) := by
      rw [fderivWithin_congr hA (hA x hx)]
      exact ((((innerSL ℝ a).smulRight ((innerSL ℝ b).smulRight X))).hasFDerivAt.const_add
        0).hasFDerivWithinAt.fderivWithin (A.uniqueDiffOn x hx)
    simp [partialDeriv, hd, hA x hx, entrySq_smul, ← Finset.mul_sum, ← Finset.sum_mul,
      e.sum_sq_inner_left, ha, hb, add_mul]
  constructor <;> refine ENNReal.rpow_le_rpow ?_ (by norm_num) <;>
    rw [← setLIntegral_const (μ := volume)] <;>
    refine setLIntegral_mono' measurableSet_closedBall fun x hx => ENNReal.ofReal_le_ofReal ?_
  · exact le_of_le_of_eq (le_mul_of_one_le_left (entrySq_nonneg X)
      (le_add_of_nonneg_left (sq_nonneg _))) (h x hx).symm
  · refine le_of_eq_of_le (h x hx) (mul_le_mul_of_nonneg_right ?_ (entrySq_nonneg X))
    rw [add_comm]
    refine add_le_add le_rfl (sq_le_sq' ?_ ?_)
    all_goals
      have h1 := abs_real_inner_le_norm a x
      rw [ha, one_mul] at h1
      have h2 : ‖x‖ ≤ r := by simpa using hx
      cases abs_le.1 (h1.trans h2)
      linarith

end Norms

/-! ### Definiteness, finiteness and gauge invariance of the norms -/

section NormProperties

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {G : Submonoid (Matrix (Fin N) (Fin N) ℂ)} {s t : Set E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuousOn_entrySq {f : E → Matrix (Fin N) (Fin N) ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => entrySq (f x)) s :=
  continuousOn_finsetSum _ fun p _ => continuousOn_finsetSum _ fun q _ =>
    (((continuous_apply q).comp (continuous_apply p)).comp_continuousOn hf).norm.pow 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuousOn_partialDeriv (A : DomainConnection G s) (u v : E) :
    ContinuousOn (fun x => A.partialDeriv x u v) s :=
  ((A.smoothOn.continuousOn_fderivWithin A.uniqueDiffOn (by simp)).clm_apply
    continuousOn_const).clm_apply continuousOn_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuousOn_curvature (A : DomainConnection G s) (u v : E) :
    ContinuousOn (fun x => A.curvature x u v) s :=
  have ha : ∀ w, ContinuousOn (fun x => A.form x w) s := fun _ =>
    A.smoothOn.continuousOn.clm_apply continuousOn_const
  ((continuousOn_partialDeriv A u v).sub (continuousOn_partialDeriv A v u)).add
    (((ha u).mul (ha v)).sub ((ha v).mul (ha u)))

/-- On a compact domain both norms are finite. -/
theorem norms_lt_top (hs : IsCompact s) (A : DomainConnection G s) :
    A.curvatureL2Norm < ⊤ ∧ A.sobolevNorm < ⊤ := by
  have key : ∀ f : E → ℝ, ContinuousOn f s →
      (∫⁻ x in s, ENNReal.ofReal (f x)) ^ (1 / 2 : ℝ) < ⊤ := by
    intro f hf
    obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hf
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M))
        (hs.measure_lt_top (μ := (volume : Measure E))).ne) ?_)
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hs.measurableSet fun x hx =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM x hx))
  exact ⟨key _ (continuousOn_const.mul (continuousOn_finsetSum _ fun _ _ =>
      continuousOn_finsetSum _ fun _ _ => continuousOn_entrySq (continuousOn_curvature A _ _))),
    key _ ((continuousOn_finsetSum _ fun _ _ => continuousOn_entrySq
      (A.smoothOn.continuousOn.clm_apply continuousOn_const)).add
      (continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun _ _ =>
        continuousOn_entrySq (continuousOn_partialDeriv A _ _)))⟩

theorem lintegral_rpow_eq_zero_iff (hs : IsOpen s) {f : E → ℝ} (hf : ContinuousOn f s)
    (h0 : ∀ x ∈ s, 0 ≤ f x) :
    (∫⁻ x in s, ENNReal.ofReal (f x)) ^ (1 / 2 : ℝ) = 0 ↔ ∀ x ∈ s, f x = 0 := by
  rw [ENNReal.rpow_eq_zero_iff_of_pos (by norm_num),
    lintegral_eq_zero_iff' (f := fun x => ENNReal.ofReal (f x))
      (ENNReal.measurable_ofReal.comp_aemeasurable (hf.aemeasurable hs.measurableSet))]
  constructor
  · intro h x hx
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (g := fun _ => (0 : ℝ)) ?_ hs hf
      continuousOn_const hx
    filter_upwards [h, ae_restrict_mem hs.measurableSet] with y hy hys
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 hy) (h0 y hys)
  · intro h
    filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
    simp [h y hy]

/-- On an open set the norm of the curvature vanishes exactly for the flat connections. -/
theorem curvatureL2Norm_eq_zero_iff (hs : IsOpen s) (A : DomainConnection G s) :
    A.curvatureL2Norm = 0 ↔ ∀ x ∈ s, ∀ u v, A.curvature x u v = 0 := by
  set e := stdOrthonormalBasis ℝ E
  show (∫⁻ x in s, ENNReal.ofReal
    (2⁻¹ * ∑ i, ∑ j, entrySq (A.curvature x (e i) (e j)))) ^ (1 / 2 : ℝ) = 0 ↔ _
  refine (lintegral_rpow_eq_zero_iff hs
    (f := fun x => 2⁻¹ * ∑ i, ∑ j, entrySq (A.curvature x (e i) (e j)))
    (continuousOn_const.mul (continuousOn_finsetSum _ fun _ _ =>
      continuousOn_finsetSum _ fun _ _ => continuousOn_entrySq (continuousOn_curvature A _ _)))
    (fun x _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => entrySq_nonneg _))).trans ?_
  refine forall₂_congr fun x hx => ⟨fun h u v => ?_, fun h => by simp [h, entrySq_eq_zero.2]⟩
  simp [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => entrySq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => entrySq_nonneg _, entrySq_eq_zero] at h
  have hB : curvatureBilin A x = 0 :=
    e.toBasis.ext fun i => e.toBasis.ext fun j => by simpa [curvatureBilin] using h i j
  exact congrArg (fun B : E →ₗ[ℝ] E →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ => B u v) hB

/-- On an open set the Sobolev norm vanishes exactly for the zero form. -/
theorem sobolevNorm_eq_zero_iff (hs : IsOpen s) (A : DomainConnection G s) :
    A.sobolevNorm = 0 ↔ ∀ x ∈ s, A.form x = 0 := by
  set e := stdOrthonormalBasis ℝ E
  show (∫⁻ x in s, ENNReal.ofReal ((∑ i, entrySq (A.form x (e i))) +
    ∑ i, ∑ j, entrySq (A.partialDeriv x (e i) (e j)))) ^ (1 / 2 : ℝ) = 0 ↔ _
  have h1 : ∀ x, 0 ≤ ∑ i, entrySq (A.form x (e i)) :=
    fun x => Finset.sum_nonneg fun _ _ => entrySq_nonneg _
  have h2 : ∀ x, 0 ≤ ∑ i, ∑ j, entrySq (A.partialDeriv x (e i) (e j)) :=
    fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => entrySq_nonneg _
  refine (lintegral_rpow_eq_zero_iff hs (f := fun x => (∑ i, entrySq (A.form x (e i))) +
      ∑ i, ∑ j, entrySq (A.partialDeriv x (e i) (e j)))
    ((continuousOn_finsetSum _ fun _ _ => continuousOn_entrySq
      (A.smoothOn.continuousOn.clm_apply continuousOn_const)).add
      (continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun _ _ =>
        continuousOn_entrySq (continuousOn_partialDeriv A _ _)))
    (fun x _ => add_nonneg (h1 x) (h2 x))).trans ?_
  constructor
  · intro h x hx
    have h' := ((add_eq_zero_iff_of_nonneg (h1 x) (h2 x)).1 (h x hx)).1
    simp [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => entrySq_nonneg _, entrySq_eq_zero] at h'
    exact ContinuousLinearMap.coe_injective (e.toBasis.ext fun i => by simpa using h' i)
  · intro h x hx
    have hd : fderivWithin ℝ A.form s x = 0 := by
      rw [fderivWithin_congr h (h x hx)]
      simp
    simp [h x hx, partialDeriv, hd, entrySq_eq_zero.2]

/-- The norm is equivalent to the sum of the `L²` norms of the form and of its derivative: it is
at most that sum, which is at most `√2` times the norm. -/
theorem sobolevNorm_equivalent (hs : MeasurableSet s) (A : DomainConnection G s) {a d : ℝ≥0∞}
    (ha : a = (∫⁻ x in s, ENNReal.ofReal
      (∑ i, entrySq (A.form x (stdOrthonormalBasis ℝ E i)))) ^ (1 / 2 : ℝ))
    (hd : d = (∫⁻ x in s, ENNReal.ofReal (∑ i, ∑ j, entrySq (A.partialDeriv x
      (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)))) ^ (1 / 2 : ℝ)) :
    A.sobolevNorm ≤ a + d ∧ a + d ≤ 2 ^ (1 / 2 : ℝ) * A.sobolevNorm := by
  have h : A.sobolevNorm = (a ^ (2 : ℝ) + d ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [ha, hd, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero,
      ENNReal.rpow_one, ENNReal.rpow_one, ← lintegral_add_left']
    · refine congrArg (fun r => r ^ (1 / 2 : ℝ)) (lintegral_congr fun x => ?_)
      exact ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => entrySq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => entrySq_nonneg _)
    · exact ENNReal.measurable_ofReal.comp_aemeasurable (ContinuousOn.aemeasurable
        (continuousOn_finsetSum _ fun _ _ => continuousOn_entrySq
          (A.smoothOn.continuousOn.clm_apply continuousOn_const)) hs)
  have h2 : ∀ b : ℝ≥0∞, (b ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = b := fun b => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
  rw [h]
  constructor
  · refine (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans_eq ?_
    rw [h2, h2]
  · rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← h2 (a + d)]
    refine ENNReal.rpow_le_rpow ((ENNReal.rpow_add_le_mul_rpow_add_rpow a d one_le_two).trans_eq ?_)
      (by norm_num)
    norm_num

/-- Conjugation by a unitary matrix keeps the squared entries. -/
theorem entrySq_conj {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (F : Matrix (Fin N) (Fin N) ℂ) : entrySq (star U * F * U) = entrySq F := by
  rw [entrySq_eq_trace, entrySq_eq_trace, Matrix.star_eq_conjTranspose]
  have h : U * U.conjTranspose = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 hU
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [show U.conjTranspose * (F.conjTranspose * U) * (U.conjTranspose * F * U) =
      U.conjTranspose * (F.conjTranspose * (U * U.conjTranspose) * F * U) by
    simp only [Matrix.mul_assoc], h, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc,
    h, Matrix.mul_one]

/-- For a unitary group, connections gauge equivalent over an open set whose complement in the
first domain is null, as the open in the closed ball, have curvatures of the same norm. -/
theorem curvatureL2Norm_eq_of_gaugeEquivalentOn (hG : G ≤ Matrix.unitaryGroup (Fin N) ℂ)
    (ht : IsOpen t) (hst : t =ᵐ[volume] s) {A : DomainConnection G s} {B : DomainConnection G t}
    (h : A.GaugeEquivalentOn B) : A.curvatureL2Norm = B.curvatureL2Norm := by
  obtain ⟨g, hg, hF⟩ := exists_mul_curvature_eq h
  refine congrArg (fun r => r ^ (1 / 2 : ℝ)) ((setLIntegral_congr hst).symm.trans
    (setLIntegral_congr_fun ht.measurableSet fun x hx => ?_))
  show ENNReal.ofReal (2⁻¹ * ∑ i, ∑ j, entrySq (A.curvature x _ _)) =
    ENNReal.ofReal (2⁻¹ * ∑ i, ∑ j, entrySq (B.curvature x _ _))
  have hu : g x ∈ Matrix.unitaryGroup (Fin N) ℂ := hG (hg x hx).1
  have hB : ∀ u v, B.curvature x u v = star (g x) * A.curvature x u v * g x := fun u v => by
    rw [mul_assoc, ← hF x hx (subset_closure (ht.interior_eq.symm ▸ hx)) u v, ← mul_assoc,
      Matrix.mem_unitaryGroup_iff'.1 hu, one_mul]
  simp_rw [hB, entrySq_conj hu]

/-- The open and the closed ball differ by a null set, as gauge fixing needs. -/
theorem curvatureL2Norm_ball_eq [Nontrivial E] (hG : G ≤ Matrix.unitaryGroup (Fin N) ℂ) {r : ℝ}
    {A : DomainConnection G (closedBall (0 : E) r)} {B : DomainConnection G (ball (0 : E) r)}
    (h : A.GaugeEquivalentOn B) : A.curvatureL2Norm = B.curvatureL2Norm := by
  refine curvatureL2Norm_eq_of_gaugeEquivalentOn hG isOpen_ball ?_ h
  refine (ae_eq_of_subset_of_measure_ge ball_subset_closedBall ?_
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne)
  rw [Measure.addHaar_closedBall_eq_addHaar_ball]

end NormProperties

/-! ### Values on the unit ball of `ℝ⁴` and on the unit interval -/

theorem volume_unitBall_four :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
    Real.sq_sqrt Real.pi_pos.le]
  norm_num

/-- The matrix with entries `i`, `-i` on the diagonal. -/
def matJ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

theorem matJ_mem : matJ ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  rw [mem_lieAlgebra_specialUnitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matJ]
  · simp [matJ, Matrix.trace_fin_two]

theorem entrySq_matJ : entrySq matJ = 2 := by
  simp [entrySq, matJ, Fin.sum_univ_two]
  norm_num

/-- On the unit ball of `ℝ⁴` the `SU(2)` connection `c x₀ J dx₁` has curvature of `L²` norm
`|c| π`: connections of small nonzero curvature exist. -/
theorem exists_curvatureL2Norm_eq (c : ℝ) :
    ∃ A : DomainConnection (Matrix.specialUnitaryGroup (Fin 2) ℂ)
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
          A.form x (EuclideanSpace.single 1 1) = (c * x 0) • matJ) ∧
        A.curvatureL2Norm = ENNReal.ofReal (|c| * Real.pi) := by
  set a : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  set b : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  obtain ⟨A, hA, -⟩ := exists_affine (G := Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (s := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (uniqueDiffOn_convex (convex_closedBall _ _)
      ((nonempty_ball.2 one_pos).mono ball_subset_interior_closedBall)) 0
    ((innerSL ℝ a).smulRight ((innerSL ℝ b).smulRight (c • matJ)))
    (fun x _ v => by simpa [smul_smul] using smul_mem_lieAlgebra matJ_mem _)
  refine ⟨A, fun x hx => by simp [hA x hx, a, b, EuclideanSpace.inner_single_left, smul_smul, mul_comm],
    ?_⟩
  rw [curvatureL2Norm_linear measurableSet_closedBall (a := a) (b := b) (X := c • matJ)
    (by simp [a]) (by simp [b]) (by simp [a, b, EuclideanSpace.inner_single_left]) A
    (fun x hx => ContinuousLinearMap.ext fun v => hA x hx v), volume_unitBall_four, entrySq_smul,
    entrySq_matJ, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    show c ^ 2 * 2 * (Real.pi ^ 2 / 2) = (|c| * Real.pi) ^ 2 by rw [mul_pow, sq_abs]; ring,
    Real.sqrt_sq (by positivity)]

/-- On the unit interval the form `t J dt` has Sobolev norm `(8/3)^(1/2)`. -/
theorem exists_sobolevNorm_interval :
    ∃ A : DomainConnection (Matrix.specialUnitaryGroup (Fin 2) ℂ) (Icc (0 : ℝ) 1),
      (∀ t ∈ Icc (0 : ℝ) 1, A.form t 1 = t • matJ) ∧
        A.sobolevNorm = ENNReal.ofReal (Real.sqrt (8 / 3)) := by
  obtain ⟨A, hA, hA'⟩ := exists_affine (G := Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (uniqueDiffOn_Icc (zero_lt_one' ℝ)) 0
    ((ContinuousLinearMap.id ℝ ℝ).smulRight ((ContinuousLinearMap.id ℝ ℝ).smulRight matJ))
    (fun x _ v => by simpa [smul_smul] using smul_mem_lieAlgebra matJ_mem _)
  refine ⟨A, fun t ht => by simp [hA t ht], ?_⟩
  rw [sobolevNorm_eq_sum (OrthonormalBasis.singleton (Fin 1) ℝ) A,
    setLIntegral_congr_fun measurableSet_Icc (g := fun t => ENNReal.ofReal (2 * t ^ 2 + 2))
      (fun t ht => by
        show ENNReal.ofReal ((∑ i, _) + ∑ i, ∑ j, _) = _
        simp [hA t ht, hA' t ht, entrySq_smul, entrySq_matJ]
        ring_nf),
    ← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun t : ℝ => 2 * t ^ 2 + 2).integrableOn_Icc)
      (ae_of_all _ fun t => by positivity),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ENNReal.ofReal_rpow_of_nonneg (intervalIntegral.integral_nonneg zero_le_one
      fun t _ => by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
  norm_num

/-- Doubling a constant form multiplies the norm of its curvature by four. -/
theorem curvatureL2Norm_two_smul {N : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {G : Submonoid (Matrix (Fin N) (Fin N) ℂ)} {s : Set E} (hs : MeasurableSet s)
    (L : E →L[ℝ] Matrix (Fin N) (Fin N) ℂ) (A B : DomainConnection G s)
    (hA : ∀ x ∈ s, A.form x = L) (hB : ∀ x ∈ s, B.form x = (2 : ℝ) • L) :
    B.curvatureL2Norm = 4 * A.curvatureL2Norm := by
  have h : ∀ i j : Fin (Module.finrank ℝ E), entrySq (((2 : ℝ) • L) (stdOrthonormalBasis ℝ E i) *
      ((2 : ℝ) • L) (stdOrthonormalBasis ℝ E j) - ((2 : ℝ) • L) (stdOrthonormalBasis ℝ E j) *
      ((2 : ℝ) • L) (stdOrthonormalBasis ℝ E i)) = 4 ^ 2 * entrySq
        (L (stdOrthonormalBasis ℝ E i) * L (stdOrthonormalBasis ℝ E j) -
          L (stdOrthonormalBasis ℝ E j) * L (stdOrthonormalBasis ℝ E i)) := fun i j => by
    rw [← entrySq_smul]
    congr 1
    simp [smul_sub, smul_smul]
    norm_num
  rw [curvatureL2Norm_const hs hB, curvatureL2Norm_const hs hA]
  simp_rw [h, ← Finset.mul_sum]
  rw [show (2⁻¹ : ℝ) * (4 ^ 2 * _) = 4 ^ 2 * (2⁻¹ * _) from mul_left_comm _ _ _,
    ENNReal.ofReal_mul (by norm_num), mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- On the unit interval the constant form `2 J dt` has Sobolev norm `8^(1/2)`. -/
theorem sobolevNorm_interval_const
    (A : DomainConnection (Matrix.specialUnitaryGroup (Fin 2) ℂ) (Icc (0 : ℝ) 1))
    (hA : ∀ t ∈ Icc (0 : ℝ) 1,
      A.form t = ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℝ) • matJ)) :
    A.sobolevNorm = ENNReal.ofReal (Real.sqrt 8) := by
  rw [sobolevNorm_eq_sum (OrthonormalBasis.singleton (Fin 1) ℝ) A,
    setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ENNReal.ofReal 8)
      (fun t ht => by
        show ENNReal.ofReal ((∑ i, _) + ∑ i, ∑ j, _) = _
        simp [hA t ht, partialDeriv, fderivWithin_congr hA (hA t ht), entrySq_smul, entrySq_matJ]
        norm_num [entrySq_eq_zero.2]),
    setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow]
  norm_num

/-- The infinitesimal rotation about the third axis lies in the Lie algebra of `SO(3)`. -/
theorem rotation_mem_lieAlgebra : (!![0, -1, 0; 1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) ∈
    lieAlgebra (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  intro t
  let ι : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ := Complex.ofRealHom.mapMatrix
  have hmem : ι !![0, -1, 0; 1, 0, 0; 0, 0, 0] ∈ lieAlgebra ((Matrix.specialOrthogonalGroup (Fin 3) ℝ).map ι) :=
    (mem_lieAlgebra_map_specialOrthogonalGroup_three_iff _).2 ⟨_, by
      ext i j
      fin_cases i <;> fin_cases j <;> simp, rfl⟩
  obtain ⟨U, hU, hUt⟩ := hmem t
  have hexp : ι (NormedSpace.exp (t • !![0, -1, 0; 1, 0, 0; 0, 0, 0])) = NormedSpace.exp (t • ι !![0, -1, 0; 1, 0, 0; 0, 0, 0]) := by
    rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) ι
      (Continuous.matrix_map continuous_id Complex.continuous_ofReal) (t • !![0, -1, 0; 1, 0, 0; 0, 0, 0])
      ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix (Fin 3) (Fin 3) ℝ)).symm ▸
        edist_lt_top _ _)]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ι]
  have : U = NormedSpace.exp (t • !![0, -1, 0; 1, 0, 0; 0, 0, 0]) :=
    Matrix.map_injective Complex.ofReal_injective (hUt.trans hexp.symm)
  exact this ▸ hU

/-- The form `x₀ R dx₁`, for an infinitesimal rotation `R`, is an `SO(3)` connection that is not flat on the unit ball. -/
theorem exists_not_flat_specialOrthogonalGroup :
    ∃ A : DomainConnection (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      A.curvature 0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) ≠ 0 := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
  have hR : R ∈ lieAlgebra (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
    rotation_mem_lieAlgebra
  set a : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  set b : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  obtain ⟨A, hA, -⟩ := exists_affine (G := Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (s := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (uniqueDiffOn_convex (convex_closedBall _ _)
      ((nonempty_ball.2 one_pos).mono ball_subset_interior_closedBall)) 0
    ((innerSL ℝ a).smulRight ((innerSL ℝ b).smulRight R))
    (fun x _ v => by simpa [smul_smul] using smul_mem_lieAlgebra hR _)
  refine ⟨A, fun h => ?_⟩
  rw [curvature_of_affine (L := 0) A (fun x hx => ContinuousLinearMap.ext fun v => hA x hx v)
    (by simp) a b] at h
  have h10 := congrFun (congrFun h 1) 0
  simp [a, b, R, EuclideanSpace.inner_single_left] at h10

/-! ### Real matrices: the case of `SO(3)` -/

section RealMatrices

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The squared entries of a linear map into real matrices have the same sum in every orthonormal
basis. -/
theorem sum_sq_entries_real_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (L : E →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) :
    ∑ i, ∑ p, ∑ q, ‖L (b i) p q‖ ^ 2 =
      ∑ i, ∑ p, ∑ q, ‖L (stdOrthonormalBasis ℝ E i) p q‖ ^ 2 := by
  have h : ∀ p q, ∑ i, ‖L (b i) p q‖ ^ 2 =
      ∑ i, ‖L (stdOrthonormalBasis ℝ E i) p q‖ ^ 2 := fun p q => by
    simp_rw [Real.norm_eq_abs, sq_abs]
    exact sum_sq_eq b ((Matrix.entryLinearMap ℝ ℝ p q).comp L)
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin (Module.finrank ℝ E))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin (Module.finrank ℝ E))]
  exact Finset.sum_congr rfl fun q _ => h p q

/-- The squared entries of a bilinear map into real matrices have the same sum in every
orthonormal basis. -/
theorem sum_sum_sq_entries_real_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) :
    ∑ i, ∑ j, ∑ p, ∑ q, ‖B (b i) (b j) p q‖ ^ 2 =
      ∑ i, ∑ j, ∑ p, ∑ q,
        ‖B (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j) p q‖ ^ 2 := by
  rw [Finset.sum_congr rfl fun i _ => sum_sq_entries_real_eq b (B (b i)), Finset.sum_comm]
  exact (Finset.sum_congr rfl fun j _ =>
    sum_sq_entries_real_eq b (B.flip (stdOrthonormalBasis ℝ E j))).trans Finset.sum_comm

variable {G : Submonoid (Matrix (Fin N) (Fin N) ℝ)} {s : Set E} [MeasurableSpace E] [BorelSpace E]

/-- For real matrices both norms are the same in every orthonormal basis. -/
theorem norms_real_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : DomainConnection G s) :
    A.curvatureL2Norm = (∫⁻ x in s, ENNReal.ofReal
        (2⁻¹ * ∑ i, ∑ j, ∑ p, ∑ q, ‖A.curvature x (b i) (b j) p q‖ ^ 2)) ^ (1 / 2 : ℝ) ∧
      A.sobolevNorm = (∫⁻ x in s, ENNReal.ofReal ((∑ i, ∑ p, ∑ q, ‖A.form x (b i) p q‖ ^ 2) +
        ∑ i, ∑ j, ∑ p, ∑ q, ‖A.partialDeriv x (b i) (b j) p q‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  let F : E → E →ₗ[ℝ] E →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ := fun x =>
    LinearMap.mk₂ ℝ (A.curvature x)
      (fun _ _ _ => by simp [curvature, partialDeriv, add_mul, mul_add]; abel)
      (fun c _ _ => by simp [curvature, partialDeriv, smul_sub, smul_add])
      (fun _ _ _ => by simp [curvature, partialDeriv, add_mul, mul_add]; abel)
      (fun c _ _ => by simp [curvature, partialDeriv, smul_sub, smul_add])
  have h1 : ∀ x, ∑ i, ∑ j, ∑ p, ∑ q, ‖A.curvature x (b i) (b j) p q‖ ^ 2 = _ :=
    fun x => sum_sum_sq_entries_real_eq b (F x)
  have h2 : ∀ x, ∑ i, ∑ p, ∑ q, ‖A.form x (b i) p q‖ ^ 2 = _ :=
    fun x => sum_sq_entries_real_eq b (A.form x).toLinearMap
  have h3 : ∀ x, ∑ i, ∑ j, ∑ p, ∑ q, ‖A.partialDeriv x (b i) (b j) p q‖ ^ 2 = _ :=
    fun x => sum_sum_sq_entries_real_eq b (partialBilin A x)
  simp_rw [h1, h2, h3]
  exact ⟨rfl, rfl⟩

end RealMatrices

/-- On the unit ball of `ℝ⁴` the form `R dx₀`, for the infinitesimal rotation `R` about the third
axis, is an `SO(3)` connection in Coulomb gauge with zero curvature and Sobolev norm `π`. -/
theorem exists_sobolevNorm_specialOrthogonalGroup :
    ∃ A : DomainConnection (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      A.IsCoulombGauge ∧ A.curvatureL2Norm = 0 ∧ A.sobolevNorm = ENNReal.ofReal Real.pi := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
  have hR : R ∈ lieAlgebra (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
    rotation_mem_lieAlgebra
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    (EuclideanSpace.proj (0 : Fin 4)).smulRight R
  obtain ⟨A, hA⟩ := exists_const_closedBall (G := Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (c := (0 : EuclideanSpace ℝ (Fin 4))) one_pos L fun v => smul_mem_lieAlgebra hR (v 0)
  have hd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ u v,
      A.partialDeriv x u v = 0 := fun x hx u v => by
    show fderivWithin ℝ A.form _ x u v = 0
    rw [fderivWithin_congr hA (hA x hx), fderivWithin_const_apply]
    rfl
  have hF : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ u v,
      A.curvature x u v = 0 := fun x hx u v => by
    simp [curvature, hd x hx, hA x hx, L, smul_smul, mul_comm]
  refine ⟨A, isCoulombGauge_const (L := L) hA, ?_, ?_⟩
  · rw [(norms_real_eq_sum (EuclideanSpace.basisFun (Fin 4) ℝ) A).1,
      setLIntegral_congr_fun measurableSet_closedBall (g := fun _ => 0) fun x hx => by
        simp [hF x hx]]
    simp
  · rw [(norms_real_eq_sum (EuclideanSpace.basisFun (Fin 4) ℝ) A).2,
      setLIntegral_congr_fun measurableSet_closedBall (g := fun _ => ENNReal.ofReal 2) fun x hx => by
        simp [hd x hx, hA x hx, L, R, Fin.sum_univ_three]
        norm_num,
      setLIntegral_const, volume_unitBall_four, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      show (2 : ℝ) * (Real.pi ^ 2 / 2) = Real.pi ^ 2 by ring, Real.sqrt_sq Real.pi_pos.le]

/-! ### Small instances in the plane -/

/-- On the plane a flat connection and one that is not flat are never gauge equivalent. -/
theorem not_gaugeEquivalentOn_plane
    (A B : DomainConnection (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ)) (univ : Set (ℝ × ℝ)))
    (hA : A.curvature 0 (1, 0) (0, 1) = 0) (hB : B.curvature 0 (1, 0) (0, 1) ≠ 0) :
    ¬ A.GaugeEquivalentOn B ∧ ¬ B.GaugeEquivalentOn A :=
  ⟨fun h => not_gaugeEquivalentOn_flat isOpen_univ (mem_univ 0) hB hA (gaugeEquivalentOn_symm h),
    not_gaugeEquivalentOn_flat isOpen_univ (mem_univ 0) hB hA⟩

/-- On the plane it is enough that `∂₀ a₀ + ∂₁ a₁` vanishes. -/
theorem isCoulombGauge_plane
    (A : DomainConnection (⊤ : Submonoid ℝ) (univ : Set (EuclideanSpace ℝ (Fin 2))))
    (hA : ∀ x, ∑ k, A.partialDeriv x (EuclideanSpace.basisFun (Fin 2) ℝ k)
      (EuclideanSpace.basisFun (Fin 2) ℝ k) = 0) : A.IsCoulombGauge :=
  (isCoulombGauge_iff (EuclideanSpace.basisFun (Fin 2) ℝ) A).2 fun x _ => hA x

/-- On a disc the `SU(2)` form `⟪a, x⟫ ⟪b, dx⟫ J`, for orthonormal `a` and `b`, has curvature of
squared size `2`. -/
theorem curvatureL2Norm_disc (a b : EuclideanSpace ℝ (Fin 2)) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = (0 : ℝ))
    (A : DomainConnection (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hA : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, A.form x =
      (innerSL ℝ a).smulRight ((innerSL ℝ b).smulRight matJ) x) :
    A.curvatureL2Norm =
      (ENNReal.ofReal 2 * volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ (1 / 2 : ℝ) := by
  have h := curvatureL2Norm_linear measurableSet_closedBall ha hb hab A fun x hx => by
    rw [hA x hx, zero_add]
  rwa [entrySq_matJ] at h

/-- On a disc of radius `1 / 2` all first derivatives count in the Sobolev norm. -/
theorem le_sobolevNorm_disc (a b : EuclideanSpace ℝ (Fin 2)) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (A : DomainConnection (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)))
    (hA : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), A.form x =
      (innerSL ℝ a).smulRight ((innerSL ℝ b).smulRight matJ) x) :
    (ENNReal.ofReal 2 * volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))) ^
      (1 / 2 : ℝ) ≤ A.sobolevNorm := by
  have h := (sobolevNorm_linear_bounds ha hb A fun x hx => by rw [hA x hx, zero_add]).1
  rwa [entrySq_matJ] at h

/-! ### Coordinate forms -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝔸 : Type*} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {s t : Set E}

/-- No `SU(2)`-connection on a domain takes the value `1` at one of its points. -/
theorem form_ne_one {A : DomainConnection (Matrix.specialUnitaryGroup (Fin 2) ℂ) s} {x : E}
    (hx : x ∈ s) (v : E) : A.form x v ≠ 1 := by
  intro h
  have h' := (mem_lieAlgebra_specialUnitaryGroup_iff _).1 (A.mem_lieAlgebra x hx v)
  rw [h] at h'
  have h2 := h'.2
  simp at h2

/-- Gauge equivalence asks the second domain to lie in the first. -/
theorem not_gaugeEquivalentOn {A : DomainConnection G s} {A' : DomainConnection G t} {x : E}
    (hx : x ∈ t) (hxs : x ∉ s) : ¬ A.GaugeEquivalentOn A' :=
  fun h => hxs (h.1 hx)

/-- On the plane, `(1 + x P) (1 + y Q)` carries the trivial connection to
`(P + y P Q) dx + Q dy`, where `P² = Q² = Q P = 0`: the inverse is on the left in `g⁻¹ dg`. -/
theorem gaugeEquivalentOn_plane [CompleteSpace 𝔸] {P Q : 𝔸} (hP : P * P = 0) (hQ : Q * Q = 0)
    (hQP : Q * P = 0) {A A' : DomainConnection (⊤ : Submonoid 𝔸) (univ : Set (ℝ × ℝ))}
    (hA : ∀ x v, A.form x v = 0)
    (hA' : ∀ (x v : ℝ × ℝ), A'.form x v = v.1 • (P + x.2 • (P * Q)) + v.2 • Q) :
    A.GaugeEquivalentOn A' := by
  let g : ℝ × ℝ → 𝔸 := fun p => (1 + p.1 • P) * (1 + p.2 • Q)
  have hinv : ∀ p : ℝ × ℝ, Ring.inverse (g p) = (1 - p.2 • Q) * (1 - p.1 • P) ∧ IsUnit (g p) := by
    intro p
    let a : 𝔸ˣ := ⟨1 + p.1 • P, 1 - p.1 • P, by simp [mul_sub, add_mul, hP],
      by simp [mul_add, sub_mul, hP]⟩
    let b : 𝔸ˣ := ⟨1 + p.2 • Q, 1 - p.2 • Q, by simp [mul_sub, add_mul, hQ],
      by simp [mul_add, sub_mul, hQ]⟩
    exact ⟨Ring.inverse_unit (a * b), (a * b).isUnit⟩
  refine ⟨subset_rfl, g, ?_, fun p _ => ⟨trivial, (hinv p).2, trivial⟩, fun p _ v => ?_⟩
  · exact (((contDiff_const.add (contDiff_fst.smul contDiff_const)).mul
      (contDiff_const.add (contDiff_snd.smul contDiff_const)))).contDiffOn
  have hd : HasFDerivAt g ((1 + p.1 • P) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Q) +
      MulOpposite.op (1 + p.2 • Q) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight P)) p :=
    ((hasFDerivAt_fst.smul_const P).const_add 1).mul'
      ((hasFDerivAt_snd.smul_const Q).const_add 1)
  rw [hA', hA, (hinv p).1, fderivWithin_univ, hd.fderiv]
  simp only [mul_zero, zero_mul, zero_add, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, op_smul_eq_mul]
  simp only [mul_add, add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    smul_smul, mul_assoc, hP, hQ, hQP, ← mul_assoc Q P, ← mul_assoc P P, zero_mul, smul_zero,
    mul_zero, smul_add, sub_zero, add_zero]
  module

end Coordinates

/-- The norm of the curvature of `x₀ X dx₁` is `(vol s · |X|²)^(1/2)`, and its Sobolev norm is at
least as large. -/
theorem norms_monomial {N : ℕ} {G : Submonoid (Matrix (Fin N) (Fin N) ℂ)}
    {s : Set (EuclideanSpace ℝ (Fin 4))} (hs : MeasurableSet s) (X : Matrix (Fin N) (Fin N) ℂ)
    (A : DomainConnection G s) (hA : ∀ x ∈ s, ∀ v, A.form x v = (x 0 * v 1) • X) :
    A.curvatureL2Norm =
        (ENNReal.ofReal (∑ p, ∑ q, ‖X p q‖ ^ 2) * volume s) ^ (1 / 2 : ℝ) ∧
      (ENNReal.ofReal (∑ p, ∑ q, ‖X p q‖ ^ 2) * volume s) ^ (1 / 2 : ℝ) ≤ A.sobolevNorm := by
  let T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ]
      Matrix (Fin N) (Fin N) ℂ := (EuclideanSpace.proj (0 : Fin 4)).smulRight
    ((EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight X)
  have hform : ∀ x ∈ s, A.form x = T x := fun x hx => by
    ext v
    simp [hA x hx, T, mul_smul]
  have hd : ∀ x ∈ s, ∀ u v, A.partialDeriv x u v = (u 0 * v 1) • X := fun x hx u v => by
    show fderivWithin ℝ A.form s x u v = _
    rw [fderivWithin_congr hform (hform x hx),
      T.hasFDerivWithinAt.fderivWithin (A.uniqueDiffOn x hx)]
    simp [T, smul_smul]
  have hc : ∀ x ∈ s, ∀ u v, A.curvature x u v = (u 0 * v 1 - v 0 * u 1) • X := fun x hx u v => by
    simp only [curvature, hd x hx, hA x hx, smul_mul_assoc, mul_smul_comm, smul_smul,
      sub_smul]
    rw [mul_comm (x 0 * v 1) (x 0 * u 1), sub_self, add_zero]
  have hsq : ∀ (c : ℝ), ∑ p, ∑ q, ‖(c • X) p q‖ ^ 2 = c ^ 2 * ∑ p, ∑ q, ‖X p q‖ ^ 2 := fun c => by
    simp only [Matrix.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
  constructor
  · rw [curvatureL2Norm_eq_sum (EuclideanSpace.basisFun (Fin 4) ℝ), ← setLIntegral_const]
    congr 1
    refine setLIntegral_congr_fun hs fun x hx => ?_
    simp only [entrySq, hc x hx, hsq, Fin.sum_univ_four, EuclideanSpace.basisFun_apply,
      PiLp.single_apply]
    simp (config := { decide := true })
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · rw [sobolevNorm_eq_sum (EuclideanSpace.basisFun (Fin 4) ℝ), ← setLIntegral_const]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    filter_upwards [ae_restrict_mem hs] with x hx
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [entrySq, hd x hx, hA x hx, hsq, Fin.sum_univ_four, EuclideanSpace.basisFun_apply,
      PiLp.single_apply]
    simp (config := { decide := true })
    positivity

/-- The Sobolev norm of a constant form `X dx₀` is `(vol s · |X|²)^(1/2)`. -/
theorem sobolevNorm_dx {N : ℕ} {G : Submonoid (Matrix (Fin N) (Fin N) ℂ)}
    {s : Set (EuclideanSpace ℝ (Fin 4))} (hs : MeasurableSet s) (X : Matrix (Fin N) (Fin N) ℂ)
    (A : DomainConnection G s) (hA : ∀ x ∈ s, ∀ v, A.form x v = v 0 • X) :
    A.sobolevNorm = (ENNReal.ofReal (∑ p, ∑ q, ‖X p q‖ ^ 2) * volume s) ^ (1 / 2 : ℝ) := by
  have hform : ∀ x ∈ s, A.form x =
      (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight X :=
    fun x hx => by
      ext v
      simp [hA x hx]
  have hd : ∀ x ∈ s, ∀ u v, A.partialDeriv x u v = 0 := fun x hx u v => by
    show fderivWithin ℝ A.form s x u v = _
    rw [fderivWithin_congr hform (hform x hx), fderivWithin_const_apply]
    rfl
  rw [sobolevNorm_eq_sum (EuclideanSpace.basisFun (Fin 4) ℝ), ← setLIntegral_const]
  congr 1
  refine setLIntegral_congr_fun hs fun x hx => ?_
  simp only [entrySq, hd x hx, hA x hx, Fin.sum_univ_four, EuclideanSpace.basisFun_apply,
    PiLp.single_apply]
  simp

end Gauge.DomainConnectionSanity

end
