/-
Three functions on the identity strip, tested against the clauses of a special Morse function.
-/
import Canon.Lemmas.Bordism.StripSeparable

/-!
# Functions on the identity strip with critical points

The identity strip of one open string is the unit square with its bottom edge as source and
its top edge as target.  This file works out three functions on it of the form
`A(t) + W(s) B(t)` that have critical points off the bottom and top edges:

* `OpenClosedStrip.flatFun`, `1/2 + 4 (t - 1/2)³ + s² t (1 - t) (t - 1/2)`: its only critical
  point is `(0, 1/2)`, where the derivative and the Hessian vanish;
* `OpenClosedStrip.twinFun`, `t + 2 (1 - 2 s)² t (1 - t) (1 - 2 t)`: its critical points are
  `(0, 1/2)` and `(1, 1/2)`, both non-degenerate, with the same value `1/2`;
* `OpenClosedStrip.foldFun`, `t (6 t² - 9 t + 4) + 3 s t³ (1 - t)`: its critical points are
  `(0, 1/3)` and `(0, 2/3)` on the left edge, both non-degenerate, with the values `5/9` and
  `4/9`; the derivative does not vanish there, it only takes one sign on the inward cone.

A fourth, `OpenClosedStrip.edgeFun`, has a degenerate critical point where the derivative does not
vanish. All are smooth, take their values in `[0, 1]`, vanish exactly on the bottom edge, are
`1` exactly on the top edge and have a surjective derivative along these two edges.
-/

open Set Filter Topology Manifold SquareTwoBordism ColouredUnitSquare Polynomial
open scoped ContDiff

noncomputable section

namespace OpenClosedStrip

variable {S : Type}

/-- A real number `f = t g` with `1 - f = (1 - t) g'`, where `t` lies in `[0, 1]` and `g`, `g'`
are positive, lies in `[0, 1]`, vanishes exactly when `t = 0` and is `1` exactly when
`t = 1`. -/
theorem values_of_factor {f g g' t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (e0 : f = t * g)
    (e1 : 1 - f = (1 - t) * g') (hg : 0 < g) (hg' : 0 < g') :
    f ∈ Icc (0 : ℝ) 1 ∧ (f = 0 ↔ t = 0) ∧ (f = 1 ↔ t = 1) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [e0]
    exact mul_nonneg ht0 hg.le
  · have h := mul_nonneg (sub_nonneg.2 ht1) hg'.le
    linarith
  · rw [e0, mul_eq_zero]
    exact ⟨fun h => h.resolve_right hg.ne', Or.inl⟩
  · constructor
    · intro h
      have h' : (1 - t) * g' = 0 := by rw [← e1, h, sub_self]
      have h'' := (mul_eq_zero.1 h').resolve_right hg'.ne'
      linarith
    · intro h
      rw [h, sub_self, zero_mul] at e1
      linarith

/-- The clauses of a special Morse function on the identity strip that concern the values and
the bottom and top edges, for a function `A(t) + W(s) B(t)`: it is smooth, and if it lies in
`[0, 1]`, vanishes exactly at height `0`, is `1` exactly at height `1` and has
`A'(t) + W(s) B'(t) ≠ 0` at these two heights, then it vanishes exactly on the source, is `1`
exactly on the target and has a surjective derivative on both. -/
theorem sepFun_strip_clauses (A W B : ℝ[X]) (l r : S)
    (hval : ∀ p : Sq, sepFun A W B p ∈ Icc (0 : ℝ) 1 ∧
      (sepFun A W B p = 0 ↔ (tc p : ℝ) = 0) ∧ (sepFun A W B p = 1 ↔ (tc p : ℝ) = 1))
    (hb : ∀ p : Sq, (tc p : ℝ) = 0 ∨ (tc p : ℝ) = 1 →
      A.derivative.eval (tc p : ℝ) + W.eval (sc p : ℝ) * B.derivative.eval (tc p : ℝ) ≠ 0) :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ (sepFun A W B) ∧
      (∀ p, sepFun A W B p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, sepFun A W B p = 0 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : EuclideanSpace ℝ (Fin 2)) ∈ stdOneManifold 0 (stringObject l r).seq ∧
            (strip l r).chart q = p) ∧
      (∀ p, sepFun A W B p = 1 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : EuclideanSpace ℝ (Fin 2)) ∈
              stdOneManifold (stringObject l r).length (stringObject l r).seq ∧
            (strip l r).chart q = p) ∧
      ∀ q, (strip l r).chart q ∉
        criticalSet (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) (sepFun A W B) := by
  have hco : ∀ (u : unitInterval) (c : unitInterval), (u : ℝ) = c ↔ u = c := fun u c =>
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  refine ⟨contMDiff_sepFun A W B, fun p => (hval p).1, fun (p : Sq) => ?_, fun (p : Sq) => ?_,
    fun q => ?_⟩
  · exact ((hval p).2.1.trans (hco (tc p) 0)).trans (exists_source_strip_chart_iff l r p).symm
  · exact ((hval p).2.2.trans (hco (tc p) 1)).trans (exists_target_strip_chart_iff l r p).symm
  · have hq : (strip l r).chart q ∈ face0 := range_strip_chart l r ▸ mem_range_self q
    refine notMem_criticalSet_sepFun A W B _ (hb _ ?_)
    rcases hq with h | h
    · exact Or.inl (congrArg Subtype.val (show tc ((strip l r).chart q) = 0 from h))
    · exact Or.inr (congrArg Subtype.val (show tc ((strip l r).chart q) = 1 from h))

/-! ### A function with a degenerate critical point -/

/-- The polynomial `4 t³ - 6 t² + 3 t = 1/2 + 4 (t - 1/2)³`. -/
def flatA : ℝ[X] := C 4 * X ^ 3 - C 6 * X ^ 2 + C 3 * X

/-- The polynomial `s²`. -/
def flatW : ℝ[X] := X ^ 2

/-- The polynomial `-t³ + 3/2 t² - 1/2 t = t (1 - t) (t - 1/2)`. -/
def flatB : ℝ[X] := -X ^ 3 + C (3 / 2) * X ^ 2 - C (1 / 2) * X

/-- The function `1/2 + 4 (t - 1/2)³ + s² t (1 - t) (t - 1/2)` on the unit square. -/
def flatFun (x : Sq) : ℝ :=
  1 / 2 + 4 * ((tc x : ℝ) - 1 / 2) ^ 3 +
    (sc x : ℝ) ^ 2 * (tc x : ℝ) * (1 - (tc x : ℝ)) * ((tc x : ℝ) - 1 / 2)

/-- The function `flatFun` is the function `A(t) + W(s) B(t)` of the polynomials `flatA`, `flatW`
and `flatB`. -/
theorem flatFun_eq : flatFun = sepFun flatA flatW flatB := by
  funext x
  simp [flatFun, sepFun, flatA, flatW, flatB]
  ring

/-- For the polynomials `A`, `W`, `B` of `flatFun`, the derivative `A'(t) + W(s) B'(t)` of `A(t) +
W(s) B(t)` along `t` is `(t - 1/2)² (12 - 3 s²) + s² / 4`. -/
theorem flat_dt (s t : ℝ) :
    flatA.derivative.eval t + flatW.eval s * flatB.derivative.eval t =
      (t - 1 / 2) ^ 2 * (12 - 3 * s ^ 2) + s ^ 2 / 4 := by
  simp [flatA, flatW, flatB]
  ring

/-- For the polynomials `A`, `W`, `B` of `flatFun`, the derivative `W'(s) B(t)` of `A(t) + W(s)
B(t)` along `s` is `2 s t (1 - t) (t - 1/2)`. -/
theorem flat_ds (s t : ℝ) :
    flatW.derivative.eval s * flatB.eval t = 2 * s * (t * (1 - t) * (t - 1 / 2)) := by
  simp [flatW, flatB]
  ring

/-- For the polynomials `A`, `W`, `B` of `flatFun`, the second derivative `W''(s) B(t)` of `A(t) +
W(s) B(t)` along `s` is `2 t (1 - t) (t - 1/2)`. -/
theorem flat_dss (s t : ℝ) :
    flatW.derivative.derivative.eval s * flatB.eval t = 2 * (t * (1 - t) * (t - 1 / 2)) := by
  simp [flatW, flatB]
  ring

/-- For the polynomials `A`, `W`, `B` of `flatFun`, the mixed second derivative `W'(s) B'(t)` of
`A(t) + W(s) B(t)` is `2 s (1/4 - 3 (t - 1/2)²)`. -/
theorem flat_dst (s t : ℝ) :
    flatW.derivative.eval s * flatB.derivative.eval t =
      2 * s * (1 / 4 - 3 * (t - 1 / 2) ^ 2) := by
  simp [flatW, flatB]
  ring

/-- The point `(0, 1/2)` of the unit square. -/
def leftMid : Sq := pt 0 ⟨1 / 2, by norm_num, by norm_num⟩

/-- The point `(1, 1/2)` of the unit square. -/
def rightMid : Sq := pt 1 ⟨1 / 2, by norm_num, by norm_num⟩

/-- The function `flatFun` takes its values in `[0, 1]`; it is `0` exactly at the points with second
coordinate `t = 0`, and `1` exactly at the points with `t = 1`. -/
theorem flat_values (p : Sq) :
    flatFun p ∈ Icc (0 : ℝ) 1 ∧ (flatFun p = 0 ↔ (tc p : ℝ) = 0) ∧
      (flatFun p = 1 ↔ (tc p : ℝ) = 1) := by
  obtain ⟨hs0, hs1⟩ := (sc p).2
  obtain ⟨ht0, ht1⟩ := (tc p).2
  have h1 : 0 ≤ (sc p : ℝ) ^ 2 := sq_nonneg _
  have h2 : (sc p : ℝ) ^ 2 ≤ 1 := by nlinarith
  refine values_of_factor ht0 ht1
    (g := 4 * (tc p : ℝ) ^ 2 - 6 * tc p + 3 +
      (sc p : ℝ) ^ 2 * (((tc p : ℝ) - 1 / 2) * (1 - tc p)))
    (g' := 4 * (tc p : ℝ) ^ 2 - 2 * tc p + 1 + (sc p : ℝ) ^ 2 * ((tc p : ℝ) * (1 / 2 - tc p)))
    (by unfold flatFun; ring) (by unfold flatFun; ring) ?_ ?_
  · nlinarith [sq_nonneg ((tc p : ℝ) - 3 / 4), mul_nonneg h1
      (show (0 : ℝ) ≤ ((tc p : ℝ) - 1 / 2) * (1 - tc p) + 1 / 2 by nlinarith)]
  · nlinarith [sq_nonneg ((tc p : ℝ) - 1 / 4), mul_nonneg h1
      (show (0 : ℝ) ≤ (tc p : ℝ) * (1 / 2 - tc p) + 1 / 2 by nlinarith)]

/-- For `s` in `[0, 1]`, the expression `(t - 1/2)² (12 - 3 s²) + s² / 4` of `flat_dt` vanishes only
for `s = 0` and `t = 1/2`. -/
theorem flat_dt_eq_zero {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : (t - 1 / 2) ^ 2 * (12 - 3 * s ^ 2) + s ^ 2 / 4 = 0) : s = 0 ∧ t = 1 / 2 := by
  have h1 : 0 ≤ (t - 1 / 2) ^ 2 * (12 - 3 * s ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have h2 : s ^ 2 = 0 := by nlinarith [sq_nonneg s]
  have hs : s = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
  subst hs
  have h3 : (t - 1 / 2) ^ 2 = 0 := by nlinarith
  exact ⟨rfl, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)⟩

/-- Off the bottom and top edges the only critical point of `OpenClosedStrip.flatFun` is
`(0, 1/2)`. -/
theorem flat_critical (l r : S) {p : Sq} (hp : p ∉ range (strip l r).chart)
    (hc : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) flatFun p) :
    (sc p : ℝ) = 0 ∧ (tc p : ℝ) = 1 / 2 := by
  obtain ⟨h0, h1⟩ := (notMem_range_strip_chart_iff l r p).1 hp
  rw [flatFun_eq] at hc
  by_contra hne
  refine not_isConeCriticalPoint_sepFun flatA flatW flatB p ?_ h0 h1 hc
  rw [flat_dt]
  exact fun h => hne (flat_dt_eq_zero (sc p).2.1 (sc p).2.2 h)

/-- `OpenClosedStrip.flatFun` satisfies every clause of a special Morse function on the
identity strip but the non-degeneracy of its critical points. -/
theorem flat_clauses (l r : S) :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ flatFun ∧
      (∀ p, flatFun p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, flatFun p = 0 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : EuclideanSpace ℝ (Fin 2)) ∈ stdOneManifold 0 (stringObject l r).seq ∧
            (strip l r).chart q = p) ∧
      (∀ p, flatFun p = 1 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : EuclideanSpace ℝ (Fin 2)) ∈
              stdOneManifold (stringObject l r).length (stringObject l r).seq ∧
            (strip l r).chart q = p) ∧
      (∀ q, (strip l r).chart q ∉
        criticalSet (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) flatFun) ∧
      InjOn flatFun {p | p ∉ range (strip l r).chart ∧
        IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) flatFun p} := by
  have hv : ∀ p : Sq, sepFun flatA flatW flatB p ∈ Icc (0 : ℝ) 1 ∧
      (sepFun flatA flatW flatB p = 0 ↔ (tc p : ℝ) = 0) ∧
      (sepFun flatA flatW flatB p = 1 ↔ (tc p : ℝ) = 1) := by
    rw [← flatFun_eq]
    exact flat_values
  have h := sepFun_strip_clauses flatA flatW flatB l r hv (fun p hp => by
    have hs1 : (sc p : ℝ) ^ 2 ≤ 1 := by nlinarith [(sc p).2.1, (sc p).2.2]
    rw [flat_dt]
    rcases hp with h | h <;> rw [h] <;> nlinarith)
  rw [← flatFun_eq] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun a ha b hb _ => ?_⟩
  obtain ⟨a0, a1⟩ := flat_critical l r ha.1 ha.2
  obtain ⟨b0, b1⟩ := flat_critical l r hb.1 hb.2
  exact ext_coord (a0.trans b0.symm) (a1.trans b1.symm)

/-- The point `(0, 1/2)` is a degenerate critical point of `OpenClosedStrip.flatFun`, off the
bottom and top edges of the strip. -/
theorem flat_degenerate (l r : S) :
    ∃ p : Sq, (sc p : ℝ) = 0 ∧ (tc p : ℝ) = 1 / 2 ∧ p ∉ range (strip l r).chart ∧
      IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) flatFun p ∧
      ¬HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2) flatFun p := by
  have es : (sc leftMid : ℝ) = 0 := rfl
  have et : (tc leftMid : ℝ) = 1 / 2 := rfl
  refine ⟨leftMid, es, et, (notMem_range_strip_chart_iff l r _).2
    ⟨by rw [et]; norm_num, by rw [et]; norm_num⟩, ?_, ?_⟩
  · rw [flatFun_eq]
    exact isConeCriticalPoint_sepFun _ _ _ _ (by rw [flat_ds, es]; norm_num)
      (by rw [flat_dt, es, et]; norm_num)
  · rw [flatFun_eq]
    exact not_isNondegenerateConeCriticalPoint_sepFun _ _ _ _ (by rw [flat_ds, es]; norm_num)
      (by rw [flat_dt, es, et]; norm_num) (by rw [flat_dss, et]; norm_num)
      (by rw [flat_dst, es]; norm_num)

/-! ### A function with two critical points of the same value -/

/-- The polynomial `t`. -/
def twinA : ℝ[X] := X

/-- The polynomial `8 s² - 8 s + 2 = 2 (1 - 2 s)²`. -/
def twinW : ℝ[X] := C 8 * X ^ 2 - C 8 * X + C 2

/-- The polynomial `2 t³ - 3 t² + t = t (1 - t) (1 - 2 t)`. -/
def twinB : ℝ[X] := C 2 * X ^ 3 - C 3 * X ^ 2 + X

/-- The function `t + 2 (1 - 2 s)² t (1 - t) (1 - 2 t)` on the unit square. -/
def twinFun (x : Sq) : ℝ :=
  (tc x : ℝ) + 2 * (1 - 2 * (sc x : ℝ)) ^ 2 *
    ((tc x : ℝ) * (1 - (tc x : ℝ)) * (1 - 2 * (tc x : ℝ)))

/-- The function `twinFun` is the function `A(t) + W(s) B(t)` of the polynomials `twinA`, `twinW`
and `twinB`. -/
theorem twinFun_eq : twinFun = sepFun twinA twinW twinB := by
  funext x
  simp [twinFun, sepFun, twinA, twinW, twinB]
  ring

/-- For the polynomials `A`, `W`, `B` of `twinFun`, the derivative `A'(t) + W(s) B'(t)` of `A(t) +
W(s) B(t)` along `t` is `4 s (1 - s) + 12 (1 - 2 s)² (t - 1/2)²`. -/
theorem twin_dt (s t : ℝ) :
    twinA.derivative.eval t + twinW.eval s * twinB.derivative.eval t =
      4 * (s * (1 - s)) + 12 * ((1 - 2 * s) ^ 2 * (t - 1 / 2) ^ 2) := by
  simp [twinA, twinW, twinB]
  ring

/-- For the polynomials `A`, `W`, `B` of `twinFun`, the derivative `W'(s) B(t)` of `A(t) + W(s)
B(t)` along `s` is `(16 s - 8) t (1 - t) (1 - 2 t)`. -/
theorem twin_ds (s t : ℝ) :
    twinW.derivative.eval s * twinB.eval t = (16 * s - 8) * (t * (1 - t) * (1 - 2 * t)) := by
  simp [twinW, twinB]
  ring

/-- For the polynomials `A`, `W`, `B` of `twinFun`, the second derivative `W''(s) B(t)` of `A(t) +
W(s) B(t)` along `s` is `16 t (1 - t) (1 - 2 t)`. -/
theorem twin_dss (s t : ℝ) :
    twinW.derivative.derivative.eval s * twinB.eval t = 16 * (t * (1 - t) * (1 - 2 * t)) := by
  simp [twinW, twinB]
  ring

/-- For the polynomials `A`, `W`, `B` of `twinFun`, the mixed second derivative `W'(s) B'(t)` of
`A(t) + W(s) B(t)` is `(16 s - 8) (6 t² - 6 t + 1)`. -/
theorem twin_dst (s t : ℝ) :
    twinW.derivative.eval s * twinB.derivative.eval t =
      (16 * s - 8) * (6 * t ^ 2 - 6 * t + 1) := by
  simp [twinW, twinB]
  ring

/-- For the polynomials `A`, `W`, `B` of `twinFun`, the second derivative `A''(t) + W(s) B''(t)` of
`A(t) + W(s) B(t)` along `t` is `2 (1 - 2 s)² (12 t - 6)`. -/
theorem twin_dtt (s t : ℝ) :
    twinA.derivative.derivative.eval t + twinW.eval s * twinB.derivative.derivative.eval t =
      2 * (1 - 2 * s) ^ 2 * (12 * t - 6) := by
  simp [twinA, twinW, twinB]
  ring

/-- The function `twinFun` takes its values in `[0, 1]`; it is `0` exactly at the points with second
coordinate `t = 0`, and `1` exactly at the points with `t = 1`. -/
theorem twin_values (p : Sq) :
    twinFun p ∈ Icc (0 : ℝ) 1 ∧ (twinFun p = 0 ↔ (tc p : ℝ) = 0) ∧
      (twinFun p = 1 ↔ (tc p : ℝ) = 1) := by
  obtain ⟨hs0, hs1⟩ := (sc p).2
  obtain ⟨ht0, ht1⟩ := (tc p).2
  have h1 : 0 ≤ (1 - 2 * (sc p : ℝ)) ^ 2 := sq_nonneg _
  have h2 : (1 - 2 * (sc p : ℝ)) ^ 2 ≤ 1 := by nlinarith
  refine values_of_factor ht0 ht1
    (g := 1 + 2 * (1 - 2 * (sc p : ℝ)) ^ 2 * ((1 - (tc p : ℝ)) * (1 - 2 * tc p)))
    (g' := 1 - 2 * (1 - 2 * (sc p : ℝ)) ^ 2 * ((tc p : ℝ) * (1 - 2 * tc p)))
    (by unfold twinFun; ring) (by unfold twinFun; ring) ?_ ?_
  · nlinarith [mul_nonneg h1 (sq_nonneg ((tc p : ℝ) - 3 / 4))]
  · nlinarith [mul_nonneg h1 (sq_nonneg ((tc p : ℝ) - 1 / 4))]

/-- For `s` in `[0, 1]`, the expression `4 s (1 - s) + 12 (1 - 2 s)² (t - 1/2)²` of `twin_dt`
vanishes only for `t = 1/2` and `s = 0` or `s = 1`. -/
theorem twin_dt_eq_zero {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : 4 * (s * (1 - s)) + 12 * ((1 - 2 * s) ^ 2 * (t - 1 / 2) ^ 2) = 0) :
    (s = 0 ∨ s = 1) ∧ t = 1 / 2 := by
  have h1 : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.2 hs1)
  have h2 : 0 ≤ (1 - 2 * s) ^ 2 * (t - 1 / 2) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 : s * (1 - s) = 0 := by linarith
  have h4 : (1 - 2 * s) ^ 2 * (t - 1 / 2) ^ 2 = 0 := by linarith
  have hs : s = 0 ∨ s = 1 := by
    rcases mul_eq_zero.1 h3 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (by linarith)
  have h5 : (1 - 2 * s) ^ 2 = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  rw [h5, one_mul] at h4
  exact ⟨hs, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)⟩

/-- Off the bottom and top edges the critical points of `OpenClosedStrip.twinFun` lie at
`(0, 1/2)` and `(1, 1/2)`. -/
theorem twin_critical (l r : S) {p : Sq} (hp : p ∉ range (strip l r).chart)
    (hc : IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) twinFun p) :
    ((sc p : ℝ) = 0 ∨ (sc p : ℝ) = 1) ∧ (tc p : ℝ) = 1 / 2 := by
  obtain ⟨h0, h1⟩ := (notMem_range_strip_chart_iff l r p).1 hp
  rw [twinFun_eq] at hc
  by_contra hne
  refine not_isConeCriticalPoint_sepFun twinA twinW twinB p ?_ h0 h1 hc
  rw [twin_dt]
  exact fun h => hne (twin_dt_eq_zero (sc p).2.1 (sc p).2.2 h)

/-- A point `(0, 1/2)` or `(1, 1/2)` is a non-degenerate critical point of
`OpenClosedStrip.twinFun`. -/
theorem twin_nondegenerate {p : Sq} (hs : (sc p : ℝ) = 0 ∨ (sc p : ℝ) = 1)
    (ht : (tc p : ℝ) = 1 / 2) :
    HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2) twinFun p := by
  rw [twinFun_eq]
  refine isNondegenerateConeCriticalPoint_sepFun _ _ _ _ (by rw [twin_ds, ht]; norm_num) ?_ ?_
  · rw [twin_dt, ht]
    rcases hs with h | h <;> rw [h] <;> norm_num
  · rw [twin_dss, twin_dtt, twin_dst, ht]
    rcases hs with h | h <;> rw [h] <;> norm_num

/-- `OpenClosedStrip.twinFun` satisfies every clause of a special Morse function on the
identity strip but the distinct critical values. -/
theorem twin_clauses (l r : S) :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ twinFun ∧
      (∀ p, twinFun p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, twinFun p = 0 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : EuclideanSpace ℝ (Fin 2)) ∈ stdOneManifold 0 (stringObject l r).seq ∧
            (strip l r).chart q = p) ∧
      (∀ p, twinFun p = 1 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : EuclideanSpace ℝ (Fin 2)) ∈
              stdOneManifold (stringObject l r).length (stringObject l r).seq ∧
            (strip l r).chart q = p) ∧
      (∀ q, (strip l r).chart q ∉
        criticalSet (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) twinFun) ∧
      ∀ p ∉ range (strip l r).chart,
        IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) twinFun p →
          HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2) twinFun p := by
  have hv : ∀ p : Sq, sepFun twinA twinW twinB p ∈ Icc (0 : ℝ) 1 ∧
      (sepFun twinA twinW twinB p = 0 ↔ (tc p : ℝ) = 0) ∧
      (sepFun twinA twinW twinB p = 1 ↔ (tc p : ℝ) = 1) := by
    rw [← twinFun_eq]
    exact twin_values
  have h := sepFun_strip_clauses twinA twinW twinB l r hv (fun p hp => by
    have hs1 := mul_nonneg (sc p).2.1 (sub_nonneg.2 (sc p).2.2)
    rw [twin_dt]
    rcases hp with h | h <;> rw [h] <;> nlinarith [sq_nonneg (1 - 2 * (sc p : ℝ))])
  rw [← twinFun_eq] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun p hp hc => ?_⟩
  obtain ⟨hs, ht⟩ := twin_critical l r hp hc
  exact twin_nondegenerate hs ht

/-- The points `(0, 1/2)` and `(1, 1/2)` are two non-degenerate critical points of
`OpenClosedStrip.twinFun` off the bottom and top edges of the strip, with the same value. -/
theorem twin_same_value (l r : S) :
    ∃ p q : Sq, (sc p : ℝ) = 0 ∧ (tc p : ℝ) = 1 / 2 ∧ (sc q : ℝ) = 1 ∧ (tc q : ℝ) = 1 / 2 ∧
      p ∉ range (strip l r).chart ∧ q ∉ range (strip l r).chart ∧
      HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2) twinFun p ∧
      HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2) twinFun q ∧
      twinFun p = 1 / 2 ∧ twinFun q = 1 / 2 := by
  have es : (sc leftMid : ℝ) = 0 := rfl
  have et : (tc leftMid : ℝ) = 1 / 2 := rfl
  have es' : (sc rightMid : ℝ) = 1 := rfl
  have et' : (tc rightMid : ℝ) = 1 / 2 := rfl
  refine ⟨leftMid, rightMid, es, et, es', et',
    (notMem_range_strip_chart_iff l r _).2 ⟨by rw [et]; norm_num, by rw [et]; norm_num⟩,
    (notMem_range_strip_chart_iff l r _).2 ⟨by rw [et']; norm_num, by rw [et']; norm_num⟩,
    twin_nondegenerate (Or.inl es) et, twin_nondegenerate (Or.inr es') et', ?_, ?_⟩
  · unfold twinFun
    rw [es, et]
    norm_num
  · unfold twinFun
    rw [es', et']
    norm_num

/-- `OpenClosedStrip.twinFun` is not injective on its critical points off the bottom and top
edges of the strip. -/
theorem twin_not_injOn (l r : S) :
    ¬InjOn twinFun {p | p ∉ range (strip l r).chart ∧
      IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) twinFun p} := by
  intro hinj
  obtain ⟨p, q, hp, -, hq, -, hpr, hqr, hpc, hqc, hpv, hqv⟩ := twin_same_value l r
  have h := hinj ⟨hpr, hpc.1⟩ ⟨hqr, hqc.1⟩ (hpv.trans hqv.symm)
  rw [h, hq] at hp
  exact one_ne_zero hp

/-! ### A special Morse function with two critical points -/

/-- The polynomial `6 t³ - 9 t² + 4 t`, which rises to `5/9` at `1/3`, falls to `4/9` at `2/3`
and rises again. -/
def foldA : ℝ[X] := C 6 * X ^ 3 - C 9 * X ^ 2 + C 4 * X

/-- The polynomial `s`. -/
def foldW : ℝ[X] := X

/-- The polynomial `3 t³ - 3 t⁴ = 3 t³ (1 - t)`. -/
def foldB : ℝ[X] := C 3 * X ^ 3 - C 3 * X ^ 4

/-- The function `t (6 t² - 9 t + 4) + 3 s t³ (1 - t)` on the unit square. -/
def foldFun (x : Sq) : ℝ :=
  (tc x : ℝ) * (6 * (tc x : ℝ) ^ 2 - 9 * (tc x : ℝ) + 4) +
    3 * (sc x : ℝ) * (tc x : ℝ) ^ 3 * (1 - (tc x : ℝ))

/-- The function `foldFun` is the function `A(t) + W(s) B(t)` of the polynomials `foldA`, `foldW`
and `foldB`. -/
theorem foldFun_eq : foldFun = sepFun foldA foldW foldB := by
  funext x
  simp [foldFun, sepFun, foldA, foldW, foldB]
  ring

/-- For the polynomials `A`, `W`, `B` of `foldFun`, the derivative `A'(t) + W(s) B'(t)` of `A(t) +
W(s) B(t)` along `t` is `18 (t - 1/3) (t - 2/3) + 3 s t² (3 - 4 t)`. -/
theorem fold_dt (s t : ℝ) :
    foldA.derivative.eval t + foldW.eval s * foldB.derivative.eval t =
      18 * ((t - 1 / 3) * (t - 2 / 3)) + 3 * s * t ^ 2 * (3 - 4 * t) := by
  simp [foldA, foldW, foldB]
  ring

/-- For the polynomials `A`, `W`, `B` of `foldFun`, the derivative `W'(s) B(t)` of `A(t) + W(s)
B(t)` along `s` is `3 t³ (1 - t)`. -/
theorem fold_ds (s t : ℝ) :
    foldW.derivative.eval s * foldB.eval t = 3 * t ^ 3 * (1 - t) := by
  simp [foldW, foldB]
  ring

/-- For the polynomials `A`, `W`, `B` of `foldFun`, the second derivative `A''(t) + W(s) B''(t)` of
`A(t) + W(s) B(t)` along `t` is `36 t - 18 + s (18 t - 36 t²)`. -/
theorem fold_dtt (s t : ℝ) :
    foldA.derivative.derivative.eval t + foldW.eval s * foldB.derivative.derivative.eval t =
      36 * t - 18 + s * (18 * t - 36 * t ^ 2) := by
  simp [foldA, foldW, foldB]
  ring

/-- The function `foldFun` takes its values in `[0, 1]`; it is `0` exactly at the points with second
coordinate `t = 0`, and `1` exactly at the points with `t = 1`. -/
theorem fold_values (p : Sq) :
    foldFun p ∈ Icc (0 : ℝ) 1 ∧ (foldFun p = 0 ↔ (tc p : ℝ) = 0) ∧
      (foldFun p = 1 ↔ (tc p : ℝ) = 1) := by
  obtain ⟨hs0, hs1⟩ := (sc p).2
  obtain ⟨ht0, ht1⟩ := (tc p).2
  refine values_of_factor ht0 ht1
    (g := 6 * (tc p : ℝ) ^ 2 - 9 * tc p + 4 + 3 * (sc p : ℝ) * (tc p : ℝ) ^ 2 * (1 - tc p))
    (g' := 6 * (tc p : ℝ) ^ 2 - 3 * tc p + 1 - 3 * (sc p : ℝ) * (tc p : ℝ) ^ 3)
    (by unfold foldFun; ring) (by unfold foldFun; ring) ?_ ?_
  · nlinarith [sq_nonneg ((tc p : ℝ) - 3 / 4),
      mul_nonneg (mul_nonneg hs0 (sq_nonneg (tc p : ℝ))) (sub_nonneg.2 ht1)]
  · nlinarith [mul_nonneg (mul_nonneg ht0 ht0) (sub_nonneg.2 ht1),
      sq_nonneg ((tc p : ℝ) - 1 / 2), mul_nonneg (pow_nonneg ht0 3) (sub_nonneg.2 hs1)]

/-- Off the bottom and top edges the critical points of `OpenClosedStrip.foldFun` are
`(0, 1/3)` and `(0, 2/3)`, on the left edge. -/
theorem fold_critical_iff (l r : S) {p : Sq} (hp : p ∉ range (strip l r).chart) :
    IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) foldFun p ↔
      (sc p : ℝ) = 0 ∧ ((tc p : ℝ) = 1 / 3 ∨ (tc p : ℝ) = 2 / 3) := by
  obtain ⟨h0, h1⟩ := (notMem_range_strip_chart_iff l r p).1 hp
  obtain ⟨hs0, hs1⟩ := (sc p).2
  rw [foldFun_eq]
  constructor
  · intro hc
    have hds : foldW.derivative.eval (sc p : ℝ) * foldB.eval (tc p : ℝ) ≠ 0 := by
      rw [fold_ds]
      exact (mul_pos (mul_pos (by norm_num) (pow_pos h0 3)) (sub_pos.2 h1)).ne'
    have hdt : foldA.derivative.eval (tc p : ℝ) +
        foldW.eval (sc p : ℝ) * foldB.derivative.eval (tc p : ℝ) = 0 := by
      by_contra hne
      exact not_isConeCriticalPoint_sepFun foldA foldW foldB p hne h0 h1 hc
    rw [fold_dt] at hdt
    rcases hs0.eq_or_lt with hs | hs
    · have hs' : (sc p : ℝ) = 0 := hs.symm
      rw [hs'] at hdt
      refine ⟨hs', ?_⟩
      have h2 : ((tc p : ℝ) - 1 / 3) * ((tc p : ℝ) - 2 / 3) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rcases hs1.eq_or_lt with hs' | hs'
      · rw [hs'] at hdt
        nlinarith [mul_nonneg (sq_nonneg ((tc p : ℝ) - 1 / 2))
          (show (0 : ℝ) ≤ 5 / 4 - tc p by linarith)]
      · exact absurd hc (not_isConeCriticalPoint_sepFun_of_ds foldA foldW foldB p hds hs hs')
  · rintro ⟨hs, ht⟩
    refine isConeCriticalPoint_sepFun_of_left foldA foldW foldB p hs ?_
    rw [fold_dt, hs]
    rcases ht with ht | ht <;> rw [ht] <;> norm_num

/-- The critical points `(0, 1/3)` and `(0, 2/3)` of `OpenClosedStrip.foldFun` are
non-degenerate. -/
theorem fold_nondegenerate (l r : S) {p : Sq} (hp : p ∉ range (strip l r).chart)
    (hs : (sc p : ℝ) = 0) (ht : (tc p : ℝ) = 1 / 3 ∨ (tc p : ℝ) = 2 / 3) :
    HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2) foldFun p := by
  have hc := (fold_critical_iff l r hp).2 ⟨hs, ht⟩
  rw [foldFun_eq] at hc ⊢
  refine isNondegenerateConeCriticalPoint_sepFun_of_ds foldA foldW foldB p hc ?_ ?_ ?_
  · rw [fold_ds]
    rcases ht with ht | ht <;> rw [ht] <;> norm_num
  · rw [fold_dt, hs]
    rcases ht with ht | ht <;> rw [ht] <;> norm_num
  · rw [fold_dtt, hs]
    rcases ht with ht | ht <;> rw [ht] <;> norm_num

/-- The critical values of `OpenClosedStrip.foldFun` are `5/9` at `(0, 1/3)` and `4/9` at
`(0, 2/3)`. -/
theorem fold_critical_values {p : Sq} (hs : (sc p : ℝ) = 0) :
    ((tc p : ℝ) = 1 / 3 → foldFun p = 5 / 9) ∧ ((tc p : ℝ) = 2 / 3 → foldFun p = 4 / 9) := by
  constructor <;> intro ht <;> unfold foldFun <;> rw [hs, ht] <;> norm_num

/-- `OpenClosedStrip.foldFun` satisfies every clause of a special Morse function on the
identity strip. -/
theorem fold_clauses (l r : S) :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ foldFun ∧
      (∀ p, foldFun p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, foldFun p = 0 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : EuclideanSpace ℝ (Fin 2)) ∈ stdOneManifold 0 (stringObject l r).seq ∧
            (strip l r).chart q = p) ∧
      (∀ p, foldFun p = 1 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : EuclideanSpace ℝ (Fin 2)) ∈
              stdOneManifold (stringObject l r).length (stringObject l r).seq ∧
            (strip l r).chart q = p) ∧
      (∀ q, (strip l r).chart q ∉
        criticalSet (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) foldFun) ∧
      (∀ p ∉ range (strip l r).chart,
        IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) foldFun p →
          HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2) foldFun p) ∧
      InjOn foldFun {p | p ∉ range (strip l r).chart ∧
        IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) foldFun p} := by
  have hv : ∀ p : Sq, sepFun foldA foldW foldB p ∈ Icc (0 : ℝ) 1 ∧
      (sepFun foldA foldW foldB p = 0 ↔ (tc p : ℝ) = 0) ∧
      (sepFun foldA foldW foldB p = 1 ↔ (tc p : ℝ) = 1) := by
    rw [← foldFun_eq]
    exact fold_values
  have h := sepFun_strip_clauses foldA foldW foldB l r hv (fun p hp => by
    have hs1 := (sc p).2.2
    rw [fold_dt]
    rcases hp with h | h <;> rw [h] <;> norm_num
    linarith)
  rw [← foldFun_eq] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun p hp hc => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨hs, ht⟩ := (fold_critical_iff l r hp).1 hc
    exact fold_nondegenerate l r hp hs ht
  · obtain ⟨as, at'⟩ := (fold_critical_iff l r ha.1).1 ha.2
    obtain ⟨bs, bt⟩ := (fold_critical_iff l r hb.1).1 hb.2
    have hab' : foldFun a = foldFun b := hab
    refine ext_coord (as.trans bs.symm) ?_
    rcases at' with at' | at' <;> rcases bt with bt | bt
    · exact at'.trans bt.symm
    · rw [(fold_critical_values as).1 at', (fold_critical_values bs).2 bt] at hab'
      norm_num at hab'
    · rw [(fold_critical_values as).2 at', (fold_critical_values bs).1 bt] at hab'
      norm_num at hab'
    · exact at'.trans bt.symm

/-- The points `(0, 1/3)` and `(0, 2/3)` are two non-degenerate critical points of
`OpenClosedStrip.foldFun` off the bottom and top edges of the strip, where its derivative is
surjective, with the values `5/9` and `4/9`. -/
theorem fold_two_critical_points (l r : S) :
    ∃ p q : Sq, (sc p : ℝ) = 0 ∧ (tc p : ℝ) = 1 / 3 ∧ (sc q : ℝ) = 0 ∧ (tc q : ℝ) = 2 / 3 ∧
      p ∉ range (strip l r).chart ∧ q ∉ range (strip l r).chart ∧
      HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2) foldFun p ∧
      HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2) foldFun q ∧
      p ∉ criticalSet (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) foldFun ∧
      q ∉ criticalSet (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) foldFun ∧
      foldFun p = 5 / 9 ∧ foldFun q = 4 / 9 := by
  have es : (sc (pt 0 ⟨1 / 3, by norm_num, by norm_num⟩) : ℝ) = 0 := rfl
  have et : (tc (pt 0 ⟨1 / 3, by norm_num, by norm_num⟩) : ℝ) = 1 / 3 := rfl
  have es' : (sc (pt 0 ⟨2 / 3, by norm_num, by norm_num⟩) : ℝ) = 0 := rfl
  have et' : (tc (pt 0 ⟨2 / 3, by norm_num, by norm_num⟩) : ℝ) = 2 / 3 := rfl
  have hp : pt 0 ⟨1 / 3, by norm_num, by norm_num⟩ ∉ range (strip l r).chart :=
    (notMem_range_strip_chart_iff l r _).2 ⟨by rw [et]; norm_num, by rw [et]; norm_num⟩
  have hq : pt 0 ⟨2 / 3, by norm_num, by norm_num⟩ ∉ range (strip l r).chart :=
    (notMem_range_strip_chart_iff l r _).2 ⟨by rw [et']; norm_num, by rw [et']; norm_num⟩
  refine ⟨_, _, es, et, es', et', hp, hq, fold_nondegenerate l r hp es (Or.inl et),
    fold_nondegenerate l r hq es' (Or.inr et'), ?_, ?_, (fold_critical_values es).1 et,
    (fold_critical_values es').2 et'⟩
  · rw [foldFun_eq]
    refine notMem_criticalSet_sepFun_of_ds foldA foldW foldB _ ?_
    rw [fold_ds, et]
    norm_num
  · rw [foldFun_eq]
    refine notMem_criticalSet_sepFun_of_ds foldA foldW foldB _ ?_
    rw [fold_ds, et']
    norm_num

/-! ### A degenerate critical point at which the derivative does not vanish -/

/-- The polynomial `s / 2`. -/
def edgeW : ℝ[X] := C (1 / 2) * X

/-- The polynomial `t³ (1 - t)`. -/
def edgeB : ℝ[X] := X ^ 3 - X ^ 4

/-- The function `1/2 + 4 (t - 1/2)³ + s t³ (1 - t) / 2` on the unit square. -/
def edgeFun (x : Sq) : ℝ :=
  1 / 2 + 4 * ((tc x : ℝ) - 1 / 2) ^ 3 + (sc x : ℝ) / 2 * ((tc x : ℝ) ^ 3 * (1 - (tc x : ℝ)))

/-- The function `edgeFun` is `A(t) + W(s) B(t)` for `flatA`, `edgeW` and `edgeB`. -/
theorem edgeFun_eq : edgeFun = sepFun flatA edgeW edgeB := by
  funext x
  simp [edgeFun, sepFun, flatA, edgeW, edgeB]
  ring

/-- The derivative of `edgeFun` along `t` is `12 (t - 1/2)² + s t² (3 - 4 t) / 2`. -/
theorem edge_dt (s t : ℝ) :
    flatA.derivative.eval t + edgeW.eval s * edgeB.derivative.eval t =
      12 * (t - 1 / 2) ^ 2 + s / 2 * (t ^ 2 * (3 - 4 * t)) := by
  simp [flatA, edgeW, edgeB]
  ring

/-- The derivative of `edgeFun` along `t` is positive except at `(0, 1/2)`. -/
theorem edge_dt_eq_zero {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : 12 * (t - 1 / 2) ^ 2 + s / 2 * (t ^ 2 * (3 - 4 * t)) = 0) : s = 0 ∧ t = 1 / 2 := by
  rcases le_total t (3 / 4) with ht | ht
  · have h2 : 0 ≤ s / 2 * (t ^ 2 * (3 - 4 * t)) :=
      mul_nonneg (by linarith) (mul_nonneg (sq_nonneg t) (by linarith))
    have h3 : (t - 1 / 2) ^ 2 = 0 := by linarith [sq_nonneg (t - 1 / 2)]
    have ht' : t = 1 / 2 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
    subst ht'
    norm_num at h
    exact ⟨h, rfl⟩
  · have h2 : t ^ 2 * (4 * t - 3) ≤ 1 := mul_le_one₀ (by nlinarith) (by linarith) (by linarith)
    have h3 : 0 ≤ t ^ 2 * (4 * t - 3) := mul_nonneg (sq_nonneg t) (by linarith)
    nlinarith [sq_nonneg (t - 3 / 4)]

/-- The function `edgeFun` takes its values in `[0, 1]`, `0` exactly at height `0` and `1` exactly
at height `1`. -/
theorem edge_values (p : Sq) :
    edgeFun p ∈ Icc (0 : ℝ) 1 ∧ (edgeFun p = 0 ↔ (tc p : ℝ) = 0) ∧
      (edgeFun p = 1 ↔ (tc p : ℝ) = 1) := by
  obtain ⟨hs0, hs1⟩ := (sc p).2
  obtain ⟨ht0, ht1⟩ := (tc p).2
  refine values_of_factor ht0 ht1
    (g := 4 * (tc p : ℝ) ^ 2 - 6 * tc p + 3 + (sc p : ℝ) / 2 * ((tc p : ℝ) ^ 2 * (1 - tc p)))
    (g' := 4 * (tc p : ℝ) ^ 2 - 2 * tc p + 1 - (sc p : ℝ) / 2 * (tc p : ℝ) ^ 3)
    (by unfold edgeFun; ring) (by unfold edgeFun; ring) ?_ ?_
  · have h : 0 ≤ (sc p : ℝ) / 2 * ((tc p : ℝ) ^ 2 * (1 - tc p)) :=
      mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (by linarith))
    nlinarith [sq_nonneg ((tc p : ℝ) - 3 / 4)]
  · have h : (sc p : ℝ) / 2 * (tc p : ℝ) ^ 3 ≤ 1 / 2 := by
      nlinarith [mul_le_one₀ hs1 (pow_nonneg ht0 3) (pow_le_one₀ (n := 3) ht0 ht1)]
    nlinarith [sq_nonneg ((tc p : ℝ) - 1 / 4)]

/-- The function `edgeFun` on the identity strip satisfies every clause of a special Morse
function but the non-degeneracy; its derivative is surjective at every point. -/
theorem edge_clauses (l r : S) :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ edgeFun ∧
      (∀ p, edgeFun p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, edgeFun p = 0 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : EuclideanSpace ℝ (Fin 2)) ∈ stdOneManifold 0 (stringObject l r).seq ∧
            (strip l r).chart q = p) ∧
      (∀ p, edgeFun p = 1 ↔
        ∃ q : (stringObject l r).blackBoundary (stringObject l r),
          (q : EuclideanSpace ℝ (Fin 2)) ∈
              stdOneManifold (stringObject l r).length (stringObject l r).seq ∧
            (strip l r).chart q = p) ∧
      (∀ p, p ∉ criticalSet (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) edgeFun) ∧
      InjOn edgeFun {p | p ∉ range (strip l r).chart ∧
        IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) edgeFun p} := by
  have hv := edge_values
  rw [edgeFun_eq] at hv ⊢
  have hz : ∀ p : Sq, flatA.derivative.eval (tc p : ℝ) +
      edgeW.eval (sc p : ℝ) * edgeB.derivative.eval (tc p : ℝ) = 0 →
      (sc p : ℝ) = 0 ∧ (tc p : ℝ) = 1 / 2 := fun p h => by
    rw [edge_dt] at h
    exact edge_dt_eq_zero (sc p).2.1 (sc p).2.2 (tc p).2.1 (tc p).2.2 h
  have h := sepFun_strip_clauses flatA edgeW edgeB l r hv (fun p hp h0 => by
    obtain ⟨-, ht⟩ := hz p h0
    rcases hp with e | e <;> linarith)
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun p => ?_, fun a ha b hb _ => ?_⟩
  · by_cases h0 : flatA.derivative.eval (tc p : ℝ) +
        edgeW.eval (sc p : ℝ) * edgeB.derivative.eval (tc p : ℝ) = 0
    · obtain ⟨-, ht⟩ := hz p h0
      refine notMem_criticalSet_sepFun_of_ds _ _ _ p ?_
      rw [ht]
      norm_num [edgeW, edgeB]
    · exact notMem_criticalSet_sepFun _ _ _ p h0
  · have key : ∀ c : Sq, c ∉ range (strip l r).chart →
        IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) (sepFun flatA edgeW edgeB) c →
        (sc c : ℝ) = 0 ∧ (tc c : ℝ) = 1 / 2 := fun c hc hcc => by
      obtain ⟨h0, h1⟩ := (notMem_range_strip_chart_iff l r c).1 hc
      by_contra hne
      exact not_isConeCriticalPoint_sepFun _ _ _ c (fun e => hne (hz c e)) h0 h1 hcc
    obtain ⟨a0, a1⟩ := key a ha.1 ha.2
    obtain ⟨b0, b1⟩ := key b hb.1 hb.2
    exact ext_coord (a0.trans b0.symm) (a1.trans b1.symm)

/-- The point `(0, 1/2)` is a degenerate critical point of `edgeFun` although the derivative is
not zero there. -/
theorem edge_degenerate (l r : S) :
    ∃ p : Sq, p ∉ range (strip l r).chart ∧
      IsConeCriticalPoint (modelWithCornersEuclideanQuadrant 2) edgeFun p ∧
      ¬HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2) edgeFun p := by
  have es : (sc leftMid : ℝ) = 0 := rfl
  have et : (tc leftMid : ℝ) = 1 / 2 := rfl
  have ht : flatA.derivative.eval (tc leftMid : ℝ) +
      edgeW.eval (sc leftMid : ℝ) * edgeB.derivative.eval (tc leftMid : ℝ) = 0 := by
    rw [edge_dt, es, et]; norm_num
  have htt : flatA.derivative.derivative.eval (tc leftMid : ℝ) +
      edgeW.eval (sc leftMid : ℝ) * edgeB.derivative.derivative.eval (tc leftMid : ℝ) = 0 := by
    rw [es, et]; norm_num [flatA, edgeW]
  have hds : edgeW.derivative.eval (sc leftMid : ℝ) * edgeB.eval (tc leftMid : ℝ) *
      ((chartSign (sc leftMid) : ℝˣ) : ℝ) ≠ 0 := by
    refine mul_ne_zero ?_ (chartSign (sc leftMid)).ne_zero
    rw [es, et]; norm_num [edgeW, edgeB]
  refine ⟨leftMid, (notMem_range_strip_chart_iff l r _).2
    ⟨by rw [et]; norm_num, by rw [et]; norm_num⟩, ?_, ?_⟩
  · rw [edgeFun_eq]
    exact isConeCriticalPoint_sepFun_of_left _ _ _ _ es ht
  · rw [edgeFun_eq]
    intro h
    have c0 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 0 = (0 : ℝ) := by simp
    have c1 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 1 = (1 : ℝ) := by simp
    have h01 := h.2 (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
      ((mfderiv_sepFun_apply _ _ _ _ _).trans (by rw [ht, c0, mul_zero, zero_mul, zero_mul, add_zero])) (fun w hw => by
        have h0 : edgeW.derivative.eval (sc leftMid : ℝ) * edgeB.eval (tc leftMid : ℝ) *
            ((chartSign (sc leftMid) : ℝˣ) : ℝ) * w 0 = 0 := by
          have h' := (mfderiv_sepFun_apply _ _ _ _ w).symm.trans hw
          rw [ht, zero_mul, zero_mul, add_zero] at h'
          exact h'
        rw [hessian_sepFun_apply, htt, (mul_eq_zero.1 h0).resolve_left hds, c0]
        ring)
    rw [h01] at c1
    exact zero_ne_one c1

end OpenClosedStrip
