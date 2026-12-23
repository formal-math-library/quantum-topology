import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.GaussDiagram.Formula.LongGaussDiagram.Sanity
import Canon.GaussDiagram.Formula.Witnesses.TrefoilSwitch
import Canon.GaussDiagram.Formula.Witnesses.TrefoilDouble
import Canon.Lemmas.GaussDiagram.Formula.KinkFamily
import Canon.Lemmas.GaussDiagram.Formula.ResolutionExists
import Canon.Lemmas.GaussDiagram.Formula.SingularOrder
import Canon.Geometry.Manifold.DoublePoint
import Canon.Lemmas.GaussDiagram.Formula.TangentKink
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Tests for Vassiliev invariants of long knots

The curve determines a singular long knot, and any numbering of its double points gives one.
The singular long knot with one double point and its resolution into a positive and a negative
kink, singular long knots without double points, and the first properties of invariants of order
at most `d`, among them that vanishing at exactly `d + 1` double points is enough.  Every singular
long knot has a resolution, unique up to isotopy, and a trefoil with two double points shows an
invariant of order exactly two.
-/

namespace Knot.SingularLongKnot.Sanity

open scoped ContDiff

open LongKnot LongKnot.Kink LongKnot.Sanity LongKnot.GaussSanity

/-- The flat kink: the line with one transversal double point. -/
noncomputable def flatKink : SingularLongKnot 1 where
  toFun := curve 1 1 0
  branch _ b := if b then -(1 / 2) else 1 / 2
  contDiff' := contDiff_curve contDiff_const contDiff_const contDiff_const contDiff_id
  deriv_ne_zero' t := by
    rw [(hasDerivAt_curve 1 1 0 t).deriv]
    exact velocity_ne_zero one_ne_zero (Or.inl (by simpa using one_lt_bump_zero.ne')) t
  eq_iff' s t := by
    constructor
    · intro h
      rcases eq_or_crossing one_ne_zero
          (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
          (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h) with h' | ⟨h', hs, hb⟩
      · exact Or.inl h'
      · rw [one_mul] at hb
        rcases eq_or_eq_neg_of_bump_eq (hb.trans bump_half.symm) hs with h2 | h2
        · exact Or.inr ⟨0, false, by simp [h2], by rw [h2] at h'; simp; linarith⟩
        · exact Or.inr ⟨0, true, by simp [h2], by rw [h2] at h'; simp; linarith⟩
    · rintro (rfl | ⟨j, b, rfl, rfl⟩)
      · rfl
      · have e : curve 1 1 0 (1 / 2) = curve 1 1 0 (-(1 / 2)) := by
          rw [curve, curve, bump_neg, bump_half]
          norm_num
        cases b
        · exact e
        · exact e.symm
  branch_injective' j b j' b' h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    cases b <;> cases b' <;> first | rfl | norm_num at h
  branch_lt' j := by norm_num
  branch_strictMono' i j h := absurd h (by simp [Subsingleton.elim i j])
  transversal' j := by
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [(hasDerivAt_curve 1 1 0 (-(1 / 2))).deriv, (hasDerivAt_curve 1 1 0 (1 / 2)).deriv,
      velocity, velocity, deriv_bump_half, deriv_bump_neg_half, bump_neg, bump_half,
      LinearIndependent.pair_iff]
    intro p q h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp at h0 h1
    exact ⟨by linarith, by linarith⟩
  eq_line' := ⟨1, fun _ ht => curve_eq_line 1 1 0 ht⟩

/-- The two resolutions of the flat kink: the second passage lifted or lowered. -/
noncomputable def kinks (ε : Fin 1 → Bool) : LongKnot :=
  knot 1 1 (if ε 0 then 1 else -1) one_ne_zero (Or.inr (by split_ifs <;> norm_num))

/-- The family unfolding the flat kink. -/
noncomputable def family (u : Fin 1 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := curve 1 1 (u 0) t

/-- The velocity at which the branches separate in the family. -/
theorem deriv_height (u : Fin 1 → ℝ) (t : ℝ) :
    deriv (fun a => curve 1 1 ((Function.update u (0 : Fin 1) a) 0) t) 0 =
      !₂[0, 0, t * bump t] := by
  have hd : HasDerivAt (fun a : ℝ => ![t * (1 - 1 * bump t), 1 * 1 * bump t, a * (t * bump t)])
      ![0, 0, t * bump t] 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact ((hasDerivAt_id (0 : ℝ)).mul_const (t * bump t)).congr_deriv (one_mul _)
  simp only [Function.update_self, curve]
  exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt 0 hd).deriv

/-- The family lifting the second passage unfolds the flat kink. -/
theorem isUnfolding_family : flatKink.IsUnfolding family := by
  refine ⟨contDiff_curve contDiff_const contDiff_const
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst) contDiff_snd,
    fun t => rfl, fun u t => ?_, ⟨1, fun u t ht => curve_eq_line 1 1 (u 0) ht⟩,
    fun u s t => ⟨fun h => ?_, ?_⟩, fun u j hj => ?_⟩
  · change deriv (curve 1 1 (u 0)) t ≠ 0
    rw [(hasDerivAt_curve _ _ _ t).deriv]
    exact velocity_ne_zero one_ne_zero (Or.inl (by simpa using one_lt_bump_zero.ne')) t
  · by_cases hu : u 0 = 0
    · simp only [family, hu] at h
      rcases (flatKink.eq_iff' s t).1 h with h' | ⟨j, b, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨j, b, by rw [Subsingleton.elim j 0, hu], h'⟩
    · exact Or.inl (curve_injective one_ne_zero (Or.inr hu) h)
  · rintro (rfl | ⟨j, b, hj, h'⟩)
    · rfl
    · have h2 := (flatKink.eq_iff' s t).2 (Or.inr ⟨j, b, h'⟩)
      rw [Subsingleton.elim j 0] at hj
      simp only [family, hj]
      exact h2
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    have hb : bump (-(1 / 2)) = 1 := by rw [bump_neg, bump_half]
    have hf : family u = curve 1 1 0 := by funext t; simp [family, hj]
    rw [hf]
    simp only [flatKink, family, ↓reduceIte, Bool.false_eq_true]
    rw [deriv_height, deriv_height, (hasDerivAt_curve 1 1 0 _).deriv,
      (hasDerivAt_curve 1 1 0 _).deriv, velocity, velocity, deriv_bump_half, deriv_bump_neg_half,
      hb, bump_half, tripleProduct, Matrix.det_fin_three]
    simp
    norm_num

/-- Lowering instead of lifting the second passage is no unfolding: it gives the negative
crossing where the positive one is asked for. -/
theorem not_isUnfolding_reversed : ¬ flatKink.IsUnfolding fun u => family (-u) := by
  intro h
  have h0 := h.2.2.2.2.2 0 0 rfl
  have hb : bump (-(1 / 2)) = 1 := by rw [bump_neg, bump_half]
  have hd : ∀ t, deriv (fun a => family (-(Function.update (0 : Fin 1 → ℝ) 0 a)) t) 0 =
      !₂[0, 0, -(t * bump t)] := fun t => by
    have hd : HasDerivAt
        (fun a : ℝ => ![t * (1 - 1 * bump t), 1 * 1 * bump t, -a * (t * bump t)])
        ![0, 0, -(t * bump t)] 0 := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
      · exact ((hasDerivAt_neg (0 : ℝ)).mul_const (t * bump t)).congr_deriv (by simp)
    simp only [family, Pi.neg_apply, Function.update_self, curve]
    exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt 0 hd).deriv
  have hf : family (-(0 : Fin 1 → ℝ)) = curve 1 1 0 := by funext t; simp [family]
  simp only [flatKink, ↓reduceIte, Bool.false_eq_true, hf] at h0
  rw [hd, hd, (hasDerivAt_curve 1 1 0 _).deriv, (hasDerivAt_curve 1 1 0 _).deriv, velocity,
    velocity, deriv_bump_half, deriv_bump_neg_half, hb, bump_half, tripleProduct,
    Matrix.det_fin_three] at h0
  simp at h0
  norm_num at h0

/-- The two kinks are a complete resolution of the flat kink. -/
theorem isResolution_kinks : flatKink.IsResolution kinks := by
  refine ⟨family, isUnfolding_family, fun ε t => ?_⟩
  simp [kinks, family, knot]

/-- The positive resolution has an arrow of sign `+1`, the negative one of sign `-1`. -/
theorem hasGaussDiagram_kinks :
    (kinks fun _ => true).HasGaussDiagram (BasedGaussDiagram.Tests.oneArrow true 1) ∧
      (kinks fun _ => false).HasGaussDiagram (BasedGaussDiagram.Tests.oneArrow false (-1)) := by
  constructor
  · exact hasGaussDiagram_knot 1 _ one_ne_zero (by norm_num) true 1 (by simp) (by simp)
  · exact hasGaussDiagram_knot 1 _ one_ne_zero (by norm_num) false (-1) (by simp) (by simp)

/-- A singular long knot without double points is a long knot. -/
theorem exists_zero_iff (f : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (∃ K : SingularLongKnot 0, K.toFun = f) ↔ ∃ K : LongKnot, K.toFun = f := by
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨⟨K.toFun, K.contDiff', K.deriv_ne_zero',
      fun s t h => ((K.eq_iff' s t).1 h).resolve_right fun ⟨j, _⟩ => j.elim0, K.eq_line'⟩, rfl⟩
  · rintro ⟨K, rfl⟩
    exact ⟨⟨K.toFun, fun j => j.elim0, K.contDiff', K.deriv_ne_zero',
      fun s t => ⟨fun h => Or.inl (K.injective' h),
        fun h => congrArg _ (h.resolve_right fun ⟨j, _⟩ => j.elim0)⟩,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, K.eq_line'⟩, rfl⟩

/-- A long knot is no singular long knot with double points. -/
theorem not_exists_of_longKnot (K : LongKnot) (k : ℕ) :
    ¬ ∃ S : SingularLongKnot (k + 1), S.toFun = K.toFun := by
  rintro ⟨S, hS⟩
  have h := (S.eq_iff' (S.branch 0 true) (S.branch 0 false)).2 (Or.inr ⟨0, true, rfl, rfl⟩)
  rw [hS] at h
  exact Bool.noConfusion (S.branch_injective' 0 true 0 false (K.injective' h)).2

/-- A family that comes back to the double point at another value of the parameter is no
unfolding: the curves have no double points but those that are asked for. -/
theorem not_isUnfolding_returning :
    ¬ flatKink.IsUnfolding fun u t => curve 1 1 (Real.sin (u 0)) t := by
  intro h
  have e : curve 1 1 (Real.sin Real.pi) (branchParam true) =
      curve 1 1 (Real.sin Real.pi) (branchParam false) :=
    (curve_eq_iff _ _ _).2 (Or.inr ⟨true, Real.sin_pi, rfl, rfl⟩)
  rcases (h.2.2.2.2.1 (fun _ => Real.pi) _ _).1 e with h' | ⟨j, b, hj, -⟩
  · exact absurd (branchParam_injective h') (by simp)
  · exact Real.pi_ne_zero hj

/-- A resolution of a singular long knot without double points is that knot. -/
theorem apply_eq_of_isResolution_zero (K : SingularLongKnot 0)
    (T : (Fin 0 → Bool) → LongKnot) (h : K.IsResolution T) (ε : Fin 0 → Bool) (t : ℝ) :
    T ε t = K.toFun t := by
  obtain ⟨F, hF, hT⟩ := h
  rw [hT, ← hF.2.1 t]
  exact congrArg (fun u => F u t) (Subsingleton.elim _ _)

/-- The straight line has no resolution by a kink. -/
theorem not_isResolution_kink (K : SingularLongKnot 0) (hK : K.toFun = straight.toFun) :
    ¬ K.IsResolution fun _ => kink := fun h =>
  kink_ne_straight (LongKnot.ext fun t =>
    (apply_eq_of_isResolution_zero K _ h Fin.elim0 t).trans (congrFun hK t))

/-- Every singular long knot has a complete resolution. -/
theorem exists_resolution_of_singular {k : ℕ} (K : SingularLongKnot k) :
    ∃ T : (Fin k → Bool) → LongKnot, K.IsResolution T :=
  K.exists_isResolution

/-- The complete resolution does not depend on the unfolding, up to isotopy. -/
theorem resolution_unique {k : ℕ} (K : SingularLongKnot k) (T T' : (Fin k → Bool) → LongKnot)
    (hT : K.IsResolution T) (hT' : K.IsResolution T') (ε : Fin k → Bool) :
    (T ε).Isotopic (T' ε) :=
  K.isotopic_of_isResolution hT hT' ε

/-- A trefoil with two double points: both crossings positive give the trefoil, and the crossing
resolved negatively has its arrow reversed with sign `-1`. -/
theorem exists_isResolution_two :
    ∃ (K : SingularLongKnot 2) (T : (Fin 2 → Bool) → LongKnot), K.IsResolution T ∧
      T (fun _ => true) = Trefoil.knot ∧
        ∀ ε, (T ε).HasGaussDiagram (Trefoil.diagramD ε) :=
  Trefoil.exists_resolution_two

/-- The two double points are resolved independently, each by its own entry of `ε`: in the singular
trefoil, whose `j`-th double point lies over parameters with sum `-√2` for `j = 0` and `√2` for
`j = 1`, the arrow between the ends `0` and `3` has the sign given by `ε 0`, that between the ends
`2` and `5` the sign given by `ε 1`, and the middle arrow keeps its sign. -/
theorem signs_of_resolution_two :
    Trefoil.doubleSingular.IsResolution Trefoil.memberD ∧
      (∀ b, Trefoil.doubleSingular.branch 0 b + Trefoil.doubleSingular.branch 0 (!b) = -√2 ∧
        Trefoil.doubleSingular.branch 1 b + Trefoil.doubleSingular.branch 1 (!b) = √2) ∧
      ∀ ε, (Trefoil.memberD ε).HasGaussDiagram (Trefoil.diagramD ε) ∧
        (Trefoil.diagramD ε).sign (0 : Fin 6) = (if ε 0 then 1 else -1) ∧
        (Trefoil.diagramD ε).sign (1 : Fin 6) = 1 ∧
        (Trefoil.diagramD ε).sign (2 : Fin 6) = (if ε 1 then 1 else -1) := by
  refine ⟨⟨Trefoil.curveD, Trefoil.isUnfolding_doubleSingular, fun _ _ => rfl⟩, fun b => ?_,
    fun ε => ⟨Trefoil.hasGaussDiagram_memberD ε, ?_, ?_, ?_⟩⟩
  · exact ⟨(Trefoil.pairParam_spec 0 b).1.trans (by simp [Trefoil.pairSum]),
      (Trefoil.pairParam_spec 1 b).1.trans (by simp [Trefoil.pairSum])⟩
  all_goals revert ε; decide

/-- A translated line is no singular long knot. -/
theorem not_exists_translated : ¬ ∃ K : SingularLongKnot 0, ∀ t, K.toFun t = !₂[t, 0, 1] := by
  rintro ⟨K, hK⟩
  obtain ⟨R, hR⟩ := K.eq_line'
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hR |R| (by simp [le_abs_self]))
  rw [hK] at h
  simp [line] at h

/-- A family with a bump that runs off to infinity is no unfolding: its curves agree with the line
outside no common compact set. -/
theorem not_isUnfolding_escaping (K : SingularLongKnot 1) :
    ¬ K.IsUnfolding fun u => escapingKink (u 0) := by
  rintro ⟨-, -, -, ⟨R, hR⟩, -, -⟩
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 / (|R| + 1) :=
    ⟨1 / (|R| + 1), by positivity, le_rfl⟩
  have hs : 0 < slope a := div_pos ha (by positivity)
  have hle : slope a ≤ a := div_le_self ha.le (by nlinarith)
  have ht : |R| + 1 ≤ 4 / slope a := by
    rw [le_div_iff₀ hs]
    have := (le_div_iff₀ (by positivity : 0 < |R| + 1)).1 ha'
    nlinarith [abs_nonneg R]
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1)
    (hR (fun _ => a) (4 / slope a) (by
      rw [abs_of_pos (by positivity)]; linarith [le_abs_self R]))
  have h1 : 1 ≤ |4 / slope a| := by
    rw [abs_of_pos (by positivity)]
    linarith [abs_nonneg R]
  simp [escapingKink, curve, line, bump_eq_zero h1, mul_div_cancel₀ _ hs.ne'] at h
  exact (bump_pos (by simp)).ne' h

/-- A family and its reflection do not both unfold a singular long knot: the positive side is
determined. -/
theorem not_isUnfolding_neg (K : SingularLongKnot 1)
    (F : (Fin 1 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (h : K.IsUnfolding F) :
    ¬ K.IsUnfolding fun u => F (-u) := by
  intro h'
  have h1 := h.2.2.2.2.2 0 0 rfl
  have h2 := h'.2.2.2.2.2 0 0 rfl
  have hd : ∀ t, deriv (fun a => F (-(Function.update (0 : Fin 1 → ℝ) 0 a)) t) 0 =
      -deriv (fun a => F (Function.update (0 : Fin 1 → ℝ) 0 a) t) 0 := fun t => by
    have e : (fun a => F (-(Function.update (0 : Fin 1 → ℝ) 0 a)) t) =
        fun a => F (Function.update (0 : Fin 1 → ℝ) 0 (-a)) t := by
      funext a
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
      simp
    rw [e, deriv_comp_neg (f := fun a => F (Function.update (0 : Fin 1 → ℝ) 0 a) t), neg_zero]
  simp only [hd, neg_zero] at h2
  simp only [tripleProduct, Matrix.det_fin_three, PiLp.neg_apply, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.of_apply] at h1 h2
  linarith

/-- A double point where the two branches are tangent is not allowed. -/
theorem not_exists_tangentKink :
    ¬ ∃ K : SingularLongKnot 1, K.toFun = tangentKink := by
  rintro ⟨K, hK⟩
  have h := (K.eq_iff' (branchParam true) (branchParam false)).1
    (by rw [hK]; exact (tangentKink_eq_iff _ _).2 (Or.inr ⟨true, rfl, rfl⟩))
  rcases h with h | ⟨j, b, h₁, h₂⟩
  · exact absurd (branchParam_injective h) (by simp)
  · have hli := K.transversal' j
    cases b
    · rw [hK, ← h₁, show K.branch j true = branchParam false from h₂.symm] at hli
      exact not_linearIndependent_tangentKink false hli
    · rw [hK, ← h₁, show K.branch j false = branchParam false from h₂.symm] at hli
      exact not_linearIndependent_tangentKink true hli

/-- The curve determines the singular long knot and the number of its double points: the lists of
parameters are no further datum. -/
theorem eq_of_toFun_eq {k k' : ℕ} (K : SingularLongKnot k) (K' : SingularLongKnot k')
    (h : K.toFun = K'.toFun) : k = k' ∧ HEq K K' := by
  have hle : ∀ {k k' : ℕ} (K : SingularLongKnot k) (K' : SingularLongKnot k'),
      K.toFun = K'.toFun → k ≤ k' := fun {k k'} K K' h => by
    choose f hf using K.exists_branch_eq_of_toFun_eq K' h
    have hinj : Function.Injective f := fun i j e =>
      (K.branch_injective' i true j true (by rw [hf, hf, e])).1
    simpa using Fintype.card_le_of_injective f hinj
  obtain rfl : k = k' := le_antisymm (hle K K' h) (hle K' K h.symm)
  exact ⟨rfl, heq_of_eq (ext_toFun h)⟩

/-- A curve with transversal double points, numbered and named in any way, is exactly one
singular long knot. -/
theorem existsUnique_of_numbered {k : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin 3))
    (b : Fin k → Bool → ℝ) (hf : ContDiff ℝ ∞ f) (hd : ∀ t, deriv f t ≠ 0)
    (heq : ∀ s t, f s = f t ↔ s = t ∨ ∃ j c, s = b j c ∧ t = b j !c)
    (hb : ∀ j c j' c', b j c = b j' c' → j = j' ∧ c = c')
    (ht : ∀ j, LinearIndependent ℝ ![deriv f (b j true), deriv f (b j false)])
    (hline : ∃ R : ℝ, ∀ t, R ≤ |t| → f t = LongKnot.line t) :
    ∃! K : SingularLongKnot k, K.toFun = f := by
  obtain ⟨K, hK, -⟩ := exists_of_branch f b hf hd heq hb ht hline
  exact ⟨K, hK, fun K' hK' => ext_toFun (hK'.trans hK.symm)⟩

/-- The double points of the flat kink are met first at `-1/2`, then at `1/2`. -/
theorem flatKink_branch :
    flatKink.branch 0 true = -(1 / 2) ∧ flatKink.branch 0 false = 1 / 2 := by
  simp [flatKink]

/-- The flat kink is a singular long knot whose first passage through the double point is at
`-1/2`. -/
theorem exists_flatKink_firstPassage :
    ∃ K : SingularLongKnot 1, K.toFun = curve 1 1 0 ∧ K.branch 0 true = -(1 / 2) :=
  ⟨flatKink, rfl, flatKink_branch.1⟩

open scoped Manifold in
/-- The double points in the sense of `Manifold.IsDoublePoint` are the images of the listed
parameters, and there are `k` of them. -/
theorem isDoublePoint_iff {k : ℕ} (K : SingularLongKnot k) :
    (∀ p, Manifold.IsDoublePoint 𝓘(ℝ) K.toFun p ↔ ∃ j, K.toFun (K.branch j true) = p) ∧
      Function.Injective fun j => K.toFun (K.branch j true) := by
  have hv : ∀ t, mvfderiv 𝓘(ℝ) K.toFun t 1 = deriv K.toFun t := fun t => by
    simp [mvfderiv, mfderiv_eq_fderiv]
    rfl
  refine ⟨fun p => ⟨?_, ?_⟩, fun i j h => ?_⟩
  · rintro ⟨t₁, t₂, hne, hpre, -⟩
    have h₁ : K.toFun t₁ = p := (hpre ▸ Set.mem_insert t₁ {t₂} : t₁ ∈ K.toFun ⁻¹' {p})
    have h₂ : K.toFun t₂ = p :=
      (hpre ▸ Set.mem_insert_of_mem t₁ rfl : t₂ ∈ K.toFun ⁻¹' {p})
    rcases (K.eq_iff' t₁ t₂).1 (h₁.trans h₂.symm) with h | ⟨j, c, e₁, e₂⟩
    · exact absurd h hne
    · cases c
      · exact ⟨j, by simp only [Bool.not_false] at e₂; rw [← e₂, h₂]⟩
      · exact ⟨j, by rw [← e₁, h₁]⟩
  · rintro ⟨j, rfl⟩
    refine ⟨K.branch j true, K.branch j false,
      (K.branch_lt' j).ne, Set.ext fun t => ⟨fun h => ?_, ?_⟩, (1 : ℝ), (1 : ℝ), ?_⟩
    · rcases (K.eq_iff' t _).1 h with h' | ⟨i, c, e₁, e₂⟩
      · exact Or.inl h'
      · obtain ⟨rfl, h'⟩ := K.branch_injective' _ _ _ _ e₂
        cases c <;> simp at h'
        exact Or.inr e₁
    · rintro (rfl | rfl)
      · rfl
      · exact (K.eq_iff' _ _).2 (Or.inr ⟨j, false, rfl, rfl⟩)
    · have h := K.transversal' j
      rw [← hv, ← hv] at h
      exact h
  · rcases (K.eq_iff' _ _).1 h with h' | ⟨a, c, e₁, e₂⟩
    · exact (K.branch_injective' _ _ _ _ h').1
    · exact (K.branch_injective' _ _ _ _ e₁).1.trans (K.branch_injective' _ _ _ _ e₂).1.symm

end Knot.SingularLongKnot.Sanity

namespace Knot.LongKnot.FiniteTypeSanity

open Sanity SingularLongKnot.Sanity
open scoped ContDiff

variable {A : Type*} [AddCommGroup A]

/-- The sign of a resolution is the product of the signs at the double points. -/
theorem sign_eq_prod {k : ℕ} (ε : Fin k → Bool) :
    (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card =
      ∏ j, if ε j then (1 : ℤ) else -1 := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 2
  ext j
  simp

/-- With one double point the extension is the value at the positive crossing minus the value at
the negative one. -/
theorem sum_one (v : LongKnot → A) (T : (Fin 1 → Bool) → LongKnot) :
    ∑ ε : Fin 1 → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) =
      v (T fun _ => true) - v (T fun _ => false) := by
  simp_rw [sign_eq_prod, Fin.prod_univ_one]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
  simp [sub_eq_add_neg, Equiv.funUnique]
  rfl

/-- A sum over resolutions with one more double point splits over the last one. -/
theorem sum_succ {k : ℕ} (f : (Fin (k + 1) → Bool) → A) :
    ∑ ε : Fin (k + 1) → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f ε =
      (∑ ε : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f (Fin.snoc ε true)) -
      ∑ ε : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f (Fin.snoc ε false) := by
  simp_rw [sign_eq_prod]
  rw [← Equiv.sum_comp (Fin.snocEquiv fun _ => Bool), Fintype.sum_prod_type, Fintype.sum_bool,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp [Fin.prod_univ_castSucc, Fin.snocEquiv]

/-- A constant is an invariant of order at most `0`. -/
theorem isVassilievOfOrderLE_const (d : ℕ) (a : A) :
    IsVassilievOfOrderLE d (fun _ : LongKnot => a) := by
  refine ⟨fun _ _ _ => rfl, fun k K T hk _ => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [sum_succ (fun _ => a), sub_self]

/-- The constant `1` has order at most `0`. -/
theorem isVassilievOfOrderLE_zero_one :
    IsVassilievOfOrderLE 0 fun _ : LongKnot => (1 : ℤ) :=
  isVassilievOfOrderLE_const 0 1

/-- The constant `1` has order at most `1`. -/
theorem isVassilievOfOrderLE_one_one :
    IsVassilievOfOrderLE 1 fun _ : LongKnot => (1 : ℤ) :=
  isVassilievOfOrderLE_const 1 1

/-- An invariant of order at most `d` has order at most every larger number. -/
theorem isVassilievOfOrderLE_mono {d d' : ℕ} (h : d ≤ d') {v : LongKnot → A}
    (hv : IsVassilievOfOrderLE d v) : IsVassilievOfOrderLE d' v :=
  ⟨hv.1, fun k K T hk => hv.2 k K T (h.trans_lt hk)⟩

/-- The invariants of order at most `d` are closed under sums. -/
theorem isVassilievOfOrderLE_add {d : ℕ} {v w : LongKnot → A} (hv : IsVassilievOfOrderLE d v)
    (hw : IsVassilievOfOrderLE d w) : IsVassilievOfOrderLE d (v + w) :=
  ⟨fun K K' h => by simp [hv.1 K K' h, hw.1 K K' h],
    fun k K T hk hT => by simp [smul_add, Finset.sum_add_distrib, hv.2 k K T hk hT,
      hw.2 k K T hk hT]⟩

/-- An invariant of order at most `0` does not see a crossing change. -/
theorem eq_of_isResolution_one {v : LongKnot → A} (hv : IsVassilievOfOrderLE 0 v)
    (K : SingularLongKnot 1) (T : (Fin 1 → Bool) → LongKnot) (hT : K.IsResolution T) :
    v (T fun _ => true) = v (T fun _ => false) :=
  sub_eq_zero.1 ((sum_one v T).symm.trans (hv.2 1 K T one_pos hT))

open Classical in
/-- A function that tells two isotopic long knots apart is no Vassiliev invariant. -/
theorem not_isVassilievOfOrderLE_indicator (d : ℕ) :
    ¬ IsVassilievOfOrderLE d fun K : LongKnot => if K = straight then (1 : ℤ) else 0 := by
  intro h
  have := h.1 straight kink isotopic_straight_kink
  simp [kink_ne_straight] at this

/-- Isotopy invariance alone does not bound the order: some invariant is not of order at most `0`,
a crossing change turning the trefoil into a knot that is not isotopic to it. -/
theorem exists_invariant_not_isVassilievOfOrderLE_zero :
    ∃ v : LongKnot → ℤ, (∀ K K' : LongKnot, K.Isotopic K' → v K = v K') ∧
      ¬ IsVassilievOfOrderLE 0 v :=
  Trefoil.exists_invariant_not_isVassilievOfOrderLE_zero

/-- An invariant which is not constant has order at most `2` and not at most `1`: on a generic
diagram it is the signed count of crossed pairs of arrows. -/
theorem exists_isVassilievOfOrderLE_two :
    ∃ v : LongKnot → ℤ, IsVassilievOfOrderLE 2 v ∧ ¬ IsVassilievOfOrderLE 1 v ∧
      v Trefoil.knot = 1 ∧ v straight = 0 ∧
      ∀ K G, K.HasGaussDiagram G → v K = G.crossedSum :=
  Trefoil.exists_isVassilievOfOrderLE_two

/-- A positive triple product needs two independent first vectors. -/
theorem linearIndependent_of_tripleProduct_pos {a b w : EuclideanSpace ℝ (Fin 3)}
    (h : 0 < tripleProduct a b w) : LinearIndependent ℝ ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro p q hpq
  by_contra hne
  refine h.ne' ?_
  have e : ∀ i, p * a i + q * b i = 0 := fun i => by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) hpq
  rw [tripleProduct, Matrix.det_fin_three]
  simp
  rcases not_and_or.1 hne with hp0 | hq0
  · apply mul_left_cancel₀ hp0
    linear_combination (b 1 * w 2 - b 2 * w 1) * e 0 +
      (b 2 * w 0 - b 0 * w 2) * e 1 + (b 0 * w 1 - b 1 * w 0) * e 2
  · apply mul_left_cancel₀ hq0
    linear_combination (w 1 * a 2 - w 2 * a 1) * e 0 +
      (w 2 * a 0 - w 0 * a 2) * e 1 + (w 0 * a 1 - w 1 * a 0) * e 2

/-- Fixing one side of the last double point of an unfolded singular long knot gives an unfolded
singular long knot with one double point fewer, with the corresponding resolution. -/
theorem exists_isResolution_snoc {k : ℕ} (K : SingularLongKnot (k + 1))
    (T : (Fin (k + 1) → Bool) → LongKnot) (hT : K.IsResolution T) (b : Bool) :
    ∃ K' : SingularLongKnot k, K'.IsResolution fun ε => T (Fin.snoc ε b) := by
  obtain ⟨F, ⟨hsm, -, hder, ⟨R, hR⟩, heq, hpos⟩, hTF⟩ := hT
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (if b then (1 : ℝ) else -1) = c := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [← hc]; split_ifs <;> norm_num
  have heq' : ∀ (u : Fin k → ℝ) s t, F (Fin.snoc u c) s = F (Fin.snoc u c) t ↔
      s = t ∨ ∃ j a, u j = 0 ∧ s = K.branch j.castSucc a ∧ t = K.branch j.castSucc !a := by
    intro u s t
    rw [heq]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨j, a, hj, hs, ht⟩
      induction j using Fin.lastCases with
      | last => simp [hc0] at hj
      | cast j => exact ⟨j, a, by simpa using hj, hs, ht⟩
    · rintro ⟨j, a, hj, hs, ht⟩
      exact ⟨j.castSucc, a, by simpa using hj, hs, ht⟩
  have hpos' : ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → 0 < tripleProduct
      (deriv (F (Fin.snoc u c)) (K.branch j.castSucc true))
      (deriv (F (Fin.snoc u c)) (K.branch j.castSucc false))
      (deriv (fun a => F (Fin.snoc (Function.update u j a) c) (K.branch j.castSucc true)) 0 -
        deriv (fun a => F (Fin.snoc (Function.update u j a) c) (K.branch j.castSucc false)) 0) := by
    intro u j hj
    simp only [Fin.snoc_update]
    exact hpos (Fin.snoc u c) j.castSucc (by simpa using hj)
  have hsm' : ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => F (Fin.snoc x.1 c) x.2 := by
    refine hsm.comp (f := fun x : (Fin k → ℝ) × ℝ => (Fin.snoc x.1 c, x.2))
      (ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_snd)
    induction i using Fin.lastCases with
    | last => simpa using contDiff_const
    | cast i => simpa using contDiff_pi.1 contDiff_fst i
  refine ⟨⟨F (Fin.snoc 0 c), fun j => K.branch j.castSucc,
      hsm'.comp ((contDiff_const (c := (0 : Fin k → ℝ))).prodMk contDiff_id), hder _,
      fun s t => by simp [heq' 0 s t],
      fun j a j' a' hb => ⟨Fin.castSucc_injective _ (K.branch_injective' _ _ _ _ hb).1,
        (K.branch_injective' _ _ _ _ hb).2⟩,
      fun j => K.branch_lt' _, fun i j h => K.branch_strictMono' (Fin.castSucc_lt_castSucc_iff.2 h),
      fun j => linearIndependent_of_tripleProduct_pos (hpos' 0 j rfl), R, hR _⟩,
    fun u => F (Fin.snoc u c), ⟨hsm', fun _ => rfl, fun u => hder _, ⟨R, fun u => hR _⟩,
      heq', hpos'⟩, fun ε t => ?_⟩
  rw [hTF]
  congr 1
  funext i
  induction i using Fin.lastCases with
  | last => simp [hc]
  | cast i => simp

/-- Vanishing on the singular long knots with exactly `d + 1` double points is enough. -/
theorem isVassilievOfOrderLE_iff_succ (d : ℕ) (v : LongKnot → A) :
    IsVassilievOfOrderLE d v ↔
      (∀ K K' : LongKnot, K.Isotopic K' → v K = v K') ∧
        ∀ (K : SingularLongKnot (d + 1)) (T : (Fin (d + 1) → Bool) → LongKnot),
          K.IsResolution T → ∑ ε : Fin (d + 1) → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0 := by
  refine ⟨fun h => ⟨h.1, fun K T => h.2 _ K T (Nat.lt_succ_self d)⟩, fun ⟨hinv, h⟩ => ?_⟩
  have key : ∀ (m : ℕ) (K : SingularLongKnot (d + 1 + m))
      (T : (Fin (d + 1 + m) → Bool) → LongKnot), K.IsResolution T →
        ∑ ε : Fin (d + 1 + m) → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0 := by
    intro m
    induction m with
    | zero => exact h
    | succ m ih =>
      intro K T hT
      obtain ⟨K₁, h₁⟩ := exists_isResolution_snoc (k := d + 1 + m) K T hT true
      obtain ⟨K₀, h₀⟩ := exists_isResolution_snoc (k := d + 1 + m) K T hT false
      exact (sum_succ (k := d + 1 + m) fun ε => v (T ε)).trans
        (by rw [ih K₁ _ h₁, ih K₀ _ h₀, sub_self])
  refine ⟨hinv, fun k K T hk hT => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = d + 1 + m := ⟨k - (d + 1), by omega⟩
  exact key m K T hT

end Knot.LongKnot.FiniteTypeSanity
