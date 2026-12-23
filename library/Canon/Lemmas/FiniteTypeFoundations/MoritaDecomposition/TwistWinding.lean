import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.FundamentalGroup.EdgeLoops
import Canon.Lemmas.Manifold.LocalCyclePushOn
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.BoundingPairTwist
import Canon.Lemmas.Topology.LogChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The boundary of a local cycle of the plane

A two-chain of the plane which represents the orientation at the point `1 / 2` has a boundary of
winding `2 π i` about that point.  So, if the boundary is a chain of the unit circle, this chain
is homologous in the circle to the loop that runs once counterclockwise.

## Main results

* `FiniteTypeFoundations.BandTwist.winding_singularChainBoundary_eq_zero`: chains off the point.
* `FiniteTypeFoundations.BandTwist.exists_boundary_eq_sub_circleLoop`: the class of the boundary.
-/

open CategoryTheory AlgebraicTopology Set Topology Module Complex
open scoped Manifold Real

noncomputable section

namespace FiniteTypeFoundations.BandTwist

/-- The curve of a singular one-simplex of the plane, moved by `- q`. -/
def edgeCurve (q : ℂ) (τ : (TopCat.toSSet.obj (TopCat.of ℂ)).obj
    (Opposite.op (SimplexCategory.mk 1))) (s : unitInterval) : ℂ :=
  SingularSimplex.toMap τ (stdSimplexHomeomorphUnitInterval.symm s) - q

/-- The total change of the logarithm of `z - q` along a one-chain of the plane. -/
def winding (q : ℂ) : singularChain ℂ 1 →ₗ[ℤ] ℂ :=
  Finsupp.linearCombination ℤ fun τ => logChange (edgeCurve q τ)

/-- The winding of one simplex. -/
theorem winding_single (q : ℂ) (τ) (c : ℤ) :
    winding q (Finsupp.single τ c) = c • logChange (edgeCurve q τ) :=
  Finsupp.linearCombination_single ℤ c τ

/-- The winding of the boundary of a simplex which misses the point vanishes. -/
theorem winding_singularChainBoundary_single (q : ℂ)
    (τ : (TopCat.toSSet.obj (TopCat.of ℂ)).obj (Opposite.op (SimplexCategory.mk 2)))
    (h : ∀ t, SingularSimplex.toMap τ t ≠ q) (c : ℤ) :
    winding q (singularChainBoundary ℂ 2 (Finsupp.single τ c)) = 0 := by
  let P : unitInterval × unitInterval → stdSimplex ℝ (Fin 3) := fun p =>
    ⟨![1 - (p.2 : ℝ), p.2 - min (p.1 : ℝ) p.2, min (p.1 : ℝ) p.2], fun i => by
      fin_cases i
      · exact sub_nonneg.2 p.2.2.2
      · exact sub_nonneg.2 (min_le_right _ _)
      · exact le_min p.1.2.1 p.2.2.1, by simp [Fin.sum_univ_three]⟩
  have hP : Continuous P := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> dsimp <;> fun_prop
  let G : unitInterval × unitInterval → ℂ := fun p => SingularSimplex.toMap τ (P p) - q
  have hd := logChange_diag (G := G)
    (((SingularSimplex.toMap τ).continuous.comp hP).sub continuous_const)
    fun p => sub_ne_zero.2 (h _)
  have hface : ∀ (i : Fin 3) (f : unitInterval → unitInterval × unitInterval),
      (∀ s, stdSimplex.map i.succAbove (stdSimplexHomeomorphUnitInterval.symm s) = P (f s)) →
      edgeCurve q ((TopCat.toSSet.obj (TopCat.of ℂ)).δ i τ) = fun s => G (f s) := by
    intro i f hf
    funext s
    rw [edgeCurve, ← SingularSimplex.ofMap_toMap τ, SingularSimplex.δ_ofMap,
      SingularSimplex.toMap_ofMap]
    exact congrArg (fun t => SingularSimplex.toMap τ t - q) (hf s)
  have h0 : ∀ s : unitInterval, (stdSimplexHomeomorphUnitInterval.symm s : Fin 2 → ℝ) =
      ![1 - (s : ℝ), s] := fun s => rfl
  have e0 := hface 0 (fun s => (s, 1)) fun s => by
    obtain ⟨a, b, d⟩ := Hurewicz.face_zero_apply (stdSimplexHomeomorphUnitInterval.symm s)
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · exact a.trans (by simp [P])
    · exact b.trans ((congrFun (h0 s) 0).trans (by simp [P, min_eq_left s.2.2]))
    · exact d.trans ((congrFun (h0 s) 1).trans (by simp [P, min_eq_left s.2.2]))
  have e1 := hface 1 (fun s => (s, s)) fun s => by
    obtain ⟨a, b, d⟩ := Hurewicz.face_one_apply (stdSimplexHomeomorphUnitInterval.symm s)
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · exact a.trans ((congrFun (h0 s) 0).trans (by simp [P]))
    · exact b.trans (by simp [P])
    · exact d.trans ((congrFun (h0 s) 1).trans (by simp [P]))
  have e2 := hface 2 (fun s => (0, s)) fun s => by
    obtain ⟨a, b, d⟩ := Hurewicz.face_two_apply (stdSimplexHomeomorphUnitInterval.symm s)
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · exact a.trans ((congrFun (h0 s) 0).trans (by simp [P]))
    · exact b.trans ((congrFun (h0 s) 1).trans (by simp [P, min_eq_left s.2.1]))
    · exact d.trans (by simp [P, min_eq_left s.2.1])
  rw [singularChainBoundary_single_succ, map_sum]
  refine (Fin.sum_univ_three _).trans ?_
  simp only [map_zsmul, winding_single, e0, e1, e2]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, zsmul_eq_mul,
    hd]
  push_cast
  ring

/-- **The winding of the boundary of a chain off the point vanishes.** -/
theorem winding_singularChainBoundary_eq_zero {q : ℂ} {u : singularChain ℂ 2}
    (hu : u ∈ singularChainsIn ℂ {q}ᶜ 2) : winding q (singularChainBoundary ℂ 2 u) = 0 := by
  rw [← Finsupp.sum_single u, map_finsuppSum, map_finsuppSum]
  exact Finset.sum_eq_zero fun τ hτ => winding_singularChainBoundary_single q τ
    ((mem_singularChainsIn_iff _).1 hu τ hτ) _

/-- The unit circle in the plane. -/
def circleIncl : C(Circle, ℂ) :=
  ⟨fun z => (z : ℂ), continuous_subtype_val⟩

/-- The loop which runs once counterclockwise round the circle, as a chain. -/
def circleChain : singularChain Circle 1 :=
  Finsupp.single (Hurewicz.pathSimplex (FundamentalGroup.circleLoop (ContinuousMap.id Circle))) 1

/-- The winding of the unit circle about the point `1 / 2`. -/
theorem winding_circleChain :
    winding (1 / 2) (singularChainPush 1 circleIncl circleChain) = 2 * π * Complex.I := by
  have he : edgeCurve (1 / 2) (singularSimplexMap 1 circleIncl
      (Hurewicz.pathSimplex (FundamentalGroup.circleLoop (ContinuousMap.id Circle)))) =
      fun s : unitInterval => Complex.exp (2 * π * Complex.I * (s : ℂ)) *
        (1 - Complex.exp (-(2 * π * Complex.I * s)) / 2) := by
    funext s
    rw [edgeCurve, toMap_singularSimplexMap, mul_sub, mul_one, ← mul_div_assoc,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    change (((FundamentalGroup.circleLoop (ContinuousMap.id Circle))
      (stdSimplexHomeomorphUnitInterval (stdSimplexHomeomorphUnitInterval.symm s)) : Circle) : ℂ)
        - 1 / 2 = _
    rw [Homeomorph.apply_symm_apply]
    change ((Circle.exp (2 * π * s) : Circle) : ℂ) - 1 / 2 = _
    rw [Circle.coe_exp]
    push_cast
    ring_nf
  have hre : ∀ s : unitInterval,
      1 - Complex.exp (-(2 * π * Complex.I * s)) / 2 ∈ slitPlane := fun s => by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : ‖Complex.exp (-(2 * π * Complex.I * s))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    have h2 := Complex.abs_re_le_norm (Complex.exp (-(2 * π * Complex.I * s)))
    rw [h1] at h2
    have h3 : (1 - Complex.exp (-(2 * π * Complex.I * s)) / 2).re =
        1 - (Complex.exp (-(2 * π * Complex.I * s))).re / 2 := by simp
    rw [h3]
    linarith [(abs_le.1 h2).2]
  rw [singularChainPush, circleChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    winding_single, one_smul, he, logChange_mul (by fun_prop) (fun s => Complex.exp_ne_zero _)
    (by fun_prop) (fun s => slitPlane_ne_zero (hre s)), logChange_exp_two_pi,
    logChange_of_mem_slitPlane (by fun_prop) hre]
  simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]

/-- A positive frame of the plane. -/
def planeFrame : Basis (Fin 2) ℝ ℂ :=
  Basis.ofEquivFun
    { toFun := fun z => ![z.im / 3, -z.re / 3]
      invFun := fun v => ⟨-3 * v 1, 3 * v 0⟩
      map_add' := fun z w => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c z => by
        ext i
        fin_cases i <;> simp <;> ring
      left_inv := fun z => Complex.ext (by simp; ring) (by simp; ring)
      right_inv := fun v => by
        ext i
        fin_cases i <;> simp }

/-- The frame is `(3 i, -3)`. -/
theorem planeFrame_apply :
    planeFrame 0 = 3 * Complex.I ∧ planeFrame 1 = -3 := by
  constructor <;> apply Complex.ext <;>
    simp [planeFrame, Basis.coe_ofEquivFun]

/-- The orientation of the plane in which `(3 i, -3)` is positive. -/
def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
    (planeFrame.reindex (finCongr Complex.finrank_real_complex.symm)).orientation

/-- The triangle round `1 / 2`. -/
def triangle : Fin 3 → ℂ :=
  ![1 / 2 + (1 - Complex.I), 1 / 2 + (1 + 2 * Complex.I), 1 / 2 + (-2 - Complex.I)]

/-- The singular simplex of the triangle. -/
def triangleSimplex : (TopCat.toSSet.obj (TopCat.of ℂ)).obj
    (Opposite.op (SimplexCategory.mk 2)) :=
  affineSimplexOn continuousOn_id triangle fun _ => mem_univ _

/-- The logarithms of a point above the axis and of the opposite point. -/
theorem log_sub_log_neg {z : ℂ} (hz : 0 < z.im) :
    Complex.log z - Complex.log (-z) = π * Complex.I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
  push_cast
  ring

/-- A side of the triangle moved to the origin, in terms of its ends. -/
theorem edgeCurve_triangle (i : Fin 3) (j k : Fin 3) (hj : i.succAbove 0 = j)
    (hk : i.succAbove 1 = k) (s : unitInterval) :
    edgeCurve (1 / 2) ((TopCat.toSSet.obj (TopCat.of ℂ)).δ i triangleSimplex) s =
      (1 - (s : ℂ)) * (triangle j - 1 / 2) + (s : ℂ) * (triangle k - 1 / 2) := by
  rw [edgeCurve, triangleSimplex, affineSimplexOn, SingularSimplex.δ_ofMap,
    SingularSimplex.toMap_ofMap]
  change SingularSimplex.affine triangle (stdSimplex.map i.succAbove
    (stdSimplexHomeomorphUnitInterval.symm s)) - 1 / 2 = _
  rw [SingularSimplex.affine_apply]
  have hw : ∀ z : stdSimplex ℝ (Fin 2),
      ∑ m, (stdSimplex.map i.succAbove z) m • triangle m =
        z 0 • triangle j + z 1 • triangle k := fun z => by
    simp only [Hurewicz.stdSimplex_map_apply, Finset.sum_smul]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl
      (g := fun m => z m • triangle (i.succAbove m))
      fun m hm => by rw [(Finset.mem_filter.1 hm).2]]
    rw [Finset.sum_fiberwise, Fin.sum_univ_two, hj, hk]
  rw [hw]
  change (1 - (s : ℝ)) • triangle j + (s : ℝ) • triangle k - 1 / 2 = _
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The winding of the boundary of the triangle. -/
theorem winding_triangle :
    winding (1 / 2) (singularChainBoundary ℂ 2 (Finsupp.single triangleSimplex 1)) =
      2 * π * Complex.I := by
  have hlog : ∀ (i j k : Fin 3), i.succAbove 0 = j → i.succAbove 1 = k → ∀ m : ℂ, m ≠ 0 →
      (∀ s : unitInterval,
        m * ((1 - (s : ℂ)) * (triangle j - 1 / 2) + (s : ℂ) * (triangle k - 1 / 2)) ∈ slitPlane) →
      logChange (edgeCurve (1 / 2) ((TopCat.toSSet.obj (TopCat.of ℂ)).δ i triangleSimplex)) =
        Complex.log (m * (triangle k - 1 / 2)) - Complex.log (m * (triangle j - 1 / 2)) := by
    intro i j k hj hk m hm hs
    rw [funext (edgeCurve_triangle i j k hj hk), ← logChange_const_mul hm (by fun_prop)
      (fun s => right_ne_zero_of_mul (slitPlane_ne_zero (hs s))),
      logChange_of_mem_slitPlane (by fun_prop) hs]
    simp
  have h0 := hlog 0 1 2 rfl rfl (-1) (by norm_num) fun s => by
    rw [mem_slitPlane_iff]
    rcases le_or_gt (s : ℝ) (1 / 2) with h | h
    · right
      simp [triangle]
      linarith
    · left
      simp [triangle]
      linarith
  have h1 := hlog 1 0 2 rfl rfl 1 one_ne_zero fun s => by
    rw [mem_slitPlane_iff]
    right
    simp [triangle]
    intro h
    linarith
  have h2 := hlog 2 0 1 rfl rfl 1 one_ne_zero fun s => by
    rw [mem_slitPlane_iff]
    left
    simp [triangle]
  rw [singularChainBoundary_single_succ, map_sum]
  refine (Fin.sum_univ_three _).trans ?_
  simp only [map_zsmul, winding_single, h0, h1, h2]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
    neg_smul, neg_one_sq]
  have ha := log_sub_log_neg (z := 1 + 2 * Complex.I) (by simp)
  have hb := log_sub_log_neg (z := 2 + Complex.I) (by simp)
  simp only [triangle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, add_sub_cancel_left, one_mul, neg_one_mul, neg_sub,
    sub_neg_eq_add]
  have e3 : (-(2 + Complex.I)) = -2 - Complex.I := by ring
  rw [e3] at hb
  rw [add_comm Complex.I 2] at *
  linear_combination ha + hb

/-- The triangle represents the orientation at `1 / 2`. -/
theorem isLocalCycleAt_triangle :
    Manifold.IsLocalCycleAt planeOrientation (Finsupp.single triangleSimplex 1) (1 / 2 : ℂ) := by
  refine Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (n := 2) Complex.finrank_real_complex
    continuousOn_id (p := (1 / 2 : ℂ)) Filter.univ_mem rfl BoundarylessManifold.isInteriorPoint
    (fun q _ h => h) (ContinuousLinearEquiv.refl ℝ ℂ) ?_ triangle (fun t => mem_univ _)
    ⟨![1 / 3, 1 / 3, 1 / 3], fun i => by fin_cases i <;> simp,
      (Fin.sum_univ_three _).trans (by simp; norm_num)⟩
    (fun i => by fin_cases i <;> exact (by norm_num : (0 : ℝ) < 1 / 3)) ?_
    (planeFrame.reindex (finCongr Complex.finrank_real_complex.symm)) ?_ 1 (Or.inl ⟨rfl, rfl⟩)
  · exact (hasFDerivAt_id (1 / 2 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [chartAt_self_eq])
  · rw [SingularSimplex.affine_apply, Fin.sum_univ_three]
    change (1 / 3 : ℝ) • triangle 0 + (1 / 3 : ℝ) • triangle 1 + (1 / 3 : ℝ) • triangle 2 = 1 / 2
    apply Complex.ext <;> simp [triangle] <;> ring
  · intro i k hk
    obtain ⟨j, rfl⟩ := (finCongr Complex.finrank_real_complex.symm).surjective i
    refine (Basis.reindex_apply planeFrame _ _).trans ((congrArg planeFrame
      (Equiv.symm_apply_apply _ j)).trans ?_)
    obtain rfl : k = j.succ := Fin.ext (by simpa using hk)
    obtain ⟨ha, hb⟩ := planeFrame_apply
    fin_cases j
    · exact ha.trans (by simp [triangle]; ring)
    · exact hb.trans (by simp [triangle]; ring)

/-- **The boundary of a local cycle in the circle.**  If a chain of the plane represents the
orientation at `1 / 2` and its boundary is a chain of the unit circle, this chain is homologous
in the circle to the loop that runs once round it. -/
theorem exists_boundary_eq_sub_circleLoop {z : singularChain ℂ 2}
    (hz : Manifold.IsLocalCycleAt planeOrientation z (1 / 2 : ℂ)) {a : singularChain Circle 1}
    (ha : singularChainBoundary ℂ 2 z = singularChainPush 1 circleIncl a) :
    ∃ b, singularChainBoundary Circle 2 b = a - circleChain := by
  obtain ⟨w, u, hu, hw⟩ := isLocalCycleAt_triangle.homologousRel (n := 2)
    Complex.finrank_real_complex BoundarylessManifold.isInteriorPoint hz
  have hbd : singularChainBoundary ℂ 2 z =
      singularChainBoundary ℂ 2 (Finsupp.single triangleSimplex 1) +
        singularChainBoundary ℂ 2 u := by
    have h := congrArg (singularChainBoundary ℂ 2) hw
    rw [singularChainBoundary_singularChainBoundary_succ, map_sub, map_sub] at h
    rw [← sub_eq_zero, h]
    abel
  have hwa : winding (1 / 2) (singularChainPush 1 circleIncl a) = 2 * π * Complex.I := by
    rw [← ha, hbd, map_add, winding_triangle, winding_singularChainBoundary_eq_zero hu, add_zero]
  have hac : singularChainBoundary Circle 1 a = 0 := by
    refine singularChainPush_injective 0 (f := circleIncl) Subtype.val_injective ?_
    rw [map_zero]
    refine (singularChainBoundary_singularChainPush 1 circleIncl a).symm.trans ?_
    rw [← ha]
    exact singularChainBoundary_singularChainBoundary_succ 1 z
  obtain ⟨hL, hLc⟩ := Hurewicz.cycleClass_single_pathSimplex
    (FundamentalGroup.circleLoop (ContinuousMap.id Circle))
  let φ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  let e := Hurewicz.circleHomologyOneEquiv φ
  have he : e (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      ((singularChainLinearEquivFinsupp ℤ Circle 1).symm circleChain)) = 1 := by
    rw [circleChain, hLc]
    refine (Hurewicz.circleHomologyOneEquiv_loopClass φ _ _).trans ?_
    change ((Multiplicative.toAdd (Circle.fundamentalGroupEquiv _
      (FundamentalGroup.circleClass (ContinuousMap.id Circle))) : ℤ)) = 1
    rw [Circle.fundamentalGroupEquiv_circleClass, Circle.degree_id]
    rfl
  let m := e (cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      ((singularChainLinearEquivFinsupp ℤ Circle 1).symm a))
  have hmL : singularChainBoundary Circle 1 (m • circleChain) = 0 := by
    rw [map_zsmul, circleChain, hL, smul_zero]
  have hcls : cycleClass ℤ (singularChainComplexB ℤ Circle) 1
      ((singularChainLinearEquivFinsupp ℤ Circle 1).symm a) =
      cycleClass ℤ (singularChainComplexB ℤ Circle) 1
        ((singularChainLinearEquivFinsupp ℤ Circle 1).symm (m • circleChain)) := by
    refine e.injective ?_
    have h1 := (cycleClass_zsmul _ 1 m _
      (isCycle_singularChainLinearEquivFinsupp_symm circleChain (show _ = 0 from hL))).2
    rw [map_zsmul]
    refine Eq.trans ?_ (congrArg e h1).symm
    exact ((map_zsmul e m _).trans (by rw [he, smul_eq_mul, mul_one])).symm
  obtain ⟨b, hb⟩ := (cycleClass_symm_eq_iff a _ hac hmL).1 hcls
  have hm : m = 1 := by
    have hb2 := congrArg (fun c => winding (1 / 2) (singularChainPush 1 circleIncl c)) hb
    have hbd2 : singularChainBoundary ℂ 2 (singularChainPush 2 circleIncl b) =
        singularChainPush 1 circleIncl (singularChainBoundary Circle (1 + 1) b) :=
      singularChainBoundary_singularChainPush 2 circleIncl b
    rw [map_sub, map_sub, map_zsmul, map_zsmul, hwa, winding_circleChain, ← hbd2,
      winding_singularChainBoundary_eq_zero] at hb2
    · have h3 : ((1 - m : ℤ) : ℂ) * (2 * π * Complex.I) = 0 := by
        rw [zsmul_eq_mul] at hb2
        push_cast
        linear_combination -hb2
      have h4 := (mul_eq_zero.1 h3).resolve_right Complex.two_pi_I_ne_zero
      have : (1 - m : ℤ) = 0 := Int.cast_eq_zero.1 h4
      omega
    · refine singularChainPush_mem_singularChainsIn _ circleIncl (T := {1 / 2}ᶜ) ?_
        ((mem_singularChainsIn_iff _).2 fun τ _ t => mem_univ (SingularSimplex.toMap τ t))
      intro x _ hx
      have hn := congrArg (fun v : ℂ => ‖v‖) (mem_singleton_iff.1 hx)
      change ‖(x : ℂ)‖ = ‖(1 / 2 : ℂ)‖ at hn
      norm_num [Circle.norm_coe] at hn
  refine ⟨b, ?_⟩
  rw [hb, hm, one_smul]

end FiniteTypeFoundations.BandTwist
