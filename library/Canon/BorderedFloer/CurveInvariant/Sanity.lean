import Canon.BorderedFloer.CurveInvariant
import Canon.BorderedFloer.CurveInvariant.Witnesses.Reduction
import Canon.BorderedFloer.DecoratedCurve.Sanity
import Canon.BorderedFloer.TorusBoundary.Sanity
import Canon.Lemmas.BorderedFloer.CurveInvariant.Models
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Equivalence
import Canon.Lemmas.BorderedFloer.CurveUniqueness.EquivalenceClass
import Canon.Lemmas.BorderedFloer.PuncturedTorus.Homotopy
import Canon.Lemmas.Supplements.BorderedFloer.CoreOrientation
import Canon.Lemmas.Supplements.BorderedFloer.SolidTorusCurves
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Tests for the curve invariant

The invariant of a solid torus is the closed curve that bounds in it.  It is a class of collections:
parallel curves may be joined and multiples unwound.  The type D structure of the manifold is that
of the curves, so none of them is null-homotopic, and curves with a kink are excluded.  The
parametrisation fixes the orientation of the manifold.  The curves have finite order in the homology
of the manifold, so that the reflected curve is not the invariant.  A collection of pulled tight
curves need not be reduced to represent it, and the type D structure determines the curves.
-/

namespace BorderedFloer.CurveInvariantTest

noncomputable section

open scoped Manifold ContDiff
open BorderedFloer DecoratedCurveTest TorusAlgebra
open BorderedFloer.CurveInvariantModel (kinkedDiagonal slopeOne)

/-! ### Solid tori -/

/-- A single curve that is no multiple is a reduced collection. -/
theorem isReducedCollection_single {c : DecoratedCurve} (hc : ¬ c.IsPeriodic) :
    IsReducedCollection fun _ : Fin 1 => c :=
  ⟨fun _ => hc, fun a b hab => absurd (Subsingleton.elim a b) hab⟩

/-- **The solid torus in which the curve of slope one bounds.**  The image of the diagonal lies over
one point of the core, and the invariant is the diagonal curve with trivial local system. -/
theorem exists_diagonal_isCurveInvariant :
    ∃ φ : ℝ × ℝ → SolidModel, (∀ t, (SolidModel.coe (φ (t, t))).2 = 1) ∧
      IsCurveInvariant φ fun _ : Fin 1 => diagonal := by
  obtain ⟨φ, hφ, hN⟩ := TorusBoundaryTest.isTorusCFD_slopeOne
  exact ⟨φ, hφ, 1, fun _ => diagonal, Relation.EqvGen.refl _,
    isReducedCollection_single fun h => CurveInvariantModel.not_isProperPower_of_displacement
      (by simp [diagonal]) (CurveUniqueness.isProperPower_of_isPeriodic h),
    fun _ => CurveInvariantModel.diagonal_isPulledTight, 2, slopeOne, hN,
    CurveInvariantModel.isTypeDOfCurves_slopeOne⟩

/-! ### Laws -/

section Laws

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ φ' : ℝ × ℝ → M} {r r' : ℕ} {C : Fin r → DecoratedCurve}
  {D : Fin r' → DecoratedCurve}

/-- The source's setting comes back: only a bordered manifold, compact, connected, orientable and
with its boundary torus parametrised by `φ`, has a curve invariant. -/
theorem isBorderedStructure_of_isCurveInvariant (h : IsCurveInvariant φ C) :
    IsBorderedStructure ((𝓡∂ 3).boundary M) φ := by
  obtain ⟨_, _, -, -, -, _, _, hN, -⟩ := h
  exact hN.1

/-- The invariant is a class of collections, of any number of curves. -/
theorem isCurveInvariant_congr
    (h : DecoratedCurve.IsEquivalent (Finset.univ.val.map C) (Finset.univ.val.map D)) :
    IsCurveInvariant φ C ↔ IsCurveInvariant φ D :=
  ⟨fun ⟨s, E, he, hE⟩ => ⟨s, E, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) he, hE⟩,
    fun ⟨s, E, he, hE⟩ => ⟨s, E, Relation.EqvGen.trans _ _ _ h he, hE⟩⟩

/-- Two parallel curves are one curve with the sum of the local systems. -/
theorem isCurveInvariant_parallel_iff : IsCurveInvariant φ ![horizontal, horizontal] ↔
    IsCurveInvariant φ ![straightCurve (1, 0) (Or.inl rfl) 2 (by norm_num) 1] :=
  isCurveInvariant_congr horizontal_join

/-- It depends on the curves `α` and `β` alone. -/
theorem isCurveInvariant_of_eq_on_axes (hC : IsCurveInvariant φ C)
    (hφ' : IsBorderedStructure ((𝓡∂ 3).boundary M) φ')
    (h : ∀ t, φ' (0, t) = φ (0, t) ∧ φ' (t, 0) = φ (t, 0)) : IsCurveInvariant φ' C := by
  obtain ⟨s, E, he, hred, ht, n, N, hN, hE⟩ := hC
  exact ⟨s, E, he, hred, ht, n, N, TorusBoundaryTest.isTorusCFD_of_eq_on_axes hN hφ' h, hE⟩

/-- **The curves determine the type D structure** of the manifold. -/
theorem exists_isTypeDOfCurves (h : IsCurveInvariant φ C) : ∃ (n : ℕ) (N : TypeD (Fin n)),
    IsTorusCFD φ N ∧ IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ)) := by
  obtain ⟨s, E, he, -, -, n, N, hN, hE⟩ := h
  have key : ∀ S T : Multiset DecoratedCurve, Relation.EqvGen CollectionStep S T →
      ((∃ (r : ℕ) (C : Fin r → DecoratedCurve), (List.ofFn C : Multiset DecoratedCurve) = S ∧
        IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ))) ↔
      ∃ (r : ℕ) (C : Fin r → DecoratedCurve), (List.ofFn C : Multiset DecoratedCurve) = T ∧
        IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ))) := fun S T h => by
    induction h with
    | rel S T h => exact CurveUniqueness.exists_isTypeDOfCurves_iff_of_collectionStep hE.1 h
    | refl S => rfl
    | symm S T _ ih => exact ih.symm
    | trans S T V _ _ ih ih' => exact ih.trans ih'
  obtain ⟨_, F, hF, hN'⟩ := (key _ _ he).2 ⟨s, E, (Fin.univ_val_map E).symm, hE⟩
  exact ⟨n, N, hN, CurveUniqueness.isTypeDOfCurves_of_perm (hF.trans (Fin.univ_val_map C)) hN'⟩

/-- No component is null-homotopic in the punctured torus. -/
theorem not_isFreelyHomotopic_const_of_isCurveInvariant (h : IsCurveInvariant φ C) (c : Fin r)
    (x : ℝ × ℝ) : ¬ IsFreelyHomotopic (C c).curve fun _ => x := fun hx => by
  obtain ⟨_, _, -, -, k, w, -, hw, -⟩ := exists_isTypeDOfCurves h
  exact PuncturedTorus.holonomy_wordCurve_ne_one (hw c).1
    ((PuncturedTorus.isNullHomotopic_iff (PuncturedTorus.isClosedCurve_wordCurve (w c))).1
      ⟨x, PuncturedTorus.isFreelyHomotopic_trans
        (PuncturedTorus.isFreelyHomotopic_symm (hw c).2) hx⟩)

/-- The boundary has to be a parametrised torus. -/
theorem constant_not_isCurveInvariant (x : M) : ¬ IsCurveInvariant (fun _ => x) C := by
  rintro ⟨_, _, -, -, -, _, _, hN, -⟩
  exact TorusBoundaryTest.not_isTorusCFD_const x hN

end Laws

theorem isReducedWord_up : IsReducedWord (k := 0) ![2] := fun i => by
  fin_cases i
  decide

/-- The type D structure with one generator in `ι₁` and the arrow `ρ₂₃` is that of the vertical
curve. -/
theorem isTypeDOfCurves_vertical :
    IsTypeDOfCurves TorusBoundaryTest.longArrow (fun _ : Fin 1 => vertical)
      (Homeomorph.refl (ℝ × ℝ)) := by
  refine CurveUniqueness.isTypeDOfCurves_of_wordTypeD (k := fun _ => 0) (w := fun _ => ![2])
    torusChange_examples.1 (fun _ => isReducedWord_up) (fun _ => ?_)
    (CurveUniqueness.isHomotopyEquivalent_of_renaming
      ⟨fun _ => ⟨0, 0, ⟨0, one_pos⟩⟩, fun _ => 0, fun _ => Subsingleton.elim _ _, ?_⟩
      (fun x => ?_) fun x y => ?_)
  · refine ⟨fun _ => vertical.curve, 0, vertical.isImmersed.1.1.comp continuous_snd,
      fun _ _ => vertical.isImmersed.1.2, rfl, fun t => ?_⟩
    simp [vertical, straightCurve, straight, wordCurve, wordVertex, stepVector, latticePoint,
      Prod.ext_iff, show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide]
    linarith [Int.floor_add_fract t]
  · rintro ⟨c, a, b⟩
    obtain rfl : c = 0 := Subsingleton.elim _ _
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : b = ⟨0, one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 b.isLt)
    rfl
  · rw [Subsingleton.elim x 0]
    decide +kernel
  · rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    decide +kernel

/-- **The solid torus in which `α` bounds.**  Its points are the pairs of a point of the closed unit
disc and a point of the unit circle.  The invariant is the vertical curve, which is `α` up to
homotopy, with trivial local system, and not the horizontal one. -/
theorem exists_vertical_isCurveInvariant :
    (Topology.IsEmbedding SolidModel.coe ∧
      Set.range SolidModel.coe = {p : ℂ × ℂ | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1}) ∧
    ∃ φ : ℝ × ℝ → SolidModel, (∀ t, (SolidModel.coe (φ (0, t))).2 = 1) ∧
      (IsCurveInvariant φ fun _ : Fin 1 => vertical) ∧
        ¬ IsCurveInvariant φ fun _ : Fin 1 => horizontal := by
  refine ⟨⟨SolidModel.isEmbedding_coe, Set.Subset.antisymm (Set.range_subset_iff.2 fun y =>
    ⟨SolidModel.norm_fst y, SolidModel.norm_snd y⟩) fun _ hp => ⟨_, SolidModel.coe_point hp⟩⟩, ?_⟩
  obtain ⟨φ, hφ, -, hN, hn⟩ := TorusBoundaryTest.isTorusCFD_longArrow
  refine ⟨φ, hφ, ⟨1, fun _ => vertical, Relation.EqvGen.refl _,
    isReducedCollection_single (straightCurve_not_isPeriodic _ _ _ _ _),
    fun _ => straightCurve_isPulledTight _ _ _ _ _, 1, _, hN, isTypeDOfCurves_vertical⟩,
    fun h => hn ?_⟩
  obtain ⟨n, N, hN', hD⟩ := exists_isTypeDOfCurves h
  refine (TorusBoundaryTest.isTorusCFD_congr (CurveExistence.isHomotopyEquivalent_trans
    (isHomotopyEquivalent_of_isTypeDOfCurves hD solid_isTypeDOfCurves)
    (CurveUniqueness.isHomotopyEquivalent_of_renaming (Equiv.refl _) (fun x => ?_)
      fun x y => ?_))).1 hN'
  · rw [Subsingleton.elim x 0]
    rfl
  · rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    rfl

/-! ### Kinks -/

/-- Regularly homotopic curves are freely homotopic. -/
theorem isFreelyHomotopic_of_regular {γ γ' : ℝ → ℝ × ℝ} (h : IsRegularlyHomotopic γ γ') :
    IsFreelyHomotopic γ γ' := by
  obtain ⟨F, p, hF, -, hc, h0, h1⟩ := h
  exact ⟨F, p, hF, fun u hu => (hc u hu).1.2, h0, h1⟩

/-- A curve with the displacement `(1, 0)` that meets itself nowhere has a velocity that deforms
through periodic vectors that are not zero to a constant one, by way of its secants, so the kinked
curve is regularly homotopic to no pulled tight curve. -/
theorem kinked_not_regular_tight (d : DecoratedCurve) (hd : d.IsPulledTight) :
    ¬ IsRegularlyHomotopic kinked d.curve := by
  rintro hreg
  have hfree := isFreelyHomotopic_of_regular hreg
  have hemb : selfIntersections d.curve = ∅ := by
    have h := hd.2 _ (straight_isImmersed (1, 0) (Or.inl rfl))
      (PuncturedTorus.isFreelyHomotopic_trans (PuncturedTorus.isFreelyHomotopic_symm hfree)
        kinked_isImmersed.2)
    rwa [straight_selfIntersections _ (Or.inl rfl), Set.encard_empty, nonpos_iff_eq_zero,
      Set.encard_eq_zero] at h
  obtain ⟨⟨hdc, ⟨q, hq⟩, -⟩, hds, hdne⟩ := d.isImmersed
  have hq' : latticePoint q = ((1, 0) : ℝ × ℝ) := by
    have h := displacement_eq hfree
    have h1 := hq 0
    rw [zero_add] at h1
    rw [h1, add_sub_cancel_left] at h
    rw [← h]
    simp [kinked]
  have hcont : Continuous (deriv d.curve) := hds.continuous_deriv (by simp)
  have hper : ∀ t, deriv d.curve (t + 1) = deriv d.curve t := fun t => by
    rw [← deriv_comp_add_const, funext hq, deriv_add_const]
  let S : ℝ → ℝ → ℝ × ℝ := fun h t => ∫ r in (0 : ℝ)..1, deriv d.curve (h * r + t)
  have hS : Continuous fun x : ℝ × ℝ => S x.1 x.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  have hmul : ∀ h t, h • S h t = d.curve (t + h) - d.curve t := fun h t => by
    show h • (∫ r in (0 : ℝ)..1, deriv d.curve (h * r + t)) = _
    rw [intervalIntegral.smul_integral_comp_mul_add, mul_zero, zero_add, mul_one, add_comm h t]
    exact intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (hds.differentiable (by simp)).differentiableAt) (hcont.intervalIntegrable _ _)
  have hSne : ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ t, S h t ≠ 0 := fun h hh t e => by
    have hm := hmul h t
    rw [e, smul_zero, eq_comm, sub_eq_zero] at hm
    rcases eq_or_lt_of_le hh.1 with rfl | hpos
    · exact hdne t (by simpa [S] using e)
    rcases eq_or_lt_of_le hh.2 with rfl | hlt
    · rw [hq, add_eq_left, hq'] at hm
      simp [Prod.ext_iff] at hm
    -- move the two parameters into the first period
    obtain ⟨n, hn0, hn1⟩ : ∃ n : ℤ, 0 ≤ t - n ∧ t - n < 1 :=
      ⟨⌊t⌋, Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hshift : ∀ x : ℝ, d.curve x = d.curve (x - n) + (n : ℝ) • latticePoint q := fun x => by
      have h' := PuncturedTorus.apply_add_intCast hq (x - n) n
      rwa [sub_add_cancel] at h'
    rw [hshift t, hshift (t + h), add_left_inj] at hm
    refine Set.eq_empty_iff_forall_notMem.1 hemb ?_ ?_
    · exact if t + h - n < 1 then (t - n, t + h - n) else (t + h - n - 1, t - n)
    · split_ifs with h1
      · exact ⟨hn0, by simp; linarith, h1, 0, by simp [hm, latticePoint]⟩
      · refine ⟨by simp; linarith, by simp; linarith, hn1, -q, ?_⟩
        have h2 := hq (t + h - n - 1)
        rw [sub_add_cancel] at h2
        show d.curve (t + h - n - 1) = d.curve (t - n) + latticePoint (-q)
        rw [← hm, h2, PuncturedTorus.latticePoint_neg]
        abel
  obtain ⟨F, p, -, hD, hc, h0, h1⟩ := hreg
  let c : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hcm : ∀ x, c x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hF1 : ∀ t, deriv (F 1) t = deriv d.curve t := fun t => by
    rw [show F 1 = fun t => d.curve t + latticePoint p from funext h1, deriv_add_const]
  -- the velocities of the regular homotopy, followed by the secants
  let K : ℝ → ℝ → ℝ × ℝ := fun u t =>
    if u ≤ 1 / 2 then deriv (F (c (2 * u))) t else S (c (2 * u - 1)) t
  have hK : Continuous fun x : ℝ × ℝ => K x.1 x.2 := by
    refine Continuous.if_le (hD.comp (f := fun y : ℝ × ℝ => (c (2 * y.1), y.2))
      (by simp only [c]; fun_prop)) (hS.comp (f := fun y : ℝ × ℝ => (c (2 * y.1 - 1), y.2))
      (by simp only [c]; fun_prop)) continuous_fst continuous_const fun y hy => ?_
    rw [hy, show c (2 * (1 / 2)) = 1 by simp [c], show c (2 * (1 / 2) - 1) = 0 by simp [c], hF1]
    simp [S]
  have hK0 : ∀ t, K 0 t = deriv kinked t := fun t => by
    simp only [K, show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true, mul_zero]
    rw [show c 0 = 0 by simp [c], h0]
  have hK1 : ∀ t, K 1 t = ((1, 0) : ℝ × ℝ) := fun t => by
    simp only [K, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false]
    rw [show c (2 * 1 - 1) = 1 by simp [c]; norm_num]
    have h := hmul 1 t
    rw [one_smul, hq, add_sub_cancel_left, hq'] at h
    exact h
  have hKne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, K u t ≠ 0 := fun u _ t => by
    simp only [K]
    split_ifs
    · exact (hc _ (hcm _)).2.2 t
    · exact hSne _ (hcm _) t
  have hKper : ∀ u ∈ Set.Icc (0 : ℝ) 1, K u 1 = K u 0 := fun u _ => by
    simp only [K]
    split_ifs
    · obtain ⟨⟨-, ⟨r, hr⟩, -⟩, -, -⟩ := hc (c (2 * u)) (hcm _)
      have h' := congrArg (fun f => deriv f 0) (funext hr)
      simp only [deriv_comp_add_const, deriv_add_const, zero_add] at h'
      exact h'
    · refine intervalIntegral.integral_congr fun r _ => ?_
      rw [add_zero]
      exact hper _
  -- a deformation of a circle to the velocity of the kinked curve, followed by `K`
  let E : ℝ → ℝ → ℝ × ℝ := fun s t =>
    (s - (1 + s * (Real.pi / 2 - 1)) * Real.cos (2 * Real.pi * t),
      -(1 + s * (Real.pi / 4 - 1)) * Real.sin (2 * Real.pi * t))
  have hk : ∀ t, deriv kinked t = E 1 t := fun t => by
    have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h : HasDerivAt kinked (1 - Real.cos (2 * Real.pi * t) * (2 * Real.pi) / 4,
        0 + -Real.sin (2 * Real.pi * t) * (2 * Real.pi) / 8) t :=
      ((hasDerivAt_id t).sub (hl.sin.div_const 4)).prodMk
        ((hasDerivAt_const t (1 / 2 : ℝ)).add (hl.cos.div_const 8))
    rw [h.deriv]
    simp only [E, Prod.mk.injEq]
    constructor <;> ring
  let G : ℝ × ℝ → ℝ × ℝ := fun y =>
    if y.1 ≤ 1 / 2 then E (c (2 * y.1)) y.2 else K (c (2 * y.1 - 1)) y.2
  have hG : Continuous G := by
    refine Continuous.if_le (by simp only [E, c]; fun_prop)
      (hK.comp (f := fun y : ℝ × ℝ => (c (2 * y.1 - 1), y.2)) (by simp only [c]; fun_prop))
      continuous_fst continuous_const fun y hy => ?_
    rw [hy, show c (2 * (1 / 2)) = 1 by simp [c], show c (2 * (1 / 2) - 1) = 0 by simp [c], hK0, hk]
  refine winding_ne_of_homotopy (g := fun y => toComplex (G y))
    (continuous_toComplex.comp hG) (fun u _ t h => ?_) (fun u _ => ?_) (-1 : ℂ)
    (toComplex (1, 0)) (fun t => ?_) fun t => ?_
  · rw [toComplex_eq_zero] at h
    simp only [G] at h
    split_ifs at h
    · obtain ⟨hs0, hs1⟩ := hcm (2 * u)
      generalize c (2 * u) = r at h hs0 hs1
      obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ h
      have hpi := Real.pi_gt_three
      have hA : r < 1 + r * (Real.pi / 2 - 1) := by nlinarith
      have hB : 0 < 1 + r * (Real.pi / 4 - 1) := by nlinarith
      have hsin : Real.sin (2 * Real.pi * t) = 0 :=
        (mul_eq_zero.1 e2).resolve_left (neg_ne_zero.2 hB.ne')
      have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [hsin] at h3
      rcases mul_self_eq_one_iff.1 (by linarith : Real.cos (2 * Real.pi * t) *
        Real.cos (2 * Real.pi * t) = 1) with e | e <;> rw [e] at e1 <;> linarith
    · exact hKne _ (hcm _) t h
  · simp only [G]
    congr 1
    split_ifs
    · simp [E]
    · exact hKper _ (hcm _)
  · simp only [G, c, mul_zero]
    norm_num [E]
    apply Complex.ext <;> simp [toComplex, Complex.exp_re, Complex.exp_im]
  · simp only [G, c]
    norm_num
    rw [hK1 t]

/-- The kinked diagonal is regularly homotopic to no pulled tight curve. -/
theorem kinkedDiagonal_not_regular_tight (d : DecoratedCurve) (hd : d.IsPulledTight) :
    ¬ IsRegularlyHomotopic kinkedDiagonal.curve d.curve := fun h => by
  have hp := CurveInvariantModel.unshear_preservesLattice
  have hps := CurveInvariantModel.shear_preservesLattice
  let d' : DecoratedCurve :=
    { d with
      curve := fun t => CurveInvariantModel.unshear (d.curve t)
      isImmersed := (CurveInvariantModel.isImmersedCurve_map hp d.isImmersed).1 }
  refine kinked_not_regular_tight d' ⟨fun x hx => hd.1 (CurveInvariantModel.shear x) ?_,
    fun γ hγ hx => ?_⟩ ?_
  · simpa [d'] using CurveInvariantModel.isFreelyHomotopic_map hps hx
  · rw [show d'.curve = fun t => CurveInvariantModel.unshear (d.curve t) from rfl,
      CurveInvariantModel.selfIntersections_map hp,
      ← CurveInvariantModel.selfIntersections_map hps γ]
    exact hd.2 _ (CurveInvariantModel.isImmersedCurve_map hps hγ).1
      (by simpa [d'] using CurveInvariantModel.isFreelyHomotopic_map hps hx)
  · have e : (fun t => CurveInvariantModel.unshear (kinkedDiagonal.curve t)) = kinked :=
      funext fun t => by
        simp [kinkedDiagonal, CurveSumModel.kinked, kinked]
    rw [← e]
    exact CurveInvariantModel.isRegularlyHomotopic_map hp h

/-- The invariant is a regular homotopy class of curves with kink-free members: the kinked
diagonal, which has the same type D structure as the diagonal, represents the invariant of no
manifold. -/
theorem kinked_not_isCurveInvariant {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (φ : ℝ × ℝ → M) :
    (∀ t, kinkedDiagonal.curve t = (t - Real.sin (2 * Real.pi * t) / 4,
      t - Real.sin (2 * Real.pi * t) / 4 + (1 / 2 + Real.cos (2 * Real.pi * t) / 8))) ∧
      ¬ IsCurveInvariant φ fun _ : Fin 1 => kinkedDiagonal := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨s, E, he, -, ht, -⟩
  obtain ⟨a, ha, hE⟩ := exists_eq_singleton_of_isEquivalent (c₀ := kinkedDiagonal) rfl
    (by simp [kinkedDiagonal, CurveSumModel.kinked]) he
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 (hE ▸ Multiset.mem_singleton_self a)
  obtain ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ := ha
  · exact kinkedDiagonal_not_regular_tight _ (ht c) h
  · exact kinkedDiagonal_not_regular_tight (reversed (E c))
      (CurveUniqueness.isPulledTight_reverse (ht c) rfl) h

end

end BorderedFloer.CurveInvariantTest

namespace Supplements.CurveInvariantTest

open scoped Manifold ContDiff Real
open BorderedFloer BorderedFloer.PointedMatchedCircle BorderedFloer.CurveInvariantTest
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open BorderedFloer.DecoratedCurveTest (diagonal)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {r r' : ℕ} {C : Fin r → DecoratedCurve}
  {D : Fin r' → DecoratedCurve}

/-- **The parametrisation orients the manifold.**  The definition of the type D invariant admits
exactly one orientation of a manifold with a curve invariant, which does not depend on the
parametrisation of the surface of the torus circle that agrees with `φ` on the cores. -/
theorem existsUnique_orientation (h : IsCurveInvariant φ C) :
    ∃! o : Manifold.Orientation (𝓡∂ 3) M, ∃ ψ : torusCircle.Surface → M,
      AgreeOnCores φ ψ ∧ IsBorderedManifold torusCircle o ψ := by
  obtain ⟨_, _, -, -, -, _, _, ⟨hφ, o, ψ, _, _, ho, hA, -⟩, -⟩ := h
  exact ⟨o, ⟨ψ, hA, ho⟩, fun o' ⟨ψ', hA', ho'⟩ =>
    CoreOrientation.orientation_eq_of_agreeOnCores hφ hA' ho' hA ho⟩

/-- Read from the reflected parametrisation the manifold has the opposite orientation. -/
theorem orientation_eq_neg (h : IsCurveInvariant φ C)
    (h' : IsCurveInvariant (fun x => φ (-x.1, x.2)) D) {o o' : Manifold.Orientation (𝓡∂ 3) M}
    {ψ ψ' : torusCircle.Surface → M} (hA : AgreeOnCores φ ψ)
    (ho : IsBorderedManifold torusCircle o ψ) (hA' : AgreeOnCores (fun x => φ (-x.1, x.2)) ψ')
    (ho' : IsBorderedManifold torusCircle o' ψ') : o' = -o :=
  CoreOrientation.orientation_eq_neg_of_reflection (fun _ _ => rfl)
    (isBorderedStructure_of_isCurveInvariant h) hA ho (isBorderedStructure_of_isCurveInvariant h')
    hA' ho'

/-- **The curves have finite order in the homology of the manifold**: every map of the manifold to
a circle has degree zero along each of them, seen in the boundary by the parametrisation. -/
theorem degree_eq_zero_of_isCurveInvariant (h : IsCurveInvariant φ C) (f : C(M, Circle)) (c : Fin r)
    {γ : C(Circle, M)} (hγ : ∀ t : ℝ, γ (Circle.exp (2 * π * t)) = φ ((C c).curve t)) :
    Circle.degree (f.comp γ) = 0 := by
  obtain ⟨_, _, hN, hC⟩ := exists_isTypeDOfCurves h
  exact TypeDGrading.degree_eq_zero_of_isTorusCFD hN hC f c hγ

/-- **The invariant of a solid torus is parallel to the curve that bounds a disc in it.**  If the
closed curve of the boundary in the direction of `v` lies over one point of the core, the
displacement of every curve of the invariant is parallel to `v`. -/
theorem solidTorus_parallel {φ : ℝ × ℝ → SolidModel} {v : ℤ × ℤ}
    (hv : ∀ t : ℝ, (SolidModel.coe (φ (t • latticePoint v))).2 = 1) {r : ℕ}
    {C : Fin r → DecoratedCurve} (h : IsCurveInvariant φ C) (c : Fin r) {p : ℤ × ℤ}
    (hp : ∀ t, (C c).curve (t + 1) = (C c).curve t + latticePoint p) : p.1 * v.2 = p.2 * v.1 := by
  obtain ⟨_, _, hN, hC⟩ := exists_isTypeDOfCurves h
  exact TypeDGrading.displacement_of_solidTorus hv hN hC c hp

/-- **The reflected curve is not the invariant.**  The diagonal is the invariant of the solid torus
in which it bounds, but not of one in which the curve of slope minus one bounds. -/
theorem diagonal_not_isCurveInvariant {φ : ℝ × ℝ → SolidModel}
    (hφ : ∀ t, (SolidModel.coe (φ (t, -t))).2 = 1) :
    ¬ IsCurveInvariant φ fun _ : Fin 1 => diagonal := fun h => by
  have h1 := solidTorus_parallel (v := (1, -1)) (fun t => by simpa [latticePoint] using hφ t) h 0
    (p := (1, 1)) fun t => by simp [diagonal, latticePoint, add_right_comm]
  norm_num at h1

/-- **Any collection can be reduced.**  Pulled tight curves with the type D structure of the
manifold represent its invariant, even if some of them are parallel or multiples. -/
theorem isCurveInvariant_of_isPulledTight (hC : ∀ c, (C c).IsPulledTight) {n : ℕ}
    {N : TypeD (Fin n)} (hN : IsTorusCFD φ N)
    (h : IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ))) : IsCurveInvariant φ C := by
  obtain ⟨s, E, hE, ht, he⟩ := CurveReduction.exists_isReducedCollection
    (Finset.univ.val.map C) (by simpa using hC)
  exact ⟨s, E, he, hE, ht, n, N, hN,
    (FurtherNotions.BorderedCurves.isTypeDOfCurves_iff_of_isEquivalent h.1 he).1 h⟩

/-- **The type D structure determines the curves.**  If all type D invariants of the parametrised
manifold are homotopy equivalent, then two collections that represent its curve invariant are
equivalent: the curves are unique up to regular homotopy, with local systems up to isomorphism. -/
theorem isEquivalent_of_isCurveInvariant (h : IsCurveInvariant φ C) (h' : IsCurveInvariant φ D)
    (hφ : ∀ (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')), IsTorusCFD φ N →
      IsTorusCFD φ N' → N.IsHomotopyEquivalent N') :
    DecoratedCurve.IsEquivalent (Finset.univ.val.map C) (Finset.univ.val.map D) := by
  obtain ⟨s, E, he, hE, ht, n, N, hN, hNE⟩ := h
  obtain ⟨s', E', he', hE', ht', n', N', hN', hH, k, w, X, hw, hidem, hδ, heq⟩ := h'
  obtain ⟨e, hee⟩ := CurveUniqueness.exists_equiv_isEquivalent_of_isPulledTight hE ht hE' ht' hNE
    ⟨hH, k, w, X, hw, hidem, hδ, CurveExistence.isHomotopyEquivalent_trans (hφ _ _ _ _ hN hN') heq⟩
  refine .trans _ _ _ he (.trans _ _ _ (CurveReduction.isEquivalent_map hee _) ?_)
  rw [← Function.comp_def, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  exact .symm _ _ he'

end Supplements.CurveInvariantTest
