/-
The twist model of a band in a bicollar that is smooth along the band.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.BandTurn
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Neg
import Mathlib.Analysis.Convex.Topology

/-!
# Twist models from bands

A band of the splitting surface in a bicollar which is smooth along the band gives a twist model:
the knot is the middle circle of the band at level `-1/2`.  The sign of the model is read off the
orientation of the coordinates `(θ, s + i t)` of the band times the levels.

## Main definitions

* `bandLift b c`: these coordinates.

## Main results

* `exists_twistModel`: the model, with its sign and the piece it spans.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff Real

noncomputable section

namespace FiniteTypeFoundations.Regluing

/-- The point, or its conjugate, by a sign. -/
def flipSign (e : ℤˣ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (1 : ℂ) + ((e : ℤ) : ℝ) • Complex.imCLM.smulRight Complex.I

/-- The real part is kept. -/
@[simp]
theorem re_flipSign (e : ℤˣ) (w : ℂ) : (flipSign e w).re = w.re := by simp [flipSign]

/-- The imaginary part is multiplied by the sign. -/
@[simp]
theorem im_flipSign (e : ℤˣ) (w : ℂ) : (flipSign e w).im = ((e : ℤ) : ℝ) * w.im := by
  simp [flipSign]

/-- Flipping twice does nothing. -/
@[simp]
theorem flipSign_flipSign (e : ℤˣ) (w : ℂ) : flipSign e (flipSign e w) = w := by
  refine Complex.ext (by simp) ?_
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

/-- Flipping an exponential flips the angle. -/
theorem flipSign_exp (e : ℤˣ) (u θ : ℝ) :
    flipSign e (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      Complex.exp ((u : ℂ) + ((((e : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    refine Complex.ext ?_ ?_ <;> simp [Complex.exp_re, Complex.exp_im]

/-- A disc about the middle of the band rectangle, with the positive real direction towards the
surface, conjugated by a sign. -/
def tubeCoord (e : ℤˣ) (w : ℂ) : ℂ := rectPoint (phaseDisc (flipSign e w))

/-- The disc of the model lies in the open rectangle. -/
theorem tubeCoord_mem (e : ℤˣ) (w : ℂ) :
    tubeCoord e w ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo (-1 : ℝ) 0 := by
  obtain ⟨r, hr, hlt, he⟩ := exists_phaseDisc_eq (flipSign e w)
  have hn : ‖phaseDisc (flipSign e w)‖ < 1 / 4 := by
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hlt
  have hre := abs_le.1 ((Complex.abs_re_le_norm (phaseDisc (flipSign e w))).trans hn.le)
  have him := abs_le.1 ((Complex.abs_im_le_norm (phaseDisc (flipSign e w))).trans hn.le)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [tubeCoord, rectPoint] <;>
    linarith [hre.1, hre.2, him.1, him.2]

/-- The disc of the model is embedded smoothly. -/
def tubeCoordDiffeo (e : ℤˣ) : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ where
  toFun := tubeCoord e
  invFun z := flipSign e ((OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 4)).symm (rectCoord z))
  source := univ
  target := rectCoord ⁻¹' Metric.ball 0 (1 / 4)
  map_source' w _ := by
    rw [mem_preimage, tubeCoord, rectCoord_rectPoint,
      ← OpenPartialHomeomorph.univBall_target (E := ℂ) (0 : ℂ)
        (show (0 : ℝ) < 1 / 4 by norm_num)]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  map_target' _ _ := mem_univ _
  left_inv' w _ := by
    rw [tubeCoord, rectCoord_rectPoint, phaseDisc,
      OpenPartialHomeomorph.left_inv _ (by simp), flipSign_flipSign]
  right_inv' z hz := by
    rw [tubeCoord, flipSign_flipSign, phaseDisc, OpenPartialHomeomorph.right_inv _ ?_,
      rectPoint_rectCoord]
    rwa [OpenPartialHomeomorph.univBall_target (E := ℂ) (0 : ℂ) (by norm_num)]
  open_source := isOpen_univ
  open_target := Metric.isOpen_ball.preimage contDiff_rectCoord.continuous
  contMDiffOn_toFun := (contDiff_rectPoint.comp (OpenPartialHomeomorph.contDiff_univBall.comp
    (flipSign e).contDiff)).contMDiff.contMDiffOn
  contMDiffOn_invFun := ((flipSign e).contDiff.comp_contDiffOn
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiff_rectCoord.contDiffOn
      fun _ h => h)).contMDiffOn

/-- The differential of the disc of the model at its centre. -/
theorem hasFDerivAt_tubeCoord (e : ℤˣ) :
    HasFDerivAt (tubeCoord e) ((Complex.I / 4) • flipSign e) 0 := by
  have hφ : DifferentiableAt ℝ (fun v : ℂ => (√(1 + ‖v‖ ^ 2))⁻¹) (0 : ℂ) :=
    (((contDiff_const (c := (1 : ℝ)) (n := 1)).add (contDiff_norm_sq ℝ)).contDiffAt.sqrt
      (by norm_num) |>.differentiableAt one_ne_zero).inv (by norm_num)
  have hd := ((hφ.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).const_smul (1 / 4 : ℝ))
  have hdisc : HasFDerivAt phaseDisc ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).congr_fderiv ?_
    · simp [phaseDisc, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall_apply,
        OpenPartialHomeomorph.unitBallBall, IsometryEquiv.vaddConst]
    · refine ContinuousLinearMap.ext fun v => ?_
      simp
  have hrect : ∀ v, rectPoint v = Complex.I * v + rectCentre := fun v =>
    Complex.ext (by simp [rectPoint, rectCentre]; ring) (by simp [rectPoint, rectCentre]; ring)
  have h := ((HasFDerivAt.comp (f := flipSign e) (0 : ℂ) (by rw [map_zero]; exact hdisc) (flipSign e).hasFDerivAt).const_mul
    Complex.I).add_const rectCentre
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w => hrect _)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [Complex.real_smul, div_eq_mul_inv]
  ring

variable {M : Type} {H₁ H₂ : Set M}

/-- The band times the levels in the coordinates `(θ, s + i t)`. -/
def bandLift (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)) (c : ↥(H₁ ∩ H₂) × ℝ → M) (p : ℝ × ℂ) : M :=
  bandMap b c (Circle.exp p.1, p.2)

/-- The points where the coordinates of the band are smooth. -/
def openLift : Set (ℝ × ℂ) := univ ×ˢ (Ioo (0 : ℝ) 1 ×ℂ Ioo (-1 : ℝ) 0)

/-- These points form a connected set. -/
theorem isPreconnected_openLift : IsPreconnected openLift :=
  (convex_univ.prod (((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Ioo (-1 : ℝ) 0).linear_preimage Complex.imLm))).isPreconnected

/-- A longitude with a disc coordinate goes to the band coordinates of the model. -/
def tubeMap (e : ℤˣ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, tubeCoord e p.2)

/-- At the origin the model coordinates keep or reverse orientation by the sign. -/
theorem preservesAt_tubeMap (e : ℤˣ) :
    let o := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
    MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (tubeMap e) 0 ∧
      (e = 1 → o.PreservesAt o (tubeMap e) 0) ∧ (e = -1 → o.PreservesAt (-o) (tubeMap e) 0) := by
  intro o
  let D : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (((Complex.I / 4) • flipSign e).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hD : HasFDerivAt (tubeMap e) D 0 :=
    (hasFDerivAt_fst (p := (0 : ℝ × ℂ))).prodMk
      (HasFDerivAt.comp (f := Prod.snd) (0 : ℝ × ℂ) (hasFDerivAt_tubeCoord e) hasFDerivAt_snd)
  have hm : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (tubeMap e) 0 = D := by
    rw [mfderiv_eq_fderiv]
    exact hD.fderiv
  have hdet : LinearMap.det (D : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) = ((e : ℤ) : ℝ) / 16 := by
    rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
    simp [D, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
    ring
  refine ⟨hD.differentiableAt.mdifferentiableAt, ?_, ?_⟩ <;> intro h <;> subst h
  · exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos
      (o := o) (o₂ := o) rfl rfl hm (by rw [hdet]; norm_num)
  · exact Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg
      (o := o) (o₂ := o) rfl rfl hm (by rw [hdet]; norm_num)

variable [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The longitude and the disc give smooth coordinates of the tube. -/
theorem isLocalDiffeomorphAt_bandLift_tubeMap {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)}
    {c : ↥(H₁ ∩ H₂) × ℝ → M}
    (hs : ∀ p ∈ (univ ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 0) : Set (Circle × (ℝ × ℝ))),
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞
        (fun q => c (b (q.1, projIcc 0 1 zero_le_one q.2.1), q.2.2)) p) (e : ℤˣ) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (bandLift b c ∘ tubeMap e) p :=
  (IsLocalDiffeomorphAt.prodMap (Manifold.isLocalDiffeomorph_circleExp p.1)
    (⟨tubeCoordDiffeo e, mem_univ _, fun _ _ => rfl⟩ :
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (tubeCoord e) p.2)).comp (K := 𝓡 3) (P := M)
    (g := bandMap b c) (isLocalDiffeomorphAt_bandMap hs ⟨mem_univ _, tubeCoord_mem e p.2⟩)

/-- A band in a bicollar which is smooth along it gives a twist model for the twist along the
band.  Its coefficient is the opposite of the number of turns where the band coordinates
`(θ, s + i t)` keep orientation, and the number of turns where they reverse it; it is spanned by
every piece of the surface bounded by the middle circle of the band. -/
theorem exists_twistModel {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)} {k : ℤˣ}
    {τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {c : ↥(H₁ ∩ H₂) × ℝ → M} (oM : Manifold.Orientation (𝓡 3) M)
    (hc : IsBicollar H₁ H₂ c) (hτ : IsTwistBand b k τ)
    (hs : ∀ p ∈ (univ ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 0) : Set (Circle × (ℝ × ℝ))),
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞
        (fun q => c (b (q.1, projIcc 0 1 zero_le_one q.2.1), q.2.2)) p) :
    ∃ D : TwistModel oM H₁ H₂ τ,
      D.knot.carrier = bandKnot b c ∧
      ((∀ p ∈ openLift,
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
            ).PreservesAt oM (bandLift b c) p) ∧ D.q = -(k : ℤ) ∨
        (∀ p ∈ openLift,
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
            ).PreservesAt (-oM) (bandLift b c) p) ∧ D.q = (k : ℤ)) ∧
      ∀ B : Set ↥(H₁ ∩ H₂), IsOpen B → IsPathConnected B → closure B ≠ univ →
        frontier B = bandCore b → D.IsSpanned c B := by
  set o := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  have hb := hτ.isEmbedding
  have hlift : ∀ p ∈ openLift,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (bandLift b c) p := fun p hp => by
    have h := (IsLocalDiffeomorphAt.prodMap (Manifold.isLocalDiffeomorph_circleExp (n := ∞) p.1)
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph p.2)).comp (K := 𝓡 3) (P := M)
        (g := bandMap b c) (isLocalDiffeomorphAt_bandMap hs ⟨mem_univ _, hp.2⟩)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h
  -- the sign of the coordinates of the band
  obtain ⟨e, he⟩ : ∃ e : ℤˣ, (∀ p ∈ openLift, o.PreservesAt oM (bandLift b c) p) ∧ e = 1 ∨
      (∀ p ∈ openLift, o.PreservesAt (-oM) (bandLift b c) p) ∧ e = -1 := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg o oM (n := ∞) (by simp)
      isPreconnected_openLift hlift with h | h
    · exact ⟨1, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨-1, Or.inr ⟨h, rfl⟩⟩
  let T : ℝ × ℂ → M := bandLift b c ∘ tubeMap e
  have hT : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T p :=
    isLocalDiffeomorphAt_bandLift_tubeMap hs e
  have hTd : ∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) T p) := fun p =>
    ((hT p).mfderivToContinuousLinearEquiv (by simp)).injective
  have hbox : ∀ p : ℝ × ℂ, (Circle.exp p.1, tubeCoord e p.2) ∈ closedBox := fun p =>
    openBox_subset ⟨mem_univ _, tubeCoord_mem e p.2⟩
  have hTinj : ∀ p p' : ℝ × ℂ, T p = T p' →
      p.2 = p'.2 ∧ ∃ m : ℤ, p.1 - p'.1 = m * (2 * π) := fun p p' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (injOn_bandMap hc hb (hbox p) (hbox p') h)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨(tubeCoordDiffeo e).toPartialEquiv.injOn (mem_univ _) (mem_univ _) h2,
      m, by rw [hm]; ring⟩
  have hTper : ∀ t w, T (t + 2 * π, w) = T (t, w) := fun t w => by
    simp [T, bandLift, tubeMap]
  let L : Knot.Link (𝓡 3) M 1 :=
    { toFun := fun _ t => T (t, 0)
      contMDiff' := fun _ t => (hT (t, 0)).contMDiffAt.comp t (f := fun t : ℝ => (t, (0 : ℂ)))
        ((contMDiffAt_id (I := 𝓘(ℝ, ℝ)) (x := t)).prodMk
          (contMDiffAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (c := (0 : ℂ))))
      periodic' := fun _ t => hTper t 0
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero
        (fun p => (hT p).contMDiffAt) (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ))
        (Or.inl one_ne_zero) (hTd _)
      injective' := fun _ _ s t h => ⟨Subsingleton.elim _ _, (hTinj _ _ h).2⟩ }
  let tube : Knot.Tube L :=
    { toFun := fun _ => T
      contMDiff' := fun _ p => (hT p).contMDiffAt
      periodic' := fun _ => hTper
      mfderiv_injective' := fun _ => hTd
      injective' := fun _ _ s t w w' h => ⟨Subsingleton.elim _ _, hTinj _ _ h⟩
      core' := fun _ _ => rfl }
  have h0 : tubeCoord e 0 = rectCentre := by
    simp [tubeCoord, phaseDisc, rectPoint, rectCentre]
    norm_num [Complex.ext_iff]
  have hcar : L.carrier = bandKnot b c := by
    ext x
    simp only [Knot.Link.carrier, mem_iUnion, bandKnot]
    constructor
    · rintro ⟨_, t, rfl⟩
      exact ⟨(Circle.exp t, rectCentre), ⟨mem_univ _, rfl⟩, by
        simp [L, T, bandLift, tubeMap, h0]⟩
    · rintro ⟨⟨z, w⟩, ⟨-, rfl : w = rectCentre⟩, rfl⟩
      exact ⟨0, Complex.arg (z : ℂ), by
        simp [L, T, bandLift, tubeMap, h0, Circle.exp_arg]⟩
  have hpos : tube.PreservesOrientation oM := fun _ => by
    have hT' : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ T p := fun p => by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hT p
    obtain ⟨hd, hplus, hminus⟩ := preservesAt_tubeMap e
    have hmem : tubeMap e 0 ∈ openLift := ⟨mem_univ _, tubeCoord_mem e _⟩
    have hld := (hlift _ hmem).mdifferentiableAt (by simp)
    have h₀ : o.PreservesAt oM T 0 := by
      rcases he with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact (h _ hmem).comp (hplus rfl) hld hd
      · exact (h _ hmem).of_neg_right.comp (hminus rfl) hld hd
    exact fun p => h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun q _ => hT' q) (mem_univ _) (mem_univ p)
  let D : TwistModel oM H₁ H₂ τ :=
    { knot := L
      tube := tube
      q := -((k : ℤ) * (e : ℤ))
      turn := bandTurn b c k
      q_eq := by
        rcases Int.units_eq_one_or k with rfl | rfl <;>
          rcases Int.units_eq_one_or e with rfl | rfl <;> simp
      preservesOrientation := hpos
      range_subset := range_subset_iff.2 fun p =>
        bandMap_mem_interior hc (p := (Circle.exp p.1, tubeCoord e p.2)) (tubeCoord_mem e p.2).2.2
      turn_surface := bandTurn_surface hc hb hτ
      continuousOn := by
        rw [hcar]
        exact continuousOn_bandTurn hc hb hτ.isOpen_image _
      bijOn := by
        rw [hcar]
        exact bijOn_bandTurn hc hb _
      smooth := fun x hx => contMDiffAt_bandTurn hc hb hs _ (hcar ▸ hx)
      preservesAt := fun x hx => preservesAt_bandTurn hc hb hs oM _ (hcar ▸ hx)
      turn_tube := fun t u θ => by
        show bandTurn b c k (T (t, _)) = T (_, _)
        simp only [T, Function.comp_apply, bandLift, tubeMap]
        rw [bandTurn_bandMap hc hb _ (hbox (t, _)), bandRot]
        simp only [tubeCoord, rectCoord_rectPoint, flipSign_exp, bandPhase_tube]
        rw [← Circle.exp_add]
        congr 3
        push_cast
        ring }
  refine ⟨D, hcar, ?_, fun B hBo hBc hBne hBf => ⟨hBo, hBc, hBne, ?_, fun t => ?_⟩⟩
  · rcases he with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact Or.inl ⟨h, by simp [D]⟩
    · exact Or.inr ⟨h, by simp [D]⟩
  · show L.carrier = _
    rw [hcar, hBf, bandKnot, bandCore]
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨⟨z, w⟩, ⟨-, rfl : w = rectCentre⟩, rfl⟩
      refine ⟨(b (z, projIcc 0 1 zero_le_one rectCentre.re), rectCentre.im),
        ⟨⟨_, ?_, rfl⟩, by simp [rectCentre]⟩, rfl⟩
      show ((projIcc 0 1 zero_le_one rectCentre.re : Icc (0 : ℝ) 1) : ℝ) = 1 / 2
      rw [projIcc_of_mem _ (by norm_num [rectCentre])]
      rfl
    · rintro ⟨⟨_, s⟩, ⟨⟨⟨z, t⟩, ht, rfl⟩, rfl : s = _⟩, rfl⟩
      refine ⟨(z, rectCentre), ⟨mem_univ _, rfl⟩, ?_⟩
      rw [bandMap, show projIcc 0 1 zero_le_one rectCentre.re = t from by
        rw [show rectCentre.re = (t : ℝ) from (ht : (t : ℝ) = 1 / 2).symm, projIcc_val]]
      rfl
  · obtain ⟨r, hr, hlt, hre⟩ := exists_phaseDisc_eq (flipSign e 1)
    have hf : flipSign e 1 = 1 := by simp [Complex.ext_iff]
    rw [hf] at hre hlt
    rw [norm_one, mul_one] at hlt
    refine ⟨(b (Circle.exp t, projIcc 0 1 zero_le_one (tubeCoord e 1).re), (tubeCoord e 1).im),
      ⟨mem_univ _, ?_⟩, rfl⟩
    show (tubeCoord e 1).im ∈ Ioo (-1 / 2 : ℝ) (-1 / 4)
    simp only [tubeCoord, hf, hre, rectPoint, mem_Ioo]
    simp only [mul_one, Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩

end FiniteTypeFoundations.Regluing
