/-
Nonlinear Cauchy-Riemann equations as smooth maps of Banach spaces.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Quasilinear
import Canon.Lemmas.Analysis.SmoothLift
import Canon.Lemmas.BareCurves.CurveFamily.EdgeMap
import Canon.Lemmas.BareCurves.CurveFamily.Equation
import Canon.Lemmas.BareCurves.Linear.Operator

/-!
# Cauchy-Riemann equations on Banach spaces

The left side of a nonlinear Cauchy-Riemann equation with parameters is a smooth map from the Banach
space of functions to the Banach space of forms.

## Main definitions

* `BareCurves.discMap`: the left side in the half disc at a point.
* `BareCurves.smallPairs`: the parameters and functions for which the equation makes sense.

## Main results

* `BareCurves.exists_familyMap`: the left side as a smooth map.
* `BareCurves.fderiv_familyMap`: its derivative.
-/

open Filter MeasureTheory Metric Set SkeinCount
open HolomorphicDisc (halfRetract halfRetract_of_mem quasilinearMap)
open scoped BoundedContinuousFunction Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace BareCurves

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {n : ℕ} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {ρ : ℝ}

/-- The coefficients of the equation in the half disc at `x`. -/
def discSymbol (x : S) (j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (J : Q → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (b : Q → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)) (q : Q × ℂ × (Fin n → ℂ)) :
    (ℂ →L[ℝ] (Fin n → ℂ)) × ℝ →L[ℝ] (Fin n → ℂ) :=
  discCutoff x q.2.1 • patchSymbol x (j q.1) (J q.1) (b q.1) q.2.1 q.2.2

variable {j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {J : Q → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {b : Q → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)}

set_option maxSynthPendingDepth 3 in
theorem contDiffOn_discSymbol (h : IsCurveFamily ρ j J b) (x : S) :
    ContDiffOn ℝ ∞ (discSymbol x j J b) (ball 0 ρ ×ˢ {t | 0 ≤ t.re} ×ˢ ball 0 ρ) := fun q hq => by
  by_cases ht : q.2.1 ∈ tsupport (discCutoff x)
  · have h1 := tsupport_discCutoff_subset x ht
    refine ((contDiff_discCutoff x).comp contDiff_snd.fst).contDiffAt.contDiffWithinAt.smul
      ((contDiffOn_patchSymbol h x q ⟨hq.1, ⟨h1, hq.2.1⟩, hq.2.2⟩).mono_of_mem_nhdsWithin ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.fst.continuousAt.preimage_mem_nhds ((isOpen_patchSet x).mem_nhds h1))]
      with s h3 h4 using ⟨h3.1, ⟨h4, h3.2.1⟩, h3.2.2⟩
  · refine (contDiffWithinAt_const (c := 0)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_snd.fst.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds ht))] with s hs
      rw [discSymbol, image_eq_zero_of_notMem_tsupport hs, zero_smul]
    · rw [discSymbol, image_eq_zero_of_notMem_tsupport ht, zero_smul]

variable [CompactSpace S]

/-- The cut-off function in the half disc. -/
def discBump (x : S) : Lp ℝ 4 (volume : Measure ℂ) :=
  toDisc x ℝ (pull x ⟨bump x, (bump x).continuous⟩)

theorem coeFn_discBump (x : S) :
    discBump x =ᵐ[volume] (discPiece x).indicator (bump x ∘ patch x) :=
  coeFn_toDisc_pull x _

/-- The derivative of a function, cut off, and a multiple of the cut-off function. -/
def discJet (x : Centre S) :
    MapSpace S n × ℝ →L[ℝ] Lp ((ℂ →L[ℝ] (Fin n → ℂ)) × ℝ) 4 (volume : Measure ℂ) :=
  (ContinuousLinearMap.inl ℝ (ℂ →L[ℝ] (Fin n → ℂ)) ℝ).compLpL 4 volume ∘L
      discDeriv x ∘L .fst ℝ _ _ +
    (ContinuousLinearMap.inr ℝ (ℂ →L[ℝ] (Fin n → ℂ)) ℝ).compLpL 4 volume ∘L
      (ContinuousLinearMap.snd ℝ _ ℝ).smulRight (discBump x.1)

theorem coeFn_discJet (x : Centre S) (u : MapSpace S n) (r : ℝ) : ∀ᵐ t, discJet x (u, r) t =
    (discDeriv x u t, r * (discPiece x.1).indicator (bump x.1 ∘ patch x.1) t) := by
  let a := (ContinuousLinearMap.inl ℝ (ℂ →L[ℝ] (Fin n → ℂ)) ℝ).compLpL 4 volume (discDeriv x u)
  let c := (ContinuousLinearMap.inr ℝ (ℂ →L[ℝ] (Fin n → ℂ)) ℝ).compLpL 4 volume (r • discBump x.1)
  have h1 : discJet x (u, r) = a + c := rfl
  filter_upwards [Lp.coeFn_add a c,
    (ContinuousLinearMap.inl ℝ (ℂ →L[ℝ] (Fin n → ℂ)) ℝ).coeFn_compLpL (discDeriv x u),
    (ContinuousLinearMap.inr ℝ (ℂ →L[ℝ] (Fin n → ℂ)) ℝ).coeFn_compLpL (r • discBump x.1),
    Lp.coeFn_smul r (discBump x.1), coeFn_discBump x.1] with t h2 h3 h4 h5 h6
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.smul_apply, h6]
  simp

/-- The left side of the equation in the half disc. -/
def discMap (x : Centre S) (j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (J : Q → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (b : Q → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)) (p : Q × MapSpace S n) :
    Lp (Fin n → ℂ) 4 (volume : Measure ℂ) :=
  quasilinearMap (discSymbol x.1 j J b) ((p.1, discValue x.1 p.2), discJet x (p.2, 1))

theorem discDeriv_eq_zero (x : Centre S) (u : MapSpace S n) :
    ∀ᵐ t, t ∉ discPiece x.1 → discDeriv x u t = 0 := by
  filter_upwards [(exists_toDisc x.1 (ℂ →L[ℝ] Fin n → ℂ)).choose_spec.2
    (postcomp ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) (Fin n → ℂ)).flip (discCoord x.1)) x.1
      (chartGradient x u))] with t h1 h2
  exact h1.trans (indicator_of_notMem (show discCoord x.1 t ∉ piece x.1 from h2) _)

omit [CompactSpace S] in
theorem discCutoff_eq_one {x : S} {t : ℂ} (ht : t ∈ discPiece x) : discCutoff x t = 1 :=
  (eventually_discCutoff_eq_one ht).self_of_nhds

omit [CompactSpace S] in
theorem halfRetract_eq {x : S} {t : ℂ} (ht : t ∈ discPiece x) : halfRetract t = t := by
  obtain ⟨h1, h2, -⟩ := mem_of_discCoord_mem ht
  exact halfRetract_of_mem ((mem_ball_zero_iff.1 h1.1).le.trans (by norm_num)) h2

variable (h : IsCurveFamily ρ j J b) (x : Centre S)
include h

/-- The values of the map. -/
theorem coeFn_discMap {p : Q × MapSpace S n} (hp : ‖p.1‖ < ρ) (hpρ : ‖inclusion S n p.2‖ < ρ) :
    ∀ᵐ t, discMap x j J b p t = (discPiece x.1).indicator (fun t =>
      patchSymbol x.1 (j p.1) (J p.1) (b p.1) t (inclusion S n p.2 (patch x.1 t))
        (discDeriv x p.2 t, bump x.1 (patch x.1 t))) t := by
  have h1 : (p.1, discValue x.1 p.2) ∈ ball (0 : Q) ρ ×ˢ ball (0 : ℂ →ᵇ (Fin n → ℂ)) ρ :=
    ⟨mem_ball_zero_iff.2 hp, mem_ball_zero_iff.2 ((norm_discValue_le _ _).trans_lt hpρ)⟩
  filter_upwards [HolomorphicDisc.coeFn_quasilinearMap isOpen_ball (contDiffOn_discSymbol h x.1)
    (x := ((p.1, discValue x.1 p.2), discJet x (p.2, 1))) h1, coeFn_discJet x p.2 1,
    discDeriv_eq_zero x p.2] with t h2 h3 h4
  rw [discMap, h2, h3, one_mul]
  by_cases ht : t ∈ discPiece x.1
  · rw [indicator_of_mem ht, indicator_of_mem ht, discSymbol, discValue_apply]
    dsimp only
    rw [halfRetract_eq ht, discCutoff_eq_one ht, one_smul, one_smul]
    rfl
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, h4 ht]
    exact map_zero _

omit h in
theorem norm_inclusion_ofMap_lt (hρ : 0 < ρ) {w : realFunctions S n} (hw : ∀ p, ‖w.1 p‖ < ρ) :
    ‖inclusion S n (ofMap S n w)‖ < ρ := (ContinuousMap.norm_lt_iff _ hρ).2 hw

/-- The values of the map on smooth functions. -/
theorem discMap_ofMap {y : Q} (hy : ‖y‖ < ρ) {w : realFunctions S n} (hw : ∀ p, ‖w.1 p‖ < ρ)
    {f : antilinearForms S n} (hf : ∀ p v, f.1 p v = (1 / 2 : ℝ) •
      (familyTerm (j y) (J y) (b y) w.1 p v +
        Complex.I • familyTerm (j y) (J y) (b y) w.1 p (turn v))) :
    discMap x j J b (y, ofMap S n w) = discForm x (ofForm S n f) := by
  let d (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w.1 p
  refine Lp.ext ?_
  filter_upwards [coeFn_discMap h x (p := (y, ofMap S n w)) hy (norm_inclusion_ofMap_lt h.pos hw),
    coeFn_discDeriv x w (d := d) fun p => rfl, coeFn_discForm x f] with t h1 h2 h3
  rw [h1, h3]
  by_cases ht : t ∈ discPiece x.1
  · obtain ⟨h4, h5, -⟩ := mem_of_discCoord_mem ht
    rw [indicator_of_mem ht, indicator_of_mem ht, h2, indicator_of_mem ht, ← patchSymbol_eq h4 h5 hf
      rfl rfl, ← map_smul, Prod.smul_mk, smul_eq_mul, mul_one]
    rfl
  · rw [indicator_of_notMem ht, indicator_of_notMem ht]

/-- The map is smooth. -/
theorem contDiffAt_discMap {p : Q × MapSpace S n} (hp : ‖p.1‖ < ρ) (hpρ : ‖inclusion S n p.2‖ < ρ) :
    ContDiffAt ℝ ∞ (discMap x j J b) p := by
  have h1 : ContDiff ℝ ∞ fun p : Q × MapSpace S n =>
      ((p.1, discValue x.1 p.2), discJet x (p.2, (1 : ℝ))) :=
    (contDiff_fst.prodMk ((discValue x.1).contDiff.comp contDiff_snd)).prodMk
      ((discJet x).contDiff.comp (contDiff_snd.prodMk contDiff_const))
  exact ContDiffAt.comp p (HolomorphicDisc.contDiffAt_quasilinearMap isOpen_ball
    (contDiffOn_discSymbol h x.1) ⟨mem_ball_zero_iff.2 hp, mem_ball_zero_iff.2
      ((norm_discValue_le _ _).trans_lt hpρ)⟩) h1.contDiffAt

omit x
omit h in
variable (Q S n ρ) in
/-- The parameters and functions for which the equation makes sense. -/
def smallPairs : Set (Q × MapSpace S n) := {p | ‖p.1‖ < ρ ∧ ‖inclusion S n p.2‖ < ρ}

omit h [NormedSpace ℝ Q] in
theorem isOpen_smallPairs : IsOpen (smallPairs S n Q ρ) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt ((inclusion S n).continuous.comp continuous_snd).norm continuous_const)

/-- **The equation as a smooth map of Banach spaces.** -/
theorem exists_familyMap : ∃ Φ : Q × MapSpace S n → FormSpace S n,
    ContDiffOn ℝ ∞ Φ (smallPairs S n Q ρ) ∧
      ∀ p ∈ smallPairs S n Q ρ, ∀ x : Centre S, discForm x (Φ p) = discMap x j J b p := by
  obtain ⟨K, hK⟩ := exists_antilipschitzWith_discForm S n
  let T := ContinuousLinearMap.pi fun x : Centre S => discForm (n := n) x
  let N (p : Q × MapSpace S n) (x : Centre S) : Lp (Fin n → ℂ) 4 (volume : Measure ℂ) :=
    discMap x j J b p
  have h1 (p : Q × MapSpace S n) (hp : p ∈ smallPairs S n Q ρ) : ContDiffAt ℝ ∞ N p :=
    contDiffAt_pi.2 fun x => contDiffAt_discMap h x hp.1 hp.2
  have h2 (p : Q × MapSpace S n) (hp : p ∈ smallPairs S n Q ρ) : N p ∈ range T := by
    let A : Set (MapSpace S n) := {u | (p.1, u) ∈ smallPairs S n Q ρ}
    have hA : IsOpen A := isOpen_smallPairs.preimage (Continuous.prodMk_right p.1)
    have h3 : ContinuousWithinAt (fun u => N (p.1, u)) (A ∩ range (ofMap S n)) p.2 :=
      (ContinuousAt.comp (f := fun u => (p.1, u)) (h1 p hp).continuousAt
        (Continuous.prodMk_right p.1).continuousAt).continuousWithinAt
    refine (hK.isClosed_range T.uniformContinuous).closure_subset
      (h3.mem_closure ((denseRange_ofMap S n).open_subset_closure_inter hA hp) ?_)
    rintro _ ⟨hu, w, rfl⟩
    have h4 (p : S) : ‖w.1 p‖ < ρ :=
      ((inclusion S n (ofMap S n w)).norm_coe_le_norm p).trans_lt hu.2
    obtain ⟨f, hf, hfF⟩ := exists_familyForm h (mem_ball_zero_iff.2 hu.1) w.2.1
      fun p => mem_ball_zero_iff.2 (h4 p)
    exact ⟨ofForm S n ⟨f, hf⟩, funext fun x => (discMap_ofMap h x hu.1 h4 hfF).symm⟩
  choose! Φ hΦ using h2
  exact ⟨Φ, hK.contDiffOn_of_comp isOpen_smallPairs (ContDiffOn.congr
    (fun p hp => (h1 p hp).contDiffWithinAt) hΦ), fun p hp x => congrFun (hΦ p hp) x⟩

omit h in
theorem fderiv_comp_add {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : Y → Z}
    (L : X →L[ℝ] Y) {o : Y} (hF : DifferentiableAt ℝ F o) (v : X) :
    fderiv ℝ (fun p => F (L p + o)) 0 v = fderiv ℝ F o (L v) := by
  have h1 : HasFDerivAt F (fderiv ℝ F o) (L 0 + o) := by
    rw [map_zero, zero_add]
    exact hF.hasFDerivAt
  exact congrArg (fun D : X →L[ℝ] Z => D v) (h1.comp 0 (L.hasFDerivAt.add_const o)).fderiv

/-- The derivative of the equation in the half disc. -/
theorem fderiv_discMap (x : Centre S) {A : potentials S n} {g : Q →ₗ[ℝ] antilinearForms S n}
    (hAg : ∀ (y : Q) (v : Fin n → ℂ) (p : S) (e : EuclideanSpace ℝ (Fin 2)),
      A.1 p v e + (g y).1 p e =
        fderiv ℝ (fun x : Q × (Fin n → ℂ) => b x.1 (⟨p, e⟩, x.2)) 0 (y, v)) (y : Q)
    (w : realFunctions S n) : fderiv ℝ (discMap x j J b) 0 (y, ofMap S n w) =
      discForm x (ofForm S n (dbarForm w + termForm A w + g y)) := by
  have h0 : ((0 : Q), (0 : ℂ →ᵇ (Fin n → ℂ))) ∈ ball (0 : Q) ρ ×ˢ ball (0 : ℂ →ᵇ (Fin n → ℂ)) ρ :=
    ⟨mem_ball_self h.pos, mem_ball_self h.pos⟩
  let L : Q × MapSpace S n →L[ℝ] (Q × (ℂ →ᵇ (Fin n → ℂ))) ×
      Lp ((ℂ →L[ℝ] (Fin n → ℂ)) × ℝ) 4 (volume : Measure ℂ) :=
    ((ContinuousLinearMap.fst ℝ _ _).prod (discValue x.1 ∘L .snd ℝ _ _)).prod
      (discJet x ∘L .inl ℝ _ ℝ ∘L .snd ℝ _ _)
  have h1 : fderiv ℝ (discMap x j J b) 0 (y, ofMap S n w) =
      fderiv ℝ (quasilinearMap (discSymbol x.1 j J b)) ((0, 0), discJet x (0, 1))
        ((y, discValue x.1 (ofMap S n w)), discJet x (ofMap S n w, 0)) := by
    let o : (Q × (ℂ →ᵇ (Fin n → ℂ))) × Lp ((ℂ →L[ℝ] (Fin n → ℂ)) × ℝ) 4 (volume : Measure ℂ) :=
      ((0, 0), discJet x (0, 1))
    have h2 : discMap x j J b = fun p => quasilinearMap (discSymbol x.1 j J b) (L p + o) := by
      funext p
      have h3 : L p + o = ((p.1, discValue x.1 p.2), discJet x (p.2, 1)) := by
        refine Prod.ext (add_zero _) ((map_add (discJet x) (p.2, 0) (0, 1)).symm.trans ?_)
        rw [Prod.mk_add_mk, add_zero, zero_add]
      rw [h3]
      rfl
    rw [h2]
    exact fderiv_comp_add L ((HolomorphicDisc.contDiffAt_quasilinearMap isOpen_ball
      (contDiffOn_discSymbol h x.1) (x := o) h0).differentiableAt (by simp)) _
  rw [h1]
  let d (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w.1 p
  refine Lp.ext ?_
  filter_upwards [HolomorphicDisc.coeFn_fderiv_quasilinearMap isOpen_ball
    (contDiffOn_discSymbol h x.1) (x := ((0, 0), discJet x (0, 1))) h0
      ((y, discValue x.1 (ofMap S n w)), discJet x (ofMap S n w, 0)),
    coeFn_discJet x (ofMap S n w) 0, coeFn_discJet x (0 : MapSpace S n) 1,
    coeFn_discDeriv x w (d := d) fun p => rfl, coeFn_discForm x (dbarForm w + termForm A w + g y),
    Lp.coeFn_zero (ℂ →L[ℝ] Fin n → ℂ) 4 (volume : Measure ℂ)] with t e1 e2 e3 e4 e5 e6
  rw [map_zero, e6, one_mul] at e3
  rw [zero_mul, e4] at e2
  rw [e1, e5, e2, e3]
  by_cases ht : t ∈ discPiece x.1
  · obtain ⟨h2, h3, -⟩ := mem_of_discCoord_mem ht
    have h4 : (fun q : Q × (Fin n → ℂ) => discSymbol x.1 j J b (q.1, t, q.2)) = fun q =>
        patchSymbol x.1 (j q.1) (J q.1) (b q.1) t q.2 := funext fun q => by
      rw [discSymbol, discCutoff_eq_one ht, one_smul]
    rw [indicator_of_mem ht, indicator_of_mem ht, indicator_of_mem ht, halfRetract_eq ht]
    have t1 : discSymbol x.1 j J b (0, t, 0)
        (bump x.1 (patch x.1 t) • d (patch x.1 t) ∘L patchVector x.1 t, 0) =
          bump x.1 (patch x.1 t) • dbar w.1 (patch x.1 t) (patchVector x.1 t 1) := by
      have h5 := patchVector_I_mul h2 h3 1
      rw [mul_one] at h5
      rw [discSymbol, discCutoff_eq_one ht, one_smul, patchSymbol_zero h x.1 h2 h3, map_smul,
        HolomorphicDisc.dbar_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        h5]
      rfl
    have t2 : fderiv ℝ (fun q : Q × (Fin n → ℂ) => discSymbol x.1 j J b (q.1, t, q.2)) 0
        (y, discValue x.1 (ofMap S n w) t) (0, bump x.1 (patch x.1 t)) = bump x.1 (patch x.1 t) •
          (A.1 (patch x.1 t) (w.1 (patch x.1 t)) (patchVector x.1 t 1) +
            (g y).1 (patch x.1 t) (patchVector x.1 t 1)) := by
      have h5 : ((0 : ℂ →L[ℝ] (Fin n → ℂ)), bump x.1 (patch x.1 t)) = bump x.1 (patch x.1 t) •
          ((0 : ℂ →L[ℝ] (Fin n → ℂ)), (1 : ℝ)) :=
        Prod.ext (ContinuousLinearMap.ext fun ζ => (smul_zero (bump x.1 (patch x.1 t))).symm)
          (mul_one _).symm
      rw [h4, discValue_apply, discCutoff_eq_one ht, one_smul, h5, map_smul]
      exact congrArg (bump x.1 (patch x.1 t) • ·) (fderiv_patchSymbol h x.1 h2 h3
        ((antilinearForms S n).add_mem (A.2 _) (g y).2) fun p e => hAg y _ p e)
    exact (congrArg₂ (· + ·) t1 t2).trans (by rw [← smul_add, ← add_assoc]; rfl)
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, indicator_of_notMem ht]
    exact (congrArg₂ (· + ·) (map_zero _) (map_zero _)).trans (add_zero 0)

/-- The derivative of the equation. -/
theorem fderiv_familyMap {Φ : Q × MapSpace S n → FormSpace S n}
    (hΦ : ContDiffOn ℝ ∞ Φ (smallPairs S n Q ρ))
    (hΦN : ∀ p ∈ smallPairs S n Q ρ, ∀ x : Centre S, discForm x (Φ p) = discMap x j J b p)
    {A : potentials S n} {g : Q →ₗ[ℝ] antilinearForms S n}
    (hAg : ∀ (y : Q) (v : Fin n → ℂ) (p : S) (e : EuclideanSpace ℝ (Fin 2)),
      A.1 p v e + (g y).1 p e =
        fderiv ℝ (fun x : Q × (Fin n → ℂ) => b x.1 (⟨p, e⟩, x.2)) 0 (y, v))
    (y : Q) (u : MapSpace S n) : fderiv ℝ Φ 0 (y, u) = operator A u + ofForm S n (g y) := by
  have h0 : (0 : Q × MapSpace S n) ∈ smallPairs S n Q ρ := by simp [smallPairs, h.pos]
  have hd : DifferentiableAt ℝ Φ 0 :=
    (hΦ.contDiffAt (isOpen_smallPairs.mem_nhds h0)).differentiableAt (by simp)
  refine (denseRange_ofMap S n).induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
  obtain ⟨K, hK⟩ := exists_antilipschitzWith_discForm S n
  refine hK.injective (funext fun x => ?_)
  show discForm x _ = discForm x _
  rw [operator_ofMap, ← map_add, ← fderiv_discMap h x hAg]
  have h1 : HasFDerivAt (discMap x j J b) (discForm x ∘L fderiv ℝ Φ 0) 0 :=
    ((discForm x).hasFDerivAt.comp 0 hd.hasFDerivAt).congr_of_eventuallyEq (by
      filter_upwards [isOpen_smallPairs.mem_nhds h0] with p hp using (hΦN p hp x).symm)
  rw [h1.fderiv]
  rfl

end BareCurves
