/-
Fields along the cores of the bands of a good parametrised link.
-/
import Canon.Bridge.Proofs.Skein.Marked.EndLevel
import Canon.Bridge.Proofs.Skein.Marked.LoopReparam
import Canon.Bridge.Proofs.Skein.Marked.Normal
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Fields along cores

Along the core of an annulus there is a transversal field of period one, and the velocity across
an annulus varies smoothly in a family.  Fields independent of the velocity along the cores of
annuli, together with normals of the rectangles along their lines of levels, are a system of
framed curves.

## Main results

* `Skein.MarkedBridge.exists_periodicNormal`: periodic transversal fields along annuli.
* `Skein.MarkedBridge.contDiffOn_coreLevel`: lines of levels move smoothly in families.
* `Skein.MarkedBridge.isMarkedCurves_of_fields`: fields along cores give framed curves.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ}

/-! ### Periodic selections -/

/-- A smooth function with values in periodically given convex sets can be made periodic. -/
theorem exists_periodic_selection {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C : ℝ → Set W} (hC : ∀ t, Convex ℝ (C t)) (hper : ∀ t, C (t + 1) = C t) {f : ℝ → W}
    (hf : ContDiff ℝ ∞ f) (hfC : ∀ t, f t ∈ C t) :
    ∃ g : ℝ → W, ContDiff ℝ ∞ g ∧ Periodic g 1 ∧ ∀ t, g t ∈ C t := by
  set s : ℝ → ℝ := fun x => Real.smoothTransition (3 * x - 1)
  set K : ℝ → W := fun x => (1 - s x) • f (x + 1) + s x • f x
  have hs : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hK : ContDiff ℝ ∞ K :=
    ((contDiff_const.sub hs).smul (hf.comp (contDiff_id.add contDiff_const))).add (hs.smul hf)
  refine ⟨fun t => K (Int.fract t), contDiff_iff_contDiffAt.2 fun t₀ => ?_,
    fun t => congrArg K (Int.fract_add_one t), fun t => ?_⟩
  · by_cases h : Int.fract t₀ = 0
    · have e : ∀ᶠ t in 𝓝 t₀, K (Int.fract t) = f (t - ⌊t₀⌋ + 1) := by
        have ht₀ : (⌊t₀⌋ : ℝ) = t₀ := by linarith [Int.floor_add_fract t₀]
        filter_upwards [Metric.ball_mem_nhds t₀ (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        rcases le_or_gt t₀ t with h1 | h1
        · have e1 : Int.fract t = t - ⌊t₀⌋ := by
            rw [Int.fract_eq_iff]
            exact ⟨by linarith, by linarith, ⌊t₀⌋, by ring⟩
          have e2 : s (Int.fract t) = 0 :=
            Real.smoothTransition.zero_of_nonpos (by rw [e1]; linarith)
          show (1 - s (Int.fract t)) • f (Int.fract t + 1) + s (Int.fract t) • f (Int.fract t) = _
          rw [e2, e1]
          module
        · have e1 : Int.fract t = t - ⌊t₀⌋ + 1 := by
            rw [Int.fract_eq_iff]
            exact ⟨by linarith, by linarith, ⌊t₀⌋ - 1, by push_cast; ring⟩
          have e2 : s (Int.fract t) = 1 :=
            Real.smoothTransition.one_of_one_le (by rw [e1]; linarith)
          show (1 - s (Int.fract t)) • f (Int.fract t + 1) + s (Int.fract t) • f (Int.fract t) = _
          rw [e2, e1]
          module
      exact ((hf.comp ((contDiff_id.sub contDiff_const).add contDiff_const)).contDiffAt
        ).congr_of_eventuallyEq e
    · have hlt : (⌊t₀⌋ : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) fun e => h (by
        rw [Int.fract, e, sub_self])
      refine ((hK.comp (contDiff_id.sub (contDiff_const (c := (⌊t₀⌋ : ℝ))))).contDiffAt
        ).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hlt (Int.lt_floor_add_one t₀)] with t ht
      show K (Int.fract t) = K (t - ⌊t₀⌋)
      rw [Int.fract, show ⌊t⌋ = ⌊t₀⌋ from Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩]
  · have hmem : ∀ k : ℤ, ∀ x, C (x + k) = C x := by
      intro k x
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [← ih]; push_cast; rw [← add_assoc, hper]
      | pred k ih =>
        rw [← ih]
        push_cast
        rw [← hper (x + (-(k : ℝ) - 1))]
        ring_nf
    have e : C t = C (Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      exact hmem _ _
    rw [e]
    refine hC _ (hper (Int.fract t) ▸ hfC _) (hfC _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel _ _)

/-! ### Annuli -/

/-- **An annulus has a transversal field of period one along its core.** -/
theorem exists_periodicNormal [T2Space F] [CompactSpace F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (hc : IsBandFamily thickeningModel c) (i : Fin n) :
    ∃ w : ℝ → Vec3, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞
        (fun t => (⟨c i (t, 0), w t⟩ : FramedPoint F)) ∧ Periodic w 1 ∧
      ∀ t, LinearIndependent ℝ ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), w t] := by
  obtain ⟨N, P, hP, hspan⟩ := exists_spanning_motion o
  set y : ℝ → F × ℝ := fun t => c i (t, 0)
  set Vl : ℝ → Vec3 := fun t => loopVel (c i) (t, 0)
  set Ac : ℝ → Vec3 := fun t => loopAcross (c i) (t, 0)
  have hy : ContMDiff 𝓘(ℝ) thickeningModel ∞ y :=
    (hc.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hfield : ∀ v : ℝ × ℝ, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (fun t : ℝ =>
      (⟨y t, mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0) v⟩ : FramedPoint F)) := by
    intro v
    rw [← contMDiffOn_univ]
    simpa only [mfderivWithin_univ] using contMDiffOn_field (D := univ)
      (contMDiffOn_univ.2 (hc.1 i)) uniqueDiffOn_univ (γ := fun t : ℝ => ((t, 0) : ℝ × ℝ))
      (V := fun _ => v) (contDiff_id.prodMk contDiff_const).contDiffOn contDiffOn_const
      (mapsTo_univ _ _)
  have hyper : ∀ t, y (t + 1) = y t := fun t => hc.2.1 i t 0
  have hdper : ∀ t v, (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t + 1, 0) v : Vec3) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0) v :=
    fun t v => mfderiv_band_add_one (hc.1 i) (hc.2.1 i) (t, 0) v
  set C : ℝ → Set ((Fin N → ℝ) × ℝ) := fun t =>
    {k | 0 < (1 : ℝ) * vol o (y t).1 (Vl t) (Ac t) (liftVec P (y t) k).vector}
  have hCper : ∀ t, C (t + 1) = C t := fun t => by
    have e1 : Vl (t + 1) = Vl t := hdper t _
    have e2 : Ac (t + 1) = Ac t := hdper t _
    simp only [C, hyper t, e1, e2]
  have hloc : ∀ t, ∃ k, ∀ᶠ t' in 𝓝 t, k ∈ C t' := by
    intro t
    have hli : LinearIndependent ℝ ![Vl t, Ac t] :=
      linearIndependent_pair_of_injective (hc.2.2.1 i t 0 (by simp))
        (v := ((1 : ℝ), (0 : ℝ))) (w := ((0 : ℝ), (1 : ℝ))) (by simp)
    obtain ⟨w, hw⟩ := exists_vol_ne_zero o (y t).1 hli
    obtain ⟨v, hv⟩ := (hspan _).1 (isInteriorPoint_prod_real_iff.1 (hc.2.2.2.2 i t 0 (by simp))) w.1
    have hw' : (liftVec P (y t) (v, w.2)).vector = w := Prod.ext hv rfl
    set d := vol o (y t).1 (Vl t) (Ac t) w
    refine ⟨d • (v, w.2), ?_⟩
    have hpos : 0 < vol o (y t).1 (Vl t) (Ac t) (liftVec P (y t) (d • (v, w.2))).vector := by
      rw [show y t = ((y t).1, (y t).2) from rfl, vol_liftVec_smul]
      show 0 < d * vol o (y t).1 (Vl t) (Ac t) (liftVec P (y t) (v, w.2)).vector
      rw [hw']
      exact mul_self_pos.2 hw
    have h := eventually_vol_pos o (X := ℝ) (s := univ)
      ((hfield (1, 0)).continuous.continuousWithinAt)
      ((hfield (0, 1)).continuous.continuousWithinAt)
      (((contMDiff_liftVec hP).continuous.comp
        (hy.continuous.prodMk (continuous_const (y := d • (v, w.2))))).continuousWithinAt)
      (fun _ _ => rfl) (fun _ _ => rfl) (z := t) hpos
    rw [nhdsWithin_univ] at h
    filter_upwards [h] with t' ht'
    show 0 < (1 : ℝ) * _
    rw [one_mul]
    exact ht'
  have hC := fun t => convex_setOf_vol_liftVec_pos o P (y t) (Vl t) (Ac t) 1
  obtain ⟨f, hf, hfC⟩ := exists_contDiff_selection hC hloc
  obtain ⟨g, hg, hgp, hgC⟩ := exists_periodic_selection hC hCper hf hfC
  refine ⟨fun t => (liftVec P (y t) (g t)).vector,
    (contMDiff_liftVec hP).comp (f := fun t => (y t, g t)) (hy.prodMk hg.contMDiff),
    fun t => ?_, fun t => linearIndependent_of_vol_ne_zero o (x := (y t).1) ?_⟩
  · show (liftVec P (y (t + 1)) (g (t + 1))).vector = _
    rw [hyper t, hgp t]
  · exact (one_mul (vol o _ _ _ _) ▸ hgC t : (0 : ℝ) < _).ne'

/-- The velocities of a family of annuli vary smoothly. -/
theorem contMDiff_loopDir {C : ℝ → ℝ × ℝ → F × ℝ}
    (hC : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z : ℝ × ℝ × ℝ => C z.1 z.2))
    {q : ℝ × ℝ → ℝ × ℝ × ℝ} (hq : ContDiff ℝ ∞ q) (v : ℝ × ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (fun x => (⟨C (q x).1 (q x).2,
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (C (q x).1) (q x).2 v⟩ : FramedPoint F)) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ × ℝ)).tangent ∞
      (fun x => (⟨q x, ((0 : ℝ), v)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) :=
    fun x => Bundle.contMDiffAt_totalSpace.2 ⟨hq.contMDiff x, by
      simpa [TangentBundle.trivializationAt_apply] using!
        (contMDiffAt_const : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          (fun _ : ℝ × ℝ => (((0 : ℝ), v) : ℝ × ℝ × ℝ)) x)⟩
  refine ((hC.contMDiff_tangentMap (m := ∞) le_rfl).comp hs).congr fun x => ?_
  refine framedPoint_ext rfl ?_
  have hι : HasFDerivAt (fun p : ℝ × ℝ => (((q x).1, p) : ℝ × ℝ × ℝ))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (q x).2 :=
    (hasFDerivAt_const (q x).1 (q x).2).prodMk (hasFDerivAt_id (q x).2)
  have hcomp := (((hC (q x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (q x).2
    (f := fun p : ℝ × ℝ => (((q x).1, p) : ℝ × ℝ × ℝ)) hι.hasMFDerivAt).mfderiv
  exact DFunLike.congr_fun hcomp v

/-! ### Rectangles -/

omit [IsManifold (𝓡∂ 2) ∞ F] [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace F] in
/-- The level at an end of a parametrised link. -/
theorem coreLevel_endTime {g : ℝ × ℝ → F × ℝ} (b : Bool) :
    coreLevel B g (endTime b) = endLevel B g (endTime b) := by
  cases b <;> simp [coreLevel, levelLine, endTime]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A rectangle of a parametrised link is a band. -/
theorem isRectBand_of_param (h : IsMarkedLinkParam (𝓡∂ 2) B c a) (j : Fin m) :
    IsRectBand (𝓡∂ 2) (a j) :=
  ⟨h.1.2.1 j, h.1.2.2.1 j, fun p hp q hq e => (h.1.2.2.2.1 j j p hp q hq e).2,
    h.1.2.2.2.2.1 j⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- An end has one point over the marked points. -/
theorem uniqueEnd_of_param (h : IsMarkedLinkParam (𝓡∂ 2) B c a) (j : Fin m) (b : Bool) :
    ∃! p, p ∈ bandRect ∧ p.1 = endTime b ∧ (a j p).1 ∈ B :=
  h.2.2.1 j (endTime b) (by cases b <;> simp [endTime])

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The line of levels stays in the band. -/
theorem coreLevel_mem (h : IsMarkedLinkParam (𝓡∂ 2) B c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : coreLevel B (a j) t ∈ Icc (-1 : ℝ) 1 :=
  (convex_Icc (-1 : ℝ) 1) (endLevel_spec (uniqueEnd_of_param h j false)).1
    (endLevel_spec (uniqueEnd_of_param h j true)).1 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

omit [IsManifold (𝓡∂ 2) ∞ F] [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace F] in
/-- A line of levels is smooth. -/
theorem contDiff_coreLevel (g : ℝ × ℝ → F × ℝ) : ContDiff ℝ ∞ (coreLevel B g) :=
  ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)

/-- **Lines of levels move smoothly in families.** -/
theorem contDiffOn_coreLevel [T2Space F] (hB : B.Finite)
    {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hd : IsSmoothBandDeformation thickeningModel C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B (C u) (A u)) (j : Fin m) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => coreLevel B (A z.1 j) z.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  have he : ∀ t, t = 0 ∨ t = 1 →
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => endLevel B (A z.1 j) t) (Icc 0 1 ×ˢ Icc 0 1) :=
    fun t ht => (contDiffOn_endLevel hB (A := fun u => A u j) (hd.2 j)
      (fun u hu => isRectBand_of_param (h u hu) j) (fun u hu => (h u hu).2.1 j) ht
      (fun u hu => (h u hu).2.2.1 j t (by simpa using ht))).comp contDiffOn_fst fun z hz => hz.1
  exact ((contDiffOn_const.sub contDiffOn_snd).mul (he 0 (.inl rfl))).add
    (contDiffOn_snd.mul (he 1 (.inr rfl)))

/-! ### Framed curves from fields -/

/-- The first and the last vector of an independent triple are independent. -/
theorem linearIndependent_pair_of_triple {u v w : Vec3} (h : LinearIndependent ℝ ![u, v, w]) :
    LinearIndependent ℝ ![u, w] := by
  have e : ![u, v, w] ∘ ![(0 : Fin 3), 2] = ![u, w] := by
    funext i
    fin_cases i <;> rfl
  exact e ▸ h.comp _ (by decide)

/-- **Fields along the cores of a good parametrised link give framed curves**: along annuli
periodic fields independent of the velocity, along rectangles normals of the lines of levels. -/
theorem isMarkedCurves_of_fields (h : IsGoodParam B c a)
    {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (hls : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loop i))
    (hlp : ∀ i t, (loop i t).proj = c i (t, 0))
    (hper : ∀ i t, (loop i (t + 1)).vector = (loop i t).vector)
    (hind : ∀ i t, LinearIndependent ℝ ![loopVel (c i) (t, 0), (loop i t).vector])
    (hap : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, coreLevel B (a j) t))
    (han : ∀ j, IsNormal (a j) (coreLevel B (a j)) fun t => (arc j t).vector) :
    IsMarkedCurves B loop arc := by
  obtain ⟨hp, hgood⟩ := h
  obtain ⟨hc, hs, himm, hinj, hbd, hdis⟩ := hp.1
  have hmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (t, coreLevel B (a j) t) ∈ bandRect :=
    fun j t ht => ⟨ht, coreLevel_mem hp j ht⟩
  have hend : ∀ j b, (arc j (endTime b)).proj = a j (endTime b, endLevel B (a j) (endTime b)) :=
    fun j b => by rw [hap j _ (by cases b <;> simp [endTime]), coreLevel_endTime]
  have hvel : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ d : ℝ, arcVelocity (fun u => (arc j u).proj) t =
      bandVel (a j) (t, coreLevel B (a j) t) + d • bandAcross (a j) (t, coreLevel B (a j) t) := by
    intro j t ht
    have hγ : ContDiffOn ℝ ∞ (fun x => ((x, coreLevel B (a j) x) : ℝ × ℝ)) (Icc 0 1) :=
      (contDiff_id.prodMk (contDiff_coreLevel (a j))).contDiffOn
    have e : arcVelocity (fun u => (arc j u).proj) t =
        arcVelocity (fun u => a j (u, coreLevel B (a j) u)) t :=
      DFunLike.congr_fun (mfderivWithin_congr (I := 𝓘(ℝ)) (I' := thickeningModel)
        (f₁ := fun u => (arc j u).proj) (f := fun u => a j (u, coreLevel B (a j) u)) (x := t)
        (fun x hx => hap j x hx) (hap j t ht)) (1 : ℝ)
    rw [e, arcVelocity_comp (hs j) hγ (fun x hx => hmem j x hx) ht]
    have hdw := ((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).prodMk
      (((contDiff_coreLevel (B := B) (a j)).differentiable (by simp) t
        ).hasDerivAt.hasDerivWithinAt)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    simp only [id_eq] at hdw
    exact ⟨deriv (coreLevel B (a j)) t, by rw [hdw]; simp⟩
  refine
    { loops := ⟨hls, fun i t => framedPoint_ext ?_ (hper i t), fun i k s t e => ?_, fun i t => ?_⟩
      smooth := fun j => (han j).1.congr fun t ht => framedPoint_ext (hap j t ht) rfl
      injective := fun j k s hs' t ht e => ?_
      disjoint := fun i j s t ht e => ?_
      loop_interior := fun i t => ?_
      arc_interior := fun j t ht => ?_
      end_boundary := fun j b => ?_
      end_mem := fun j b => ?_
      transverse := fun j b => ?_
      independent := fun j t ht => ?_
      vertical := fun j b => (han j).2.2 b }
  · rw [hlp, hlp, hc.2.1]
  · rw [hlp, hlp] at e
    obtain ⟨rfl, -, k, hk⟩ := hc.2.2.2.1 i k s 0 t 0 (by simp) (by simp) e
    exact ⟨rfl, k, hk⟩
  · have hv : (curveVelocity thickeningModel (fun u => (loop i u).proj) t : Vec3) =
        loopVel (c i) (t, 0) := by
      rw [show (fun u => (loop i u).proj) = fun u => c i (u, 0) from funext (hlp i)]
      refine (curveVelocity_comp_band (hc.1 i) (γ := fun u : ℝ => ((u, 0) : ℝ × ℝ))
        (differentiableAt_id.prodMk (differentiableAt_const 0))).trans ?_
      rw [show deriv (fun u : ℝ => ((u, 0) : ℝ × ℝ)) t = (1, 0) from
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t 0)).deriv]
      exact (congrArg₂ (fun v w : Vec3 => v + w) (one_smul ℝ _) (zero_smul ℝ _)).trans (add_zero _)
    show LinearIndependent ℝ ![(curveVelocity thickeningModel (fun u => (loop i u).proj) t : Vec3),
      (loop i t).vector]
    rw [hv]
    exact hind i t
  · rw [hap j s hs', hap k t ht] at e
    obtain ⟨rfl, e'⟩ := hinj j k _ (hmem j s hs') _ (hmem k t ht) e
    exact ⟨rfl, congrArg Prod.fst e'⟩
  · rw [hlp, hap j t ht] at e
    exact disjoint_left.1 hdis ⟨i, s, 0, by simp, rfl⟩
      (e ▸ mem_iUnion.2 ⟨j, mem_image_of_mem _ (hmem j t ht)⟩)
  · rw [hlp]
    exact isInteriorPoint_prod_real_iff.1 (hc.2.2.2.2 i t 0 (by simp))
  · rw [hap j t (Ioo_subset_Icc_self ht)]
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    rcases (hbd j _ (hmem j t (Ioo_subset_Icc_self ht))).1
      (TangleStack.mem_boundary_prod_real_iff.2 hb) with e | e
    · exact ht.1.ne' e
    · exact ht.2.ne e
  · rw [hend]
    exact TangleStack.mem_boundary_prod_real_iff.1 ((hbd j _
      ⟨by cases b <;> simp [endTime], (endLevel_spec (uniqueEnd_of_param hp j b)).1⟩).2
      (by cases b <;> simp [endTime]))
  · rw [hend]
    exact (endLevel_spec (uniqueEnd_of_param hp j b)).2
  · have ht : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
    have he : endTime b = 0 ∨ endTime b = 1 := by cases b <;> simp [endTime]
    obtain ⟨d, hv⟩ := hvel j _ ht
    rw [hv]
    show (bandVel (a j) _).1 0 + d * (bandAcross (a j) _).1 0 ≠ 0
    rw [(bandAcross_end (isRectBand_of_param hp j) (hp.2.1 j) (hmem j _ ht) he).1, mul_zero,
      add_zero]
    exact hgood j _ (hmem j _ ht) he
  · obtain ⟨d, hv⟩ := hvel j t ht
    rw [hv]
    simpa using linearIndependent_plane ((han j).2.1 t ht) (v := ((1 : ℝ), d)) (w := (0, 0))
      (z := 1) (by simp) (.inr one_ne_zero)

end Skein.MarkedBridge
