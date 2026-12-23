/-
The constant strip at the crossing of a meridian and a longitude of the torus is transverse.
-/
import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.HeegaardFloer.TorusDisk
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.HeegaardFloer.TorusShear

/-!
# The constant strip at a transverse crossing

On the first symmetric product of the torus of two angles the tangent lines of the meridian and of
the longitude at their crossing are perpendicular in any holomorphic coordinate, so the operator
of the constant strip for the complex structure is that of the crossing of the two axes of the
plane, and it is onto.

## Main results

* `FloerAnalysis.TorusCrossing.tangentVectors_meridian`, `tangentVectors_longitude`: the two
  tangent lines.
* `FloerAnalysis.TorusCrossing.exists_stripRep_point`: the constant strip at the crossing of a
  meridian and a longitude has a surjective linearised operator for the constant family at the
  complex structure; `exists_stripRep_crossing` is the case of the angles zero.
-/

open scoped Manifold ContDiff Real Topology

open Complex Set Metric HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.TorusShear
  FloerAnalysis.Orientation

noncomputable section

namespace FloerAnalysis.TorusCrossing

/-- The first symmetric product of the torus of two angles. -/
abbrev SymTorus : Type := SymmetricProductSpace AngleTorus 1

/-- The entry of a point of the first symmetric product of the torus. -/
def entry (x : SymTorus) : AngleTorus :=
  TorusModel.symmDiffeomorph.symm x 0

theorem entry_mk (p : Fin 1 → AngleTorus) : entry (SymmetricProductSpace.mk p) = p 0 :=
  congrFun (TorusModel.symmDiffeomorph.symm_apply_apply p) 0

/-- The point with angles the parts of `c`, where the meridian and the longitude with these
angles cross. -/
def point (c : ℂ) : SymTorus :=
  SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.proj c

/-- The curve through the point `point c` with the velocity `z` in the coordinate of the two
angles. -/
def line (c z : ℂ) (τ : ℝ) : SymTorus :=
  SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.proj (c + (τ : ℂ) * z)

variable {c : ℂ}

theorem contMDiff_line (z : ℂ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) ∞ (line c z) :=
  ((ModuliTransport.realDiffeomorph TorusModel.symmDiffeomorph).contMDiff.comp
    (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) ∞
        (fun (τ : ℝ) (_ : Fin 1) => AngleTorus.proj (c + (τ : ℂ) * z)) from by
      intro τ
      rw [contMDiffAt_iff]
      have h := contMDiffAt_iff.1 ((AngleTorus.contMDiff_proj_comp
        (φ := fun τ : ℝ => c + (τ : ℂ) * z)
        (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))) τ)
      exact ⟨continuousAt_pi.2 fun _ => h.1, contDiffWithinAt_pi.2 fun _ => h.2⟩))

theorem line_zero (z : ℂ) : line c z 0 = point c := by
  simp [line, point]

theorem hasMFDerivAt_entry_line (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun τ => entry (line c z τ)) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight z) := by
  set l : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  have h := (TorusDisk.hasMFDerivAt_proj_comp ((hasFDerivAt_id (l 0)).const_add c)).comp (0 : ℝ)
    l.hasFDerivAt.hasMFDerivAt
  rw [show (fun τ => entry (line c z τ)) = fun τ => AngleTorus.proj (c + l τ) from
    funext fun τ => by
    rw [line, entry_mk]; simp [l]]
  exact h

/-- In the charts the entry has at the crossing the derivative `v ↦ a v₀` with `a ≠ 0`. -/
theorem exists_hasMFDerivAt_entry :
    ∃ L : (Fin 1 → ℂ) →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) entry (point c) L ∧
      ∃ a : ℂ, a ≠ 0 ∧ ∀ v, L v = a * v 0 := by
  have hc : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω entry :=
    TorusModel.contMDiff_eval.comp TorusModel.symmDiffeomorph.symm.contMDiff
  have h := (hc.mdifferentiable (by simp) (point c)).hasMFDerivAt
  set D : (Fin 1 → ℂ) →L[ℂ] ℂ := mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) entry (point c) with hD
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) (point c) entry) D
      (range 𝓘(ℂ, Fin 1 → ℂ)) (extChartAt 𝓘(ℂ, Fin 1 → ℂ) (point c) (point c)) := h.2
  have hR : HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) entry (point c) (D.restrictScalars ℝ) :=
    ⟨h.1, h2.restrictScalars ℝ⟩
  have hv : ∀ v : Fin 1 → ℂ, D v = (D fun _ => 1) * v 0 := fun v => by
    rw [mul_comm, ← smul_eq_mul, ← D.map_smul]
    congr 1
    funext k
    simp [Subsingleton.elim k 0]
  refine ⟨D.restrictScalars ℝ, hR, D fun _ => 1, fun ha => one_ne_zero (α := ℂ) ?_, hv⟩
  -- the entry carries a curve of velocity one to a curve of velocity one
  have hc1 := ((line_zero (c := c) 1).symm ▸ hR).comp (0 : ℝ)
    (((contMDiff_line (c := c) 1).mdifferentiable (by simp)) 0).hasMFDerivAt
  have e := DFunLike.congr_fun ((hasMFDerivAt_entry_line 1).mfderiv.symm.trans hc1.mfderiv) (1 : ℝ)
  exact (one_smul ℝ (1 : ℂ)).symm.trans (e.trans ((hv _).trans (by rw [ha, zero_mul])))

/-- The velocities at the crossing of the curves in a torus through it along a line of
velocities, in the coordinate of the two angles, form the preimage of that line. -/
theorem tangentVectors_torus {γs : Fin 1 → Set AngleTorus} (f : ℂ →L[ℝ] ℝ)
    (hline : ∀ z, f z = 0 → ∀ τ : ℝ, AngleTorus.proj (c + (τ : ℂ) * z) ∈ γs 0)
    (hvel : ∀ γ : ℝ → AngleTorus, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ → (∀ τ, γ τ ∈ γs 0) →
      γ 0 = AngleTorus.proj c →
      f (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 (1 : ℝ)) = 0)
    {L : (Fin 1 → ℂ) →L[ℝ] ℂ} (hL : HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) entry (point c) L)
    (hinj : Function.Injective L) :
    tangentVectors (d := 1) (torus γs) (point c) = {v | f (L v) = 0} := by
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro v ⟨γ, hγ, hsub, h0, rfl⟩
    have hd := (h0.symm ▸ hL).comp (0 : ℝ) (hγ.mdifferentiable (by simp) 0).hasMFDerivAt
    have h1 := hvel (entry ∘ γ) ?_ (fun τ => ?_) ?_
    · rw [hd.mfderiv] at h1
      exact h1
    · have he : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) ∞ entry := by
        have hc : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω entry :=
          TorusModel.contMDiff_eval.comp TorusModel.symmDiffeomorph.symm.contMDiff
        exact fun x => ⟨(hc x).1, ((hc x).2.restrict_scalars ℝ).of_le le_top⟩
      exact he.comp hγ
    · obtain ⟨p, hp, he⟩ := hsub (mem_range_self τ)
      show entry (γ τ) ∈ γs 0
      rw [← he, entry_mk]
      exact hp 0
    · show entry (γ 0) = _
      rw [h0, point, entry_mk]
  · refine ⟨line c (L v), contMDiff_line _, ?_, line_zero _, hinj ?_⟩
    · rintro _ ⟨τ, rfl⟩
      exact ⟨_, fun k => Subsingleton.elim k 0 ▸ hline _ hv τ, rfl⟩
    · have hd := ((line_zero (c := c) (L v)).symm ▸ hL).comp (0 : ℝ)
        ((contMDiff_line (c := c) (L v)).mdifferentiable (by simp) 0).hasMFDerivAt
      have e := DFunLike.congr_fun
        (hd.mfderiv.symm.trans (hasMFDerivAt_entry_line (L v)).mfderiv) (1 : ℝ)
      exact e.trans (one_smul ℝ _)

/-- The tangent line of the meridian at the crossing. -/
theorem tangentVectors_meridian {L : (Fin 1 → ℂ) →L[ℝ] ℂ}
    (hL : HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) entry (point c) L) (hinj : Function.Injective L) :
    tangentVectors (d := 1) (torus (TorusModel.meridian (Circle.exp c.im))) (point c) =
      {v | (L v).im = 0} := by
  refine tangentVectors_torus Complex.imCLM (fun z hz τ => ?_) (fun γ hγ hc h0 => ?_) hL hinj
  · have hz' : z.im = 0 := hz
    show Circle.exp (c + (τ : ℂ) * z).im = Circle.exp c.im
    simp [hz']
  · refine TorusModel.im_eq_zero_of_isTangentVector (c := (Circle.exp c.im))
      (p := AngleTorus.proj c)
      ⟨γ, h0, hc, hγ.continuous.continuousAt, ?_⟩
    have hd := ((hγ.mdifferentiable (by simp) 0).hasMFDerivAt).2
    simp only [writtenInExtChartAt, modelWithCornersSelf_coe, range_id, mfld_simps] at hd
    rw [h0] at hd
    obtain ⟨D, hD⟩ : ∃ D : ℝ →L[ℝ] ℂ, D = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 : ℝ →L[ℝ] ℂ) := ⟨_, rfl⟩
    have hd' : HasFDerivAt (fun t : ℝ => chartAt ℂ (AngleTorus.proj c) (γ t)) D 0 :=
      hD ▸ hasFDerivWithinAt_univ.1 hd
    exact (congrArg (fun E : ℝ →L[ℝ] ℂ => E 1) hD) ▸ hd'.hasDerivAt

/-- The tangent line of the longitude at the crossing. -/
theorem tangentVectors_longitude {L : (Fin 1 → ℂ) →L[ℝ] ℂ}
    (hL : HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) entry (point c) L) (hinj : Function.Injective L) :
    tangentVectors (d := 1) (torus (TorusModel.longitude (Circle.exp c.re))) (point c) =
      {v | (L v).re = 0} := by
  refine tangentVectors_torus Complex.reCLM (fun z hz τ => ?_) (fun γ hγ hc h0 => ?_) hL hinj
  · have hz' : z.re = 0 := hz
    show Circle.exp (c + (τ : ℂ) * z).re = Circle.exp c.re
    simp [hz']
  · refine TorusModel.re_eq_zero_of_isTangentVector (c := (Circle.exp c.re))
      (p := AngleTorus.proj c)
      ⟨γ, h0, hc, hγ.continuous.continuousAt, ?_⟩
    have hd := ((hγ.mdifferentiable (by simp) 0).hasMFDerivAt).2
    simp only [writtenInExtChartAt, modelWithCornersSelf_coe, range_id, mfld_simps] at hd
    rw [h0] at hd
    obtain ⟨D, hD⟩ : ∃ D : ℝ →L[ℝ] ℂ, D = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 : ℝ →L[ℝ] ℂ) := ⟨_, rfl⟩
    have hd' : HasFDerivAt (fun t : ℝ => chartAt ℂ (AngleTorus.proj c) (γ t)) D 0 :=
      hD ▸ hasFDerivWithinAt_univ.1 hd
    exact (congrArg (fun E : ℝ →L[ℝ] ℂ => E 1) hD) ▸ hd'.hasDerivAt

/-- The chart of a manifold at a point has the identity as derivative there. -/
theorem mfderiv_extChartAt_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (x : X) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
  ContinuousLinearMap.ext fun v => by
    have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source E x),
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source E x)]
    exact (tangentBundleCore 𝓘(ℝ, E) X).coordChange_self (achart E x) x (mem_chart_source E x) v

/-- In every chart the coefficients of the complex structure are multiplication by `i`. -/
theorem fderiv_pathInChart_complexStructurePath (x : SymTorus) (s : ℝ) :
    fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath SymTorus) x (s, z))
      (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x x) = 0 := by
  have hev : (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath SymTorus) x (s, z))
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x x)] fun _ =>
        ((Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ :
          (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with y hy
    have h2 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Fin 1 → ℂ)) hy
    have hs : (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x).symm y ∈ (chartAt (Fin 1 → ℂ) x).source := by
      have h := (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x).map_target hy
      rwa [extChartAt_source] at h
    refine ContinuousLinearMap.ext fun v => ?_
    refine (Scaling.mfderiv_chart_smul_I hs _).trans (congrArg (Complex.I • ·) ?_)
    exact DFunLike.congr_fun h2 v
  exact hev.fderiv_eq.trans (fderiv_const_apply _)

/-- The frame of the constant strip at the crossing. -/
def frameFactor (w : ℂ) (p : ℝ × ℝ) : ℂ := w * crossingFrame p

/-- The constant strip at a crossing, for the constant family at the complex structure, has a
representative with a linearised operator that is onto. -/
theorem exists_stripRep_point (c : ℂ)
    (hW : IsWhitneyDisk (torus (TorusModel.meridian (Circle.exp c.im)))
      (torus (TorusModel.longitude (Circle.exp c.re)))
      (point c) (point c) (ContinuousMap.const (closedBall (0 : ℂ) 1) (point c))) :
    ∃ r : StripRep 1 SymTorus, r.IsOver (Quot.mk _ ⟨_, hW⟩) ∧ (∀ p, r.map p = (point c)) ∧
      IsFamilyLinearization r (fun s _ => complexStructurePath SymTorus s) ∧
      SurjOn (familyOperator r fun s _ => complexStructurePath SymTorus s) (stripSections 1)
        (stripTargets 1) := by
  obtain ⟨L, hL, a, ha, hLa⟩ := exists_hasMFDerivAt_entry (c := c)
  have hinj : Function.Injective L := fun v v' h => by
    rw [hLa, hLa] at h
    exact funext fun k => Subsingleton.elim k 0 ▸ mul_left_cancel₀ ha h
  set F := frameFactor a⁻¹ with hFdef
  have hF : ∀ p, F p ≠ 0 := fun p => mul_ne_zero (inv_ne_zero ha) (Complex.exp_ne_zero _)
  have hFc : ContDiff ℝ ∞ F := contDiff_const.mul contDiff_crossingFrame
  have hFd : ∀ p, HasFDerivAt F (a⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (crossingFrame p * (Complex.I * (π / 2)))) p := fun p =>
    (hasFDerivAt_crossingFrame p).const_mul a⁻¹
  set q : StripRep 1 (Fin 1 → ℂ) := planeRep (fun _ => 0) F crossingCoefficient.toFun
  have hend : ∀ σ : ℤˣ, q.HasEnd (single (0 : ℂ)) σ := fun σ =>
    hasEnd_planeRep (u := fun _ => 0) (F := F) (a := crossingCoefficient.toFun) (σ := σ) (c := 1)
      one_pos (x := 0) isOpen_univ (subset_univ _) (Gu := fun _ => 0) (GF := F)
      (Ga := fun _ => Complex.I * (π / 2 : ℝ)) contDiffOn_const hFc.contDiffOn contDiffOn_const
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (L := fun s => F (s, 0)) (fun _ _ => hF _)
      (fun s => (hFc.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s)
      (fun _ _ => rfl) fun s _ => by
        have hd : HasDerivAt (fun s : ℝ => F (s, 0)) (F (s, 0) * (Complex.I * (π / 2))) s := by
          have := (hFd (s, 0)).comp_hasDerivAt s
            ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
          simpa [Function.comp_def, hFdef, frameFactor, mul_assoc] using this
        rw [hd.deriv]
        push_cast
        ring
  set r : StripRep 1 SymTorus := ((fun _ => (point c)), q.2)
  have hchart : ∀ p, r.frameInChart (point c) p = q.frame p := fun p => by
    show (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (point c)) (point c) :
      (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)).comp (q.frame p) = _
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun (mfderiv_extChartAt_self (point c)) _
  have hinv : ∀ p, (r.frame p).comp (r.coframe p) = ContinuousLinearMap.id ℝ _ ∧
      (r.coframe p).comp (r.frame p) = ContinuousLinearMap.id ℝ _ :=
    fun p => scalarMul_inverse (hF p)
  have hop : familyOperator r (fun s _ => complexStructurePath SymTorus s) =
      q.operator standardStructure := rfl
  refine ⟨r, ⟨⟨_, hW, rfl, fun p _ => ?_⟩, fun p _ => hinv p, ?_, ?_, fun t => ⟨?_, ?_⟩, ?_, ?_⟩,
    fun p => rfl, ?_, ?_⟩
  · unfold diskExtension
    split <;> rfl
  · intro b hb
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_const, ?_⟩
    refine ContMDiffWithinAt.congr_of_eventuallyEq_of_mem
      (f := fun c : (ℝ × ℝ) × (Fin 1 → ℂ) => scalarMul (F c.1) c.2) ?_ ?_ hb
    · exact contMDiffWithinAt_iff_contDiffWithinAt.2
        (((scalarL.contDiff.comp_contDiffOn (hFc.contDiffOn (s := HeegaardFloer.strip))).comp
          contDiff_fst.contDiffOn fun q hq => hq.1).clm_apply contDiff_snd.contDiffOn b hb)
    · refine Filter.Eventually.of_forall fun b' => ?_
      have hcoord : ∀ w : TangentSpace 𝓘(ℝ, Fin 1 → ℂ) (point c),
          (trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) (point c) ⟨(point c), w⟩).2 =
            mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (point c))
              (point c) w := fun w => by
        rw [← (trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ))
            (point c)).continuousLinearMapAt_apply_of_mem (R := ℝ)
            (FiberBundle.mem_baseSet_trivializationAt' (point c)),
          TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ (point c))]
        rfl
      exact (hcoord _).trans (DFunLike.congr_fun (mfderiv_extChartAt_self (point c)) _)
  · exact scalarL.contDiff.comp_contDiffOn ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.comp contDiff_snd))).contDiffOn)
  · show scalarMul (F (1, t)) '' realVectors 1 =
      tangentVectors (torus (TorusModel.meridian (Circle.exp c.im))) (point c)
    rw [tangentVectors_meridian hL hinj]
    ext v
    simp only [mem_image, realVectors, mem_ofPred, scalarMul_apply, hLa, hFdef, frameFactor,
      crossingFrame_one, mul_one]
    refine ⟨?_, fun h => ⟨a • v, fun k => ?_, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      simp [mul_inv_cancel_left₀ ha, hw 0]
    · simpa [Subsingleton.elim k 0] using h
    · rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  · show scalarMul (F (0, t)) '' realVectors 1 =
      tangentVectors (torus (TorusModel.longitude (Circle.exp c.re))) (point c)
    rw [tangentVectors_longitude hL hinj]
    ext v
    simp only [mem_image, realVectors, mem_ofPred, scalarMul_apply, hLa, hFdef, frameFactor,
      crossingFrame_zero]
    refine ⟨?_, fun h => ⟨(Complex.I * a) • v, fun k => ?_, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      simp [← mul_assoc, mul_inv_cancel₀ ha, hw 0]
    · simpa [Subsingleton.elim k 0, mul_assoc] using h
    · rw [smul_smul, show a⁻¹ * -Complex.I * (Complex.I * a) = 1 from by
        rw [show a⁻¹ * -Complex.I * (Complex.I * a) = -(Complex.I * Complex.I) * (a⁻¹ * a) by ring,
          Complex.I_mul_I, inv_mul_cancel₀ ha]
        ring, one_smul]
  iterate 2
    obtain ⟨l, l', h1, h2, -, -, h5, h6⟩ := hend _
    refine ⟨l, l', h1, h2, ⟨0, fun p _ _ => mem_extChartAt_source (point c)⟩, fun n =>
      ⟨1, one_pos, 0, 0, fun p _ _ => ?_⟩, ?_, h6⟩
    · simp [r, StripRep.map]
    · rw [funext hchart]
      rw [frameInChart_eq_line] at h5
      exact h5
  · intro ξ hξ p hp
    have h := isLinearization_planeRep (u := fun _ => 0) (F := F) (a := crossingCoefficient.toFun)
      (fun p _ => hF p) (fun p _ => (hFd p).differentiableAt) (fun p _ => by
        rw [(hFd p).fderiv]
        simp [hFdef, frameFactor, crossingCoefficient]
        ring) ξ hξ p hp
    have hz : fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ)
        (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))
        (q.map p) (p.1, z)) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (q.map p) (q.map p)) = 0 := by
      rw [show (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ)
          (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))
          (q.map p) (p.1, z)) =
        fun _ => ((Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ :
          (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) from funext fun z => ContinuousLinearMap.ext fun v => by
        simp [pathInChart, chartAt_self_eq, standardStructure]
        rfl]
      exact fderiv_const_apply _
    rw [hz, frameInChart_eq_line] at h
    show r.frame p (familyOperator r _ ξ p) =
      fderiv ℝ (fun p' => r.frameInChart (point c) p' (ξ p')) p (1, 0) + _ + _
    rw [funext hchart, hop]
    have hx : fderiv ℝ
        (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ) (fun s => complexStructurePath SymTorus s)
        (point c) (p.1, z)) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (point c) (point c)) = 0 :=
      fderiv_pathInChart_complexStructurePath (point c) p.1
    refine h.trans ?_
    show _ = _ + _ + (fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin 1 → ℂ)
      (fun s => complexStructurePath SymTorus s) (point c) (p.1, z))
      (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (point c) (point c))) (r.frame p (ξ p))
      (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (point c) (r.map p')) p (0, 1))
    rw [hx, show r.map p = (point c) from rfl, funext hchart]
    simp only [zero_apply]
    rfl
  · rw [hop]
    exact (isScalarRep_planeRep (u := fun _ => 0) (a := crossingCoefficient.toFun)
      fun p _ => hF p).surjOn crossingCoefficient

/-- The constant strip at the crossing through `(1, 1)`, for the constant family at the complex
structure, has a representative with a linearised operator that is onto. -/
theorem exists_stripRep_crossing
    (hW : IsWhitneyDisk (torus (TorusModel.meridian 1)) (torus (TorusModel.longitude 1))
      crossing crossing (ContinuousMap.const (closedBall (0 : ℂ) 1) crossing)) :
    ∃ r : StripRep 1 SymTorus, r.IsOver (Quot.mk _ ⟨_, hW⟩) ∧ (∀ p, r.map p = crossing) ∧
      IsFamilyLinearization r (fun s _ => complexStructurePath SymTorus s) ∧
      SurjOn (familyOperator r fun s _ => complexStructurePath SymTorus s) (stripSections 1)
        (stripTargets 1) := by
  revert hW
  rw [show crossing = point 0 by simp [crossing, point, AngleTorus.proj], ← Circle.exp_zero]
  exact exists_stripRep_point 0

end FloerAnalysis.TorusCrossing

end
