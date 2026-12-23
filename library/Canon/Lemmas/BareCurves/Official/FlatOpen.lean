/-
The flat part as an open part of the resolved conifold.
-/
import Canon.Lemmas.BareCurves.FlatConormal
import Canon.Lemmas.BareCurves.Path.FlatPart
import Canon.Lemmas.BareCurves.Path.FlatStructure
import Canon.Lemmas.BareCurves.Value.OpenPart
import Canon.Lemmas.StatementNotions.CurveArea.AreaClass

/-!
# The flat part as an open part

The covectors `y` with `|y| > h` at the points `x` with `|x| < R` are an open part of the resolved
conifold that contains the shifted conormal of a knot.  The almost complex structures are flat
there, and for small areas of the line the symplectic form is near that of the cotangent bundle.

## Main result

* `BareCurves.IsFlatConormal.exists_isOpenPart`
-/

open ConifoldTransition KnotContact Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {i : thickening Annulus.region → X}
  {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {K : SpaceKnot}
  {b g : ℝ → ℝ} {N N' : ℝ → Space} {R h : ℝ} {τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The flat part is an open part of the resolved conifold.** -/
theorem IsFlatConormal.exists_isOpenPart (hK : IsFlatConormal E K b g N N' R h e i)
    (hτ : IsCutArea τ F) {κ R' : ℝ} (hκ : 0 < κ) (hR : R ≤ R') :
    ∃ (ψ : flatPart R' h → X) (j : thickening Annulus.region → flatPart R' h),
      (∀ q, e (ψ q) = flatPoint q) ∧
      (∀ m, (j m : Phase) = conormalPoint K b g N N' 0 0 0 (torusCoord 0 m)) ∧
      ∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ σ : SymplecticForm 𝓘(ℝ, E) X,
        IsRestriction e σ (fun x => coneForm + a • τ x) → σ.IsLagrangianEmbedding (𝓡 3) i →
        ∀ J : EndoField E X, IsFlatOn e J κ {q | ‖q.1‖ ≤ R' ∧ h ≤ ‖q.2‖} →
          ∃ σ' : SymplecticForm 𝓘(ℝ, Phase) (flatPart R' h),
            (∀ q (v w : Phase), let J := slopeStructure (κ * ‖q.1.2‖)
              |σ'.toFun q ![v, w] - phaseForm ![v, w]| ≤
                1 / 10 * √(phaseForm ![v, J v]) * √(phaseForm ![w, J w])) ∧
            σ'.IsLagrangianEmbedding (𝓡 3) j ∧
            ∀ closes : C(Circle, OrientedFrameBundle (thickeningOrientation Annulus.region)) → Prop,
              IsOpenPart closes σ' (slopeField κ) j closes σ J i ψ id := by
  have hh := hK.height_pos
  have he := hK.isSmoothEmbedding
  obtain ⟨φ, hφ, hs, hinj, -, hb⟩ := exists_flatMap he hK.range_eq
  have hO : IsOpen {q : Phase | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have h0 (q : flatPart R' h) : q.1.2 ≠ 0 := norm_pos_iff.1 (hh.trans q.2.2)
  let ψ (q : flatPart R' h) : X := φ q
  have hψe (q) : e (ψ q) = flatPoint q := hφ q (h0 q)
  have hm (x : ℝ × ℂ) : conormalPoint K b g N N' 0 0 0 x ∈ flatPart R' h := by
    have h1 : (conormalPoint K b g N N' 0 0 0 x).1 = K 0 x.1 := by simp [conormalPoint]
    have h2 := hK.le_norm _ ⟨x.1, h1.symm, (inner_conormalPoint_zero hK.toIsConormalFrame x).2.2⟩
    exact ⟨h1 ▸ (hK.norm_lt x.1).trans_le hR, by linarith⟩
  let j (m : thickening Annulus.region) : flatPart R' h := ⟨_, hm (torusCoord 0 m)⟩
  have hj (m) : ψ (j m) = i m := he.isEmbedding.injective ((hψe _).trans (hK.apply_eq m).symm)
  -- the map is a local diffeomorphism
  have hφs (q : flatPart R' h) : ContMDiffAt 𝓘(ℝ, Phase) 𝓘(ℝ, E) ∞ φ q :=
    (hs q (h0 q)).contMDiffAt (hO.mem_nhds (h0 q))
  have hψs : ContMDiff 𝓘(ℝ, Phase) 𝓘(ℝ, E) ∞ ψ := fun q =>
    (hφs q).comp q contMDiff_subtype_val.contMDiffAt
  have hψd (q) : mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) ψ q = mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) φ q := by
    have h1 := mfderiv_comp q ((hφs q).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓘(ℝ, Phase)) (n := ∞)).mdifferentiableAt (by simp))
    rw [mfderiv_opens_subtype_val] at h1
    exact h1
  have hd (q : flatPart R' h) (v : Phase) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (ψ q)
      (mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) ψ q v) = fderiv ℝ flatPoint q v := by
    have h1 := mfderiv_comp q.1 ((he.contMDiff (φ q)).mdifferentiableAt (by simp))
      ((hφs q).mdifferentiableAt (by simp))
    have h2 : e ∘ φ =ᶠ[nhds q.1] flatPoint := Filter.eventually_of_mem (hO.mem_nhds (h0 q)) hφ
    rw [hψd, ← h2.fderiv_eq, ← mfderiv_eq_fderiv, h1]
    rfl
  have hb' (q : flatPart R' h) : Function.Bijective (mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) ψ q) := by
    rw [hψd]
    exact hb q (h0 q)
  -- the bound
  obtain ⟨B, hB⟩ := hτ.exists_le
  obtain ⟨C, hC, hCq⟩ := exists_forall_sq_norm_fderiv_flatPoint_le hκ hh R'
  refine ⟨ψ, j, hψe, fun _ => rfl, (10 * (|B| * C + 1))⁻¹, by positivity,
    fun a ha σ hσ hL J hJ => ?_⟩
  obtain ⟨hσ1, hσ2⟩ := StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ
  have hpair (q) (v w : TangentSpace 𝓘(ℝ, Phase) q) :
      pullback 𝓘(ℝ, Phase) 𝓘(ℝ, E) ψ σ.toFun q ![v, w] = σ.toFun (ψ q)
        ![mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) ψ q v, mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) ψ q w] :=
    congrArg (σ.toFun (ψ q)) (funext fun k => by fin_cases k <;> rfl)
  obtain ⟨σ', hσ'⟩ := exists_symplecticForm (hσ1.pullback hψs)
    (by rw [extDeriv_pullback hσ1 hψs, hσ2]; rfl) fun q v hv => by
      refine (hb' q).1 ((σ.nondegenerate _ _ fun w => ?_).trans (map_zero _).symm)
      obtain ⟨w, rfl⟩ := (hb' q).2 w
      exact (hpair q v w).symm.trans (hv w)
  have hform (q) (v w : TangentSpace 𝓘(ℝ, Phase) q) : σ'.toFun q ![v, w] = σ.toFun (ψ q)
      ![mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) ψ q v, mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) ψ q w] := by
    rw [hσ', hpair]
  have hform' (q) (v w : Phase) : σ'.toFun q ![v, w] = phaseForm ![v, w] +
      a * τ (flatPoint q) ![fderiv ℝ flatPoint q v, fderiv ℝ flatPoint q w] := by
    refine (hform q v w).trans ?_
    rw [hσ, hd, hd, hψe, ← coneForm_flatPoint (h0 q) v w]
    rfl
  obtain ⟨-, -, -, -, ⟨hj1, hj2, -⟩, -⟩ := exists_flatForm hK.toIsConormalFrame hκ hh
    (i := j) fun _ => rfl
  refine ⟨σ', fun q v w => ?_, ⟨hj1, hj2, fun m v w => ?_⟩, fun closes =>
    ⟨fun q => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hψs) (hb' q),
      ?_, contMDiff_id, .id, ?_, ?_, hform, fun q v => ?_, hj, fun q m hq => ⟨m, ?_, rfl⟩⟩⟩
  · have hmem : flatPoint q ∈ resolvedConifold := (image_flatPoint.le (mem_image_of_mem _ (h0 q))).1
    have hT (v : Phase) : fderiv ℝ flatPoint q v ∈ resolvedConifoldTangent (flatPoint q) :=
      (range_fderiv_flatPoint (h0 q)).le (mem_range_self v)
    let p (v : Phase) : ℝ := √(phaseForm ![v, slopeStructure (κ * ‖q.1.2‖) v])
    have h2 (v : Phase) : ‖fderiv ℝ flatPoint q v‖ ≤ √C * p v := by
      rw [← Real.sqrt_mul hC]
      exact Real.le_sqrt_of_sq_le (hCq q q.2.1.le q.2.2.le v)
    have h3 : a * (|B| * C) ≤ 1 / 10 := by
      have h4 := mul_le_mul_of_nonneg_right ha.2 (show 0 ≤ |B| * C + 1 by positivity)
      rw [mul_inv, inv_mul_cancel_right₀ (by positivity)] at h4
      linarith [ha.1]
    rw [hform', add_sub_cancel_left, abs_mul, abs_of_pos ha.1]
    calc a * |τ (flatPoint q) ![fderiv ℝ flatPoint q v, fderiv ℝ flatPoint q w]|
        ≤ a * (|B| * (√C * p v) * (√C * p w)) := by
          refine mul_le_mul_of_nonneg_left ((hB _ hmem _ (hT v) _ (hT w)).trans ?_) ha.1.le
          gcongr
          exacts [le_abs_self B, h2 v, h2 w]
      _ = a * (|B| * C) * p v * p w := by
          linear_combination a * |B| * p v * p w * Real.mul_self_sqrt hC
      _ ≤ 1 / 10 * p v * p w := by gcongr
  · have hc : ψ ∘ j = i := funext hj
    have h1 (v : TangentSpace (𝓡 3) m) : mfderiv 𝓘(ℝ, Phase) 𝓘(ℝ, E) ψ (j m)
        (mfderiv (𝓡 3) 𝓘(ℝ, Phase) j m v) = mfderiv (𝓡 3) 𝓘(ℝ, E) i m v := by
      rw [← hc, mfderiv_comp m (hψs.mdifferentiableAt (by simp))
        (hj1.contMDiff.mdifferentiableAt (by simp))]
      rfl
    rw [hform, h1, h1]
    exact (congrArg (fun x => σ.toFun x (![mfderiv (𝓡 3) 𝓘(ℝ, E) i m v,
      mfderiv (𝓡 3) 𝓘(ℝ, E) i m w] : Fin 2 → E)) (hj m)).trans (hL.2.2 m v w)
  · exact fun q q' hq => Subtype.ext (hinj (h0 q) (h0 q') hq)
  · exact fun m => Orientation.preservesAt_id _ m
  · refine fun c => iff_of_eq (congrArg closes (ContinuousMap.ext fun z => ?_))
    refine OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun k => ?_
    refine Eq.trans ?_ (OrientedFrameBundle.vec_pushMap
      (hf := fun m => Orientation.preservesAt_id _ m) (hc := contMDiff_id) (h := rfl) (c z) k).symm
    rw [mfderiv_id]
    rfl
  · refine he.isImmersion.injective_mfderiv (by simp) (ψ q) ((hd q _).trans ?_)
    exact (hJ q ⟨q.2.1.le, q.2.2.le⟩ (ψ q) (hψe q) v _ (hd q v)).symm
  · exact Subtype.ext (injOn_flatPoint (h0 _) (h0 q) (by rw [← hψe, ← hψe, hj, hq]))

end BareCurves
