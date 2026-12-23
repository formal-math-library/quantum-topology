/-
Coordinates on the planar disc, with the clockwise orientation.
-/
import Canon.DefectTQFT.FRS.WorldSheet
import Canon.Lemmas.DefectTQFT.FRS.RimPath
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The flat disc

The planar disc, read in the plane through complex conjugation, so that its orientation becomes
the clockwise one; the inverse of these coordinates on the closed unit disc, smooth up to the
circle; positive pairs and positive boundary vectors in these coordinates.

## Main definitions

* `DefectTQFT.FlatDisc.flatCoord`: the coordinates.
* `DefectTQFT.FlatDisc.flatPt`: their inverse.

## Main results

* `DefectTQFT.FlatDisc.isPositivePair_iff`: positive pairs turn clockwise.
* `DefectTQFT.FlatDisc.isBoundaryPositive_iff`: positive boundary vectors run anticlockwise.
-/

open BordismB Set Filter Module
open scoped Manifold ContDiff Topology
open DefectTQFT.FRS

noncomputable section

namespace DefectTQFT.FlatDisc

/-- The planar disc. -/
abbrev Carrier : Type := planarDisc.carrier

/-- The closed unit disc of the plane. -/
def disc : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- The conjugate of a point of the plane, as a complex number. -/
def toComplex : (ℝ × ℝ) →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The conjugate of a complex number, as a point of the plane. -/
def ofComplex : ℂ →L[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)

theorem ofComplex_apply (z : ℂ) : ofComplex z = (z.re, -z.im) := rfl

theorem toComplex_re (p : ℝ × ℝ) : (toComplex p).re = p.1 := by simp [toComplex]

theorem toComplex_im (p : ℝ × ℝ) : (toComplex p).im = -p.2 := by simp [toComplex]

theorem ofComplex_toComplex (p : ℝ × ℝ) : ofComplex (toComplex p) = p := by
  simp [ofComplex_apply, toComplex_re, toComplex_im]

theorem toComplex_ofComplex (z : ℂ) : toComplex (ofComplex z) = z :=
  Complex.ext (by simp [toComplex_re, ofComplex_apply]) (by simp [toComplex_im, ofComplex_apply])

theorem norm_toComplex_sq (p : ℝ × ℝ) : ‖toComplex p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, toComplex_re, toComplex_im]
  ring

theorem toComplex_mem_range {p : ℝ × ℝ} (hp : p ∈ disc) : toComplex p ∈ range planarDiscVal := by
  rw [range_planarDiscVal, mem_closedBall_zero_iff]
  have h := norm_toComplex_sq p
  have h' : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
  nlinarith [norm_nonneg (toComplex p)]

/-- The coordinates of a point of the disc. -/
def flatCoord (x : Carrier) : ℝ × ℝ :=
  ofComplex (planarDiscVal x)

instance : Nonempty Carrier :=
  ⟨planarDisc.outCollar (Manifold.halfLineMk 0, (1 : Circle))⟩

/-- The point with the given coordinates, if they lie in the disc. -/
def flatPt (p : ℝ × ℝ) : Carrier :=
  Function.invFun planarDiscVal (toComplex p)

theorem val_flatPt {p : ℝ × ℝ} (hp : p ∈ disc) : planarDiscVal (flatPt p) = toComplex p :=
  Function.invFun_eq (toComplex_mem_range hp)

theorem flatCoord_flatPt {p : ℝ × ℝ} (hp : p ∈ disc) : flatCoord (flatPt p) = p := by
  rw [flatCoord, val_flatPt hp, ofComplex_toComplex]

theorem flatCoord_mem (x : Carrier) : flatCoord x ∈ disc := by
  have h : planarDiscVal x ∈ Metric.closedBall (0 : ℂ) 1 :=
    range_planarDiscVal ▸ mem_range_self x
  rw [mem_closedBall_zero_iff] at h
  have h2 := norm_toComplex_sq (flatCoord x)
  rw [flatCoord, toComplex_ofComplex] at h2
  show (flatCoord x).1 ^ 2 + (flatCoord x).2 ^ 2 ≤ 1
  rw [flatCoord, ← h2]
  exact pow_le_one₀ (norm_nonneg _) h

theorem flatPt_flatCoord (x : Carrier) : flatPt (flatCoord x) = x := by
  rw [flatPt, flatCoord, toComplex_ofComplex]
  exact Function.leftInverse_invFun injective_planarDiscVal x

theorem range_flatCoord : range flatCoord = disc :=
  Subset.antisymm (range_subset_iff.2 flatCoord_mem) fun p hp => ⟨_, flatCoord_flatPt hp⟩

theorem flatCoord_injective : Function.Injective flatCoord := fun x y h => by
  rw [← flatPt_flatCoord x, h, flatPt_flatCoord]

theorem contMDiff_flatCoord : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ flatCoord :=
  ofComplex.contMDiff.comp contMDiff_planarDiscVal

/-- The collar starts at the circle. -/
theorem val_rim (z : Circle) :
    planarDiscVal (planarDisc.outCollar (Manifold.halfLineMk 0, z)) = (z : ℂ) :=
  (planarDiscVal_outCollar _).trans (by simp [Manifold.halfLineMk])

/-- The boundary is the circle. -/
theorem mem_boundary_iff (x : Carrier) :
    x ∈ (𝓡∂ 2).boundary Carrier ↔ (flatCoord x).1 ^ 2 + (flatCoord x).2 ^ 2 = 1 := by
  have hn := norm_toComplex_sq (flatCoord x)
  rw [flatCoord, toComplex_ofComplex] at hn
  rw [flatCoord, ← hn]
  constructor
  · intro hx
    obtain ⟨z, rfl⟩ := exists_of_mem_boundary hx
    exact (congrArg (fun w : ℂ => ‖w‖ ^ 2) (val_rim z)).trans
      ((congrArg (· ^ 2) (Circle.norm_coe z)).trans (one_pow 2))
  · intro h
    have h1 : ‖planarDiscVal x‖ = 1 := by
      nlinarith [norm_nonneg (planarDiscVal x)]
    have hx : x = planarDisc.outCollar (Manifold.halfLineMk 0,
        (⟨planarDiscVal x, mem_sphere_zero_iff_norm.2 h1⟩ : Circle)) :=
      injective_planarDiscVal
        (val_rim (⟨planarDiscVal x, mem_sphere_zero_iff_norm.2 h1⟩ : Circle)).symm
    rw [hx, planarDisc.boundary_eq]
    exact Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩

theorem mem_interior_iff (x : Carrier) :
    x ∈ (𝓡∂ 2).interior Carrier ↔ (flatCoord x).1 ^ 2 + (flatCoord x).2 ^ 2 < 1 := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_iff]
  exact ⟨fun h => lt_of_le_of_ne (flatCoord_mem x) h, fun h => h.ne⟩

/-- The inverse of the coordinates is smooth up to the circle. -/
theorem contMDiffOn_flatPt : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ flatPt disc := by
  intro p hp
  rcases (show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from hp).lt_or_eq with h | h
  · refine (contMDiffAt_of_planarDiscVal_comp 𝓘(ℝ, ℝ × ℝ) flatPt p ?_).contMDiffWithinAt
    refine toComplex.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (show p ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1} from h)] with q hq
    exact val_flatPt (le_of_lt (show q.1 ^ 2 + q.2 ^ 2 < 1 from hq))
  · obtain ⟨z, hz⟩ := exists_of_mem_boundary
      ((mem_boundary_iff _).2 ((flatCoord_flatPt hp).symm ▸ h))
    obtain ⟨φ, hφ, -, hφc⟩ := (PlanarDomain.isPlanarCollar_outerCollar
      PlanarDomain.noRadius_pos PlanarDomain.noCentre_lt).2.2 (Manifold.halfLineMk 0, z)
    have hval : toComplex p = ((PlanarDomain.outerCollar PlanarDomain.noRadius_pos
        PlanarDomain.noCentre_lt (Manifold.halfLineMk 0, z)) : ℂ) :=
      (val_flatPt hp).symm.trans (congrArg planarDiscVal hz)
    have hS : ∀ q ∈ disc, toComplex q ∈ PlanarDomain.discRegion := fun q hq => by
      rw [PlanarDomain.discRegion_eq, ← range_planarDiscVal]
      exact toComplex_mem_range hq
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞ (φ ∘ toComplex) disc p :=
      (hval ▸ hφ).comp p toComplex.contMDiff.contMDiffAt.contMDiffWithinAt hS
    refine ((planarDisc.isLocalDiffeomorph_outCollar.contMDiff _).comp_contMDiffWithinAt p
      h1).congr_of_eventuallyEq ?_ ?_
    · have htend : Tendsto toComplex (𝓝[disc] p) (𝓝[PlanarDomain.discRegion] (toComplex p)) :=
        tendsto_nhdsWithin_iff.2 ⟨toComplex.continuous.continuousAt.continuousWithinAt,
          eventually_mem_nhdsWithin.mono hS⟩
      filter_upwards [htend.eventually (hval ▸ hφc), eventually_mem_nhdsWithin] with q hq hqd
      exact injective_planarDiscVal ((val_flatPt hqd).trans hq.symm)
    · exact injective_planarDiscVal ((val_flatPt hp).trans
        ((hval ▸ hφc).self_of_nhdsWithin (hS p hp)).symm)

/-- The differential of the coordinates. -/
def flatDeriv {x : Carrier} (v : TangentSpace (𝓡∂ 2) x) : ℝ × ℝ :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) flatCoord x v

theorem flatDeriv_eq {x : Carrier} (v : TangentSpace (𝓡∂ 2) x) :
    flatDeriv v = ofComplex (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) planarDiscVal x v) := by
  refine (mfderiv_comp_apply x ofComplex.differentiableAt.mdifferentiableAt
    (contMDiff_planarDiscVal.mdifferentiable (by simp) x) v).trans ?_
  rw [mfderiv_eq_fderiv, ofComplex.fderiv]
  rfl

theorem flatDeriv_smul {x : Carrier} (c : ℝ) (v : TangentSpace (𝓡∂ 2) x) :
    flatDeriv (c • v) = c • flatDeriv v :=
  map_smul _ c v

/-- A pair is positive exactly when it turns clockwise in the coordinates. -/
theorem isPositivePair_iff {x : Carrier} (u v : TangentSpace (𝓡∂ 2) x) :
    IsPositivePair planarDisc.orientation x u v ↔
      (flatDeriv u).1 * (flatDeriv v).2 - (flatDeriv u).2 * (flatDeriv v).1 < 0 := by
  obtain ⟨L, hL, ho⟩ := preserves_planarDiscVal x
  let L' : TangentSpace (𝓡∂ 2) x ≃ₗ[ℝ] ℂ := L
  have hL' : ∀ w, L' w = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) planarDiscVal x w := hL
  let s : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ ℂ :=
    Complex.basisOneI.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hc : (s.map L'.symm).orientation = planarDisc.orientation.toFun x := by
    have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ ℂ := by
      rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex]
    have hs : s.orientation =
        Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) L'
          (planarDisc.orientation.toFun x) := by
      have hco : PlanarDomain.complexOrientation =
          (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation := by
        rw [Basis.orientation_reindex]
        rfl
      refine (Orientation.reindex ℝ ℂ (finCongr h2)).injective (Eq.trans ?_ ho.symm)
      refine Eq.trans ?_ hco.symm
      rw [← Basis.orientation_reindex]
      congr 1
      apply Basis.eq_of_apply_eq
      intro i
      simp [s]
    rw [Basis.orientation_map, hs, ← Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _
  show (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) x), _) ↔ _
  rw [exists_basis_iff_det (s.map L'.symm) hc, Basis.det_map]
  obtain ⟨du, hdu⟩ : ∃ du : ℂ, (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) planarDiscVal x u : ℂ) = du := ⟨_, rfl⟩
  obtain ⟨dv, hdv⟩ : ∃ dv : ℂ, (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) planarDiscVal x v : ℂ) = dv := ⟨_, rfl⟩
  have fu : flatDeriv u = (du.re, -du.im) := (flatDeriv_eq u).trans (congrArg ofComplex hdu)
  have fv : flatDeriv v = (dv.re, -dv.im) := (flatDeriv_eq v).trans (congrArg ofComplex hdv)
  have e : (L'.symm.symm ∘ fun i => ![u, v] (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i)) =
      fun i => ![du, dv]
        (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i) := by
    funext i
    simp only [Function.comp_apply, LinearEquiv.symm_symm]
    generalize Fin.cast finrank_euclideanSpace_fin i = j
    fin_cases j
    · exact (hL' u).trans hdu
    · exact (hL' v).trans hdv
  rw [e]
  simp only [s]
  rw [Basis.det_reindex, fu, fv, Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, Complex.coe_basisOneI_repr]
  constructor <;> intro h <;> linarith

theorem eq_zero_of_flatDeriv {x : Carrier} {v : TangentSpace (𝓡∂ 2) x} (h : flatDeriv v = 0) :
    v = 0 := by
  obtain ⟨L, hL, -⟩ := preserves_planarDiscVal x
  refine L.injective ?_
  rw [map_zero, hL]
  exact ((toComplex_ofComplex _).symm.trans
    (congrArg toComplex ((flatDeriv_eq v).symm.trans h))).trans (map_zero _)

/-- The disc and its open parts have unique derivatives. -/
theorem uniqueMDiffWithinAt_disc {p : ℝ × ℝ} (hp : p ∈ disc) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hpO : p ∈ O) : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (disc ∩ O) p := by
  refine uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (UniqueDiffWithinAt.inter ?_ (hO.mem_nhds hpO))
  have hconv : Convex ℝ disc := by
    intro a ha b hb s t hs ht hst
    have ha' : a.1 ^ 2 + a.2 ^ 2 ≤ 1 := ha
    have hb' : b.1 ^ 2 + b.2 ^ 2 ≤ 1 := hb
    obtain rfl : t = 1 - s := by linarith
    show (s • a + (1 - s) • b).1 ^ 2 + (s • a + (1 - s) • b).2 ^ 2 ≤ 1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a.1 - b.1)),
      mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a.2 - b.2)),
      mul_nonneg hs (sub_nonneg.2 ha'), mul_nonneg ht (sub_nonneg.2 hb')]
  refine (uniqueDiffOn_convex hconv ⟨0, ?_⟩) p hp
  refine mem_interior.2 ⟨{q | q.1 ^ 2 + q.2 ^ 2 < 1}, fun q hq => le_of_lt (a := q.1 ^ 2 + q.2 ^ 2) hq,
    isOpen_lt (by fun_prop) continuous_const, by simp⟩

/-- The coordinates undo the differential of their inverse. -/
theorem flatDeriv_mfderivWithin {p : ℝ × ℝ} (hp : p ∈ disc) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hpO : p ∈ O) (v : ℝ × ℝ) :
    flatDeriv (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (disc ∩ O) p v) = v := by
  have hu := uniqueMDiffWithinAt_disc hp hO hpO
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (disc ∩ O) p :=
    ((contMDiffOn_flatPt p hp).mono inter_subset_left).mdifferentiableWithinAt (by simp)
  have h := mfderiv_comp_mfderivWithin p (contMDiff_flatCoord.mdifferentiable (by simp) _) hd hu
  rw [mfderivWithin_congr (f := flatCoord ∘ flatPt) (f₁ := id)
    (fun q hq => (flatCoord_flatPt hq.1).symm) (flatCoord_flatPt hp).symm |>.symm,
    mfderivWithin_id hu] at h
  exact (DFunLike.congr_fun h v).symm

/-- The vectors at the point over `p` are positive when they turn clockwise. -/
theorem isPositivePair_flatPt {p : ℝ × ℝ} (hp : p ∈ disc) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hpO : p ∈ O) {v w : ℝ × ℝ} (h : v.1 * w.2 - v.2 * w.1 < 0) :
    IsPositivePair planarDisc.orientation (flatPt p)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (disc ∩ O) p v)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (disc ∩ O) p w) := by
  rw [isPositivePair_iff, flatDeriv_mfderivWithin hp hO hpO, flatDeriv_mfderivWithin hp hO hpO]
  exact h

/-- The coordinate `0` of the preferred chart grows into the disc. -/
theorem exists_inward {x : Carrier} (hx : x ∈ (𝓡∂ 2).boundary Carrier) :
    ∃ n : TangentSpace (𝓡∂ 2) x, 0 ≤ tangentCoord n 0 ∧ flatDeriv n = -flatCoord x := by
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ disc, flatPt p = x := ⟨_, flatCoord_mem x, flatPt_flatCoord x⟩
  rw [mem_boundary_iff, flatCoord_flatPt hp] at hx
  let γ : ℝ → ℝ × ℝ := fun t => p - t • p
  have hγd : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ disc := fun t ht => by
    show (p.1 - t * p.1) ^ 2 + (p.2 - t * p.2) ^ 2 ≤ 1
    nlinarith [ht.1, ht.2, mul_nonneg ht.1 (by linarith [ht.2] : (0 : ℝ) ≤ 2 - t)]
  have hγ : HasDerivAt γ (-p) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_sub p
  let n : TangentSpace (𝓡∂ 2) (flatPt p) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (disc ∩ univ) p (-p)
  refine ⟨n, ?_, (flatDeriv_mfderivWithin hp isOpen_univ trivial _).trans
    (congrArg _ (flatCoord_flatPt hp).symm)⟩
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) flatPt (disc ∩ univ) p :=
    ((contMDiffOn_flatPt p hp).mono inter_subset_left).mdifferentiableWithinAt (by simp)
  have hch := (mdifferentiableAt_extChartAt (I := 𝓡∂ 2)
    (mem_chart_source _ (flatPt p))).hasMFDerivAt
  have hproj := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    |>.hasMFDerivAt.comp (flatPt p) hch
  have hg := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    (hproj.comp_hasMFDerivWithinAt p hd.hasMFDerivWithinAt)
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) (disc ∩ univ) := fun t ht => ⟨hγd t ht, trivial⟩
  have hderiv := hg.comp_hasDerivWithinAt_of_eq (0 : ℝ) hγ.hasDerivWithinAt hmaps (by simp [γ])
  have h0 : extChartAt (𝓡∂ 2) (flatPt p) (flatPt p) 0 = 0 := by
    have hb : (𝓡∂ 2).IsBoundaryPoint (flatPt p) :=
      (mem_boundary_iff (flatPt p)).2 ((flatCoord_flatPt hp).symm ▸ hx)
    rw [ModelWithCorners.isBoundaryPoint_iff,
      frontier_range_modelWithCornersEuclideanHalfSpace] at hb
    exact hb.symm
  have hnn : ∀ y : Carrier, 0 ≤ extChartAt (𝓡∂ 2) (flatPt p) y 0 := fun y =>
    (chartAt (EuclideanHalfSpace 2) (flatPt p) y).2
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioc (0 : ℝ) 1) (by simp)).1
    (hderiv.mono Ioc_subset_Icc_self)
  have hne : (𝓝[Ioc (0 : ℝ) 1] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    infer_instance
  refine le_of_le_of_eq (ge_of_tendsto hlim ?_) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field]
    refine div_nonneg (sub_nonneg.2 (le_of_eq_of_le ?_ (hnn _))) (by linarith [ht.1])
    simpa [γ] using h0
  · rw [mfderiv_extChartAt_self]
    rfl

theorem flatCoord_rimPath (t : ℝ) : flatCoord (rimPath t) = (Real.cos t, -Real.sin t) := by
  refine (congrArg ofComplex (val_rim (Circle.exp t))).trans ?_
  simp [ofComplex_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- In the coordinates the rim runs clockwise. -/
theorem flatDeriv_rimVel (t : ℝ) :
    flatDeriv (x := rimPath t) (rimVel t) = (-Real.sin t, -Real.cos t) := by
  have h : HasDerivAt (fun r => flatCoord (rimPath r)) (-Real.sin t, -Real.cos t) t := by
    simp only [flatCoord_rimPath]
    exact (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t).fun_neg
  have hc := (contMDiff_flatCoord.mdifferentiable (by simp) (rimPath t)).hasMFDerivAt.comp t
    (hasMFDerivAt_rimPath t)
  have e := hasMFDerivAt_unique hc (hasMFDerivAt_iff_hasFDerivAt.2 h.hasFDerivAt)
  have e1 := DFunLike.congr_fun e (1 : ℝ)
  exact ((congrArg _ (one_smul ℝ (rimVel t)).symm).trans e1).trans (one_smul ℝ _)

/-- A tangent vector of the boundary is a multiple of the velocity of the rim. -/
theorem exists_eq_smul_rimVel {t : ℝ} {v : TangentSpace (𝓡∂ 2) (rimPath t)}
    (hv : tangentCoord v 0 = 0) : ∃ c : ℝ, flatDeriv v = c • (-Real.sin t, -Real.cos t) := by
  refine ⟨tangentCoord v 1 / rimVel t 1, ?_⟩
  have e : v = (tangentCoord v 1 / rimVel t 1) •
      (show TangentSpace (𝓡∂ 2) (rimPath t) from rimVel t) := by
    refine (show tangentCoord v = (tangentCoord v 1 / rimVel t 1) • rimVel t from
      PiLp.ext fun i => ?_)
    fin_cases i
    · simp [hv, rimVel_zero]
    · simp [rimVel_one_ne_zero t]
  conv_lhs => rw [e]
  rw [flatDeriv_smul]
  exact congrArg _ (flatDeriv_rimVel t)

theorem exists_rimPath {x : Carrier} (hx : x ∈ (𝓡∂ 2).boundary Carrier) : ∃ t, rimPath t = x := by
  obtain ⟨z, rfl⟩ := exists_of_mem_boundary hx
  exact ⟨Complex.arg z, by rw [rimPath, Circle.exp_arg]⟩

/-- A vector tangent to the circle is positive when it runs anticlockwise in the coordinates. -/
theorem isBoundaryPositive_iff {x : Carrier} (hx : x ∈ (𝓡∂ 2).boundary Carrier)
    {v : TangentSpace (𝓡∂ 2) x} (hv : tangentCoord v 0 = 0) :
    IsBoundaryPositive planarDisc.orientation x v ↔
      0 < (flatCoord x).1 * (flatDeriv v).2 - (flatCoord x).2 * (flatDeriv v).1 := by
  obtain ⟨n, hn, hnd⟩ := exists_inward hx
  obtain ⟨σ, hσ0, hσ⟩ := exists_sign_isPositivePair planarDisc.orientation x
  have hn' : 0 < tangentCoord n 0 := by
    refine hn.lt_of_ne fun h => ?_
    obtain ⟨t, rfl⟩ := exists_rimPath hx
    obtain ⟨c, hc⟩ := exists_eq_smul_rimVel h.symm
    rw [hnd, flatCoord_rimPath] at hc
    have e1 := congrArg Prod.fst hc
    have e2 := congrArg Prod.snd hc
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    have : Real.sin t ^ 2 + Real.cos t ^ 2 = 0 := by
      linear_combination Real.sin t * e2 - Real.cos t * e1
    linarith [Real.sin_sq_add_cos_sq t]
  have key : IsPositivePair planarDisc.orientation x n v ↔
      0 < (flatCoord x).1 * (flatDeriv v).2 - (flatCoord x).2 * (flatDeriv v).1 := by
    rw [isPositivePair_iff, hnd]
    simp only [Prod.fst_neg, Prod.snd_neg]
    constructor <;> intro h <;> linarith
  refine ⟨fun h => key.1 (h.2 n hn'), fun h => ⟨hv, fun m hm => ?_⟩⟩
  have h1 := (hσ n v).1 (key.2 h)
  rw [hσ]
  simp only [area, hv, mul_zero, sub_zero] at h1 ⊢
  have : 0 < σ * tangentCoord v 1 := by nlinarith
  nlinarith

end DefectTQFT.FlatDisc

end
