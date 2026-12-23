/-
Convergence and smoothness of the forms of the boundary faces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.FaceFactors
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Sectors
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Integral.Frame

/-!
# The boundary faces are smooth

For the forms of a gauge fixing the integrals of the boundary faces converge and their forms are
smooth on their part of the boundary, and likewise for edges which carry forms of their own, of
any degree.  Near a point the fibre integral is read in the chart of `M` there; the change of
chart costs the sign of its Jacobian, which the orientation signs compensate up to a locally
constant factor.

## Main definitions

* `BVBFV.variedFaceForm`: the form of a boundary face with given forms on the edges.

## Main results

* `BVBFV.exists_faceIntegral`: the fibre integral of a boundary face in a chart.
* `BVBFV.variedFaceForm_mem_sideForms`: its form is smooth on the part.
* `BVBFV.boundaryFacesAreSmooth_gaugeData`: the boundary faces of a BF-like theory are smooth.
-/

open Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k' : ℕ} {P : PolarisedManifold n}

/-- The differential of the boundary coordinates in the chart at `y₀`. -/
theorem fderiv_boundaryCoord_symm {y₀ y₁ : P.N} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) y₀).target)
    (hy : P.incl ((extChartAt (𝓡 n) y₀).symm z) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl y₁)).source) :
    fderiv ℝ (boundaryCoord P y₁ ∘ (extChartAt (𝓡 n) y₀).symm) z =
      (boundaryFrame P y₁ ((extChartAt (𝓡 n) y₀).symm z)).comp
        (tangentCoordChange (𝓡 n) y₀ ((extChartAt (𝓡 n) y₀).symm z)
          ((extChartAt (𝓡 n) y₀).symm z)) := by
  have hs := mfderiv_eq_of_eventuallyEq (I := 𝓡 n) (x₀ := y₀)
    (f := (extChartAt (𝓡 n) y₀).symm) (g := id) differentiableAt_id
    ((isOpen_extChartAt_target y₀).mem_nhds hz) EventuallyEq.rfl
  rw [fderiv_id, ContinuousLinearMap.comp_id] at hs
  have h := mfderiv_comp z ((contMDiffAt_boundaryCoord hy).mdifferentiableAt (by simp)) hs.1
  rw [mfderiv_eq_fderiv] at h
  rw [boundaryFrame, ← hs.2]
  exact h

/-- The orientation sign at `y` of the coordinates along the boundary from the chart at
`incl y₀`. -/
def collapseChartSign (oN : Manifold.Orientation (𝓡 n) P.N) (y₀ y : P.N) : ℝ :=
  SignType.sign (boundaryFrame P y₀ y).det * relativeSign oN y 1

/-- **The orientation sign of the coordinates along the boundary is locally constant.** -/
theorem eventually_collapseChartSign_eq (oN : Manifold.Orientation (𝓡 n) P.N) (y₀ : P.N) :
    ∀ᶠ y in 𝓝 y₀, collapseChartSign oN y₀ y = collapseChartSign oN y₀ y₀ := by
  set e := extChartAt (𝓡 n) y₀
  let fb := finBasis ℝ (EuclideanSpace ℝ (Fin n))
  let sb : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hsb : ⇑sb = fun a => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 := by
    funext a
    simp [sb]
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := fb.constr ℝ ⇑sb
  let D : P.N → ℝ := fun y => (fderiv ℝ (boundaryCoord P y₀ ∘ e.symm) (e y)).det
  have hA : ⇑A ∘ ⇑fb = ⇑sb := funext fun i => fb.constr_basis ℝ _ i
  have hA0 : LinearMap.det A ≠ 0 := by
    intro h0
    have h1 := fb.det_comp A fb
    rw [hA, Basis.det_self, mul_one, h0] at h1
    exact (fb.isUnit_det sb).ne_zero h1
  have hkey : ∀ y, y ∈ e.source →
      P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source → D y ≠ 0 ∧
      collapseChartSign oN y₀ y = SignType.sign (LinearMap.det A) * SignType.sign (D y) *
        Manifold.frameSign (oN.toFun y) (Manifold.chartFrame (𝓡 n) y₀ y) := by
    intro y hy hy'
    have hD : D y =
        (boundaryFrame P y₀ y).det * (tangentCoordChange (𝓡 n) y₀ y y).det := by
      have h := fderiv_boundaryCoord_symm (y₀ := y₀) (y₁ := y₀) (e.map_source hy)
        (by rwa [e.left_inv hy])
      rw [e.left_inv hy] at h
      have h' : fderiv ℝ (boundaryCoord P y₀ ∘ e.symm) (e y) =
          (boundaryFrame P y₀ y).comp (tangentCoordChange (𝓡 n) y₀ y y) := h
      simp only [D, h', ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp]
    have hT : (boundaryFrame P y₀ y).det ≠ 0 :=
      (LinearEquiv.ofBijective (boundaryFrame P y₀ y).toLinearMap
        (boundaryFrame_bijective hy')).isUnit_det'.ne_zero
    have hc := Manifold.det_tangentCoordChange_ne_zero (𝓡 n) (c := y₀) (x := y) hy
    refine ⟨hD ▸ mul_ne_zero hT hc, ?_⟩
    have : FiniteDimensional ℝ (TangentSpace (𝓡 n) y) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) y) := fb
    have h1 := Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 n) y) (oN.toFun y) b A hA0
    have h2 : Manifold.frameSign (oN.toFun y) (Manifold.chartFrame (𝓡 n) y₀ y) =
        SignType.sign (tangentCoordChange (𝓡 n) y₀ y y).det *
          Manifold.frameSign (oN.toFun y) b :=
      Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 n) y) (oN.toFun y) b _ hc
    have h3 : relativeSign oN y 1 =
        SignType.sign (LinearMap.det A) * Manifold.frameSign (oN.toFun y) b := by
      rw [relativeSign, pow_one, ← hsb, ← hA]
      exact h1
    have hsq : ((SignType.sign (tangentCoordChange (𝓡 n) y₀ y y).det : SignType) : ℝ) *
        SignType.sign (tangentCoordChange (𝓡 n) y₀ y y).det = 1 := by
      rcases lt_or_gt_of_ne hc with h | h
      · rw [sign_neg h]; simp
      · rw [sign_pos h]; simp
    rw [collapseChartSign, h3, h2, hD, sign_mul, SignType.coe_mul]
    linear_combination -(SignType.sign (LinearMap.det A) *
      SignType.sign (boundaryFrame P y₀ y).det * Manifold.frameSign (oN.toFun y) b : ℝ) * hsq
  have hcont : ContinuousAt D y₀ := by
    obtain ⟨hπ, -⟩ := contDiffAt_boundaryCoord_symm
      (mem_extChartAt_source (I := 𝓡∂ (n + 1)) (P.incl y₀))
    exact ContinuousLinearMap.continuous_det.continuousAt.comp
      (ContinuousAt.comp (g := fderiv ℝ (boundaryCoord P y₀ ∘ e.symm))
        (hπ.continuousAt_fderiv (by simp)) (continuousAt_extChartAt y₀))
  have h0 := hkey y₀ (mem_extChartAt_source y₀) (mem_extChartAt_source _)
  have hsign : ∀ᶠ y in 𝓝 y₀, SignType.sign (D y) = SignType.sign (D y₀) := by
    rcases lt_or_gt_of_ne h0.1 with h | h
    · filter_upwards [hcont.eventually_lt continuousAt_const h] with y hy
      rw [sign_neg hy, sign_neg h]
    · filter_upwards [continuousAt_const.eventually_lt hcont h] with y hy
      rw [sign_pos hy, sign_pos h]
  filter_upwards [hsign, extChartAt_source_mem_nhds (I := 𝓡 n) y₀,
    P.smooth_incl.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡∂ (n + 1)) (P.incl y₀)),
    Manifold.frameSign_chartFrame_eventuallyEq (M := P.N) (𝓡 n) oN (c := y₀) (x₀ := y₀)
      (mem_extChartAt_source y₀)]
    with y hs hy hy' hf
  rw [(hkey y hy hy').2, h0.2, hs, hf]

variable {ι : Type} {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}
  {τ : Fin (k' + 1) → V.Monomial} {S : List (G.variables ι).Point}
  {η : HalfEdge V G τ S → Σ q, P.PairForm q}
  {Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)}

open Classical in
/-- The form of a boundary face with given forms on the edges, in a given degree: the integral
over the relative positions of the limit of the integrand, with their orientation sign, and zero
off the part. -/
def variedFaceForm (η : HalfEdge V G τ S → Σ q, P.PairForm q)
    (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (oN : Manifold.Orientation (𝓡 n) P.N)
    (inA : Bool) (q : ℕ) : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ := fun y =>
  if y ∈ (bif inA then G.aPart else G.aPartᶜ) then
    show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
    formOfValues fun v => relativeSign oN y (k' + boundaryCount G S) *
      ∫ u in relativeDomain (boundaryCount G S),
        limUnder (𝓝[>] 0) fun t => faceIntegrandWith η Pj y v t u
  else 0

/-- The map with given values. -/
theorem formOfValues_eq {d q : ℕ} {f : (Fin q → EuclideanSpace ℝ (Fin d)) → ℝ}
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin q]→L[ℝ] ℝ) (h : ∀ v, α v = f v) :
    formOfValues f = α := by
  have he : ∃ β : EuclideanSpace ℝ (Fin d) [⋀^Fin q]→L[ℝ] ℝ, ∀ v, β v = f v := ⟨α, h⟩
  rw [formOfValues, dif_pos he]
  ext v
  exact (he.choose_spec v).trans (h v).symm

section Graph

variable {Γ : FaceGraph k' (boundaryCount G S) P} {pos : Γ.Index → Option (Fin S.length)}
  (hincl : G.incl = P.incl)
  (hΓ : ∀ x yb, internalFactorsWith η Pj x yb =
    Γ.indexList.map fun j => (⟨Γ.degree j, Γ.factorValue G.incl x yb j⟩, pos j))

include hincl hΓ

/-- **The fibre integral of a boundary face in a chart.** -/
theorem exists_faceIntegral (y₀ : P.N) (q : ℕ) :
    ∃ W, IsOpen W ∧ boundaryCoord P y₀ y₀ ∈ W ∧
      ∃ J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ J W ∧ ∀ y, P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source →
          boundaryCoord P y₀ y ∈ W → ∀ v : Fin q → EuclideanSpace ℝ (Fin n),
            (∀ u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G S), ∃ c, Tendsto
              (fun t => faceIntegrandWith η Pj y v t u) (𝓝[>] 0) (𝓝 c)) ∧
            IntegrableOn
              (fun u => limUnder (𝓝[>] 0) fun t => faceIntegrandWith η Pj y v t u)
              (relativeDomain (boundaryCount G S)) ∧
            ∫ u in relativeDomain (boundaryCount G S),
                limUnder (𝓝[>] 0) (fun t => faceIntegrandWith η Pj y v t u) =
              (SignType.sign (boundaryFrame P y₀ y).det : ℝ) ^ (k' + boundaryCount G S) *
                J (boundaryCoord P y₀ y) fun i => boundaryFrame P y₀ y (v i) := by
  choose F hF using fun e => (Γ.smooth_eta e).2 (P.incl y₀)
  obtain ⟨fr, hfr⟩ := exists_basis_eq_relativeFrame n k' (boundaryCount G S)
  have hm : MeasurableSet (relativeDomain (n := n) (k' := k') (boundaryCount G S)) :=
    isOpen_relativeDomain.measurableSet
  obtain ⟨W, hW, hW₀, -, J, hJ, hJ'⟩ := Γ.exists_fibreIntegral (F := F) hF
    (boundaryCoord_mem_range (mem_extChartAt_source _) : boundaryCoord P y₀ y₀ ∈ _) q fr hm
    fun z hz => ⟨hz.1, fun e => pointPosition_ne_of_mem_relativeDomain hz (Γ.edge_ne e)⟩
  refine ⟨W, hW, hW₀, J, hJ, fun y hy hyW v => ?_⟩
  set κ := collapseHeight P y₀ y
  set T := boundaryFrame P y₀ y
  set q₀ := collapseDrift P y₀ y
  have hlim := fun u (hu : u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G S)) =>
    tendsto_faceIntegrandWith hincl Γ hΓ hy hF hu hfr v
  have hκ : 0 < κ := collapseHeight_pos hy
  have hT : T.det ≠ 0 := (LinearEquiv.ofBijective T.toLinearMap
    (boundaryFrame_bijective hy)).isUnit_det'.ne_zero
  have hdet : (κ⁻¹ • T).det = κ⁻¹ ^ n * T.det := by
    simp [ContinuousLinearMap.det, LinearMap.det_smul]
  have hκT : (κ⁻¹ • T).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ (inv_pos.2 hκ).ne') hT
  obtain ⟨hint, hval⟩ := hJ' _ hyW fun i => T (v i)
  obtain ⟨hint', hval'⟩ := integral_comp_relativeAffine hκT q₀ hint
  refine ⟨fun u hu => ⟨_, hlim u hu⟩,
    (Integrable.const_mul hint' _).congr ((ae_restrict_iff' hm).2
      (.of_forall fun u hu => (hlim u hu).limUnder_eq.symm)), ?_⟩
  rw [setIntegral_congr_fun hm fun u hu => (hlim u hu).limUnder_eq]
  refine hval'.trans ?_
  rw [← hval, det_relativeLinear, hdet]
  congr 1
  have hpos : ∀ j, ((SignType.sign ((κ⁻¹ ^ n * T.det) ^ j) : SignType) : ℝ) =
      (SignType.sign T.det : ℝ) ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, sign_mul, SignType.coe_mul, ih, pow_succ, sign_mul,
        sign_pos (pow_pos (inv_pos.2 hκ) n), one_mul]
  exact hpos _

/-- The values of the form of a boundary face at a point of the part. -/
theorem variedFaceForm_apply_of_faceGraph (oN : Manifold.Orientation (𝓡 n) P.N) {inA : Bool}
    {y : P.N} (hy : y ∈ bif inA then G.aPart else G.aPartᶜ) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin n)) :
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from variedFaceForm η Pj oN inA q y) v =
      relativeSign oN y (k' + boundaryCount G S) *
        ∫ u in relativeDomain (boundaryCount G S),
          limUnder (𝓝[>] 0) fun t => faceIntegrandWith η Pj y v t u := by
  obtain ⟨W, -, hW₀, J, -, hJ⟩ := exists_faceIntegral hincl hΓ y q
  set T := boundaryFrame P y y
  let α : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ :=
    (relativeSign oN y (k' + boundaryCount G S) *
      (SignType.sign T.det : ℝ) ^ (k' + boundaryCount G S)) •
      (J (boundaryCoord P y y)).compContinuousLinearMap T
  have hα : ∀ w, α w = relativeSign oN y (k' + boundaryCount G S) *
      ∫ u in relativeDomain (boundaryCount G S),
        limUnder (𝓝[>] 0) fun t => faceIntegrandWith η Pj y w t u := fun w => by
    rw [(hJ y (mem_extChartAt_source _) hW₀ w).2.2, ← mul_assoc]
    rfl
  have h : (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
      variedFaceForm η Pj oN inA q y) = α :=
    (if_pos hy).trans (formOfValues_eq α hα)
  rw [h, hα]

/-- **The form of a boundary face with given forms on the edges is smooth on its part.** -/
theorem variedFaceForm_mem_sideForms_of_faceGraph (oN : Manifold.Orientation (𝓡 n) P.N)
    (inA : Bool) (hpart : IsClopen G.aPart) (q : ℕ) :
    variedFaceForm η Pj oN inA q ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) q := by
  set part : Set P.N := bif inA then G.aPart else G.aPartᶜ with hdef
  have hp : IsClopen part := by cases inA <;> simp [hdef, hpart, hpart.compl]
  refine ⟨Manifold.isSmoothForm_of_forall_contDiffWithinAt fun y₀ => ?_, fun y hy => if_neg hy⟩
  set e := extChartAt (𝓡 n) y₀
  refine ContDiffAt.contDiffWithinAt ?_
  have hsymm : Tendsto e.symm (𝓝 (e y₀)) (𝓝 y₀) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡 n) y₀).tendsto
    rwa [extChartAt_to_inv] at h
  by_cases hy₀ : y₀ ∈ part
  · obtain ⟨W, hW, hW₀, J, hJ, hval⟩ := exists_faceIntegral hincl hΓ y₀ q
    obtain ⟨hπ, -⟩ := contDiffAt_boundaryCoord_symm
      (mem_extChartAt_source (I := 𝓡∂ (n + 1)) (P.incl y₀))
    set π := boundaryCoord P y₀ ∘ e.symm
    set j := k' + boundaryCount G S
    set c : ℝ := collapseChartSign oN y₀ y₀ ^ j
    have hev : ∀ᶠ z in 𝓝 (e y₀), Manifold.formInChartB (𝓡 n) y₀
        (variedFaceForm η Pj oN inA q) z =
          c • (J (π z)).compContinuousLinearMap (fderiv ℝ π z) := by
      filter_upwards [hsymm.eventually (eventually_collapseChartSign_eq oN y₀),
        (isOpen_extChartAt_target y₀).mem_nhds (mem_extChartAt_target y₀),
        hsymm.eventually (hp.isOpen.mem_nhds hy₀),
        hsymm.eventually (P.smooth_incl.continuous.continuousAt.preimage_mem_nhds
          (extChartAt_source_mem_nhds (I := 𝓡∂ (n + 1)) (P.incl y₀))),
        hπ.continuousAt.preimage_mem_nhds (hW.mem_nhds (by
          simpa [π, e] using hW₀))] with z hs hz hzp hzs hzW
      have hform : variedFaceForm η Pj oN inA q (e.symm z) =
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
            c • (J (π z)).compContinuousLinearMap (boundaryFrame P y₀ (e.symm z))) := by
        refine (if_pos hzp).trans (formOfValues_eq _ fun v => ?_)
        rw [(hval _ hzs hzW v).2.2, ContinuousAlternatingMap.smul_apply]
        simp only [c]
        rw [← hs]
        simp only [collapseChartSign, mul_pow, relativeSign, pow_one, smul_eq_mul]
        change (_ * _) * J (π z) (fun i => boundaryFrame P y₀ (e.symm z) (v i)) = _
        simp only [π, j, Function.comp_apply]
        ring
      rw [fderiv_boundaryCoord_symm hz hzs]
      change (variedFaceForm η Pj oN inA q (e.symm z)).compContinuousLinearMap _ = _
      rw [hform]
      rfl
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContDiffAt ℝ ∞ (J ∘ π) (e y₀) :=
      (hJ.contDiffAt (hW.mem_nhds (by simpa [π, e] using hW₀))).comp (e y₀) hπ
    exact (Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp (e y₀)
      (h1.prodMk (hπ.fderiv_right (by simp)))).const_smul c
  · refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := 0)) ?_
    filter_upwards [hsymm.eventually (hp.isClosed.isOpen_compl.mem_nhds hy₀)] with z hz
    change (variedFaceForm η Pj oN inA q (e.symm z)).compContinuousLinearMap _ = 0
    rw [show variedFaceForm η Pj oN inA q (e.symm z) = 0 from if_neg hz]
    rfl

end Graph

section Varied

variable (hincl : G.incl = P.incl) (hη : ∀ h, IsSmoothOnTwoPoints P (η h).2) {inA : Bool}
  (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
  (hPj : IsJoining V G τ S Pj)

include hincl hη hS hPj

/-- **The integrals of a boundary face with given forms on the edges converge.** -/
theorem faceIntegrandWith_converges (y : P.N) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin n)) :
    (∀ u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G S), ∃ c, Tendsto
      (fun t => faceIntegrandWith η Pj y v t u) (𝓝[>] 0) (𝓝 c)) ∧
    IntegrableOn (fun u => limUnder (𝓝[>] 0) fun t => faceIntegrandWith η Pj y v t u)
      (relativeDomain (boundaryCount G S)) := by
  obtain ⟨Γ, pos, hΓ⟩ := exists_faceGraph hη hS hPj
  obtain ⟨W, -, hW₀, J, -, hJ⟩ := exists_faceIntegral hincl hΓ y q
  exact ⟨(hJ y (mem_extChartAt_source _) hW₀ v).1, (hJ y (mem_extChartAt_source _) hW₀ v).2.1⟩

/-- The values of the form of a boundary face at a point of the part. -/
theorem variedFaceForm_apply (oN : Manifold.Orientation (𝓡 n) P.N) {y : P.N}
    (hy : y ∈ bif inA then G.aPart else G.aPartᶜ) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin n)) :
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from variedFaceForm η Pj oN inA q y) v =
      relativeSign oN y (k' + boundaryCount G S) *
        ∫ u in relativeDomain (boundaryCount G S),
          limUnder (𝓝[>] 0) fun t => faceIntegrandWith η Pj y v t u := by
  obtain ⟨Γ, pos, hΓ⟩ := exists_faceGraph hη hS hPj
  exact variedFaceForm_apply_of_faceGraph hincl hΓ oN hy v

/-- **The forms of the boundary faces with given forms on the edges are smooth on the part.** -/
theorem variedFaceForm_mem_sideForms (oN : Manifold.Orientation (𝓡 n) P.N)
    (hpart : IsClopen G.aPart) (q : ℕ) :
    variedFaceForm η Pj oN inA q ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) q := by
  obtain ⟨Γ, pos, hΓ⟩ := exists_faceGraph hη hS hPj
  exact variedFaceForm_mem_sideForms_of_faceGraph hincl hΓ oN inA hpart q

end Varied

section Propagator

variable {Γ : FaceGraph k' (boundaryCount G S) P} {pos : Γ.Index → Option (Fin S.length)}
  (hincl : G.incl = P.incl)
  (hΓ : ∀ x yb, internalFactorsWith (fun _ => ⟨n, G.eta⟩) Pj x yb =
    Γ.indexList.map fun j => (⟨Γ.degree j, Γ.factorValue G.incl x yb j⟩, pos j))

include hΓ

/-- The Koszul sign of the internal parameters does not depend on the point. -/
theorem internalParity_eq (y y' : P.N) :
    internalParity V G S τ Pj y = internalParity V G S τ Pj y' := by
  rw [internalParity, internalParity, ← internalFactorsWith_eta, ← internalFactorsWith_eta,
    hΓ, hΓ]
  exact (parameterSign_map Γ.indexList Γ.degree pos _ 0).trans
    (parameterSign_map Γ.indexList Γ.degree pos _ 0).symm

include hincl

/-- The integrals of a boundary face converge. -/
theorem boundaryFaceConverges_of_faceGraph : BoundaryFaceConverges V G S τ Pj := by
  intro y q v
  obtain ⟨W, -, hW₀, J, -, hJ⟩ := exists_faceIntegral hincl hΓ y q
  obtain ⟨h1, h2, -⟩ := hJ y (mem_extChartAt_source _) hW₀ v
  simp only [faceIntegrandWith_eta] at h1 h2
  exact ⟨(ae_restrict_iff' isOpen_relativeDomain.measurableSet).2 (.of_forall h1), h2⟩

/-- The form of a boundary face is, up to a constant sign, that with the propagator on every
edge. -/
theorem boundaryFaceForm_eq (oN : Manifold.Orientation (𝓡 n) P.N) (inA : Bool) (y y₁ : P.N) :
    boundaryFaceForm V G S τ Pj oN inA y =
      (if k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S Pj then
        (((sortingSign (actionOrder V G τ S (collapsedRank V G τ S Pj HalfEdge.position)) *
          internalParity V G S τ Pj y₁ : ℤˣ) : ℤ) : ℝ) else 0) •
        variedFaceForm (fun _ => ⟨n, G.eta⟩) Pj oN inA (boundaryFaceDegree V G S τ Pj) y := by
  by_cases hdim : k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S Pj
  · rw [if_pos hdim]
    by_cases hy : y ∈ bif inA then G.aPart else G.aPartᶜ
    · refine (if_pos ⟨hy, hdim⟩).trans (formOfValues_eq _ fun v => ?_)
      change _ * (show EuclideanSpace ℝ (Fin n) [⋀^Fin _]→L[ℝ] ℝ from
        variedFaceForm (fun _ => ⟨n, G.eta⟩) Pj oN inA _ y) v = _
      rw [variedFaceForm_apply_of_faceGraph hincl hΓ oN hy v, internalParity_eq hΓ y y₁,
        ← mul_assoc]
      simp only [faceIntegrandWith_eta]
    · rw [show boundaryFaceForm V G S τ Pj oN inA y = 0 from if_neg fun h => hy h.1,
        show variedFaceForm (fun _ => ⟨n, G.eta⟩) Pj oN inA _ y = 0 from if_neg hy, smul_zero]
  · rw [if_neg hdim, zero_smul]
    exact if_neg fun h => hdim h.2

end Propagator

/-- **The boundary faces are smooth** for a smooth propagator. -/
theorem boundaryFacesAreSmooth_of_isSmoothOnTwoPoints (V : Interaction n P.M ι)
    (hincl : G.incl = P.incl) (hη : IsSmoothOnTwoPoints P G.eta) (hpart : IsClopen G.aPart)
    (oN : Manifold.Orientation (𝓡 n) P.N) : BoundaryFacesAreSmooth V G oN := by
  intro inA k' τ S Pj hS hPj
  obtain ⟨Γ, pos, hΓ⟩ := exists_faceGraph (η := fun _ => ⟨n, G.eta⟩) (fun _ => hη) hS hPj.1
  refine ⟨boundaryFaceConverges_of_faceGraph hincl hΓ, ?_⟩
  rcases isEmpty_or_nonempty P.N with hN | ⟨⟨y₁⟩⟩
  · exact ⟨Manifold.isSmoothForm_of_forall_contDiffWithinAt fun y => isEmptyElim y,
      fun y => isEmptyElim y⟩
  · rw [funext fun y => boundaryFaceForm_eq hincl hΓ oN inA y y₁]
    exact Submodule.smul_mem _ _
      (variedFaceForm_mem_sideForms_of_faceGraph hincl hΓ oN inA hpart _)

/-- **The boundary faces of a BF-like theory are smooth**: for the forms given by a gauge fixing
the face integrals converge and the forms of the faces are smooth. -/
theorem boundaryFacesAreSmooth_gaugeData (P : PolarisedManifold n) {ι : Type}
    (V : Interaction n P.M ι) (gf : GaugeFixing P) (c : ResidualBases gf) :
    BoundaryFacesAreSmooth V c.gaugeData P.boundaryOrientation :=
  boundaryFacesAreSmooth_of_isSmoothOnTwoPoints V rfl gf.isPropagator.1 P.isClopen_aPart _

end BVBFV
