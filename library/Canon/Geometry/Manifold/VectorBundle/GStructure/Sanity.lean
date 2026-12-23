import Canon.Geometry.Manifold.VectorBundle.GStructure
import Canon.Geometry.Manifold.VectorBundle.TangentStructure
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

open Bundle

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- `tangentCoordMatrix` is the matrix of the tangent coordinate change. -/
private theorem tangentCoordMatrix_eq_toMatrix (i j : atlas H M) (y : M) :
    tangentCoordMatrix I M i j y =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        ((tangentBundleCore I M).coordChange i j y :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  ext r s
  simp only [tangentCoordMatrix, Matrix.of_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

/-- The tangent coordinate matrices compose. -/
private theorem tangentCoordMatrix_mul (i j k : atlas H M) (y : M) (hi : y ∈ i.1.source)
    (hj : y ∈ j.1.source) (hk : y ∈ k.1.source) :
    tangentCoordMatrix I M j k y * tangentCoordMatrix I M i j y = tangentCoordMatrix I M i k y := by
  rw [tangentCoordMatrix_eq_toMatrix, tangentCoordMatrix_eq_toMatrix,
    tangentCoordMatrix_eq_toMatrix, ← LinearMap.toMatrix_mul]
  congr 1
  ext v : 1
  exact (tangentBundleCore I M).coordChange_comp i j k y ⟨⟨hi, hj⟩, hk⟩ v

/-- The tangent coordinate matrix of a chart with itself is `1`. -/
private theorem tangentCoordMatrix_self (i : atlas H M) (y : M) (hi : y ∈ i.1.source) :
    tangentCoordMatrix I M i i y = 1 := by
  rw [tangentCoordMatrix_eq_toMatrix,
    ← LinearMap.toMatrix_id (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  congr 1
  ext v : 1
  exact (tangentBundleCore I M).coordChange_self i y hi v

/-- The tangent coordinate matrix is continuous on the chart overlap. -/
private theorem continuousOn_tangentCoordMatrix (i j : atlas H M) :
    ContinuousOn (tangentCoordMatrix I M i j) (i.1.source ∩ j.1.source) := by
  have h := (tangentBundleCore I M).continuousOn_coordChange i j
  refine continuousOn_pi.mpr fun r => continuousOn_pi.mpr fun s => ?_
  have hev : Continuous fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      f (EuclideanSpace.single s 1) r :=
    (continuous_apply r).comp (PiLp.continuous_ofLp 2 _ |>.comp
      ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single s 1)).continuous))
  exact hev.comp_continuousOn h

/-- `tangentCoordMatrix` acting on `ℝⁿ` is the tangent coordinate change. -/
private theorem toEuclideanCLM_tangentCoordMatrix (i j : atlas H M) (y : M) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentCoordMatrix I M i j y) =
      (tangentBundleCore I M).coordChange i j y := by
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
    fun s => ?_)
  ext r
  simp only [tangentCoordMatrix, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single,
    Matrix.mulVec_single, MulOpposite.op_one, Pi.smul_apply, Matrix.col_apply, Matrix.of_apply,
    one_smul]

/-- The tangent coordinate change at `y ∈ U a ∩ U b`, as an invertible matrix. -/
private noncomputable def tangentCoordUnit (a b y : M)
    (hy : y ∈ (chartAt H a).source ∩ (chartAt H b).source) : GL (Fin n) ℝ where
  val := tangentCoordMatrix I M (achart H a) (achart H b) y
  inv := tangentCoordMatrix I M (achart H b) (achart H a) y
  val_inv := by
    rw [tangentCoordMatrix_mul I M _ _ _ y hy.2 hy.1 hy.2, tangentCoordMatrix_self I M _ y hy.2]
  inv_val := by
    rw [tangentCoordMatrix_mul I M _ _ _ y hy.1 hy.2 hy.1, tangentCoordMatrix_self I M _ y hy.1]

open Classical in
/-- The frame bundle of `M` as a `GL(n, ℝ)`-cocycle on the chart domains, with the
tangent coordinate changes as transitions (extended by `1` off the overlaps). -/
private noncomputable def frameCocycle : Bundle.GCocycle (GL (Fin n) ℝ) M where
  U a := (chartAt H a).source
  isOpen_U a := (chartAt H a).open_source
  mem_U a := mem_chart_source H a
  transition a b y :=
    if hy : y ∈ (chartAt H a).source ∩ (chartAt H b).source then tangentCoordUnit I M a b y hy
    else 1
  continuousOn_transition a b := by
    refine Units.isEmbedding_embedProduct.continuousOn_iff.mpr ?_
    refine ContinuousOn.congr (f := fun y => (tangentCoordMatrix I M (achart H a) (achart H b) y,
      MulOpposite.op (tangentCoordMatrix I M (achart H b) (achart H a) y))) ?_ ?_
    · exact (continuousOn_tangentCoordMatrix I M _ _).prodMk
        (MulOpposite.continuous_op.comp_continuousOn
          ((continuousOn_tangentCoordMatrix I M _ _).mono fun _ h => ⟨h.2, h.1⟩))
    · intro y hy
      simp only [Function.comp_apply, dif_pos hy]
      rfl
  transition_self a y hy := by
    rw [dif_pos ⟨hy, hy⟩]
    exact Units.ext (tangentCoordMatrix_self I M _ y hy)
  transition_comp a b c y ha hb hc := by
    rw [dif_pos ⟨hb, hc⟩, dif_pos ⟨ha, hb⟩, dif_pos ⟨ha, hc⟩]
    exact Units.ext (tangentCoordMatrix_mul I M _ _ _ y ha hb hc)

/-- On `U a ∩ U b` the frame cocycle is the tangent coordinate change. -/
private theorem frameCocycle_transition (a b y : M)
    (hy : y ∈ (chartAt H a).source ∩ (chartAt H b).source) :
    (frameCocycle I M).transition a b y = tangentCoordUnit I M a b y hy :=
  dif_pos hy

/-- The frame bundle as a reduction of `τ_M` along `GL(n, ℝ) = GL(n, ℝ)`, with trivial
frame changes. -/
private noncomputable def frameReduction :
    TangentGStructure I M (ContinuousMonoidHom.id (GL (Fin n) ℝ)) where
  toGCocycle := frameCocycle I M
  chart a := achart H a
  U_subset _ := subset_rfl
  frame _ _ := 1
  continuousOn_frame _ := continuousOn_const
  spec a b y ha hb := by
    rw [frameCocycle_transition I M a b y ⟨ha, hb⟩, inv_one, Units.val_one, one_mul, mul_one]
    rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The frame `λ_a` conjugate `λ_a K λ_a⁻¹` of a matrix `K`. -/
private noncomputable def frameConj {ρ : G →ₜ* GL (Fin n) ℝ} (s : TangentGStructure I M ρ)
    (K : Matrix (Fin n) (Fin n) ℝ) (a y : M) : Matrix (Fin n) (Fin n) ℝ :=
  (s.frame a y).val * K * (s.frame a y)⁻¹.val

/-- If `K` commutes with `ρ(G)`, its frame conjugates are carried into one another by the
tangent coordinate changes, `τ_ab · λ_a K λ_a⁻¹ = λ_b K λ_b⁻¹ · τ_ab`. -/
private theorem tangentCoordMatrix_mul_frameConj {ρ : G →ₜ* GL (Fin n) ℝ}
    (s : TangentGStructure I M ρ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : ∀ g, (ρ g : Matrix (Fin n) (Fin n) ℝ) * K = K * ρ g) (a b y : M) (ha : y ∈ s.U a)
    (hb : y ∈ s.U b) :
    tangentCoordMatrix I M (s.chart a) (s.chart b) y * frameConj I M s K a y =
      frameConj I M s K b y * tangentCoordMatrix I M (s.chart a) (s.chart b) y := by
  have h : (ρ (s.transition a b y) : Matrix (Fin n) (Fin n) ℝ) =
      (s.frame b y)⁻¹.val * tangentCoordMatrix I M (s.chart a) (s.chart b) y *
        (s.frame a y).val := s.spec a b y ha hb
  have hτ : tangentCoordMatrix I M (s.chart a) (s.chart b) y =
      (s.frame b y).val * (ρ (s.transition a b y) : Matrix (Fin n) (Fin n) ℝ) *
        (s.frame a y)⁻¹.val := by
    rw [h, mul_assoc, mul_assoc, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
  have hc := hK (s.transition a b y)
  rw [hτ]
  simp only [frameConj, mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc _ K, hc, mul_assoc]

/-- The matrix of the endomorphism field at `x`, read in the chart at `x`. -/
private noncomputable def fieldMatrix {ρ : G →ₜ* GL (Fin n) ℝ} (s : TangentGStructure I M ρ)
    (K : Matrix (Fin n) (Fin n) ℝ) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  tangentCoordMatrix I M (s.chart x) (achart H x) x * frameConj I M s K x x *
    tangentCoordMatrix I M (achart H x) (s.chart x) x

private theorem fieldMatrix_mul_self {ρ : G →ₜ* GL (Fin n) ℝ} (s : TangentGStructure I M ρ)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K * K = -1) (x : M) :
    fieldMatrix I M s K x * fieldMatrix I M s K x = -1 := by
  have hx : x ∈ (s.chart x).1.source := s.U_subset x (s.mem_U x)
  have hx' : x ∈ (achart H x).1.source := mem_chart_source H x
  have h1 : tangentCoordMatrix I M (achart H x) (s.chart x) x *
      tangentCoordMatrix I M (s.chart x) (achart H x) x = 1 := by
    rw [tangentCoordMatrix_mul I M _ _ _ x hx hx' hx, tangentCoordMatrix_self I M _ x hx]
  have h2 : tangentCoordMatrix I M (s.chart x) (achart H x) x *
      tangentCoordMatrix I M (achart H x) (s.chart x) x = 1 := by
    rw [tangentCoordMatrix_mul I M _ _ _ x hx' hx hx', tangentCoordMatrix_self I M _ x hx']
  have h3 : frameConj I M s K x x * frameConj I M s K x x = -1 := by
    simp only [frameConj, mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc K, hK, neg_one_mul, mul_neg, Units.mul_inv]
  simp only [fieldMatrix, mul_assoc]
  rw [← mul_assoc (tangentCoordMatrix I M (achart H x) (s.chart x) x), h1, one_mul,
    ← mul_assoc (frameConj I M s K x x), h3, neg_one_mul, mul_neg, h2]

/-- Near `x₀`, the field read in the chart at `x₀` is the conjugate of `K` by the frame
`λ_{x₀}`, carried to the chart at `x₀`. -/
private theorem fieldMatrix_inCoordinates {ρ : G →ₜ* GL (Fin n) ℝ} (s : TangentGStructure I M ρ)
    (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : ∀ g, (ρ g : Matrix (Fin n) (Fin n) ℝ) * K = K * ρ g) (x₀ x : M) (h₀ : x ∈ s.U x₀)
    (hx₀ : x ∈ (chartAt H x₀).source) :
    tangentCoordMatrix I M (achart H x) (achart H x₀) x * fieldMatrix I M s K x *
        tangentCoordMatrix I M (achart H x₀) (achart H x) x =
      tangentCoordMatrix I M (s.chart x₀) (achart H x₀) x * frameConj I M s K x₀ x *
        tangentCoordMatrix I M (achart H x₀) (s.chart x₀) x := by
  have hc : x ∈ (s.chart x).1.source := s.U_subset x (s.mem_U x)
  have hc₀ : x ∈ (s.chart x₀).1.source := s.U_subset x₀ h₀
  have ha : x ∈ (achart H x).1.source := mem_chart_source H x
  have ha₀ : x ∈ (achart H x₀).1.source := hx₀
  have hcomm := tangentCoordMatrix_mul_frameConj I M s K hK x x₀ x (s.mem_U x) h₀
  have e1 : tangentCoordMatrix I M (achart H x) (achart H x₀) x *
      tangentCoordMatrix I M (s.chart x) (achart H x) x =
      tangentCoordMatrix I M (s.chart x₀) (achart H x₀) x *
        tangentCoordMatrix I M (s.chart x) (s.chart x₀) x := by
    rw [tangentCoordMatrix_mul I M _ _ _ x hc ha ha₀, tangentCoordMatrix_mul I M _ _ _ x hc hc₀ ha₀]
  have e2 : tangentCoordMatrix I M (achart H x) (s.chart x) x *
      tangentCoordMatrix I M (achart H x₀) (achart H x) x =
      tangentCoordMatrix I M (s.chart x₀) (s.chart x) x *
        tangentCoordMatrix I M (achart H x₀) (s.chart x₀) x := by
    rw [tangentCoordMatrix_mul I M _ _ _ x ha₀ ha hc, tangentCoordMatrix_mul I M _ _ _ x ha₀ hc₀ hc]
  have e3 : tangentCoordMatrix I M (s.chart x) (s.chart x₀) x *
      tangentCoordMatrix I M (s.chart x₀) (s.chart x) x = 1 := by
    rw [tangentCoordMatrix_mul I M _ _ _ x hc₀ hc hc₀, tangentCoordMatrix_self I M _ x hc₀]
  calc tangentCoordMatrix I M (achart H x) (achart H x₀) x * fieldMatrix I M s K x *
        tangentCoordMatrix I M (achart H x₀) (achart H x) x
      = (tangentCoordMatrix I M (achart H x) (achart H x₀) x *
          tangentCoordMatrix I M (s.chart x) (achart H x) x) * frameConj I M s K x x *
          (tangentCoordMatrix I M (achart H x) (s.chart x) x *
            tangentCoordMatrix I M (achart H x₀) (achart H x) x) := by
        simp only [fieldMatrix, mul_assoc]
    _ = tangentCoordMatrix I M (s.chart x₀) (achart H x₀) x *
          (tangentCoordMatrix I M (s.chart x) (s.chart x₀) x * frameConj I M s K x x) *
          tangentCoordMatrix I M (s.chart x₀) (s.chart x) x *
          tangentCoordMatrix I M (achart H x₀) (s.chart x₀) x := by
        rw [e1, e2]
        simp only [mul_assoc]
    _ = _ := by
        rw [hcomm]
        simp only [mul_assoc]
        rw [← mul_assoc (tangentCoordMatrix I M (s.chart x) (s.chart x₀) x), e3, one_mul]

/-- An endomorphism of `T_xM` given by a matrix, read in the chart at `x₀`. -/
private theorem inCoordinates_toEuclideanCLM (x₀ x : M) (hx : x ∈ (chartAt H x₀).source)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousLinearMap.inCoordinates (EuclideanSpace ℝ (Fin n)) (TangentSpace I)
        (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀ x x₀ x (Matrix.toEuclideanCLM (𝕜 := ℝ) X) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (tangentCoordMatrix I M (achart H x) (achart H x₀) x * X *
        tangentCoordMatrix I M (achart H x₀) (achart H x) x) := by
  unfold ContinuousLinearMap.inCoordinates
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx,
    TangentBundle.symmL_trivializationAt_eq_core hx, map_mul, map_mul,
    toEuclideanCLM_tangentCoordMatrix, toEuclideanCLM_tangentCoordMatrix]
  rfl

/-- A matrix `K` with `K² = -1` commuting with `ρ(G)` makes a `G`-structure into a
continuous almost complex structure, `J_x = λ_a K λ_a⁻¹` in chart `a`. -/
private noncomputable def almostComplexStructureOfCommute {ρ : G →ₜ* GL (Fin n) ℝ}
    (s : TangentGStructure I M ρ) (K : Matrix (Fin n) (Fin n) ℝ) (hK : K * K = -1)
    (hρK : ∀ g, (ρ g : Matrix (Fin n) (Fin n) ℝ) * K = K * ρ g) :
    AlmostComplexStructure I M 0 where
  J x := Matrix.toEuclideanCLM (𝕜 := ℝ) (fieldMatrix I M s K x)
  J_J x v := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (fieldMatrix I M s K x) *
      Matrix.toEuclideanCLM (𝕜 := ℝ) (fieldMatrix I M s K x)) v = -v
    rw [← map_mul, fieldMatrix_mul_self I M s K hK, map_neg, map_one]
    rfl
  contMDiff x₀ := by
    refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
    set N := s.U x₀ ∩ (chartAt H x₀).source
    have hN : IsOpen N := (s.isOpen_U x₀).inter (chartAt H x₀).open_source
    have hx₀N : x₀ ∈ N := ⟨s.mem_U x₀, mem_chart_source H x₀⟩
    have hcont : ContinuousOn (fun x => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (tangentCoordMatrix I M (s.chart x₀) (achart H x₀) x * frameConj I M s K x₀ x *
          tangentCoordMatrix I M (achart H x₀) (s.chart x₀) x)) N := by
      have hsub : N ⊆ (s.chart x₀).1.source ∩ (achart H x₀).1.source :=
        fun x hx => ⟨s.U_subset x₀ hx.1, hx.2⟩
      have hΦ : Continuous (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) :=
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
          |>.continuous_of_finiteDimensional
      have hfr : ContinuousOn (fun x => ((s.frame x₀ x : GL (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ)) N :=
        Units.continuous_val.comp_continuousOn ((s.continuousOn_frame x₀).mono fun _ h => h.1)
      have hfr' : ContinuousOn (fun x => (((s.frame x₀ x)⁻¹ : GL (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ)) N :=
        Units.continuous_coe_inv.comp_continuousOn ((s.continuousOn_frame x₀).mono fun _ h => h.1)
      have hconj : ContinuousOn (frameConj I M s K x₀) N :=
        (hfr.mul continuousOn_const).mul hfr'
      have h1 : ContinuousOn (tangentCoordMatrix I M (s.chart x₀) (achart H x₀)) N :=
        (continuousOn_tangentCoordMatrix I M _ _).mono hsub
      have h2 : ContinuousOn (tangentCoordMatrix I M (achart H x₀) (s.chart x₀)) N :=
        (continuousOn_tangentCoordMatrix I M _ _).mono fun x hx => (hsub hx).symm
      exact hΦ.comp_continuousOn ((h1.mul hconj).mul h2)
    refine ((contMDiffOn_zero_iff.mpr hcont).contMDiffAt (hN.mem_nhds hx₀N)).congr_of_eventuallyEq
      ?_
    filter_upwards [hN.mem_nhds hx₀N] with x hx
    exact (inCoordinates_toEuclideanCLM I M x₀ x hx.2 _).trans
      (congrArg _ (fieldMatrix_inCoordinates I M s K hρK x₀ x hx.1 hx.2))

/-- A `G`-structure for the trivial homomorphism `ρ = 1` is a global frame: on every overlap the
tangent coordinate change carries the frame `λ_a` to the frame `λ_b`, `τ_ab · λ_a = λ_b`. -/
theorem TangentGStructure.tangentCoordMatrix_mul_frame_of_trivial
    (s : TangentGStructure I M (1 : G →ₜ* GL (Fin n) ℝ)) (a b y : M) (ha : y ∈ s.U a)
    (hb : y ∈ s.U b) :
    tangentCoordMatrix I M (s.chart a) (s.chart b) y * (s.frame a y).val = (s.frame b y).val := by
  have h : (1 : Matrix (Fin n) (Fin n) ℝ) =
      (s.frame b y)⁻¹.val * tangentCoordMatrix I M (s.chart a) (s.chart b) y *
        (s.frame a y).val := s.spec a b y ha hb
  calc tangentCoordMatrix I M (s.chart a) (s.chart b) y * (s.frame a y).val
      = (s.frame b y).val * ((s.frame b y)⁻¹.val *
          tangentCoordMatrix I M (s.chart a) (s.chart b) y * (s.frame a y).val) := by
        rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    _ = (s.frame b y).val := by rw [← h, mul_one]

/-- Every `C¹` manifold modelled on `ℝⁿ` has a `GL(n, ℝ)`-structure (`ρ = id`): the structure
group of `τ_M` is a priori `GL(n, ℝ)`. -/
theorem hasGStructure_id : HasGStructure I M (ContinuousMonoidHom.id (GL (Fin n) ℝ)) :=
  ⟨frameReduction I M⟩

/-- For `ρ = id`, the transition `g_ab(y)` of a `GL(n, ℝ)`-structure is the tangent coordinate
change read in the frames: `g_ab = λ_b⁻¹ · τ_ab · λ_a` (from frame `a` to frame `b`, not back). -/
theorem TangentGStructure.transition_eq_of_id
    (s : TangentGStructure I M (ContinuousMonoidHom.id (GL (Fin n) ℝ)))
    (a b y : M) (ha : y ∈ s.U a) (hb : y ∈ s.U b) :
    (s.transition a b y : Matrix (Fin n) (Fin n) ℝ) =
      (s.frame b y)⁻¹.val * tangentCoordMatrix I M (s.chart a) (s.chart b) y *
        (s.frame a y).val := by
  exact s.spec a b y ha hb

/-- In dimension `0` (`GL(0, ℝ)` trivial) every manifold has a `G`-structure, for every `G` and
every `ρ`: all transitions and frames `1`. -/
theorem hasGStructure_of_dim_zero {H₀ : Type*} [TopologicalSpace H₀]
    (I₀ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 0)) H₀) (M₀ : Type*) [TopologicalSpace M₀]
    [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀] (ρ : G →ₜ* GL (Fin 0) ℝ) :
    HasGStructure I₀ M₀ ρ := by
  unfold HasGStructure
  exact ⟨{
    U a := (chartAt H₀ a).source
    isOpen_U a := (chartAt H₀ a).open_source
    mem_U a := mem_chart_source H₀ a
    transition _ _ _ := 1
    continuousOn_transition _ _ := continuousOn_const
    transition_self _ _ _ := rfl
    transition_comp _ _ _ _ _ _ _ := mul_one 1
    chart a := achart H₀ a
    U_subset _ := subset_rfl
    frame _ _ := 1
    continuousOn_frame _ := continuousOn_const
    spec _ _ _ _ _ := Matrix.ext fun i => Fin.elim0 i }⟩

/-- One direction: for `ρ` the realification `U(m) → O(2m) ⊆ GL(2m, ℝ)`, a
`U(m)`-structure gives a (continuous) almost complex structure. `J` is `λ_a J₀ λ_a⁻¹` in chart `a`,
where `J₀` is the realification of `i`, which commutes with the realification of `U(m)`. -/
theorem HasGStructure.nonempty_almostComplexStructure_of_realify (m : ℕ) {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m * 2))) H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (ρ : Matrix.unitaryGroup (Fin m) ℂ →ₜ* GL (Fin (m * 2)) ℝ)
    (hρ : ∀ g, (ρ g : Matrix (Fin (m * 2)) (Fin (m * 2)) ℝ) =
      OrthogonalSpectrum.realifyMatrix m (g : Matrix (Fin m) (Fin m) ℂ))
    (h : HasGStructure I M ρ) : Nonempty (AlmostComplexStructure I M 0) := by
  obtain ⟨s⟩ := h
  refine ⟨almostComplexStructureOfCommute I M s
    (OrthogonalSpectrum.realifyMatrix m (Complex.I • 1)) ?_ fun g => ?_⟩
  · rw [← map_mul, smul_mul_smul_comm, Complex.I_mul_I, mul_one, neg_smul, one_smul, map_neg,
      map_one]
  · rw [hρ, ← map_mul, ← map_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]

end Manifold
