/-
Families of linear maps from the stabilized tangent spaces to `ℂ³` near families of p₁-structures.
-/
import Canon.Lemmas.Manifold.P1Structure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Linear families near p₁-structures

A p₁-structure gives at every point a basis of `ℂ³` for a basis of the stabilized tangent space, so
every other linear map to `ℂ³` arises from it by a complex matrix.  For continuous families the
matrix is continuous.  When it is regular, a turn of the first coordinate makes the determinants
real again, and the family becomes one of p₁-structures.

## Main definitions and results

* `Manifold.P1Lift.Smoothing.total`: a family of linear maps as a function on the bundle.
* `Manifold.P1Lift.Smoothing.ratio`: the matrices, with `continuousAt_ratio`.
* `Manifold.P1Lift.Smoothing.ofRegular`: the turned family, with `continuous_turned`.
-/

open Set Module Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.P1Lift.Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {k : ℕ} {ε : ℝ}

/-! ### Linear maps near a given one -/

/-- The linear map `B` is the composite of `A` with a complex matrix whose entries differ by less
than `ε` from those of the unit matrix. -/
def IsNear (ε : ℝ) {V : Type*} [AddCommGroup V] [Module ℝ V] (A B : V →ₗ[ℝ] (Fin 3 → ℂ)) : Prop :=
  ∃ N : Matrix (Fin 3) (Fin 3) ℂ, (∀ i j, ‖N i j - (1 : Matrix (Fin 3) (Fin 3) ℂ) i j‖ < ε) ∧
    ∀ v, B v = N.mulVec (A v)

theorem IsNear.refl {V : Type*} [AddCommGroup V] [Module ℝ V] (hε : 0 < ε)
    (A : V →ₗ[ℝ] (Fin 3 → ℂ)) : IsNear ε A A :=
  ⟨1, fun i j => by simpa using hε, fun v => (Matrix.one_mulVec _).symm⟩

/-- The maps near a given one form a convex set. -/
theorem convex_isNear {V : Type*} [AddCommGroup V] [Module ℝ V] (ε : ℝ)
    (A : V →ₗ[ℝ] (Fin 3 → ℂ)) : Convex ℝ {B | IsNear ε A B} := by
  rintro B ⟨N, hN, hB⟩ C ⟨P, hP, hC⟩ a b ha hb hab
  refine ⟨a • N + b • P, fun i j => ?_, fun v => ?_⟩
  · have h1 := convex_ball ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j) ε
      (mem_ball_iff_norm.2 (hN i j)) (mem_ball_iff_norm.2 (hP i j)) ha hb hab
    exact mem_ball_iff_norm.1 h1
  · rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hB, hC,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]

/-- The determinants of matrices near the unit matrix have a positive real part. -/
theorem exists_forall_det_re_pos : ∃ ε : ℝ, 0 < ε ∧ ∀ N : Matrix (Fin 3) (Fin 3) ℂ,
    (∀ i j, ‖N i j - (1 : Matrix (Fin 3) (Fin 3) ℂ) i j‖ < ε) → 0 < N.det.re := by
  have ho : IsOpen {N : Fin 3 → Fin 3 → ℂ | 0 < (Matrix.of N).det.re} :=
    isOpen_lt continuous_const (by
      simp only [Matrix.det_fin_three, Matrix.of_apply]
      fun_prop)
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 ho (1 : Matrix (Fin 3) (Fin 3) ℂ) (by
    show 0 < (1 : Matrix (Fin 3) (Fin 3) ℂ).det.re
    simp)
  refine ⟨ε, hε, fun N hN => h (a := N) ?_⟩
  refine Metric.mem_ball.2 ((dist_pi_lt_iff hε).2 fun i => (dist_pi_lt_iff hε).2 fun j => ?_)
  rw [dist_eq_norm]
  exact hN i j

/-! ### Frames -/

/-- The determinant of the images of a stabilized frame. -/
def frameDet (h : k + finrank ℝ E = 3) {x : M}
    (A : (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ))
    (v : Fin (finrank ℝ E) → TangentSpace I x) : ℂ :=
  (Matrix.of fun i j => A (stabilizedFrame h v j) i).det

theorem frameDet_eq_mul (h : k + finrank ℝ E = 3) {x : M}
    {A B : (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ)} {N : Matrix (Fin 3) (Fin 3) ℂ}
    (hN : ∀ v, B v = N.mulVec (A v)) (v : Fin (finrank ℝ E) → TangentSpace I x) :
    frameDet h B v = N.det * frameDet h A v := by
  rw [frameDet, frameDet, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.of_apply, hN]
  rfl

/-- A stabilized frame is a basis. -/
theorem exists_basis_stabilizedFrame (h : k + finrank ℝ E = 3) {x : M}
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    ∃ B : Basis (Fin 3) ℝ ((Fin k → ℝ) × TangentSpace I x), ⇑B = stabilizedFrame h b := by
  refine ⟨((Pi.basisFun ℝ (Fin k)).prod b).reindex (finSumFinEquiv.trans (finCongr h)), ?_⟩
  ext1 j
  obtain ⟨j, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective j
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  rcases j with a | a <;> simp [stabilizedFrame]

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] {o : Orientation I M}

/-- The base set of the trivialization of the tangent bundle at a point. -/
abbrev chartBase (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (x₀ : M) : Set M :=
  (trivializationAt E (TangentSpace I (M := M)) x₀).baseSet

omit [FiniteDimensional ℝ E] in
theorem mem_chartBase (x : M) : x ∈ chartBase I x :=
  FiberBundle.mem_baseSet_trivializationAt' x

omit [FiniteDimensional ℝ E] in
theorem eventually_mem_chartBase {Q : Type*} [TopologicalSpace Q] {x₀ : M} {z₀ : Q × M}
    (hz : z₀.2 ∈ chartBase I x₀) : ∀ᶠ z : Q × M in 𝓝 z₀, z.2 ∈ chartBase I x₀ :=
  continuousAt_snd.eventually ((trivializationAt E (TangentSpace I (M := M))
    x₀).open_baseSet.mem_nhds hz)

/-- The frame of a trivialization. -/
def chartFrame (x₀ x : M) (j : Fin (finrank ℝ E)) : TangentSpace I x :=
  (trivializationAt E (TangentSpace I (M := M)) x₀).localFrame (Module.finBasis ℝ E) j x

theorem exists_basis_chartFrame {x₀ x : M} (hx : x ∈ chartBase I x₀) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), ⇑b = chartFrame (I := I) x₀ x :=
  ⟨(trivializationAt E (TangentSpace I (M := M)) x₀).basisAt (Module.finBasis ℝ E) hx,
    funext fun _ => ((trivializationAt E (TangentSpace I (M := M))
      x₀).localFrame_apply_of_mem_baseSet (Module.finBasis ℝ E) hx).symm⟩

/-- The vectors of the stabilized frame as points of the bundle. -/
def stableVector (h : k + finrank ℝ E = 3) (x₀ : M) (j : Fin 3) (x : M) :
    (Fin k → ℝ) × TangentBundle I M :=
  ((stabilizedFrame h (chartFrame (I := I) x₀ x) j).1,
    ⟨x, (stabilizedFrame h (chartFrame (I := I) x₀ x) j).2⟩)

theorem contMDiffAt_stableVector (h : k + finrank ℝ E = 3) {x₀ x : M} (hx : x ∈ chartBase I x₀)
    (j : Fin 3) :
    ContMDiffAt I (𝓘(ℝ, Fin k → ℝ).prod I.tangent) ∞ (stableVector (I := I) h x₀ j) x := by
  obtain ⟨j, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective j
  rcases j with a | a
  · have h1 : stableVector (I := I) h x₀ (finSumFinEquiv.trans (finCongr h) (Sum.inl a)) =
        fun x => (Pi.single a 1, Bundle.zeroSection E (TangentSpace I (M := M)) x) := by
      funext y
      simp [stableVector, stabilizedFrame, Bundle.zeroSection]
    rw [h1]
    exact contMDiffAt_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M)) x)
  · have h1 : stableVector (I := I) h x₀ (finSumFinEquiv.trans (finCongr h) (Sum.inr a)) =
        fun x => (0, ⟨x, chartFrame x₀ x a⟩) := by
      funext y
      simp [stableVector, stabilizedFrame]
    rw [h1]
    exact contMDiffAt_const.prodMk (contMDiffAt_localFrame_of_mem ∞
      (trivializationAt E (TangentSpace I (M := M)) x₀) (Module.finBasis ℝ E) a hx)

/-! ### Families of linear maps -/

/-- A family of linear maps on the stabilized tangent spaces as a function on the bundle. -/
def total {Q : Type*} (B : Q → (x : M) → (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ))
    (q : Q × (Fin k → ℝ) × TangentBundle I M) : Fin 3 → ℂ :=
  B q.1 q.2.2.proj (q.2.1, q.2.2.2)

/-- The matrix of a family of linear maps in the frame of a trivialization. -/
def frameMatrix {Q : Type*} (h : k + finrank ℝ E = 3)
    (B : Q → (x : M) → (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ)) (x₀ : M) (z : Q × M) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => total B (z.1, stableVector h x₀ j z.2) i

section Family

variable {Q : Type*} {F : Q → P1Lift o k}
  {B : Q → (x : M) → (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ)}

theorem continuousAt_frameMatrix [TopologicalSpace Q] (h : k + finrank ℝ E = 3) {x₀ : M}
    {z : Q × M} (hz : z.2 ∈ chartBase I x₀)
    (hB : ∀ v : (Fin k → ℝ) × TangentBundle I M, v.2.proj = z.2 →
      ContinuousAt (total B) (z.1, v)) : ContinuousAt (frameMatrix h B x₀) z := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  have h1 : ContinuousAt (fun z : Q × M => (z.1, stableVector (I := I) h x₀ j z.2)) z :=
    continuousAt_fst.prodMk
      ((contMDiffAt_stableVector h hz j).continuousAt.comp continuousAt_snd)
  have h2 : ContinuousAt (fun z => total B (z.1, stableVector h x₀ j z.2)) z :=
    ContinuousAt.comp (x := z) (g := total B) (hB _ rfl) h1
  exact continuousAt_pi.1 h2 i

theorem det_frameMatrix_ne_zero {x₀ : M} {z : Q × M} (hz : z.2 ∈ chartBase I x₀) :
    ∃ r : ℝ, r ≠ 0 ∧
      (frameMatrix (F z.1).add_finrank (fun q => (F q).toFun) x₀ z).det = (r : ℂ) := by
  obtain ⟨b, hb⟩ := exists_basis_chartFrame (I := I) hz
  obtain ⟨r, hr, -, hd⟩ := (F z.1).det_sign z.2 b
  rw [hb] at hd
  exact ⟨r, hr, hd⟩

variable (F B) in
/-- The complex matrix by which a linear map arises from a p₁-structure, computed in the frame of
the trivialization at `x₀`. -/
def ratioAt (x₀ : M) (z : Q × M) : Matrix (Fin 3) (Fin 3) ℂ :=
  (frameMatrix (F z.1).add_finrank (fun q => (F q).toFun) x₀ z).det⁻¹ •
    (frameMatrix (F z.1).add_finrank B x₀ z *
      (frameMatrix (F z.1).add_finrank (fun q => (F q).toFun) x₀ z).adjugate)

theorem ratioAt_mul {x₀ : M} {z : Q × M} (hz : z.2 ∈ chartBase I x₀) :
    ratioAt F B x₀ z * frameMatrix (F z.1).add_finrank (fun q => (F q).toFun) x₀ z =
      frameMatrix (F z.1).add_finrank B x₀ z := by
  obtain ⟨r, hr, h⟩ := det_frameMatrix_ne_zero (F := F) hz
  rw [ratioAt, Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, inv_mul_cancel₀ (h ▸ Complex.ofReal_ne_zero.2 hr), one_smul]

/-- A linear map arises from a p₁-structure by the matrix. -/
theorem ratioAt_mulVec {x₀ : M} {z : Q × M} (hz : z.2 ∈ chartBase I x₀)
    (v : (Fin k → ℝ) × TangentSpace I z.2) :
    B z.1 z.2 v = (ratioAt F B x₀ z).mulVec ((F z.1).toFun z.2 v) := by
  obtain ⟨b, hb⟩ := exists_basis_chartFrame (I := I) hz
  obtain ⟨C, hC⟩ := exists_basis_stabilizedFrame (F z.1).add_finrank b
  have h1 : B z.1 z.2 = ((ratioAt F B x₀ z).mulVecLin.restrictScalars ℝ) ∘ₗ (F z.1).toFun z.2 :=
    C.ext fun j => by
      rw [hC, hb]
      ext i
      exact (congrFun (congrFun (ratioAt_mul (F := F) (B := B) hz) i) j).symm
  exact LinearMap.congr_fun h1 v

/-- The matrix is determined. -/
theorem ratioAt_eq {x₀ : M} {z : Q × M} (hz : z.2 ∈ chartBase I x₀)
    {N : Matrix (Fin 3) (Fin 3) ℂ} (hN : ∀ v, B z.1 z.2 v = N.mulVec ((F z.1).toFun z.2 v)) :
    ratioAt F B x₀ z = N := by
  obtain ⟨r, hr, h⟩ := det_frameMatrix_ne_zero (F := F) hz
  have h1 : N * frameMatrix (F z.1).add_finrank (fun q => (F q).toFun) x₀ z =
      frameMatrix (F z.1).add_finrank B x₀ z := by
    ext i j
    exact (congrFun (hN _) i).symm
  have h2 : IsUnit (frameMatrix (F z.1).add_finrank (fun q => (F q).toFun) x₀ z) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (h ▸ (Complex.ofReal_ne_zero.2 hr).isUnit)
  exact h2.mul_right_cancel ((ratioAt_mul hz).trans h1.symm)

variable (F B) in
/-- The complex matrix by which a linear map arises from a p₁-structure. -/
def ratio (z : Q × M) : Matrix (Fin 3) (Fin 3) ℂ :=
  ratioAt F B z.2 z

theorem ratio_mulVec (z : Q × M) (v : (Fin k → ℝ) × TangentSpace I z.2) :
    B z.1 z.2 v = (ratio F B z).mulVec ((F z.1).toFun z.2 v) :=
  ratioAt_mulVec (mem_chartBase z.2) v

theorem ratio_eq {z : Q × M} {N : Matrix (Fin 3) (Fin 3) ℂ}
    (hN : ∀ v, B z.1 z.2 v = N.mulVec ((F z.1).toFun z.2 v)) : ratio F B z = N :=
  ratioAt_eq (mem_chartBase z.2) hN

theorem ratio_eq_one {z : Q × M} (h : B z.1 z.2 = (F z.1).toFun z.2) : ratio F B z = 1 :=
  ratio_eq fun v => by rw [h, Matrix.one_mulVec]

theorem ratioAt_eq_ratio {x₀ : M} {z : Q × M} (hz : z.2 ∈ chartBase I x₀) :
    ratioAt F B x₀ z = ratio F B z :=
  ratioAt_eq hz (ratio_mulVec z)

/-- Between two p₁-structures the matrix has a positive determinant. -/
theorem hasPosDet_ratio (G : Q → P1Lift o k) (z : Q × M) :
    HasPosDet (ratio F (fun q => (G q).toFun) z) := by
  obtain ⟨b, -⟩ := exists_basis_chartFrame (I := I) (mem_chartBase z.2)
  obtain ⟨r, hr, hro, hd⟩ := (F z.1).det_sign z.2 b
  obtain ⟨s, hs, hso, he⟩ := (G z.1).det_sign z.2 b
  have h1 := frameDet_eq_mul (F z.1).add_finrank
    (ratio_mulVec (F := F) (B := fun q => (G q).toFun) z) b
  rw [frameDet, frameDet, hd, he] at h1
  refine ⟨s / r, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hr with hn | hp
    · exact div_pos_of_neg_of_neg ((lt_or_gt_of_ne hs).resolve_right fun h =>
        lt_asymm hn (hro.2 (hso.1 h))) hn
    · exact div_pos (hso.2 (hro.1 hp)) hp
  · rw [Complex.ofReal_div, h1, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hr)]

/-- The quotient of continuous matrices is continuous. -/
theorem continuousAt_quotient {X : Type*} [TopologicalSpace X] {P R : X → Matrix (Fin 3) (Fin 3) ℂ}
    {z : X} (hP : ContinuousAt P z) (hR : ContinuousAt R z) (h : (P z).det ≠ 0) :
    ContinuousAt (fun z => (P z).det⁻¹ • (R z * (P z).adjugate)) z := by
  have h1 : Continuous fun A : Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ =>
      A.1 * A.2.adjugate := continuous_fst.matrix_mul continuous_snd.matrix_adjugate
  have h2 : Continuous fun A : Matrix (Fin 3) (Fin 3) ℂ => A.det := continuous_id.matrix_det
  have h3 : ContinuousAt (fun z => (R z, P z)) z := hR.prodMk hP
  exact ((h2.continuousAt.comp hP).inv₀ h).smul (h1.continuousAt.comp h3)

/-- The matrices of continuous families are continuous. -/
theorem continuousAt_ratio [TopologicalSpace Q] (hF : Continuous (total fun q => (F q).toFun))
    {z₀ : Q × M} (hB : ∀ v : (Fin k → ℝ) × TangentBundle I M, v.2.proj = z₀.2 →
      ContinuousAt (total B) (z₀.1, v)) : ContinuousAt (ratio F B) z₀ := by
  have h := (F z₀.1).add_finrank
  obtain ⟨r, hr, hd⟩ := det_frameMatrix_ne_zero (F := F) (mem_chartBase (I := I) z₀.2)
  have h1 : ContinuousAt (frameMatrix h (fun q => (F q).toFun) z₀.2) z₀ :=
    continuousAt_frameMatrix h (mem_chartBase z₀.2) fun v _ => hF.continuousAt
  have h2 : ContinuousAt (frameMatrix h B z₀.2) z₀ :=
    continuousAt_frameMatrix h (mem_chartBase z₀.2) hB
  have h3 : (frameMatrix h (fun q => (F q).toFun) z₀.2 z₀).det ≠ 0 := by
    rw [hd]
    exact Complex.ofReal_ne_zero.2 hr
  have h4 : ratioAt F B z₀.2 =ᶠ[𝓝 z₀] ratio F B :=
    (eventually_mem_chartBase (mem_chartBase z₀.2)).mono fun z hz => ratioAt_eq_ratio hz
  exact (continuousAt_quotient h1 h2 h3).congr h4

/-- A continuous family that agrees at one point with a family of p₁-structures is near to it
around the point. -/
theorem eventually_isNear [TopologicalSpace Q] (hF : Continuous (total fun q => (F q).toFun))
    {z₀ : Q × M} (hB : ∀ v : (Fin k → ℝ) × TangentBundle I M, v.2.proj = z₀.2 →
      ContinuousAt (total B) (z₀.1, v)) (h₀ : B z₀.1 z₀.2 = (F z₀.1).toFun z₀.2) (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 z₀, IsNear ε ((F z.1).toFun z.2) (B z.1 z.2) := by
  have h1 : ∀ᶠ z in 𝓝 z₀, ∀ i j,
      ‖ratio F B z i j - (1 : Matrix (Fin 3) (Fin 3) ℂ) i j‖ < ε := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have h2 : ContinuousAt (fun z => ‖ratio F B z i j - (1 : Matrix (Fin 3) (Fin 3) ℂ) i j‖) z₀ :=
      (((continuous_apply_apply i j).continuousAt.comp
        (continuousAt_ratio hF hB)).sub continuousAt_const).norm
    refine h2.eventually (gt_mem_nhds ?_)
    simpa [ratio_eq_one h₀] using hε
  exact h1.mono fun z hz => ⟨_, hz, ratio_mulVec z⟩

/-! ### The turned family -/

/-- The number of modulus one which makes the product with `d` positive. -/
def phase (d : ℂ) : ℂ := starRingEnd ℂ d / ‖d‖

theorem phase_mul_self {d : ℂ} (hd : d ≠ 0) : phase d * d = ‖d‖ := by
  have h1 : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd)
  rw [phase, div_mul_eq_mul_div, Complex.conj_mul', pow_two, mul_div_assoc, div_self h1, mul_one]

theorem phase_mul (c d : ℂ) : phase (c * d) = phase c * phase d := by
  rw [phase, phase, phase, map_mul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

theorem phase_ofReal_of_pos {r : ℝ} (hr : 0 < r) : phase r = 1 := by
  rw [phase, Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg hr.le,
    div_self (Complex.ofReal_ne_zero.2 hr.ne')]

theorem contDiffAt_phase {d : ℂ} (hd : d ≠ 0) : ContDiffAt ℝ ∞ phase d := by
  unfold phase
  simp only [div_eq_mul_inv]
  exact Complex.conjCLE.contDiff.contDiffAt.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
    (contDiffAt_norm ℝ hd)).inv (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hd)))

/-- The first coordinate of a linear map to `ℂ³` is multiplied by a number. -/
def turn {V : Type*} [AddCommGroup V] [Module ℝ V] (p : ℂ) (A : V →ₗ[ℝ] (Fin 3 → ℂ)) :
    V →ₗ[ℝ] (Fin 3 → ℂ) :=
  LinearMap.mulLeft ℝ (Function.update 1 0 p) ∘ₗ A

theorem turn_one {V : Type*} [AddCommGroup V] [Module ℝ V] (A : V →ₗ[ℝ] (Fin 3 → ℂ)) :
    turn 1 A = A := by
  ext v i
  simp [turn]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
theorem frameDet_turn (h : k + finrank ℝ E = 3) {x : M} (p : ℂ)
    (A : (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ))
    (v : Fin (finrank ℝ E) → TangentSpace I x) :
    frameDet h (turn p A) v = p * frameDet h A v := by
  have h1 := Matrix.det_mul_column (Function.update (1 : Fin 3 → ℂ) 0 p)
    (Matrix.of fun i j => A (stabilizedFrame h v j) i)
  rw [Fin.prod_univ_three] at h1
  simpa [frameDet, turn] using h1

variable (F B) in
/-- The members of the family `B` arise from those of `F` by regular complex matrices. -/
def IsRegular : Prop := ∀ z : Q × M, (ratio F B z).det ≠ 0

variable (F B) in
/-- The family `B` with the first coordinate turned so that its determinants are real. -/
def turned (q : Q) (x : M) : (Fin k → ℝ) × TangentSpace I x →ₗ[ℝ] (Fin 3 → ℂ) :=
  turn (phase (ratio F B (q, x)).det) (B q x)

/-- The turned family is continuous. -/
theorem continuous_turned [TopologicalSpace Q] (hF : Continuous (total fun q => (F q).toFun))
    (hB : Continuous (total B)) (hN : IsRegular F B) : Continuous (total (turned F B)) := by
  have h1 : Continuous (ratio F B) :=
    continuous_iff_continuousAt.2 fun z => continuousAt_ratio hF fun v _ => hB.continuousAt
  have h2 : Continuous fun z => phase (ratio F B z).det := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (f := fun z => (ratio F B z).det) (contDiffAt_phase (hN z)).continuousAt
      h1.matrix_det.continuousAt
  have h3 : Continuous fun q : Q × (Fin k → ℝ) × TangentBundle I M =>
      phase (ratio F B (q.1, q.2.2.proj)).det :=
    h2.comp (continuous_fst.prodMk
      ((FiberBundle.continuous_proj E (TangentSpace I)).comp (continuous_snd.comp continuous_snd)))
  exact (continuous_const.update 0 h3).mul hB

/-- The members of the turned family are p₁-structures. -/
def ofRegular [TopologicalSpace Q] (hF : Continuous (total fun q => (F q).toFun))
    (hB : Continuous (total B)) (hN : IsRegular F B) (q : Q) : P1Lift o k where
  toFun := turned F B q
  continuous_toFun := by
    have h1 : Continuous fun p : (Fin k → ℝ) × TangentBundle I M => (q, p) :=
      continuous_const.prodMk continuous_id
    have h2 := (continuous_turned hF hB hN).comp h1
    simpa only [Function.comp_def, total] using h2
  add_finrank := (F q).add_finrank
  det_sign x b := by
    obtain ⟨r, hr, hpos, h1⟩ := (F q).det_sign x b
    have hn : 0 < ‖(ratio F B (q, x)).det‖ := norm_pos_iff.2 (hN (q, x))
    refine ⟨‖(ratio F B (q, x)).det‖ * r, mul_ne_zero hn.ne' hr,
      (mul_pos_iff_of_pos_left hn).trans hpos, ?_⟩
    rw [Complex.ofReal_mul, ← h1]
    change frameDet (F q).add_finrank (turn (phase (ratio F B (q, x)).det) (B q x)) b =
      ‖(ratio F B (q, x)).det‖ * frameDet (F q).add_finrank ((F q).toFun x) b
    rw [frameDet_turn, frameDet_eq_mul (F q).add_finrank (ratio_mulVec (F := F) (B := B) (q, x)),
      ← mul_assoc, phase_mul_self (hN (q, x))]

/-- Where the matrix has a positive determinant nothing is turned. -/
theorem turned_eq {q : Q} {x : M} {r : ℝ} (hr : 0 < r) (h : (ratio F B (q, x)).det = r) :
    turned F B q x = B q x := by
  rw [turned, h, phase_ofReal_of_pos hr, turn_one]

/-- Where the families agree nothing is turned. -/
theorem turned_eq_of_eq {q : Q} {x : M} (h : B q x = (F q).toFun x) :
    turned F B q x = (F q).toFun x :=
  (turned_eq one_pos (by rw [ratio_eq_one (z := (q, x)) h, Matrix.det_one,
    Complex.ofReal_one])).trans h

end Family

end Manifold.P1Lift.Smoothing
