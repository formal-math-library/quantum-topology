/-
Half-densities on a vector space and their Lie derivatives.
-/
import Canon.Geometry.Manifold.ChernSimons.WKB.SmoothDensity
import Canon.Lemmas.Manifold.Divergence.Determinant

/-!
# Half-densities on a vector space

A half-density on a vector space is a product `φ |du|^{1/2}` with a function `φ`. Its Lie derivative
along a vector field `Y` is `(Y φ + (1/2) (div Y) φ) |du|^{1/2}`.

## Main results

* `ComplementaryLemmas.HalfDensity.liftHalf`: the half-density `φ |du|^{1/2}`.
* `ComplementaryLemmas.HalfDensity.exists_mfderiv_eq_mul`: the Lie derivative in coordinates.
* `ComplementaryLemmas.HalfDensity.isInvariantDensity_line_iff`: the half-densities on a line which are
  invariant under a vector field without zeros.
-/

noncomputable section

namespace ComplementaryLemmas.HalfDensity

open Bundle Bundle.FrameBundle Set MulOpposite Manifold
open scoped Manifold ContDiff

section ModelSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {n : ℕ} (h : Module.finrank ℝ E' = n)

/-- The matrix `g(p)` of a frame `p` of `T E'` in the coordinate frame, read in the local
trivialization of the frame bundle over the chart at `0`, which is all of `E'`. -/
def gMat (p : (Bundle.frameBundle E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) h).E) :
    GL (Fin n) ℝ :=
  (pretrivialization (modelEquiv E' h) (trivializationAt E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) 0)
    p).2

/-- The trivialization over the chart at `0` is continuous on the whole frame bundle. -/
theorem continuous_pretriv₀ :
    Continuous fun p : (Bundle.frameBundle E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) h).E =>
      pretrivialization (modelEquiv E' h)
        (trivializationAt E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) 0) p :=
  by
  let := totalSpaceTopology (modelEquiv E' h) (TangentSpace 𝓘(ℝ, E') : E' → Type _)
  let T := triv (modelEquiv E' h) (TangentSpace 𝓘(ℝ, E') : E' → Type _)
    (trivializationAt E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) 0)
  have hs : T.source = univ := by
    rw [T.source_eq]
    exact preimage_univ
  exact continuousOn_univ.mp (hs ▸ T.continuousOn)

/-- `g(p)` is continuous in `p`. -/
theorem continuous_gMat : Continuous (gMat h) :=
  continuous_snd.comp (continuous_pretriv₀ h)

/-- `g(p·g) = g(p) g`. -/
theorem gMat_smul (g : GL (Fin n) ℝ)
    (p : (Bundle.frameBundle E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) h).E) :
    gMat h (op g • p) = gMat h p * g :=
  congrArg Prod.snd (pretriv_smul (modelEquiv E' h) _ _ p (mem_univ _) g)

/-- On a coordinate frame, `g = 1`. -/
theorem gMat_coordFrame (x₀ x : E') :
    gMat h ⟨x, coordFrame 𝓘(ℝ, E') h x₀ x⟩ = 1 := by
  change (pretrivialization (modelEquiv E' h) _ ⟨x, coordFrame 𝓘(ℝ, E') h 0 x⟩).2 = 1
  rw [pretriv_apply (modelEquiv E' h) _ _ (mem_univ x)]
  change toGL n _ = 1
  have hx : x ∈ (trivializationAt E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) 0).baseSet :=
    mem_univ x
  simp only [coordFrame, dif_pos hx, LinearEquiv.symm_trans_self]
  exact map_one _

/-- The half-density `|du|^{1/2}` of a vector space: a frame goes to the square root of the absolute
value of its determinant. -/
def detHalf : C((Bundle.frameBundle E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) h).E, ℂ) where
  toFun p := ((|((gMat h p : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  continuous_toFun := by
    refine Complex.continuous_ofReal.comp (Continuous.rpow_const ?_ fun _ => Or.inr (by norm_num))
    exact ((Units.continuous_val.comp (continuous_gMat h)).matrix_det).abs

/-- `detHalf` is a half-density: `detHalf (p·g) = |det g|^{1/2} detHalf p`.
See more: gukov-a-polynomial, footnote 13, pdf p. 24 (printed p. 23). -/
theorem detHalf_mem :
    detHalf h ∈ (Bundle.frameBundle E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) h).halfDensities := by
  intro g p
  change ((|((gMat h (op g • p) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) :
    ℝ) : ℂ) = _
  rw [gMat_smul, Units.val_mul, Matrix.det_mul, abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Complex.ofReal_mul, mul_comm]
  rfl

/-- `detHalf` is `1` on the coordinate frames. -/
theorem detHalf_coordFrame (x₀ x : E') : detHalf h ⟨x, coordFrame 𝓘(ℝ, E') h x₀ x⟩ = 1 := by
  change ((|((gMat h _ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1
  rw [gMat_coordFrame, Units.val_one, Matrix.det_one, abs_one, Real.one_rpow,
    Complex.ofReal_one]

/-- The half-density `φ |du|^{1/2}` of a function `φ : E' → ℂ`. -/
def liftHalf (φ : E' → ℂ) (hφ : Continuous φ) :
    C((Bundle.frameBundle E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) h).E, ℂ) where
  toFun p := φ p.proj * detHalf h p
  continuous_toFun :=
    (hφ.comp (continuous_fst.comp (continuous_pretriv₀ h))).mul (detHalf h).continuous

/-- `φ |du|^{1/2}` is a half-density. -/
theorem liftHalf_mem (φ : E' → ℂ) (hφ : Continuous φ) : liftHalf h φ hφ ∈
    (Bundle.frameBundle E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) h).halfDensities := by
  intro g p
  change φ p.proj * detHalf h (op g • p) = _ * (φ p.proj * detHalf h p)
  rw [detHalf_mem h g p, mul_left_comm]

/-- `φ |du|^{1/2}` is a smooth half-density when `φ` is smooth. -/
theorem liftHalf_isSmoothDensity (φ : E' → ℂ) (hφ : ContDiff ℝ ∞ φ) :
    IsSmoothDensity 𝓘(ℝ, E') h (1 / 2) (liftHalf h φ hφ.continuous) := by
  refine (isSmoothDensity_iff_coordFrame 𝓘(ℝ, E') h _ _ (liftHalf_mem h φ _)).mpr fun x₀ => ?_
  refine hφ.contMDiff.contMDiffOn.congr fun x _ => ?_
  change φ x * detHalf h _ = φ x
  rw [detHalf_coordFrame, mul_one]

end ModelSpace

section LieDerivative

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {n : ℕ} (h : Module.finrank ℝ E' = n)

/-- The determinant of the matrix of a frame is the determinant of its vectors `v` in the basis of
the model space. -/
theorem det_gMat (x : E') (φ : Frame n (TangentSpace 𝓘(ℝ, E') : E' → Type _) x) (v : Fin n → E')
    (hv : ∀ i, v i = φ (Pi.single i 1)) :
    ((gMat h ⟨x, φ⟩ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det =
      (Module.finBasisOfFinrankEq ℝ E' h).det v := by
  have hx : x ∈ (trivializationAt E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) 0).baseSet :=
    mem_univ x
  have e1 : gMat h ⟨x, φ⟩ = chart (modelEquiv E' h) _ hx φ :=
    congrArg Prod.snd (pretriv_apply (modelEquiv E' h) _ _ hx φ)
  refine ((congrArg (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ).det) e1).trans
    (det_chart_eq 𝓘(ℝ, E') h 0 x hx φ)).trans ?_
  rw [Module.Basis.det_apply]
  congr 1
  ext j i
  rw [Module.Basis.toMatrix_apply, hv, Matrix.of_apply, trivializationAt_model_space_apply]
  rfl

omit [FiniteDimensional ℝ E'] in
/-- The Lie bracket of vector fields on a vector space. -/
theorem mlieBracket_vectorSpace (V W : (x : E') → TangentSpace 𝓘(ℝ, E') x) (x : E') :
    VectorField.mlieBracket 𝓘(ℝ, E') V W x = VectorField.lieBracket ℝ V W x := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  exact congrFun (VectorField.lieBracketWithin_univ (V := V) (W := W)) x

omit [FiniteDimensional ℝ E'] in
/-- The vectors of a frame form a basis. -/
theorem coe_map_basisFun {x : E'} (φ : Frame n (TangentSpace 𝓘(ℝ, E') : E' → Type _) x) :
    ⇑((Pi.basisFun ℝ (Fin n)).map φ) = fun i => φ (Pi.single i 1) :=
  funext fun i => by rw [Module.Basis.map_apply, Pi.basisFun_apply]

variable {h}

/-- **The Lie derivative in coordinates.** Let the vector field `Y` carry a smooth local frame `s`
along. Then the derivative along `Y` of the half-density `φ |du|^{1/2}` on `s` is its Lie derivative
`(Y φ + (1/2) (div Y) φ) |du|^{1/2}` on `s`. -/
theorem exists_mfderiv_eq_mul
    {f : C((Bundle.frameBundle E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) h).E, ℂ)}
    {φ : E' → ℂ} (hφ : Differentiable ℝ φ)
    (hf : ∀ p, f p = φ p.proj *
      ((|((gMat h p : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ))
    {Y : E' → E'} {U : Set E'}
    {s : (x : E') → Frame n (TangentSpace 𝓘(ℝ, E') : E' → Type _) x} (hU : IsOpen U)
    (hs : IsLocalFrameOn 𝓘(ℝ, E') E' ∞ (fun i x => s x (Pi.single i 1)) U)
    (hb : ∀ x ∈ U, ∀ i,
      VectorField.mlieBracket 𝓘(ℝ, E') Y (fun x => s x (Pi.single i 1)) x = 0)
    {x : E'} (hx : x ∈ U) :
    ∃ c : ℂ, c ≠ 0 ∧ mfderiv 𝓘(ℝ, E') 𝓘(ℝ, ℂ) (fun x => f ⟨x, s x⟩) x (Y x) =
      (c * (fderiv ℝ φ x (Y x) +
        (1 / 2) * (LinearMap.trace ℝ E' (fderiv ℝ Y x) : ℝ) * φ x) : ℂ) := by
  let X : Fin n → E' → E' := fun i y => s y (Pi.single i 1)
  have hX (i : Fin n) : DifferentiableAt ℝ (X i) x :=
    ((contMDiffOn_vectorSpace_iff_contDiffOn.1 (hs.contMDiffOn i)).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  let B : Module.Basis (Fin n) ℝ E' := (Pi.basisFun ℝ (Fin n)).map (s x)
  have hB (j : Fin n) : B j = X j x := congrFun (coe_map_basisFun (s x)) j
  have hd := hasFDerivAt_basis_det hX B hB
  set D := ∑ j, (B.coord j).toContinuousLinearMap.comp (fderiv ℝ (X j) x) with hD
  have h1 : (B.det fun j => X j x) = 1 := by
    rw [show (fun j => X j x) = B from funext fun j => (hB j).symm, B.det_self]
  have hDY : D (Y x) = LinearMap.trace ℝ E' (fderiv ℝ Y x) := by
    have hbr (j : Fin n) : fderiv ℝ (X j) x (Y x) = fderiv ℝ Y x (X j x) :=
      sub_eq_zero.1 ((mlieBracket_vectorSpace Y (X j) x).symm.trans (hb x hx j))
    rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace]
    simp [hD, hbr, LinearMap.toMatrix_apply, hB]
  set b := Module.finBasisOfFinrankEq ℝ E' h
  have hdet (v : Fin n → E') : b.det v = b.det B * B.det v :=
    congrArg (fun g => g v) (AlternatingMap.eq_smul_basis_det B b.det)
  have hfs (y : E') : f ⟨y, s y⟩ =
      φ y * ((|b.det B| ^ (1 / 2 : ℝ) * |B.det fun j => X j y| ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    refine (hf _).trans ?_
    rw [det_gMat h y (s y) (fun j => X j y) fun _ => rfl, hdet, abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have h3 : HasFDerivAt (fun y => (B.det fun j => X j y) ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) • D) x := by
    simpa [h1] using hd.rpow_const (p := 1 / 2) (Or.inl (h1 ▸ one_ne_zero))
  have hpos : ∀ᶠ y in nhds x, 0 < B.det fun j => X j y :=
    hd.continuousAt.eventually (lt_mem_nhds (one_pos.trans_eq h1.symm))
  have h4 : HasFDerivAt (fun y => |B.det fun j => X j y| ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) • D) x :=
    h3.congr_of_eventuallyEq (hpos.mono fun y hy => by simp only [abs_of_pos hy])
  have h5 := (hφ x).hasFDerivAt.mul
    (Complex.ofRealCLM.hasFDerivAt.comp x (h4.const_mul (|b.det B| ^ (1 / 2 : ℝ))))
  have h6 : HasFDerivAt (fun y => f ⟨y, s y⟩) _ x :=
    h5.congr_of_eventuallyEq (Filter.Eventually.of_forall hfs)
  have hc : |b.det B| ^ (1 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.2 (b.isUnit_det B).ne_zero) _).ne'
  refine ⟨((|b.det B| ^ (1 / 2 : ℝ) : ℝ) : ℂ), Complex.ofReal_ne_zero.2 hc, ?_⟩
  have h8 : fderiv ℝ (fun y => f ⟨y, s y⟩) x (Y x) = ((|b.det B| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      (fderiv ℝ φ x (Y x) +
        (1 / 2) * (LinearMap.trace ℝ E' (fderiv ℝ Y x) : ℝ) * φ x) := by
    rw [h6.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply, hDY, h1,
      abs_one, Real.one_rpow, Complex.ofRealCLM_apply, smul_eq_mul, mul_one, Complex.ofReal_mul]
    push_cast
    ring
  rw [mfderiv_eq_fderiv]
  exact h8

/-- The half-density `φ |du|^{1/2}` on a vector space is invariant under `Y` if its Lie derivative
`(Y φ + (1/2) (div Y) φ) |du|^{1/2}` is zero. -/
theorem isInvariantDensity_of_fderiv
    {f : C((Bundle.frameBundle E' (TangentSpace 𝓘(ℝ, E') : E' → Type _) h).E, ℂ)}
    {φ : E' → ℂ} (hφ : Differentiable ℝ φ)
    (hf : ∀ p, f p = φ p.proj *
      ((|((gMat h p : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ))
    {Y : E' → E'}
    (hYφ : ∀ x, fderiv ℝ φ x (Y x) +
      (1 / 2) * (LinearMap.trace ℝ E' (fderiv ℝ Y x) : ℝ) * φ x = 0) :
    IsInvariantDensity f Y := fun U s hU hs hb x hx => by
  obtain ⟨c, -, hc⟩ := exists_mfderiv_eq_mul hφ hf hU hs hb hx
  exact hc.trans ((congrArg (c * ·) (hYφ x)).trans (mul_zero c))

/-- The frame of the line formed by a nonzero vector. -/
def lineFrame (x v : ℝ) (hv : v ≠ 0) : Frame 1 (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) x :=
  (LinearEquiv.funUnique (Fin 1) ℝ ℝ).trans (LinearEquiv.smulOfNeZero ℝ ℝ v hv)

theorem lineFrame_single (x v : ℝ) (hv : v ≠ 0) (i : Fin 1) :
    (lineFrame x v hv (Pi.single i 1) : ℝ) = v := by
  rw [Subsingleton.elim i 0]
  change v • (Pi.single 0 1 : Fin 1 → ℝ) 0 = v
  simp

theorem isLocalFrameOn_lineFrame {Y : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (h0 : ∀ x, Y x ≠ 0) :
    IsLocalFrameOn 𝓘(ℝ, ℝ) ℝ ∞ (fun i x => lineFrame x (Y x) (h0 x) (Pi.single i 1)) univ where
  linearIndependent {x} _ := by
    rw [← coe_map_basisFun]
    exact ((Pi.basisFun ℝ (Fin 1)).map (lineFrame x (Y x) (h0 x))).linearIndependent
  generating {x} _ := by
    rw [← coe_map_basisFun]
    exact ((Pi.basisFun ℝ (Fin 1)).map (lineFrame x (Y x) (h0 x))).span_eq.ge
  contMDiffOn i := contMDiffOn_vectorSpace_iff_contDiffOn.2
    (hY.contDiffOn.congr fun x _ => lineFrame_single x (Y x) (h0 x) i)

/-- On the line, for a vector field without zeros, the invariant half-densities are those whose Lie
derivative is zero. -/
theorem isInvariantDensity_line_iff {h : Module.finrank ℝ ℝ = 1}
    {f : C((Bundle.frameBundle ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) h).E, ℂ)}
    {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (hf : ∀ p, f p = φ p.proj *
      ((|((gMat h p : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ))
    {Y : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (h0 : ∀ x, Y x ≠ 0) :
    IsInvariantDensity f Y ↔ ∀ x, Y x * deriv φ x + (1 / 2) * deriv Y x * φ x = 0 := by
  have htr (x : ℝ) : LinearMap.trace ℝ ℝ (fderiv ℝ Y x) = deriv Y x := by
    have : (fderiv ℝ Y x : ℝ →ₗ[ℝ] ℝ) = deriv Y x • LinearMap.id := by ext; simp
    simp [this]
  have h2 (x : ℝ) : fderiv ℝ φ x (Y x) = Y x * deriv φ x := by
    rw [fderiv_eq_smul_deriv, Complex.real_smul]
  refine ⟨fun hinv x => ?_, fun h1 => isInvariantDensity_of_fderiv (Y := Y) hφ hf fun x => ?_⟩
  · have hb (x : ℝ) (i : Fin 1) : VectorField.mlieBracket 𝓘(ℝ, ℝ) Y
        (fun x => lineFrame x (Y x) (h0 x) (Pi.single i 1)) x = 0 := by
      refine (mlieBracket_vectorSpace _ _ x).trans ?_
      have : (fun x => (lineFrame x (Y x) (h0 x) (Pi.single i 1) : ℝ)) = Y :=
        funext fun x => lineFrame_single x (Y x) (h0 x) i
      change VectorField.lieBracket ℝ Y
        (fun x => (lineFrame x (Y x) (h0 x) (Pi.single i 1) : ℝ)) x = 0
      rw [this]
      simp [VectorField.lieBracket]
    obtain ⟨c, hc, he⟩ := exists_mfderiv_eq_mul (Y := Y) hφ hf isOpen_univ
      (isLocalFrameOn_lineFrame hY h0) (fun x _ => hb x) (mem_univ x)
    have h3 := he.symm.trans (hinv univ _ isOpen_univ (isLocalFrameOn_lineFrame hY h0)
      (fun x _ => hb x) x (mem_univ x))
    have h4 := (mul_eq_zero.1 h3).resolve_left hc
    rw [← h2, ← htr]
    exact h4
  · have := h1 x
    rw [← h2, ← htr] at this
    exact this

end LieDerivative

end ComplementaryLemmas.HalfDensity
