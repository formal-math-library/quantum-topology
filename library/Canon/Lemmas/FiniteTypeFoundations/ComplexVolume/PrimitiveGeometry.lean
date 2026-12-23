/-
The volume form and invariance for the primitive of a gauge.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.VolumePrimitive
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Canon.Lemmas.Hyperbolic.MoebiusHeight

/-!
# The geometry of the primitive

The Hermitian matrix of a point is congruent by the frame to that of the moved point, so the frame
forms compute the volume form. An equivariant map gives invariant frame forms, so the wedges of
the primitive are invariant.

## Main results

* `FiniteTypeFoundations.triple_frame_eq`: the volume form in the frame.
* `FiniteTypeFoundations.exists_eventually_apply_eq_mul`: equivariance by a local constant.
* `FiniteTypeFoundations.isInvariantForm_primitive`: invariance of the factors.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace ComplexConjugate
open scoped MatrixGroups ContDiff

namespace FiniteTypeFoundations

/-- The inverse of the Hermitian matrix of a point, with the conjugate as a variable. -/
def hermInverse (z z' t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / t, -(z / t); -(z' / t), (z * z' + t ^ 2) / t]

/-- The Hermitian matrix of a point, with the conjugate as a variable. -/
def hermMatrix (z z' t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z * z' + t ^ 2) / t, z / t; z' / t, 1 / t]

/-- The derivative of the Hermitian matrix along a vector. -/
def hermVariation (z z' t dz dz' dt : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(dz * z' + z * dz') / t + (1 - z * z' / t ^ 2) * dt, dz / t - z * dt / t ^ 2;
    dz' / t - z' * dt / t ^ 2, -(dt / t ^ 2)]

/-- The inverse matrix is inverse. -/
theorem hermInverse_mul (z z' : ℂ) {t : ℂ} (ht : t ≠ 0) :
    hermInverse z z' t * hermMatrix z z' t = 1 := by
  rw [hermInverse, hermMatrix, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- The inverse matrix is a right inverse. -/
theorem hermMatrix_mul (z z' : ℂ) {t : ℂ} (ht : t ≠ 0) :
    hermMatrix z z' t * hermInverse z z' t = 1 :=
  mul_eq_one_comm.1 (hermInverse_mul z z' ht)

/-- The library matrix of a point. -/
theorem hermMatrix_eq_herm (z : ℂ) (t : ℝ) :
    hermMatrix z (conj z) (t : ℂ) = HalfSpaceAux.herm z t := by
  rw [hermMatrix, HalfSpaceAux.herm]
  push_cast
  rw [← Complex.mul_conj]

/-- The gradient of the Hermitian matrix of functions. -/
theorem gradient_hermMatrix {Z Z' T : ℂ × ℝ → ℂ} {x : ℂ × ℝ} (hZ : DifferentiableAt ℝ Z x)
    (hZ' : DifferentiableAt ℝ Z' x) (hT : DifferentiableAt ℝ T x) (h0 : T x ≠ 0) (i j : Fin 2)
    (a : Fin 3) : gradient (fun y => hermMatrix (Z y) (Z' y) (T y) i j) x a =
      hermVariation (Z x) (Z' x) (T x) (gradient Z x a) (gradient Z' x a) (gradient T x a) i j := by
  have hi : DifferentiableAt ℝ (fun y => (T y)⁻¹) x := hT.inv h0
  have g1 := gradient_mul (f := fun y => Z y * Z' y + T y ^ 2) (g := fun y => (T y)⁻¹)
    ((hZ.fun_mul hZ').fun_add (hT.fun_pow 2)) hi
  have g2 := gradient_mul hZ hi
  have g3 := gradient_mul hZ' hi
  rw [gradient_add (hZ.fun_mul hZ') (hT.fun_pow 2), gradient_mul hZ hZ', gradient_sq hT,
    gradient_inv hT h0] at g1
  rw [gradient_inv hT h0] at g2 g3
  have e1 := congrFun g1 a
  have e2 := congrFun g2 a
  have e3 := congrFun g3 a
  have e4 := congrFun (gradient_inv hT h0) a
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4
  fin_cases i <;> fin_cases j <;>
    simp [hermMatrix, hermVariation, div_eq_mul_inv, one_mul, e1, e2, e3, e4] <;>
    field_simp <;> ring

variable {g : UpperHalfSpace → SL(2, ℂ)}

/-- The differential of the entries is the entries times `g⁻¹ dg`. -/
theorem gradient_matrixEntries {n : ℕ} {f : UpperHalfSpace → SL(n, ℂ)} {x : ℂ × ℝ}
    (hx : 0 < x.2) (i j : Fin n) :
    gradient (fun y => matrixEntries f y i j) x =
      ∑ m, matrixEntries f x i m • mcForm f m j x := by
  simp only [mcForm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, sum_matrixEntries_mul_inv hx, Matrix.one_apply, ite_smul]

/-- **The volume form in the frame.** -/
theorem triple_frame_eq (hg : ContDiffOn ℝ ∞ (matrixEntries g) {x | 0 < x.2})
    (p : UpperHalfSpace) :
    Complex.I / 2 * (zetaForm g (coords p) ⬝ᵥ
      (conjVec (zetaForm g (coords p)) ⨯₃ omegaForm g (coords p))) = 1 / heightCube p := by
  set x := coords p
  have hx : 0 < x.2 := p.t_pos
  have hU := isOpen_halfSpace.mem_nhds hx
  have hgd : DifferentiableAt ℝ (matrixEntries g) x :=
    (hg.differentiableOn (by simp)).differentiableAt hU
  have dZ : DifferentiableAt ℝ (movedZ g) x :=
    (contDiffAt_movedZ hg hx).differentiableAt (by simp)
  have dT : DifferentiableAt ℝ (movedHeightC g) x :=
    (contDiffAt_movedHeightC hg hx).differentiableAt (by simp)
  have dTr : DifferentiableAt ℝ (movedHeight g) x :=
    (contDiffAt_movedHeight hg hx).differentiableAt (by simp)
  have dZ' : DifferentiableAt ℝ (fun y => conj (movedZ g y)) x :=
    Complex.conjCLE.differentiableAt.comp x dZ
  set G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (matrixEntries g x) with hG
  have hGdet : IsUnit G.det := by
    rw [hG, matrixEntries_coords]
    exact (g p).2.symm ▸ isUnit_one
  set Z := movedZ g x
  set T := movedHeightC g x
  set P := hermMatrix Z (conj Z) T with hP
  set K := hermInverse Z (conj Z) T with hK
  have hT0 : T ≠ 0 := movedHeightC_ne_zero g x
  set A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a => Matrix.of fun i j => mcForm g i j x a
    with hA
  set D : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a => hermVariation Z (conj Z) T
    (gradient (movedZ g) x a) (conj (gradient (movedZ g) x a)) (gradient (movedHeightC g) x a)
    with hD
  set Q := hermMatrix p.z (conj p.z) (p.t : ℂ) with hQ
  set L := hermInverse p.z (conj p.z) (p.t : ℂ) with hL
  set N : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a => hermVariation p.z (conj p.z) (p.t : ℂ)
    (covector ((ContinuousLinearMap.fst ℝ ℂ ℝ)) a)
    (conj (covector ((ContinuousLinearMap.fst ℝ ℂ ℝ)) a))
    (covector (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) a) with hN
  -- congruence of the matrices near the point
  have hev : ∀ᶠ y in 𝓝 x, ∀ i j, hermMatrix y.1 (conj y.1) (y.2 : ℂ) i j =
      ∑ k, ∑ l, matrixEntries g y i k *
        (hermMatrix (movedZ g y) (conj (movedZ g y)) (movedHeightC g y) k l *
          conj (matrixEntries g y j l)) := by
    filter_upwards [hU] with y hy i j
    obtain ⟨q, rfl⟩ := exists_coords_eq hy
    have h := congrFun (congrFun ((congrArg (fun r : UpperHalfSpace => HalfSpaceAux.herm r.z r.t)
      (smul_inv_smul (g q) q)).symm.trans (herm_smul_point (g q) ((g q)⁻¹ • q))) i) j
    simp only [coords_fst, coords_snd, hermMatrix_eq_herm, movedHeightC, movedHeight_coords,
      movedZ_coords, matrixEntries_coords, movedPoint]
    rw [h]
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply, Complex.star_def]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  have hQP : Q = G * P * Gᴴ := by
    ext i j
    rw [hQ, show hermMatrix p.z (conj p.z) (p.t : ℂ) i j = _ from hev.self_of_nhds i j]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hG, Matrix.of_apply,
      Finset.sum_mul, Complex.star_def, hP, mul_assoc]
    rw [Finset.sum_comm]
  have hdG : ∀ a i j, gradient (fun y => matrixEntries g y i j) x a = (G * A a) i j := by
    intro a i j
    rw [gradient_matrixEntries hx]
    simp [Matrix.mul_apply, hG, hA]
  have hN' : ∀ a, N a = G * (A a * P + D a + P * (A a)ᴴ) * Gᴴ := by
    intro a
    ext i j
    have hd1 : DifferentiableAt ℝ (fun y : ℂ × ℝ => y.1) x := differentiableAt_fst
    have hd3 : DifferentiableAt ℝ (fun y : ℂ × ℝ => (y.2 : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x differentiableAt_snd
    have hl := gradient_hermMatrix (Z := fun y => y.1) (Z' := fun y => conj y.1)
      (T := fun y => (y.2 : ℂ)) hd1 (Complex.conjCLE.differentiableAt.comp x hd1) hd3
      (Complex.ofReal_ne_zero.2 hx.ne') i j a
    rw [gradient_congr (hev.mono fun y hy => hy i j), gradient_conj hd1] at hl
    have e1 : gradient (fun y : ℂ × ℝ => y.1) x = covector (ContinuousLinearMap.fst ℝ ℂ ℝ) :=
      congrArg covector (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.fderiv
    have e3 : gradient (fun y : ℂ × ℝ => (y.2 : ℂ)) x =
        covector (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) :=
      congrArg covector (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)).hasFDerivAt.fderiv
    rw [e1, e3] at hl
    show N a i j = _
    refine (show N a i j = _ from hl.symm).trans ?_
    have dG : ∀ a b, DifferentiableAt ℝ (fun y => matrixEntries g y a b) x := fun a b =>
      differentiableAt_pi.1 (differentiableAt_pi.1 hgd a) b
    have dGc : ∀ a b, DifferentiableAt ℝ (fun y => conj (matrixEntries g y a b)) x := fun a b =>
      Complex.conjCLE.differentiableAt.comp x (dG a b)
    have dP : ∀ k l, DifferentiableAt ℝ
        (fun y => hermMatrix (movedZ g y) (conj (movedZ g y)) (movedHeightC g y) k l) x := by
      intro k l
      have hi := dT.inv hT0
      fin_cases k <;> fin_cases l <;> simp [hermMatrix, div_eq_mul_inv]
      exacts [((dZ.fun_mul dZ').fun_add (dT.fun_pow 2)).fun_mul hi, dZ.fun_mul hi,
        dZ'.fun_mul hi, hi]
    rw [gradient_sum _ fun k _ => DifferentiableAt.fun_sum fun l _ =>
      (dG i k).fun_mul ((dP k l).fun_mul (dGc j l))]
    simp only [Finset.sum_apply, gradient_sum _ fun l _ => (dG i _).fun_mul
      ((dP _ l).fun_mul (dGc j l)), gradient_mul (dG i _) ((dP _ _).fun_mul (dGc j _)),
      gradient_mul (dP _ _) (dGc j _), gradient_conj (dG j _), Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hdG, gradient_hermMatrix dZ dZ' dT hT0, gradient_conj dZ]
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
      hG, hP, hD, Matrix.of_apply, Complex.star_def, map_add, map_mul]
    ring
  -- the traces
  have hLG : L = Gᴴ⁻¹ * K * G⁻¹ := by
    have hGH : IsUnit Gᴴ.det := by rw [Matrix.det_conjTranspose]; exact hGdet.star
    refine left_inv_eq_right_inv (hermInverse_mul _ _ (Complex.ofReal_ne_zero.2 p.t_pos.ne')) ?_
    rw [show hermMatrix p.z (conj p.z) (p.t : ℂ) = G * P * Gᴴ from hQP]
    calc G * P * Gᴴ * (Gᴴ⁻¹ * K * G⁻¹) = G * P * (Gᴴ * Gᴴ⁻¹) * K * G⁻¹ := by noncomm_ring
      _ = G * (P * K) * G⁻¹ := by rw [Matrix.mul_nonsing_inv _ hGH]; noncomm_ring
      _ = 1 := by rw [hP, hK, hermMatrix_mul _ _ hT0, mul_one, Matrix.mul_nonsing_inv _ hGdet]
  set M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a => K * (A a * P + D a + P * (A a)ᴴ) with hM
  have hLN : ∀ a, L * N a = Gᴴ⁻¹ * M a * Gᴴ := fun a => by
    rw [hLG, hN', hM]
    calc Gᴴ⁻¹ * K * G⁻¹ * (G * (A a * P + D a + P * (A a)ᴴ) * Gᴴ) =
        Gᴴ⁻¹ * K * (G⁻¹ * G) * (A a * P + D a + P * (A a)ᴴ) * Gᴴ := by noncomm_ring
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hGdet]; noncomm_ring
  have hGH : IsUnit Gᴴ.det := by rw [Matrix.det_conjTranspose]; exact hGdet.star
  have hcomm : (L * N 0 * (L * N 1 * (L * N 2) - L * N 2 * (L * N 1))).trace =
      (M 0 * (M 1 * M 2 - M 2 * M 1)).trace := by
    rw [hLN, hLN, hLN, show Gᴴ⁻¹ * M 0 * Gᴴ * (Gᴴ⁻¹ * M 1 * Gᴴ * (Gᴴ⁻¹ * M 2 * Gᴴ) -
        Gᴴ⁻¹ * M 2 * Gᴴ * (Gᴴ⁻¹ * M 1 * Gᴴ)) = Gᴴ⁻¹ * (M 0 * ((Gᴴ * Gᴴ⁻¹) *
          (M 1 * (Gᴴ * Gᴴ⁻¹) * M 2 - M 2 * (Gᴴ * Gᴴ⁻¹) * M 1))) * Gᴴ by noncomm_ring,
      Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hGH]
    simp
  have hconj : ∀ u : ℂ × ℝ → ℂ, ∀ a, conjVec (gradient u x) a = conj (gradient u x a) :=
    fun _ _ => rfl
  have h11 : mcForm g 1 1 x = -mcForm g 0 0 x := mcForm_one_one hx hgd
  have key := trace_hermitian_variation (mcForm g 0 0 x) (mcForm g 0 1 x) (mcForm g 1 0 x)
    (gradient (movedZ g) x) (conjVec (mcForm g 0 0 x)) (conjVec (mcForm g 0 1 x))
    (conjVec (mcForm g 1 0 x)) (conjVec (gradient (movedZ g) x)) (gradient (movedHeightC g) x)
    (zetaForm g x) (conjVec (zetaForm g x)) (omegaForm g x) Z (conj Z) T hT0 rfl
    (by simp [zetaForm, conj_two, show conj (movedHeightC g x) = movedHeightC g x from
      Complex.conj_ofReal _, Z, T])
    (by simp [omegaForm, diagForm, Z, T]) M fun a => by
      show K * (A a * P + D a + P * (A a)ᴴ) = _
      congr 2
      · congr 2
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hA, h11]
      · congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hA, h11, conjVec]
  have key₀ := trace_hermitian_variation 0 0 0
    (covector (ContinuousLinearMap.fst ℝ ℂ ℝ)) 0 0 0
    (conjVec (covector (ContinuousLinearMap.fst ℝ ℂ ℝ)))
    (covector (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ))) _ _ _ p.z (conj p.z)
    (p.t : ℂ) (Complex.ofReal_ne_zero.2 p.t_pos.ne') rfl rfl rfl (fun a => L * N a) fun a => by
      show L * N a = L * _
      congr 1
      have z0 : (!![(0 : ℂ), 0; 0, -0] : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      simp only [Pi.zero_apply, z0, zero_mul, mul_zero, zero_add, add_zero]
      rfl
  rw [hcomm, key] at key₀
  rw [mul_left_cancel₀ two_ne_zero key₀]
  simp [covector, conjVec, coordAxis, cross_apply, dotProduct, Fin.sum_univ_three, heightCube]
  field_simp
  linear_combination (-2 * ((p.t : ℂ)⁻¹) ^ 3) * Complex.I_sq

/-- An equivariant smooth map changes near each point by a constant left factor. -/
theorem exists_eventually_apply_eq_mul (hg : ContinuousOn (matrixEntries g) {x | 0 < x.2})
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h : ∀ p, moebius (g (γ p)) = γ * moebius (g p))
    (p : UpperHalfSpace) : ∃ M : SL(2, ℂ), moebius M = γ ∧ ∀ᶠ q in 𝓝 p, g (γ q) = M * g q := by
  have hgc : Continuous g := Continuous.subtype_mk (continuous_matrix fun i j => by
    have := ((continuous_comp_coords hg))
    simp only [matrixEntries_coords] at this
    exact ((continuous_apply j).comp ((continuous_apply i).comp this) : _)) fun q => (g q).2
  set M := g (γ p) * (g p)⁻¹ with hM
  have hMγ : ∀ q, moebius (g (γ q) * (g q)⁻¹) = γ := fun q => by
    rw [map_mul, map_inv, h, mul_inv_cancel_right]
  have hc : Continuous fun q => g (γ q) * (g q)⁻¹ := (hgc.comp γ.continuous).mul hgc.inv
  have hne : M ≠ -M := fun e => by
    have e' : (M : Matrix (Fin 2) (Fin 2) ℂ) = -M := congrArg Subtype.val e
    have h0 : (M : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      ext i j
      have := congrFun (congrFun e' i) j
      simp only [Matrix.neg_apply, Matrix.zero_apply] at this ⊢
      linear_combination this / 2
    have hdet := M.2
    rw [h0, Matrix.det_zero] at hdet
    exact zero_ne_one hdet
  refine ⟨M, hMγ p, ?_⟩
  filter_upwards [hc.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hne)] with q hq
  rcases eq_or_eq_neg_of_moebius_eq ((hMγ q).trans (hMγ p).symm) with e | e
  · rw [show M = g (γ q) * (g q)⁻¹ from e.symm, inv_mul_cancel_right]
  · exact absurd e hq

/-- The moved point is unchanged by an equivariant map. -/
theorem movedPoint_apply {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ p, moebius (g (γ p)) = γ * moebius (g p)) (p : UpperHalfSpace) :
    movedPoint g (γ p) = movedPoint g p := by
  show moebius (g (γ p))⁻¹ (γ p) = moebius (g p)⁻¹ p
  rw [map_inv, map_inv, h, _root_.mul_inv_rev, IsometryEquiv.mul_apply]
  exact congrArg _ (γ.symm_apply_apply p)

/-- **The factors of the primitive of an equivariant map are invariant.** -/
theorem isInvariantForm_primitive {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hg : ContDiffOn ℝ ∞ (matrixEntries g) {x | 0 < x.2})
    (h : ∀ γ ∈ Γ, ∀ p, moebius (g (γ p)) = γ * moebius (g p)) :
    IsInvariantForm Γ (zetaForm g) ∧ IsInvariantForm Γ (omegaForm g) ∧
      ∀ k, IsInvariantForm Γ (primitiveLeft g k) ∧ IsInvariantForm Γ (primitiveRight g k) := by
  have hd : ∀ p : UpperHalfSpace, DifferentiableAt ℝ (matrixEntries g) (coords p) := fun p =>
    (hg.differentiableOn (by simp)).differentiableAt (isOpen_halfSpace.mem_nhds p.t_pos)
  have hmc : ∀ i j, IsInvariantForm Γ (mcForm g i j) := fun i j γ hγ p => by
    obtain ⟨M, -, hM⟩ := exists_eventually_apply_eq_mul hg.continuousOn (h γ hγ) p
    exact mcForm_vecMul_jacobian γ p (hd _) M hM (hd p) i j
  have hZ : ∀ γ ∈ Γ, ∀ p, movedZ g (coords (γ p)) = movedZ g (coords p) := fun γ hγ p => by
    rw [movedZ_coords, movedZ_coords, movedPoint_apply (h γ hγ)]
  have hTr : ∀ γ ∈ Γ, ∀ p, movedHeight g (coords (γ p)) = movedHeight g (coords p) :=
    fun γ hγ p => by rw [movedHeight_coords, movedHeight_coords, movedPoint_apply (h γ hγ)]
  have hT : ∀ γ ∈ Γ, ∀ p, movedHeightC g (coords (γ p)) = movedHeightC g (coords p) :=
    fun γ hγ p => by rw [movedHeightC, movedHeightC, hTr γ hγ]
  have hL : ∀ γ ∈ Γ, ∀ p, movedLogHeight g (coords (γ p)) = movedLogHeight g (coords p) :=
    fun γ hγ p => by rw [movedLogHeight, movedLogHeight, hTr γ hγ]
  have hgZ : IsInvariantForm Γ (FiniteTypeFoundations.gradient (movedZ g)) :=
    .gradient (fun p => (contDiffAt_movedZ hg p.t_pos).differentiableAt (by simp)) hZ
  have hgT : IsInvariantForm Γ (FiniteTypeFoundations.gradient (movedHeightC g)) :=
    .gradient (fun p => (contDiffAt_movedHeightC hg p.t_pos).differentiableAt (by simp)) hT
  have hs : IsInvariantForm Γ (diagForm g) := (hmc 0 0).sub ((hmc 1 0).smul hZ)
  have he : IsInvariantForm Γ (lowerForm g) := (hmc 1 0).smul hT
  have hω : IsInvariantForm Γ (omegaForm g) :=
    ((hgT.smul fun γ hγ p => by rw [hT γ hγ]).add hs).add hs.conj
  have hζ : IsInvariantForm Γ (zetaForm g) :=
    IsInvariantForm.smul (((hgZ.add (hmc 0 1)).add ((hmc 0 0).smul fun γ hγ p => by rw [hZ γ hγ])
      |>.sub ((hmc 1 0).smul fun γ hγ p => by rw [hZ γ hγ])).add
        ((hmc 1 0).conj.smul fun γ hγ p => by rw [hT γ hγ])) fun γ hγ p => by rw [hT γ hγ]
  refine ⟨hζ, hω, fun k => ?_⟩
  fin_cases k
  exacts [⟨hζ.smul fun _ _ _ => rfl, hζ.conj⟩, ⟨hω.smul fun _ _ _ => rfl, hs.sub hs.conj⟩,
    ⟨he.smul fun γ hγ p => by rw [hL γ hγ], he.conj⟩,
    ⟨(hmc 1 0).smul fun _ _ _ => rfl, hgZ⟩,
    ⟨(hmc 1 0).conj.smul fun _ _ _ => rfl, hgZ.conj⟩,
    ⟨he.smul fun γ hγ p => by rw [hL γ hγ], hζ⟩,
    ⟨he.conj.smul fun γ hγ p => by rw [hL γ hγ], hζ.conj⟩]

end FiniteTypeFoundations

end
