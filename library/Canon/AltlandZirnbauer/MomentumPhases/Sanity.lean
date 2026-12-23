import Canon.AltlandZirnbauer.MomentumPhases
import Canon.Lemmas.AltlandZirnbauer.ChargeConservation
import Canon.Lemmas.AltlandZirnbauer.CliffordGenerators
import Canon.Lemmas.AltlandZirnbauer.MajoranaModes
import Canon.Lemmas.AltlandZirnbauer.SpinRotation
import Canon.Lemmas.BandInsulator.UniformGap
import Canon.Lemmas.FreeFermion.Labels
import Canon.Lemmas.FreeFermion.Table
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Tests for phases of Hamiltonians on momentum space

Model systems, admissible and inadmissible families, direct sums, the spectral gap of a pair,
homotopies and an invariant that separates phases in dimension zero, and the inverse of a pair.
-/

noncomputable section

namespace AltlandZirnbauer.Sanity

open scoped ComplexConjugate

/-! ### Model systems -/

/-- Class A on `ℂ`. -/
def spaceA : ClassSpace .A where
  carrier := ℂ
  finiteDimensional := inferInstance
  timeReversalOp _ h := nomatch h
  particleHoleOp _ h := nomatch h
  chiralOp h := nomatch h
  timeReversalOp_sq _ h := nomatch h
  particleHoleOp_sq _ h := nomatch h
  commute_ops _ h := nomatch h
  chiralOp_sq h := nomatch h

/-- Class A on `ℂ ⊕ ℂ`. -/
def spaceA₂ : ClassSpace .A where
  carrier := WithLp 2 (ℂ × ℂ)
  finiteDimensional := inferInstance
  timeReversalOp _ h := nomatch h
  particleHoleOp _ h := nomatch h
  chiralOp h := nomatch h
  timeReversalOp_sq _ h := nomatch h
  particleHoleOp_sq _ h := nomatch h
  commute_ops _ h := nomatch h
  chiralOp_sq h := nomatch h

/-- Class AI on `ℂ`. -/
def spaceAI : ClassSpace (.real .AI) where
  carrier := ℂ
  finiteDimensional := inferInstance
  timeReversalOp _ _ := starₗᵢ ℂ
  particleHoleOp _ h := nomatch h
  chiralOp h := nomatch h
  timeReversalOp_sq ε h v := by
    obtain rfl : ε = 1 := (Option.some.inj h).symm
    simp [starₗᵢ_apply]
  particleHoleOp_sq _ h := nomatch h
  commute_ops ε h η h' := nomatch h'
  chiralOp_sq h := nomatch h

/-- Class D on `ℂ`. -/
def spaceD : ClassSpace (.real .D) where
  carrier := ℂ
  finiteDimensional := inferInstance
  timeReversalOp _ h := nomatch h
  particleHoleOp _ _ := starₗᵢ ℂ
  chiralOp h := nomatch h
  timeReversalOp_sq _ h := nomatch h
  particleHoleOp_sq ε h v := by
    obtain rfl : ε = 1 := (Option.some.inj h).symm
    simp [starₗᵢ_apply]
  commute_ops _ h := nomatch h
  chiralOp_sq h := nomatch h

/-- The two-dimensional space. -/
abbrev C₂ : Type := EuclideanSpace ℂ (Fin 2)

/-- The antiunitary `(a, b) ↦ (-b̄, ā)`, of square `-1`. -/
def kramers : C₂ ≃ₗᵢ⋆[ℂ] C₂ where
  toFun v := !₂[-conj (v 1), conj (v 0)]
  invFun v := !₂[conj (v 1), -conj (v 0)]
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

/-- Coordinatewise conjugation. -/
def conjCoord : C₂ ≃ₗᵢ⋆[ℂ] C₂ where
  toFun v := !₂[conj (v 0), conj (v 1)]
  invFun v := !₂[conj (v 0), conj (v 1)]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The unitary `(a, b) ↦ (a, -b)`. -/
def flipSecond : C₂ ≃ₗᵢ[ℂ] C₂ where
  toFun v := !₂[v 0, -v 1]
  invFun v := !₂[v 0, -v 1]
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem conjCoord_kramers (v : C₂) : kramers (conjCoord v) = conjCoord (kramers v) := by
  ext i; fin_cases i <;> simp [kramers, conjCoord]

/-- Class DIII on `ℂ²`. -/
def spaceDIII : ClassSpace (.real .DIII) where
  carrier := C₂
  finiteDimensional := inferInstance
  timeReversalOp _ _ := kramers
  particleHoleOp _ _ := conjCoord
  chiralOp h := nomatch h
  timeReversalOp_sq ε h v := by
    obtain rfl : ε = -1 := (Option.some.inj h).symm
    ext i; fin_cases i <;> simp [kramers]
  particleHoleOp_sq ε h v := by
    obtain rfl : ε = 1 := (Option.some.inj h).symm
    ext i; fin_cases i <;> simp [conjCoord]
  commute_ops ε h η h' v := conjCoord_kramers v
  chiralOp_sq h := nomatch h

/-- Class AIII on `ℂ²`. -/
def spaceAIII : ClassSpace .AIII where
  carrier := C₂
  finiteDimensional := inferInstance
  timeReversalOp _ h := nomatch h
  particleHoleOp _ h := nomatch h
  chiralOp _ := flipSecond
  timeReversalOp_sq _ h := nomatch h
  particleHoleOp_sq _ h := nomatch h
  commute_ops _ h := nomatch h
  chiralOp_sq h v := by ext i; fin_cases i <;> simp [flipSecond]

/-- An antiunitary of square `-1` needs at least two dimensions. -/
theorem classAII_not_one_dimensional (V : ClassSpace (.real .AII)) (e : V.carrier ≃ₗ[ℂ] ℂ) :
    False := by
  let T := V.timeReversalOp (-1) rfl
  let v := e.symm 1
  have hv : v ≠ 0 := by simp [v]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, T v = c • v :=
    ⟨e (T v), e.injective (by rw [map_smul]; simp [v])⟩
  have h := V.timeReversalOp_sq (-1) rfl v
  change T (T v) = _ at h
  rw [hc, LinearIsometryEquiv.map_smulₛₗ, hc, smul_smul] at h
  have h₁ := smul_left_injective ℂ hv h
  have h₂ := congrArg Complex.re h₁
  simp [Complex.mul_re] at h₂
  nlinarith [mul_self_nonneg c.re, mul_self_nonneg c.im]

theorem ops_square {L : CartanLabel} (V : ClassSpace L) (η : ℤˣ)
    (h : η ∈ L.particleHoleSquare) (v : V.carrier) :
    V.particleHoleOp η h (V.particleHoleOp η h v) = ((η : ℤ) : ℂ) • v :=
  V.particleHoleOp_sq η h v

/-- The product of the two antiunitaries squares to the product of their squares, so it gives the
chiral symmetry of a class that has both. -/
theorem product_square {L : CartanLabel} (V : ClassSpace L) (ε : ℤˣ) (h : ε ∈ L.timeReversalSquare)
    (η : ℤˣ) (h' : η ∈ L.particleHoleSquare) (v : V.carrier) :
    V.timeReversalOp ε h (V.particleHoleOp η h' (V.timeReversalOp ε h (V.particleHoleOp η h' v))) =
      ((ε * η : ℤˣ) : ℤ) • v := by
  rw [← V.commute_ops ε h η h' (V.particleHoleOp η h' v), V.particleHoleOp_sq,
    LinearIsometryEquiv.map_smulₛₗ, LinearIsometryEquiv.map_smulₛₗ, V.timeReversalOp_sq, smul_smul]
  simp [← Int.cast_smul_eq_zsmul ℂ, mul_comm]

/-- The chiral symmetry has eigenvalues `1` and `-1` alone: it moves no non-zero vector by the
phase `i`. -/
theorem chiral_not_phase (V : ClassSpace .AIII) (v : V.carrier) (hv : v ≠ 0) :
    V.chiralOp rfl v ≠ Complex.I • v := fun h => by
  have h₁ := V.chiralOp_sq rfl v
  rw [h, map_smul, h, smul_smul, Complex.I_mul_I, neg_one_smul] at h₁
  have h₂ : (2 : ℂ) • v = 0 := by rw [two_smul, eq_neg_iff_add_eq_zero.1 h₁.symm]
  exact hv ((smul_eq_zero.1 h₂).resolve_left two_ne_zero)

/-! ### Admissible families -/

theorem one_admissible_A {K : Type} [Neg K] : spaceA.IsAdmissible fun _ : K => 1 :=
  ⟨fun _ => ⟨fun _ _ => rfl, Function.bijective_id⟩, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun h => nomatch h)⟩

theorem neg_one_admissible_A {K : Type} [Neg K] : spaceA.IsAdmissible fun _ : K => -1 := by
  refine ⟨fun _ => ⟨fun x y => ?_, ?_⟩, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun h => nomatch h)⟩
  · simp
  · exact ⟨fun x y h => neg_injective h, fun y => ⟨-y, by simp⟩⟩

theorem zero_not_admissible : ¬ spaceA.IsAdmissible fun _ : ℤˣ => 0 := fun h => by
  have h₁ : (1 : ℂ) = (0 : ℂ) := (h.1 1).2.1 rfl
  exact one_ne_zero h₁

theorem imaginary_not_admissible :
    ¬ spaceA.IsAdmissible fun _ : ℤˣ => Complex.I • (1 : ℂ →L[ℂ] ℂ) := fun h => by
  have h₁ := (h.1 1).1 (1 : ℂ) (1 : ℂ)
  change (1 : ℂ) * conj (Complex.I * 1) = Complex.I * 1 * conj (1 : ℂ) at h₁
  norm_num [Complex.ext_iff] at h₁

theorem bijective_mul {c : ℂ} (hc : c ≠ 0) : Function.Bijective fun v : ℂ => c * v :=
  ⟨fun _ _ h => mul_left_cancel₀ hc h, fun v => ⟨c⁻¹ * v, mul_inv_cancel_left₀ hc v⟩⟩

/-- An odd real family on the two-point momentum space. -/
def oddFamily (k : ℤˣ) : ℂ →L[ℂ] ℂ := ((k : ℤ) : ℂ) • 1

theorem oddFamily_apply (k : ℤˣ) (v : ℂ) : oddFamily k v = ((k : ℤ) : ℂ) * v := rfl

theorem oddFamily_admissible_D : spaceD.IsAdmissible oddFamily := by
  refine ⟨fun k => ⟨fun (x y : ℂ) => ?_, ?_⟩, (fun _ h => nomatch h), fun ε h k (v : ℂ) => ?_,
    (fun h => nomatch h)⟩
  · show y * conj (oddFamily k x) = oddFamily k y * conj x
    simp [oddFamily_apply]; ring
  · exact bijective_mul (c := ((k : ℤ) : ℂ)) (by
      rcases Int.units_eq_one_or k with rfl | rfl <;> simp)
  · show (starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ) (oddFamily k v) = -oddFamily (-k) ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ) v)
    simp [oddFamily_apply, starₗᵢ_apply]

theorem oddFamily_not_admissible_AI : ¬ spaceAI.IsAdmissible oddFamily := fun h => by
  have h₁ : (starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ) (oddFamily 1 1) =
      oddFamily (-1) ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ) 1) := h.2.1 1 rfl 1 (1 : ℂ)
  norm_num [oddFamily_apply, starₗᵢ_apply] at h₁

theorem one_admissible_AI {K : Type} [Neg K] : spaceAI.IsAdmissible fun _ : K => 1 :=
  ⟨fun _ => ⟨fun _ _ => rfl, Function.bijective_id⟩, fun _ _ _ _ => rfl, (fun _ h => nomatch h),
    (fun h => nomatch h)⟩

theorem one_not_admissible_D : ¬ spaceD.IsAdmissible fun _ : ℤˣ => 1 := fun h => by
  have h₁ : (starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ) 1 = -((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ) 1) :=
    h.2.2.1 1 rfl 1 (1 : ℂ)
  norm_num [starₗᵢ_apply] at h₁

theorem one_not_admissible_AIII : ¬ spaceAIII.IsAdmissible fun _ : ℤˣ => 1 := fun h => by
  have h₁ : flipSecond !₂[1, 0] = -flipSecond !₂[1, 0] := h.2.2.2 rfl 1 !₂[1, 0]
  have h₂ := congrArg (fun v : C₂ => v 0) h₁
  norm_num [flipSecond] at h₂

/-! ### Pairs and their phases -/

/-- A constant pair. -/
def constPair {L : CartanLabel} {d : ℕ} (V : ClassSpace L) (a : V.carrier →L[ℂ] V.carrier)
    (h : V.IsAdmissible fun _ : EuclideanSpace ℝ (Fin d) => a) : MomentumPair L d :=
  ⟨V, ContinuousMap.const _ a, a, h, h, 0, fun _ _ => rfl⟩

theorem constPair_trivial {L : CartanLabel} {d : ℕ} (V : ClassSpace L)
    (a : V.carrier →L[ℂ] V.carrier)
    (h : V.IsAdmissible fun _ : EuclideanSpace ℝ (Fin d) => a) :
    (constPair V a h).IsTrivial := fun _ => rfl

/-- A pair in dimension zero. -/
def pointPair {L : CartanLabel} (V : ClassSpace L) (a b : V.carrier →L[ℂ] V.carrier)
    (ha : V.IsAdmissible fun _ : EuclideanSpace ℝ (Fin 0) => a)
    (hb : V.IsAdmissible fun _ : EuclideanSpace ℝ (Fin 0) => b) : MomentumPair L 0 :=
  ⟨V, ContinuousMap.const _ a, b, ha, hb, 0, fun k hk => by
    rw [Subsingleton.elim k 0, norm_zero] at hk
    exact (lt_irrefl _ hk).elim⟩

/-- The occupied and the empty level of class A in dimension zero. -/
def levelPair : MomentumPair .A 0 :=
  pointPair spaceA (-1) 1 neg_one_admissible_A one_admissible_A

theorem levelPair_not_trivial : ¬ levelPair.IsTrivial := fun h => by
  have h₁ : -(1 : ℂ) = 1 := DFunLike.congr_fun (h 0) (1 : ℂ)
  norm_num at h₁

variable {L : CartanLabel} {d : ℕ}

theorem eventually_const (P : MomentumPair L d) :
    ∃ R : ℝ, ∀ k : EuclideanSpace ℝ (Fin d), R < ‖k‖ → P.hamiltonian k = P.atInfinity :=
  P.eventually_eq

theorem det_real (V : ClassSpace L) (f : V.carrier →L[ℂ] V.carrier)
    (hf : (f : V.carrier →ₗ[ℂ] V.carrier).IsSymmetric) : (f.det : ℂ).im = 0 := by
  have := V.finiteDimensional
  let b := stdOrthonormalBasis ℂ V.carrier
  have hH := (LinearMap.isHermitian_toMatrix_iff b).2 hf
  have h₁ : f.det = (LinearMap.toMatrix b.toBasis b.toBasis
      (f : V.carrier →ₗ[ℂ] V.carrier)).det := (LinearMap.det_toMatrix _ _).symm
  have h₂ := congrArg Matrix.det hH.eq
  rw [Matrix.det_conjTranspose, ← h₁] at h₂
  exact Complex.conj_eq_iff_im.1 h₂

theorem det_ne_zero (V : ClassSpace L) (f : V.carrier →L[ℂ] V.carrier)
    (hf : Function.Bijective f) : (f.det : ℂ) ≠ 0 := by
  have := V.finiteDimensional
  exact (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2 hf)).ne_zero

/-- The product of the two determinants, a non-zero real number. -/
def detProduct (P : MomentumPair L d) : ℝ :=
  (P.hamiltonian 0).det.re * P.atInfinity.det.re

theorem re_det_ne_zero (V : ClassSpace L) (f : V.carrier →L[ℂ] V.carrier)
    (hs : (f : V.carrier →ₗ[ℂ] V.carrier).IsSymmetric) (hb : Function.Bijective f) :
    (f.det : ℂ).re ≠ 0 := fun h =>
  det_ne_zero V f hb (Complex.ext h (det_real V f hs))

theorem detProduct_ne_zero (P : MomentumPair L d) : detProduct P ≠ 0 :=
  mul_ne_zero (re_det_ne_zero _ _ (P.isAdmissible.1 0).1 (P.isAdmissible.1 0).2)
    (re_det_ne_zero _ _ (P.isAdmissible_atInfinity.1 0).1 (P.isAdmissible_atInfinity.1 0).2)

/-- The limit of a pair has a real determinant, being self-adjoint. -/
theorem atInfinity_det_real (P : MomentumPair L d) : (P.atInfinity.det : ℂ).im = 0 :=
  det_real _ _ (P.isAdmissible_atInfinity.1 0).1

theorem detProduct_homotopic {P Q : MomentumPair L d} (h : P.Homotopic Q) :
    (detProduct P < 0 ↔ detProduct Q < 0) := by
  obtain ⟨V, H, Hlim, h, h', R, hR, rfl, rfl⟩ := h
  have := V.finiteDimensional
  let f : unitInterval → ℝ := fun t => (H (t, 0)).det.re * (Hlim t).det.re
  have hf : Continuous f :=
    (Complex.continuous_re.comp (ContinuousLinearMap.continuous_det.comp
        (H.continuous.comp (continuous_id.prodMk continuous_const)))).mul
      (Complex.continuous_re.comp (ContinuousLinearMap.continuous_det.comp Hlim.continuous))
  have hne : ∀ t, f t ≠ 0 := fun t =>
    mul_ne_zero (re_det_ne_zero _ _ ((h t).1 0).1 ((h t).1 0).2)
      (re_det_ne_zero _ _ ((h' t).1 0).1 ((h' t).1 0).2)
  show f 0 < 0 ↔ f 1 < 0
  constructor <;> intro h₀ <;> by_contra h₁ <;> push Not at h₁
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨0, h₀.le⟩ ⟨1, h₁⟩
    exact hne t ht
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨1, h₀.le⟩ ⟨0, h₁⟩
    exact hne t ht

theorem det_sum {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]
    (e : E ≃ₗᵢ[ℂ] WithLp 2 (F × G)) (f : E →L[ℂ] E) (g : F →L[ℂ] F) (k : G →L[ℂ] G)
    (h : ∀ v, e (f v) = WithLp.toLp 2 (g (e v).fst, k (e v).snd)) :
    f.det = g.det * k.det := by
  let e' : E ≃ₗ[ℂ] F × G := e.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ (F × G))
  have h₁ : (e'.toLinearMap ∘ₗ (f : E →ₗ[ℂ] E) ∘ₗ e'.symm.toLinearMap) =
      LinearMap.prodMap (g : F →ₗ[ℂ] F) (k : G →ₗ[ℂ] G) := by
    refine LinearMap.ext fun w => ?_
    have := h (e'.symm w)
    have hw : e (e'.symm w) = WithLp.toLp 2 w := by simp [e']
    rw [hw] at this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prodMap_apply]
    show WithLp.ofLp (e (f (e'.symm w))) = _
    rw [this]
    rfl
  have h₂ := congrArg LinearMap.det h₁
  rw [LinearMap.det_conj, LinearMap.det_prodMap] at h₂
  exact h₂

theorem detProduct_sum {P Q R : MomentumPair L d} (h : P.IsDirectSum Q R) :
    detProduct P = detProduct Q * detProduct R := by
  obtain ⟨e, -, -, -, hH, hlim⟩ := h
  have := Q.space.finiteDimensional
  have := R.space.finiteDimensional
  rw [detProduct, detProduct, detProduct,
    det_sum e (P.hamiltonian 0) (Q.hamiltonian 0) (R.hamiltonian 0) (hH 0),
    det_sum e _ _ _ hlim, Complex.mul_re, Complex.mul_re,
    det_real _ _ (Q.isAdmissible.1 0).1, det_real _ _ (Q.isAdmissible_atInfinity.1 0).1]
  ring

/-- The parity of the number of levels that cross zero between `H_∞` and `H(0)`. -/
def parity : MomentumPhases L d →+ ZMod 2 :=
  QuotientAddGroup.lift (phaseRelations L d)
    (FreeAbelianGroup.lift fun P => if detProduct P < 0 then 1 else 0) <| by
    rw [phaseRelations, AddSubgroup.closure_le]
    rintro a ((⟨P, Q, h, rfl⟩ | ⟨P, Q, R, h, rfl⟩) | ⟨P, h, rfl⟩) <;>
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    · simp only [detProduct_homotopic h, sub_self]
    · have hQ := detProduct_ne_zero Q
      have hR := detProduct_ne_zero R
      rw [detProduct_sum h]
      rcases hQ.lt_or_gt with hQ | hQ <;> rcases hR.lt_or_gt with hR | hR <;>
        simp [mul_neg_iff, hQ, hR, hQ.not_gt, hR.not_gt]
    · rw [if_neg]
      rw [detProduct, h 0]
      exact not_lt.2 (mul_self_nonneg _)

theorem parity_mk (P : MomentumPair L d) :
    parity (MomentumPhases.mk P) = if detProduct P < 0 then 1 else 0 := by
  show FreeAbelianGroup.lift _ (FreeAbelianGroup.of P) = _
  rw [FreeAbelianGroup.lift_apply_of]

/-- The single crossed level is a non-zero phase. -/
theorem mk_levelPair_ne_zero : MomentumPhases.mk levelPair ≠ 0 := fun h => by
  have h₁ := congrArg parity h
  rw [map_zero, parity_mk, if_pos] at h₁
  · exact one_ne_zero h₁
  · show ((-1 : ℂ →L[ℂ] ℂ).det).re * ((1 : ℂ →L[ℂ] ℂ).det).re < 0
    simp [ContinuousLinearMap.det]

theorem mk_trivial (P : MomentumPair L d) (h : P.IsTrivial) : MomentumPhases.mk P = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr ⟨P, h, rfl⟩))

theorem mk_homotopic {P Q : MomentumPair L d} (h : P.Homotopic Q) :
    MomentumPhases.mk P = MomentumPhases.mk Q := by
  have h₁ : (QuotientAddGroup.mk (FreeAbelianGroup.of P - .of Q) : MomentumPhases L d) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.subset_closure (Or.inl (Or.inl ⟨P, Q, h, rfl⟩)))
  exact sub_eq_zero.1 h₁

theorem mk_sum {P Q R : MomentumPair L d} (h : P.IsDirectSum Q R) :
    MomentumPhases.mk P = MomentumPhases.mk Q + MomentumPhases.mk R := by
  have h₁ : (QuotientAddGroup.mk (FreeAbelianGroup.of P - .of Q - .of R) : MomentumPhases L d) =
      0 := (QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.subset_closure (Or.inl (Or.inr ⟨P, Q, R, h, rfl⟩)))
  exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans h₁)

/-- **The universal property.**  A quantity of pairs that is kept by homotopies, adds up under
direct sums and vanishes on constant pairs is a homomorphism from the group of phases, and one
only. -/
theorem existsUnique_hom {A : Type*} [AddCommGroup A] (f : MomentumPair L d → A)
    (hf : ∀ P Q : MomentumPair L d, P.Homotopic Q → f P = f Q)
    (hs : ∀ P Q R : MomentumPair L d, P.IsDirectSum Q R → f P = f Q + f R)
    (ht : ∀ P : MomentumPair L d, P.IsTrivial → f P = 0) :
    ∃! φ : MomentumPhases L d →+ A, ∀ P, φ (.mk P) = f P := by
  refine ⟨QuotientAddGroup.lift (phaseRelations L d) (FreeAbelianGroup.lift f) ?_,
    fun P => FreeAbelianGroup.lift_apply_of f P, fun ψ hψ => ?_⟩
  · rw [phaseRelations, AddSubgroup.closure_le]
    rintro a ((⟨P, Q, h, rfl⟩ | ⟨P, Q, R, h, rfl⟩) | ⟨P, h, rfl⟩)
    · simp [hf P Q h]
    · simp [hs P Q R h]
    · simp [ht P h]
  · refine QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ fun P => ?_)
    exact (hψ P).trans (FreeAbelianGroup.lift_apply_of f P).symm

theorem homotopic_refl (P : MomentumPair L d) : P.Homotopic P := by
  obtain ⟨V, H, a, hH, ha, R, hR⟩ := P
  exact ⟨V, H.comp ContinuousMap.snd, ContinuousMap.const _ a, fun _ => hH, fun _ => ha, R,
    fun _ k hk => hR k hk, rfl, rfl⟩

/-- A crossed level is not homotopic to a constant pair. -/
theorem levelPair_not_homotopic :
    ¬ levelPair.Homotopic (constPair spaceA 1 one_admissible_A) := fun h =>
  mk_levelPair_ne_zero ((mk_homotopic h).trans (mk_trivial _ (constPair_trivial _ _ _)))

/-- The height of the bump above `1`. -/
def bump (k : EuclideanSpace ℝ (Fin 1)) : ℝ := max 0 (1 - ‖k‖)

theorem scalar_admissible_A {K : Type} [Neg K] (f : K → ℝ) (hf : ∀ k, 0 < f k) :
    spaceA.IsAdmissible fun k => ((f k : ℂ) • (1 : ℂ →L[ℂ] ℂ)) := by
  refine ⟨fun k => ⟨fun (x y : ℂ) => ?_, ?_⟩, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun h => nomatch h)⟩
  · show y * conj ((f k : ℂ) * x) = (f k : ℂ) * y * conj x
    simp; ring
  · exact bijective_mul (c := (f k : ℂ)) (by exact_mod_cast (hf k).ne')

/-- A family that varies near the origin and is `1` outside the unit ball. -/
def bumpFamily : C(unitInterval × EuclideanSpace ℝ (Fin 1), ℂ →L[ℂ] ℂ) :=
  ⟨fun p => ((1 + (1 - (p.1 : ℝ)) * bump p.2 : ℝ) : ℂ) • 1, by unfold bump; fun_prop⟩

/-- The bump pair in dimension one. -/
def bumpPair (t : unitInterval) : MomentumPair .A 1 :=
  ⟨spaceA, bumpFamily.comp ((ContinuousMap.const _ t).prodMk (ContinuousMap.id _)), 1,
    scalar_admissible_A _ fun k => by
      have : (0 : ℝ) ≤ (1 - (t : ℝ)) * bump k :=
        mul_nonneg (sub_nonneg.2 t.2.2) (le_max_left _ _)
      show 0 < 1 + (1 - (t : ℝ)) * bump k
      linarith,
    one_admissible_A, 1, fun k hk => by
      show ((1 + (1 - (t : ℝ)) * bump k : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) = 1
      rw [bump, max_eq_left (by linarith)]
      simp⟩

theorem bumpPair_not_trivial : ¬ (bumpPair 0).IsTrivial := fun h => by
  have h₁ : ((1 + (1 - ((0 : unitInterval) : ℝ)) * bump 0 : ℝ) : ℂ) * 1 = 1 :=
    DFunLike.congr_fun (h 0) (1 : ℂ)
  norm_num [bump] at h₁

theorem bumpPair_homotopic : (bumpPair 0).Homotopic (bumpPair 1) :=
  ⟨spaceA, bumpFamily, ContinuousMap.const _ 1, fun t => (bumpPair t).isAdmissible,
    fun _ => one_admissible_A, 1, fun t k hk => by
      show ((1 + (1 - (t : ℝ)) * bump k : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) = 1
      rw [bump, max_eq_left (by linarith)]
      simp, rfl, rfl⟩

/-- A non-constant pair can have zero phase. -/
theorem mk_bumpPair : MomentumPhases.mk (bumpPair 0) = 0 := by
  rw [mk_homotopic bumpPair_homotopic]
  refine mk_trivial _ fun k => ?_
  show ((1 + (1 - ((1 : unitInterval) : ℝ)) * bump k : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ) = 1
  simp

/-- The diagonal operator on `ℂ ⊕ ℂ`. -/
def diag (a : ℂ) : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := a • 1

theorem diag_admissible {K : Type} [Neg K] (a : ℝ) (ha : a ≠ 0) :
    spaceA₂.IsAdmissible fun _ : K => diag (a : ℂ) := by
  refine ⟨fun _ => ⟨fun (x y : WithLp 2 (ℂ × ℂ)) => ?_, ?_⟩, (fun _ h => nomatch h),
    (fun _ h => nomatch h), (fun h => nomatch h)⟩
  · show inner ℂ ((a : ℂ) • x) y = inner ℂ x ((a : ℂ) • y)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  · have hne : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    exact ⟨smul_right_injective _ hne,
      fun (y : WithLp 2 (ℂ × ℂ)) => ⟨(a : ℂ)⁻¹ • y, smul_inv_smul₀ hne y⟩⟩

/-- Two crossed levels. -/
def doublePair : MomentumPair .A 0 :=
  pointPair spaceA₂ (diag ((-1 : ℝ) : ℂ)) (diag ((1 : ℝ) : ℂ))
    (diag_admissible _ (by norm_num)) (diag_admissible _ (by norm_num))

theorem doublePair_isDirectSum : doublePair.IsDirectSum levelPair levelPair := by
  refine ⟨LinearIsometryEquiv.refl ℂ _, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun h => nomatch h), fun _ (v : WithLp 2 (ℂ × ℂ)) => ?_, fun (v : WithLp 2 (ℂ × ℂ)) => ?_⟩
  · show ((-1 : ℝ) : ℂ) • v = WithLp.toLp 2 (-v.fst, -v.snd)
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  · show ((1 : ℝ) : ℂ) • v = WithLp.toLp 2 (v.fst, v.snd)
    exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

theorem mk_doublePair :
    MomentumPhases.mk doublePair = MomentumPhases.mk levelPair + MomentumPhases.mk levelPair :=
  mk_sum doublePair_isDirectSum

theorem isDirectSum_finrank {P Q R : MomentumPair L d} (h : P.IsDirectSum Q R) :
    Module.finrank ℂ P.space.carrier =
      Module.finrank ℂ Q.space.carrier + Module.finrank ℂ R.space.carrier := by
  have := Q.space.finiteDimensional
  have := R.space.finiteDimensional
  obtain ⟨e, -⟩ := h
  rw [(e.toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)).finrank_eq, Module.finrank_prod]

theorem levelPair_not_isDirectSum : ¬ levelPair.IsDirectSum levelPair levelPair := fun h => by
  have h₁ : Module.finrank ℂ ℂ = Module.finrank ℂ ℂ + Module.finrank ℂ ℂ := isDirectSum_finrank h
  simp at h₁

/-! ### The symmetries in a direct sum -/

/-- The antiunitary `(a, b) ↦ (s ā, t b̄)` of two signs `s` and `t`. -/
def signConj (s t : ℤˣ) : C₂ ≃ₗᵢ⋆[ℂ] C₂ where
  toFun v := !₂[((s : ℤ) : ℂ) * conj (v 0), ((t : ℤ) : ℂ) * conj (v 1)]
  invFun v := !₂[((s : ℤ) : ℂ) * conj (v 0), ((t : ℤ) : ℂ) * conj (v 1)]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]
  left_inv v := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      ext i <;> fin_cases i <;> simp
  right_inv v := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      ext i <;> fin_cases i <;> simp
  norm_map' v := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem signConj_apply (s t : ℤˣ) (v : C₂) :
    signConj s t v = !₂[((s : ℤ) : ℂ) * conj (v 0), ((t : ℤ) : ℂ) * conj (v 1)] := rfl

/-- Class BDI on `ℂ²`: time reversal is `s` times the conjugation of coordinates, and particle-hole
conjugation is `t` times the conjugation with a sign in the second coordinate. -/
def spaceBDI (s t : ℤˣ) : ClassSpace (.real .BDI) where
  carrier := C₂
  finiteDimensional := inferInstance
  timeReversalOp _ _ := signConj s s
  particleHoleOp _ _ := signConj t (-t)
  chiralOp h := nomatch h
  timeReversalOp_sq ε h v := by
    obtain rfl : ε = 1 := (Option.some.inj h).symm
    rcases Int.units_eq_one_or s with rfl | rfl <;> ext i <;> fin_cases i <;> simp [signConj_apply]
  particleHoleOp_sq ε h v := by
    obtain rfl : ε = 1 := (Option.some.inj h).symm
    rcases Int.units_eq_one_or t with rfl | rfl <;> ext i <;> fin_cases i <;> simp [signConj_apply]
  commute_ops ε h η h' v := by
    ext i; fin_cases i <;> simp [signConj_apply] <;> ring
  chiralOp_sq h := nomatch h

/-- The operator with off-diagonal entries `z̄` and `z`. -/
def hop (z : ℂ) : C₂ →L[ℂ] C₂ := LinearMap.toContinuousLinearMap
  { toFun := fun v => !₂[conj z * v 1, z * v 0]
    map_add' := fun v w => by ext i; fin_cases i <;> simp [mul_add]
    map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm] }

theorem hop_apply (z : ℂ) (v : C₂) : hop z v = !₂[conj z * v 1, z * v 0] := rfl

theorem continuous_hop : Continuous hop := by
  have h : hop = fun z : ℂ => (z.re : ℂ) • hop 1 + (z.im : ℂ) • hop Complex.I := by
    ext z v i
    fin_cases i <;> simp [hop_apply, Complex.ext_iff, sub_eq_add_neg]
  rw [h]
  fun_prop

theorem hop_hop (z : ℂ) (v : C₂) : hop z (hop z v) = (conj z * z) • v := by
  ext i; fin_cases i <;> simp [hop_apply] <;> ring

theorem hop_bijective {z : ℂ} (hz : z ≠ 0) : Function.Bijective (hop z) := by
  have h : conj z * z ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hz) hz
  refine ⟨fun v w e => smul_right_injective C₂ h ?_, fun v => ⟨(conj z * z)⁻¹ • hop z v, ?_⟩⟩
  · show (conj z * z) • v = (conj z * z) • w
    rw [← hop_hop, ← hop_hop, e]
  · rw [map_smul, hop_hop, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem hop_isSymmetric (z : ℂ) : (hop z : C₂ →ₗ[ℂ] C₂).IsSymmetric := fun v w => by
  show inner ℂ (hop z v) w = inner ℂ v (hop z w)
  simp [hop_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- In class AIII a family of hoppings between the two sites of a cell is admissible when it vanishes
nowhere: the chiral symmetry does not relate opposite momenta. -/
theorem hop_admissible_AIII_iff {K : Type} [Neg K] (z : K → ℂ) :
    (spaceAIII.IsAdmissible fun k => hop (z k)) ↔ ∀ k, z k ≠ 0 := by
  refine ⟨fun h k hk => ?_, fun hz => ⟨fun k => ⟨hop_isSymmetric _, hop_bijective (hz k)⟩,
    (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ k (v : C₂) => ?_⟩⟩
  · have h₁ : (!₂[1, 0] : C₂) = 0 := (h.1 k).2.1 (by
      show hop (z k) !₂[1, 0] = hop (z k) 0
      simp [hop_apply, hk])
    simpa using congrArg (fun v : C₂ => v 0) h₁
  · show flipSecond (hop (z k) v) = -hop (z k) (flipSecond v)
    ext i; fin_cases i <;> simp [hop_apply, flipSecond]

theorem hop_admissible {K : Type} [Neg K] (s t : ℤˣ) (z : K → ℂ) (hz : ∀ k, z k ≠ 0)
    (hc : ∀ k, z (-k) = conj (z k)) : (spaceBDI s t).IsAdmissible fun k => hop (z k) := by
  refine ⟨fun k => ⟨hop_isSymmetric _, hop_bijective (hz k)⟩, fun _ _ k (v : C₂) => ?_,
    fun _ _ k (v : C₂) => ?_, fun h => nomatch h⟩
  · show signConj s s (hop (z k) v) = hop (z (-k)) (signConj s s v)
    rw [hc]
    ext i; fin_cases i <;> simp [hop_apply, signConj_apply] <;> ring
  · show signConj t (-t) (hop (z k) v) = -hop (z (-k)) (signConj t (-t) v)
    rw [hc]
    ext i; fin_cases i <;> simp [hop_apply, signConj_apply] <;> ring

/-- The entry `1 + i k (1 - |k|)` of the Hamiltonian near the origin, and `1` elsewhere. -/
def entry (k : EuclideanSpace ℝ (Fin 1)) : ℂ := ⟨1, k 0 * bump k⟩

/-- A chain of class BDI with the signs `s` and `t` in its symmetries. -/
def chain (s t : ℤˣ) : MomentumPair (.real .BDI) 1 :=
  ⟨spaceBDI s t, ⟨fun k => hop (entry k), continuous_hop.comp (by
      have h : entry = fun k => ((1 : ℝ) : ℂ) + ((k 0 * bump k : ℝ) : ℂ) * Complex.I :=
        funext fun k => Complex.mk_eq_add_mul_I _ _
      rw [h]
      unfold bump
      fun_prop)⟩,
    hop 1,
    hop_admissible s t entry (fun k h => one_ne_zero (congrArg Complex.re h)) fun k =>
      Complex.ext rfl (by simp [entry, bump]),
    hop_admissible s t (fun _ => 1) (fun _ => one_ne_zero) fun _ => (map_one _).symm,
    1, fun k hk => congrArg hop (Complex.ext rfl (by simp [entry, bump, hk.le]))⟩

/-- The system of dimension zero. -/
def emptySpace (L : CartanLabel) : ClassSpace L where
  carrier := EuclideanSpace ℂ (Fin 0)
  finiteDimensional := inferInstance
  timeReversalOp _ _ :=
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, norm_map' := fun _ => rfl, map_smul' := fun _ _ => Subsingleton.elim _ _ }
  particleHoleOp _ _ :=
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, norm_map' := fun _ => rfl, map_smul' := fun _ _ => Subsingleton.elim _ _ }
  chiralOp _ := LinearIsometryEquiv.refl ℂ _
  timeReversalOp_sq _ _ _ := Subsingleton.elim _ _
  particleHoleOp_sq _ _ _ := Subsingleton.elim _ _
  commute_ops _ _ _ _ _ := Subsingleton.elim _ _
  chiralOp_sq _ _ := Subsingleton.elim _ _

instance (L : CartanLabel) : Unique (emptySpace L).carrier :=
  inferInstanceAs (Unique (EuclideanSpace ℂ (Fin 0)))

/-- The pair of dimension zero. -/
def emptyPair (L : CartanLabel) (d : ℕ) : MomentumPair L d :=
  have h : (emptySpace L).IsAdmissible fun _ : EuclideanSpace ℝ (Fin d) => 0 :=
    ⟨fun _ => ⟨fun _ _ => rfl, fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩,
      fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _⟩
  ⟨emptySpace L, ContinuousMap.const _ 0, 0, h, h, 0, fun _ _ => rfl⟩

/-- Every pair is the direct sum of itself and the pair of dimension zero. -/
theorem isDirectSum_emptyPair (P : MomentumPair L d) : P.IsDirectSum P (emptyPair L d) :=
  have h : ∀ (v : P.space.carrier) (a b : EuclideanSpace ℂ (Fin 0)),
      WithLp.toLp 2 (v, a) = WithLp.toLp 2 (v, b) := fun v a b => by rw [Subsingleton.elim a b]
  ⟨(LinearIsometryEquiv.withLpProdUnique 2 ℂ P.space.carrier (emptySpace L).carrier).symm,
    fun _ _ _ => h _ _ _, fun _ _ _ => h _ _ _, fun _ _ => h _ _ _, fun _ _ => h _ _ _,
    fun _ => h _ _ _⟩

/-- A map that commutes with the hoppings of the chain keeps the first site. -/
theorem apply_one_eq_zero {f : C₂ → C₂} (hf : ∀ (c : ℂ) v, f (c • v) = c • f v)
    (hH : ∀ k, f (hop (entry k) !₂[1, 0]) = hop (entry k) (f !₂[1, 0]))
    (hlim : f (hop 1 !₂[1, 0]) = hop 1 (f !₂[1, 0])) : f !₂[1, 0] 1 = 0 := by
  let k : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
  have hk : (entry k).im = 1 / 4 := by
    simp [entry, bump, k]
    norm_num
  have hz : entry k • hop 1 (f !₂[1, 0]) = hop (entry k) (f !₂[1, 0]) := by
    rw [← hlim, ← hf, ← hH]
    congr 1
    ext i; fin_cases i <;> simp [hop_apply]
  have a4 : (entry k - conj (entry k)) * f !₂[1, 0] 1 = 0 := by
    rw [sub_mul, sub_eq_zero]
    simpa [hop_apply] using congrArg (fun w : C₂ => w 0) hz
  refine (mul_eq_zero.1 a4).resolve_left fun a5 => ?_
  have := congrArg Complex.im a5
  simp [hk] at this

/-- **Both antiunitary symmetries belong to a system**: the chain with a sign in only one of them is
another chain. -/
theorem eq_of_chain_isDirectSum {s t : ℤˣ}
    (h : (chain s t).IsDirectSum (chain 1 1) (emptyPair (.real .BDI) 1)) : s = t := by
  obtain ⟨e, hT, hC, -, hH, hlim⟩ := h
  let v : C₂ := !₂[1, 0]
  let f : C₂ → C₂ := fun v => (e v).fst
  have hf : ∀ (c : ℂ) v, f (c • v) = c • f v := fun c v => congrArg WithLp.fst (map_smul e c v)
  have eT : f (signConj s s v) = signConj 1 1 (f v) := congrArg WithLp.fst (hT 1 rfl v)
  have eC : f (signConj t (-t) v) = signConj 1 (-1) (f v) := congrArg WithLp.fst (hC 1 rfl v)
  have eH : ∀ k, f (hop (entry k) v) = hop (entry k) (f v) := fun k => congrArg WithLp.fst (hH k v)
  have el : f (hop 1 v) = hop 1 (f v) := congrArg WithLp.fst (hlim v)
  rw [show signConj s s v = ((s : ℤ) : ℂ) • v by
    ext i; fin_cases i <;> simp [signConj_apply, v], hf] at eT
  rw [show signConj t (-t) v = ((t : ℤ) : ℂ) • v by
    ext i; fin_cases i <;> simp [signConj_apply, v], hf] at eC
  by_contra hst
  have hs : s = -t := Int.units_ne_iff_eq_neg.1 hst
  have h0 : f v 0 = 0 := by
    have a1 := congrArg (fun w : C₂ => w 0) eT
    have a2 := congrArg (fun w : C₂ => w 0) eC
    rw [hs] at a1
    simp only [signConj_apply] at a1 a2
    have a3 : -(((t : ℤ) : ℂ) * f v 0) = ((t : ℤ) : ℂ) * f v 0 := by
      simpa using a1.trans a2.symm
    simpa using neg_eq_self.1 a3
  have h5 : f v 1 = 0 := apply_one_eq_zero hf eH el
  have hv : e v = 0 := WithLp.ofLp_injective 2 (Prod.ext
    (show f v = 0 by ext i; fin_cases i <;> simp [h0, h5])
    (Subsingleton.elim (α := EuclideanSpace ℂ (Fin 0)) _ _))
  exact one_ne_zero (α := ℂ)
    (congrArg (fun w : C₂ => w 0) ((map_eq_zero_iff e e.injective).1 hv))

/-- The unitary `(a, b) ↦ (t a, -t b)` of a sign `t`. -/
def signFlip (t : ℤˣ) : C₂ ≃ₗᵢ[ℂ] C₂ where
  toFun v := !₂[((t : ℤ) : ℂ) * v 0, -((t : ℤ) : ℂ) * v 1]
  invFun v := !₂[((t : ℤ) : ℂ) * v 0, -((t : ℤ) : ℂ) * v 1]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]
  left_inv v := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> ext i <;> fin_cases i <;> simp
  right_inv v := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> ext i <;> fin_cases i <;> simp
  norm_map' v := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem signFlip_apply (t : ℤˣ) (v : C₂) :
    signFlip t v = !₂[((t : ℤ) : ℂ) * v 0, -((t : ℤ) : ℂ) * v 1] := rfl

/-- Class AIII on `ℂ²` with the chiral symmetry `(a, b) ↦ (t a, -t b)`. -/
def signedAIII (t : ℤˣ) : ClassSpace .AIII where
  carrier := C₂
  finiteDimensional := inferInstance
  timeReversalOp _ h := nomatch h
  particleHoleOp _ h := nomatch h
  chiralOp _ := signFlip t
  timeReversalOp_sq _ h := nomatch h
  particleHoleOp_sq _ h := nomatch h
  commute_ops _ h := nomatch h
  chiralOp_sq _ v := (signFlip t).left_inv v

theorem signedAIII_isAdmissible {K : Type} [Neg K] (t : ℤˣ) (z : K → ℂ) (hz : ∀ k, z k ≠ 0) :
    (signedAIII t).IsAdmissible fun k => hop (z k) :=
  ⟨fun k => ⟨hop_isSymmetric _, hop_bijective (hz k)⟩, (fun _ h => nomatch h),
    (fun _ h => nomatch h), fun _ k (v : C₂) => by
      show signFlip t (hop (z k) v) = -hop (z k) (signFlip t v)
      ext i; fin_cases i <;> simp [hop_apply, signFlip_apply] <;> ring⟩

/-- The chain in class AIII with the sign `t` in its chiral symmetry. -/
def chiralChain (t : ℤˣ) : MomentumPair .AIII 1 :=
  ⟨signedAIII t, (chain 1 1).hamiltonian, hop 1,
    signedAIII_isAdmissible t entry fun _ h => one_ne_zero (congrArg Complex.re h),
    signedAIII_isAdmissible t (fun _ => 1) fun _ => one_ne_zero, (chain 1 1).eventually_eq⟩

/-- **The chiral symmetry belongs to a system**: the chain with the opposite one is another
chain. -/
theorem eq_one_of_chiralChain_isDirectSum {t : ℤˣ}
    (h : (chiralChain t).IsDirectSum (chiralChain 1) (emptyPair .AIII 1)) : t = 1 := by
  obtain ⟨e, -, -, hS, hH, hlim⟩ := h
  let f : C₂ → C₂ := fun v => (e v).fst
  have hf : ∀ (c : ℂ) v, f (c • v) = c • f v := fun c v => congrArg WithLp.fst (map_smul e c v)
  have h1 : f !₂[1, 0] 1 = 0 := apply_one_eq_zero hf
    (fun k => congrArg WithLp.fst (hH k _)) (congrArg WithLp.fst (hlim _))
  by_contra ht
  obtain rfl : t = -1 := (Int.units_eq_one_or t).resolve_left ht
  have eS : f (signFlip (-1) !₂[1, 0]) = signFlip 1 (f !₂[1, 0]) := congrArg WithLp.fst (hS rfl _)
  rw [show signFlip (-1) !₂[1, 0] = (-1 : ℂ) • (!₂[1, 0] : C₂) by
    ext i; fin_cases i <;> simp [signFlip_apply], hf] at eS
  have h0 : f !₂[1, 0] 0 = 0 := by
    simpa [signFlip_apply, neg_eq_self] using congrArg (fun w : C₂ => w 0) eS
  have hv : e !₂[1, 0] = 0 := WithLp.ofLp_injective 2 (Prod.ext
    (show f !₂[1, 0] = 0 by ext i; fin_cases i <;> simp [h0, h1])
    (Subsingleton.elim (α := EuclideanSpace ℂ (Fin 0)) _ _))
  exact one_ne_zero (α := ℂ)
    (congrArg (fun w : C₂ => w 0) ((map_eq_zero_iff e e.injective).1 hv))

/-! ### Direct sums -/

/-- **Isometric pairs have the same phase**: only the symmetries and the two operators count, not
the space on which they are written. -/
theorem mk_eq_of_isometry {P Q : MomentumPair L d} (e : P.space.carrier ≃ₗᵢ[ℂ] Q.space.carrier)
    (hT : ∀ ε h v, e (P.space.timeReversalOp ε h v) = Q.space.timeReversalOp ε h (e v))
    (hC : ∀ ε h v, e (P.space.particleHoleOp ε h v) = Q.space.particleHoleOp ε h (e v))
    (hS : ∀ h v, e (P.space.chiralOp h v) = Q.space.chiralOp h (e v))
    (hH : ∀ k v, e (P.hamiltonian k v) = Q.hamiltonian k (e v))
    (hlim : ∀ v, e (P.atInfinity v) = Q.atInfinity (e v)) :
    MomentumPhases.mk P = MomentumPhases.mk Q := by
  have h : ∀ {v w : Q.space.carrier} (a b : EuclideanSpace ℂ (Fin 0)), v = w →
      WithLp.toLp 2 (v, a) = WithLp.toLp 2 (w, b) := fun a b hv => by
    rw [hv, Subsingleton.elim a b]
  have hsum : P.IsDirectSum Q (emptyPair L d) :=
    ⟨e.trans (LinearIsometryEquiv.withLpProdUnique 2 ℂ Q.space.carrier (emptySpace L).carrier).symm,
      fun _ _ _ => h _ _ (hT _ _ _), fun _ _ _ => h _ _ (hC _ _ _), fun _ _ => h _ _ (hS _ _),
      fun _ _ => h _ _ (hH _ _), fun _ => h _ _ (hlim _)⟩
  rw [mk_sum hsum, mk_trivial (emptyPair L d) fun _ => rfl, add_zero]

section DirectSum

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W]

/-- The orthogonal sum of two symmetries, both unitary or both antiunitary. -/
def sumIsometry {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (f : V ≃ₛₗᵢ[σ] V)
    (g : W ≃ₛₗᵢ[σ] W) : WithLp 2 (V × W) ≃ₛₗᵢ[σ] WithLp 2 (V × W) where
  toFun v := WithLp.toLp 2 (f v.fst, g v.snd)
  invFun v := WithLp.toLp 2 (f.symm v.fst, g.symm v.snd)
  map_add' v w := WithLp.ofLp_injective 2 (Prod.ext (map_add f _ _) (map_add g _ _))
  map_smul' c v := WithLp.ofLp_injective 2 (Prod.ext (map_smulₛₗ f _ _) (map_smulₛₗ g _ _))
  left_inv v := WithLp.ofLp_injective 2 (Prod.ext (f.symm_apply_apply _) (g.symm_apply_apply _))
  right_inv v := WithLp.ofLp_injective 2 (Prod.ext (f.apply_symm_apply _) (g.apply_symm_apply _))
  norm_map' v := by simp [WithLp.prod_norm_eq_of_L2]

/-- The sum of two operators. -/
def sumOp (A : V →L[ℂ] V) (B : W →L[ℂ] W) : WithLp 2 (V × W) →L[ℂ] WithLp 2 (V × W) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ V W
  (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ V W)).comp
      (A.comp ((ContinuousLinearMap.fst ℂ V W).comp e.toContinuousLinearMap)) +
    (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ V W)).comp
      (B.comp ((ContinuousLinearMap.snd ℂ V W).comp e.toContinuousLinearMap))

theorem sumOp_apply (A : V →L[ℂ] V) (B : W →L[ℂ] W) (v : WithLp 2 (V × W)) :
    sumOp A B v = WithLp.toLp 2 (A v.fst, B v.snd) :=
  WithLp.ofLp_injective 2 (Prod.ext (by simp [sumOp]) (by simp [sumOp]))

/-- The direct sum of two systems. -/
def sumSpace (V W : ClassSpace L) : ClassSpace L where
  carrier := WithLp 2 (V.carrier × W.carrier)
  finiteDimensional := by
    have := V.finiteDimensional
    have := W.finiteDimensional
    infer_instance
  timeReversalOp ε h := sumIsometry (V.timeReversalOp ε h) (W.timeReversalOp ε h)
  particleHoleOp ε h := sumIsometry (V.particleHoleOp ε h) (W.particleHoleOp ε h)
  chiralOp h := sumIsometry (V.chiralOp h) (W.chiralOp h)
  timeReversalOp_sq ε h v := WithLp.ofLp_injective 2
    (Prod.ext (V.timeReversalOp_sq ε h v.fst) (W.timeReversalOp_sq ε h v.snd))
  particleHoleOp_sq ε h v := WithLp.ofLp_injective 2
    (Prod.ext (V.particleHoleOp_sq ε h v.fst) (W.particleHoleOp_sq ε h v.snd))
  commute_ops ε h η h' v := WithLp.ofLp_injective 2
    (Prod.ext (V.commute_ops ε h η h' v.fst) (W.commute_ops ε h η h' v.snd))
  chiralOp_sq h v := WithLp.ofLp_injective 2
    (Prod.ext (V.chiralOp_sq h v.fst) (W.chiralOp_sq h v.snd))

theorem sumOp_admissible {K : Type} [Neg K] {V W : ClassSpace L}
    {H : K → V.carrier →L[ℂ] V.carrier} {H' : K → W.carrier →L[ℂ] W.carrier}
    (h : V.IsAdmissible H) (h' : W.IsAdmissible H') :
    (sumSpace V W).IsAdmissible fun k => sumOp (H k) (H' k) := by
  have key : ∀ k (v : WithLp 2 (V.carrier × W.carrier)),
      sumOp (H k) (H' k) v = WithLp.toLp 2 (H k v.fst, H' k v.snd) := fun k v => sumOp_apply _ _ v
  refine ⟨fun k => ⟨fun (x y : WithLp 2 (V.carrier × W.carrier)) => ?_, fun x y hxy => ?_,
    fun (y : WithLp 2 (V.carrier × W.carrier)) => ?_⟩,
    fun ε hε k (v : WithLp 2 (V.carrier × W.carrier)) => ?_,
    fun ε hε k (v : WithLp 2 (V.carrier × W.carrier)) => ?_,
    fun hε k (v : WithLp 2 (V.carrier × W.carrier)) => ?_⟩
  · show inner ℂ (sumOp (H k) (H' k) x) y = inner ℂ x (sumOp (H k) (H' k) y)
    rw [key, key, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) ((h.1 k).1 _ _) ((h'.1 k).1 _ _)
  · have hxy' : WithLp.toLp 2 (H k (WithLp.fst x), H' k (WithLp.snd x)) =
        WithLp.toLp 2 (H k (WithLp.fst y), H' k (WithLp.snd y)) :=
      (key k x).symm.trans (hxy.trans (key k y))
    exact WithLp.ofLp_injective 2 (Prod.ext ((h.1 k).2.1 (congrArg WithLp.fst hxy'))
      ((h'.1 k).2.1 (congrArg WithLp.snd hxy')))
  · obtain ⟨a, ha⟩ := (h.1 k).2.2 y.fst
    obtain ⟨b, hb⟩ := (h'.1 k).2.2 y.snd
    exact ⟨WithLp.toLp 2 (a, b), (key k _).trans (WithLp.ofLp_injective 2 (Prod.ext ha hb))⟩
  · show sumIsometry _ _ (sumOp (H k) (H' k) v) = sumOp (H (-k)) (H' (-k)) (sumIsometry _ _ v)
    rw [key, key]
    exact WithLp.ofLp_injective 2 (Prod.ext (h.2.1 ε hε k v.fst) (h'.2.1 ε hε k v.snd))
  · show sumIsometry _ _ (sumOp (H k) (H' k) v) = -sumOp (H (-k)) (H' (-k)) (sumIsometry _ _ v)
    rw [key, key]
    exact WithLp.ofLp_injective 2 (Prod.ext (h.2.2.1 ε hε k v.fst) (h'.2.2.1 ε hε k v.snd))
  · show sumIsometry _ _ (sumOp (H k) (H' k) v) = -sumOp (H k) (H' k) (sumIsometry _ _ v)
    rw [key, key]
    exact WithLp.ofLp_injective 2 (Prod.ext (h.2.2.2 hε k v.fst) (h'.2.2.2 hε k v.snd))

end DirectSum

/-- **Phases are added by direct sums**: any two pairs have a direct sum, and its phase is the sum
of their phases. -/
theorem exists_isDirectSum (Q R : MomentumPair L d) :
    ∃ P : MomentumPair L d, P.IsDirectSum Q R ∧
      MomentumPhases.mk P = MomentumPhases.mk Q + MomentumPhases.mk R := by
  obtain ⟨r, hr⟩ := Q.eventually_eq
  obtain ⟨r', hr'⟩ := R.eventually_eq
  have hc : Continuous fun k => sumOp (Q.hamiltonian k) (R.hamiltonian k) := by
    unfold sumOp
    fun_prop
  let P : MomentumPair L d :=
    ⟨sumSpace Q.space R.space, ⟨fun k => sumOp (Q.hamiltonian k) (R.hamiltonian k), hc⟩,
      sumOp Q.atInfinity R.atInfinity, sumOp_admissible Q.isAdmissible R.isAdmissible,
      sumOp_admissible Q.isAdmissible_atInfinity R.isAdmissible_atInfinity, max r r', fun k hk => by
        show sumOp (Q.hamiltonian k) (R.hamiltonian k) = sumOp Q.atInfinity R.atInfinity
        rw [hr k ((le_max_left _ _).trans_lt hk), hr' k ((le_max_right _ _).trans_lt hk)]⟩
  have h : P.IsDirectSum Q R :=
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
      fun _ v => sumOp_apply _ _ v, fun v => sumOp_apply _ _ v⟩
  exact ⟨P, h, mk_sum h⟩

/-! ### The gap -/

/-- **The gap.**  The squares of the eigenvalues of a pair lie between some `α > 0` and `α⁻¹`,
with one `α` for all momenta. -/
theorem exists_gap_bound (P : MomentumPair L d) :
    ∃ α : ℝ, 0 < α ∧ ∀ k μ,
      Module.End.HasEigenvalue (P.hamiltonian k : P.space.carrier →ₗ[ℂ] P.space.carrier) μ →
        α ≤ ‖μ‖ ^ 2 ∧ ‖μ‖ ^ 2 ≤ α⁻¹ := by
  have := P.space.finiteDimensional
  have := FiniteDimensional.complete ℂ P.space.carrier
  have hu : ∀ k, IsUnit (P.hamiltonian k) := fun k =>
    ContinuousLinearMap.isUnit_iff_bijective.2 (P.isAdmissible.1 k).2
  obtain ⟨R, hR⟩ := P.eventually_eq
  have hinv : Continuous fun k => Ring.inverse (P.hamiltonian k) :=
    continuous_iff_continuousAt.2 fun k => by
      obtain ⟨u, hu⟩ := hu k
      exact ContinuousAt.comp (hu ▸ NormedRing.inverse_continuousAt u)
        P.hamiltonian.continuous.continuousAt
  have hK := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn P.hamiltonian.continuous.continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hinv.continuousOn
  set M := max 1 (max (max C ‖P.atInfinity‖) (max D ‖Ring.inverse P.atInfinity‖))
  have h1 : (1 : ℝ) ≤ M := le_max_left _ _
  refine ⟨(M ^ 2)⁻¹, by positivity, fun k μ hμ => ?_⟩
  have hM : ‖P.hamiltonian k‖ ≤ M ∧ ‖Ring.inverse (P.hamiltonian k)‖ ≤ M := by
    rcases le_or_gt ‖k‖ R with hk | hk
    · have hk' : k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
        mem_closedBall_zero_iff.2 hk
      exact ⟨le_trans (hC k hk') (by simp [M]), le_trans (hD k hk') (by simp [M])⟩
    · rw [hR k hk]
      exact ⟨by simp [M], by simp [M]⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv' : P.hamiltonian k v = μ • v := hv.apply_eq_smul
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv.2
  have e₁ : ‖μ‖ * ‖v‖ ≤ M * ‖v‖ := by
    rw [← norm_smul, ← hv']
    exact (ContinuousLinearMap.le_opNorm _ v).trans (by gcongr; exact hM.1)
  have e₂ : 1 * ‖v‖ ≤ M * ‖μ‖ * ‖v‖ := by
    have h : Ring.inverse (P.hamiltonian k) (P.hamiltonian k v) = v := by
      show (Ring.inverse (P.hamiltonian k) * P.hamiltonian k) v = v
      rw [Ring.inverse_mul_cancel _ (hu k)]
      rfl
    rw [one_mul, mul_assoc, ← norm_smul, ← hv']
    conv_lhs => rw [← h]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hM.2)
  have hle := le_of_mul_le_mul_right e₁ hpos
  have hge := le_of_mul_le_mul_right e₂ hpos
  rw [inv_inv]
  refine ⟨?_, pow_le_pow_left₀ (norm_nonneg μ) hle 2⟩
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith

/-- In dimension zero an operator of class A is admissible exactly when it is self-adjoint and
`α`-gapped for some `α > 0`. -/
theorem isAdmissible_iff_gap (V : ClassSpace .A) (a : V.carrier →L[ℂ] V.carrier) :
    (V.IsAdmissible fun _ : EuclideanSpace ℝ (Fin 0) => a) ↔
      (a : V.carrier →ₗ[ℂ] V.carrier).IsSymmetric ∧ ∃ α : ℝ, 0 < α ∧ ∀ μ,
        Module.End.HasEigenvalue (a : V.carrier →ₗ[ℂ] V.carrier) μ →
          α ≤ ‖μ‖ ^ 2 ∧ ‖μ‖ ^ 2 ≤ α⁻¹ := by
  constructor
  · intro h
    obtain ⟨α, hα, hb⟩ := exists_gap_bound (constPair V a h)
    exact ⟨(h.1 0).1, α, hα, hb 0⟩
  · rintro ⟨hs, α, hα, hb⟩
    have := V.finiteDimensional
    have hi : Function.Injective (a : V.carrier →ₗ[ℂ] V.carrier) := by
      rw [← LinearMap.ker_eq_bot]
      by_contra hne
      have := (hb 0 (Module.End.hasEigenvalue_iff.2
        (by rwa [Module.End.eigenspace_zero]))).1
      simp at this
      linarith
    exact ⟨fun _ => ⟨hs, hi, LinearMap.injective_iff_surjective.1 hi⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), fun h => nomatch h⟩

/-! ### Homotopic pairs -/

/-- Pairs on one system with the same operators are equal. -/
theorem pair_congr (V : ClassSpace L)
    {H H' : C(EuclideanSpace ℝ (Fin d), V.carrier →L[ℂ] V.carrier)}
    {a a' : V.carrier →L[ℂ] V.carrier} (eH : H = H') (ea : a = a') (h h' i i' r r') :
    (⟨V, H, a, h, i, r⟩ : MomentumPair L d) = ⟨V, H', a', h', i', r'⟩ := by
  subst eH ea
  rfl

/-- Homotopic pairs have the same size. -/
theorem homotopic_finrank {P Q : MomentumPair L d} (h : P.Homotopic Q) :
    Module.finrank ℂ P.space.carrier = Module.finrank ℂ Q.space.carrier := by
  obtain ⟨V, H, Hlim, h, h', R, hR, rfl, rfl⟩ := h
  rfl

/-- A level of energy `r`. -/
def level (r : ℝ) : ℂ →L[ℂ] ℂ := (r : ℂ) • 1

theorem level_admissible {K : Type} [Neg K] (f : K → ℝ) (hf : ∀ k, f k ≠ 0) :
    spaceA.IsAdmissible fun k => level (f k) := by
  refine ⟨fun k => ⟨fun (x y : ℂ) => ?_, ?_⟩, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun h => nomatch h)⟩
  · show y * conj ((f k : ℂ) * x) = (f k : ℂ) * y * conj x
    simp; ring
  · exact bijective_mul (c := (f k : ℂ)) (by exact_mod_cast hf k)

theorem continuous_level : Continuous level :=
  Complex.continuous_ofReal.smul continuous_const

theorem det_level (r : ℝ) : ((level r).det : ℂ).re = r := by
  simp [level, ContinuousLinearMap.det]

/-- The pair of two levels at a point. -/
def levels (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) : MomentumPair .A 0 :=
  pointPair spaceA (level r) (level s) (level_admissible _ fun _ => hr)
    (level_admissible _ fun _ => hs)

/-- The signs of the determinants at the origin and at infinity are kept by homotopies. -/
theorem sign_det_homotopic {P Q : MomentumPair L d} (h : P.Homotopic Q) :
    ((P.hamiltonian 0).det.re < 0 ↔ (Q.hamiltonian 0).det.re < 0) ∧
      (P.atInfinity.det.re < 0 ↔ Q.atInfinity.det.re < 0) := by
  obtain ⟨V, H, Hlim, h, h', R, hR, rfl, rfl⟩ := h
  have key : ∀ f : unitInterval → ℝ, Continuous f → (∀ t, f t ≠ 0) → (f 0 < 0 ↔ f 1 < 0) := by
    intro f hf hne
    constructor <;> intro h₀ <;> by_contra h₁ <;> push Not at h₁
    · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨0, h₀.le⟩ ⟨1, h₁⟩
      exact hne t ht
    · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨1, h₀.le⟩ ⟨0, h₁⟩
      exact hne t ht
  exact ⟨key (fun t => (H (t, 0)).det.re)
      (Complex.continuous_re.comp (ContinuousLinearMap.continuous_det.comp
        (H.continuous.comp (continuous_id.prodMk continuous_const))))
      fun t => re_det_ne_zero _ _ ((h t).1 0).1 ((h t).1 0).2,
    key (fun t => (Hlim t).det.re)
      (Complex.continuous_re.comp (ContinuousLinearMap.continuous_det.comp Hlim.continuous))
      fun t => re_det_ne_zero _ _ ((h' t).1 0).1 ((h' t).1 0).2⟩

/-- **Pairs of single levels are homotopic exactly when their numbers of negative levels
agree.** -/
theorem levels_homotopic_iff (r s r' s' : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (hr' : r' ≠ 0)
    (hs' : s' ≠ 0) :
    (levels r s hr hs).Homotopic (levels r' s' hr' hs') ↔
      ((r < 0 ↔ r' < 0) ∧ (s < 0 ↔ s' < 0)) := by
  constructor
  · intro h
    have h1 := sign_det_homotopic h
    change (((level r).det : ℂ).re < 0 ↔ ((level r').det : ℂ).re < 0) ∧
      (((level s).det : ℂ).re < 0 ↔ ((level s').det : ℂ).re < 0) at h1
    rwa [det_level, det_level, det_level, det_level] at h1
  · rintro ⟨h₁, h₂⟩
    have seg : ∀ {a b : ℝ}, a ≠ 0 → b ≠ 0 → (a < 0 ↔ b < 0) → ∀ t : unitInterval,
        (1 - (t : ℝ)) * a + t * b ≠ 0 := fun {a b} ha hb hab t => by
      have h0 := t.2.1
      have h1 := t.2.2
      rcases ha.lt_or_gt with ha | ha
      · have hb := hab.1 ha
        rcases h0.eq_or_lt with h0 | h0
        · simp [← h0, ha.ne]
        · exact (by nlinarith : (1 - (t : ℝ)) * a + t * b < 0).ne
      · have hb := hb.lt_or_gt.resolve_left fun h => ha.not_gt (hab.2 h)
        rcases h0.eq_or_lt with h0 | h0
        · simp [← h0, ha.ne']
        · exact (by nlinarith : 0 < (1 - (t : ℝ)) * a + t * b).ne'
    refine ⟨spaceA, ⟨fun p => level ((1 - (p.1 : ℝ)) * r + p.1 * r'),
        continuous_level.comp (by fun_prop)⟩,
      ⟨fun t => level ((1 - (t : ℝ)) * s + t * s'), continuous_level.comp (by fun_prop)⟩,
      fun t => level_admissible _ fun _ => seg hr hr' h₁ t,
      fun t => level_admissible _ fun _ => seg hs hs' h₂ t, 0, fun t k hk => ?_,
      pair_congr spaceA ?_ ?_ _ _ _ _ _ _, pair_congr spaceA ?_ ?_ _ _ _ _ _ _⟩
    · rw [Subsingleton.elim k 0, norm_zero] at hk
      exact (lt_irrefl _ hk).elim
    · exact ContinuousMap.ext fun k => congrArg level (by simp)
    · exact congrArg level (by simp)
    · exact ContinuousMap.ext fun k => congrArg level (by simp)
    · exact congrArg level (by simp)

/-! ### The inverse of a pair -/

/-- The sum of two copies of a system of class A. -/
def double (V : ClassSpace .A) : ClassSpace .A where
  carrier := WithLp 2 (V.carrier × V.carrier)
  finiteDimensional := have := V.finiteDimensional; inferInstance
  timeReversalOp _ h := nomatch h
  particleHoleOp _ h := nomatch h
  chiralOp h := nomatch h
  timeReversalOp_sq _ h := nomatch h
  particleHoleOp_sq _ h := nomatch h
  commute_ops _ h := nomatch h
  chiralOp_sq h := nomatch h

section Rotation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `[[c A, s], [s, -c A]]` on two copies of a space. -/
def rotation (c s : ℝ) (A : V →L[ℂ] V) : WithLp 2 (V × V) →L[ℂ] WithLp 2 (V × V) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ V V
  let fst := (ContinuousLinearMap.fst ℂ V V).comp e.toContinuousLinearMap
  let snd := (ContinuousLinearMap.snd ℂ V V).comp e.toContinuousLinearMap
  let inl := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ V V)
  let inr := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ V V)
  (c : ℂ) • (inl.comp (A.comp fst) - inr.comp (A.comp snd)) +
    (s : ℂ) • (inl.comp snd + inr.comp fst)

theorem rotation_fst (c s : ℝ) (A : V →L[ℂ] V) (v : WithLp 2 (V × V)) :
    (rotation c s A v).fst = (c : ℂ) • A v.fst + (s : ℂ) • v.snd := by
  simp [rotation]

theorem rotation_snd (c s : ℝ) (A : V →L[ℂ] V) (v : WithLp 2 (V × V)) :
    (rotation c s A v).snd = -((c : ℂ) • A v.snd) + (s : ℂ) • v.fst := by
  simp [rotation]

theorem rotation_isSymmetric (c s : ℝ) {A : V →L[ℂ] V}
    (hA : (A : V →ₗ[ℂ] V).IsSymmetric) :
    (rotation c s A : WithLp 2 (V × V) →ₗ[ℂ] WithLp 2 (V × V)).IsSymmetric := by
  intro x y
  have h : ∀ u w, inner ℂ (A u) w = inner ℂ u (A w) := hA
  show inner ℂ (rotation c s A x) y = inner ℂ x (rotation c s A y)
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  show inner ℂ (rotation c s A x).fst y.fst + inner ℂ (rotation c s A x).snd y.snd =
    inner ℂ x.fst (rotation c s A y).fst + inner ℂ x.snd (rotation c s A y).snd
  simp only [rotation_fst, rotation_snd, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, h]
  ring

theorem rotation_injective {c s : ℝ} (hcs : c ≠ 0 ∨ s ≠ 0) {A : V →L[ℂ] V}
    (hs : (A : V →ₗ[ℂ] V).IsSymmetric) (hA : Function.Injective A) :
    Function.Injective (rotation c s A) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h₁ := congrArg WithLp.fst hv
  have h₂ := congrArg WithLp.snd hv
  simp only [rotation_fst, rotation_snd, WithLp.zero_fst, WithLp.zero_snd] at h₁ h₂
  have h₂' : (s : ℂ) • v.fst = (c : ℂ) • A v.snd := by
    rw [← sub_eq_zero, sub_eq_add_neg, add_comm]; exact h₂
  have h₁' : (s : ℂ) • v.snd = -((c : ℂ) • A v.fst) := eq_neg_of_add_eq_zero_right h₁
  rcases eq_or_ne c 0 with rfl | hc
  · have hs0 : (s : ℂ) ≠ 0 := by simpa using hcs
    simp only [Complex.ofReal_zero, zero_smul, neg_zero, smul_eq_zero, hs0, false_or] at h₁' h₂'
    exact WithLp.ofLp_injective 2 (Prod.ext h₂' h₁')
  · have hkey : ((c : ℂ) * c) • A (A v.fst) + ((s : ℂ) * s) • v.fst = 0 := by
      have := congrArg (fun w => (c : ℂ) • A w) h₁'
      simp only [map_smul, map_neg] at this
      rw [smul_comm (c : ℂ) (s : ℂ), ← h₂', smul_neg, smul_smul, smul_smul] at this
      rw [this, add_neg_cancel]
    have h := congrArg (fun w => (inner ℂ v.fst w).re) hkey
    have hin : inner ℂ v.fst (A (A v.fst)) = inner ℂ (A v.fst) (A v.fst) := (hs _ _).symm
    simp only [inner_add_right, inner_smul_right, inner_zero_right, hin,
      inner_self_eq_norm_sq_to_K, Complex.zero_re] at h
    norm_cast at h
    have hz : A v.fst = 0 := by
      rw [← norm_eq_zero]
      by_contra hne
      have : 0 < c * c * ‖A v.fst‖ ^ 2 :=
        mul_pos (mul_self_pos.2 hc) (by positivity)
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
      simp only [← RCLike.re_eq_complex_re, RCLike.ofReal_re] at h
      nlinarith [mul_nonneg (mul_self_nonneg s) (sq_nonneg ‖v.fst‖)]
    have hf : v.fst = 0 := hA (hz.trans (map_zero A).symm)
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    have hsn : v.snd = 0 := by
      rw [hf, smul_zero, eq_comm, smul_eq_zero] at h₂'
      exact hA ((h₂'.resolve_left hc').trans (map_zero A).symm)
    exact WithLp.ofLp_injective 2 (Prod.ext hf hsn)

theorem rotation_admissible (W : ClassSpace .A) {K : Type} [Neg K] (c s : ℝ)
    (hcs : c ≠ 0 ∨ s ≠ 0) (H : K → W.carrier →L[ℂ] W.carrier) (h : W.IsAdmissible H) :
    (double W).IsAdmissible fun k => rotation c s (H k) := by
  have := W.finiteDimensional
  have := (double W).finiteDimensional
  refine ⟨fun k => ⟨rotation_isSymmetric c s (h.1 k).1, ?_⟩, (fun _ h => nomatch h),
    (fun _ h => nomatch h), fun h => nomatch h⟩
  have hi := rotation_injective hcs (h.1 k).1 (h.1 k).2.1
  exact ⟨hi, LinearMap.injective_iff_surjective.1
    (show Function.Injective (rotation c s (H k)).toLinearMap from hi)⟩

theorem continuous_rotation {X : Type*} [TopologicalSpace X] {c s : X → ℝ}
    {A : X → V →L[ℂ] V} (hc : Continuous c) (hs : Continuous s) (hA : Continuous A) :
    Continuous fun x => rotation (c x) (s x) (A x) := by
  unfold rotation
  fun_prop

end Rotation

/-- **A pair plus its negative is homotopic to a trivial pair.**  So every phase of class A has
an inverse given by a pair. -/
theorem neg_pair_inverse (P : MomentumPair .A d) :
    ∃ N S T : MomentumPair .A d, S.IsDirectSum P N ∧ S.Homotopic T ∧ T.IsTrivial ∧
      MomentumPhases.mk N = -MomentumPhases.mk P := by
  let V := P.space
  have hneg : ∀ {K : Type} [Neg K] {H : K → V.carrier →L[ℂ] V.carrier}, V.IsAdmissible H →
      V.IsAdmissible fun k => -H k := fun {K} _ H h =>
    ⟨fun k => ⟨fun x y => by
        show inner ℂ (-(H k x)) y = inner ℂ x (-(H k y))
        rw [inner_neg_left, inner_neg_right]
        exact congrArg Neg.neg ((h.1 k).1 x y),
      (Equiv.neg V.carrier).bijective.comp (h.1 k).2⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h), fun h => nomatch h⟩
  obtain ⟨R, hR⟩ := P.eventually_eq
  let N : MomentumPair .A d := ⟨V, -P.hamiltonian, -P.atInfinity, hneg P.isAdmissible,
    hneg P.isAdmissible_atInfinity, R, fun k hk => congrArg Neg.neg (hR k hk)⟩
  let H : C(unitInterval × EuclideanSpace ℝ (Fin d),
      (double V).carrier →L[ℂ] (double V).carrier) :=
    ⟨fun p => rotation (1 - (p.1 : ℝ)) p.1 (P.hamiltonian p.2),
      continuous_rotation (by fun_prop) (by fun_prop) (by fun_prop)⟩
  let Hlim : C(unitInterval, (double V).carrier →L[ℂ] (double V).carrier) :=
    ⟨fun t => rotation (1 - (t : ℝ)) t P.atInfinity,
      continuous_rotation (by fun_prop) (by fun_prop) continuous_const⟩
  have hne : ∀ t : unitInterval, 1 - (t : ℝ) ≠ 0 ∨ (t : ℝ) ≠ 0 := fun t => by
    by_contra hc
    push Not at hc
    linarith [hc.1, hc.2]
  have hH : ∀ t, (double V).IsAdmissible fun k => H (t, k) := fun t =>
    rotation_admissible V _ _ (hne t) _ P.isAdmissible
  have hL : ∀ t, (double V).IsAdmissible fun _ : EuclideanSpace ℝ (Fin d) => Hlim t := fun t =>
    rotation_admissible V _ _ (hne t) _ P.isAdmissible_atInfinity
  have hR' : ∀ (t : unitInterval) (k : EuclideanSpace ℝ (Fin d)),
      R < ‖k‖ → H (t, k) = Hlim t := fun t k hk =>
    congrArg (rotation (1 - (t : ℝ)) t) (hR k hk)
  let S : MomentumPair .A d :=
    ⟨double V, H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)), Hlim 0, hH 0, hL 0,
      R, hR' 0⟩
  let T : MomentumPair .A d :=
    ⟨double V, H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)), Hlim 1, hH 1, hL 1,
      R, hR' 1⟩
  have hsum : S.IsDirectSum P N := by
    refine ⟨LinearIsometryEquiv.refl ℂ _, (fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun h => nomatch h), fun k (v : WithLp 2 (V.carrier × V.carrier)) => ?_,
      fun (v : WithLp 2 (V.carrier × V.carrier)) => ?_⟩
    · show rotation (1 - (0 : ℝ)) 0 (P.hamiltonian k) v =
        WithLp.toLp 2 (P.hamiltonian k v.fst, -(P.hamiltonian k v.snd))
      exact WithLp.ofLp_injective 2 (Prod.ext
        ((rotation_fst _ _ _ v).trans (by simp)) ((rotation_snd _ _ _ v).trans (by simp)))
    · show rotation (1 - (0 : ℝ)) 0 P.atInfinity v =
        WithLp.toLp 2 (P.atInfinity v.fst, -(P.atInfinity v.snd))
      exact WithLp.ofLp_injective 2 (Prod.ext
        ((rotation_fst _ _ _ v).trans (by simp)) ((rotation_snd _ _ _ v).trans (by simp)))
  have hhom : S.Homotopic T := ⟨double V, H, Hlim, hH, hL, R, hR', rfl, rfl⟩
  have htriv : T.IsTrivial := fun k => by
    show rotation (1 - (1 : ℝ)) 1 (P.hamiltonian k) = rotation (1 - (1 : ℝ)) 1 P.atInfinity
    refine ContinuousLinearMap.ext fun v => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact ((rotation_fst _ _ _ v).trans (by simp)).trans (rotation_fst _ _ _ v).symm
    · exact ((rotation_snd _ _ _ v).trans (by simp)).trans (rotation_snd _ _ _ v).symm
  refine ⟨N, S, T, hsum, hhom, htriv, (neg_eq_of_add_eq_zero_right ?_).symm⟩
  rw [← mk_sum hsum, mk_homotopic hhom, mk_trivial T htriv]

/-! ### Kitaev's Majorana form -/

section Majorana

open Matrix
open FreeFermion (matOf)

variable {L : CartanLabel} {d : ℕ}

/-- **Majorana modes**: where `C² = 1`, in a basis of modes fixed by `C` time reversal is a real
orthogonal generator `M` and the admissible families are the `H = i A` with `A` skew-Hermitian
and invertible, `A(p)* = A(-p)` and `M A = -A M`. -/
theorem majorana_form (V : ClassSpace L) (h1 : (1 : ℤˣ) ∈ L.particleHoleSquare) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V.carrier)) ℂ V.carrier,
      (∀ i, V.particleHoleOp 1 h1 (b i) = b i) ∧
      (∀ ε h, (matOf b b (V.timeReversalOp ε h)).map (starRingEnd ℂ) =
          matOf b b (V.timeReversalOp ε h) ∧
        (matOf b b (V.timeReversalOp ε h))ᵀ * matOf b b (V.timeReversalOp ε h) = 1 ∧
        matOf b b (V.timeReversalOp ε h) * matOf b b (V.timeReversalOp ε h) =
          ((ε : ℤ) : ℂ) • 1) ∧
      ∀ {K : Type} [Neg K] (H : K → (V.carrier →L[ℂ] V.carrier)),
        V.IsAdmissible H ↔ ∀ k,
          (-Complex.I • matOf b b (H k))ᴴ = -(-Complex.I • matOf b b (H k)) ∧
          IsUnit (-Complex.I • matOf b b (H k)) ∧
          (-Complex.I • matOf b b (H k)).map (starRingEnd ℂ) = -Complex.I • matOf b b (H (-k)) ∧
          ∀ ε h, matOf b b (V.timeReversalOp ε h) * (-Complex.I • matOf b b (H k)) =
            -((-Complex.I • matOf b b (H k)) * matOf b b (V.timeReversalOp ε h)) :=
  V.exists_majorana_basis h1

/-- Entrywise conjugation of `n` modes. -/
def conjModes (n : ℕ) : EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun v := WithLp.toLp 2 (star v.ofLp)
  invFun v := WithLp.toLp 2 (star v.ofLp)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by simp
  map_smul' a v := by ext i; simp
  norm_map' v := by simp [EuclideanSpace.norm_eq]

/-- The class D system of `n` Majorana modes. -/
def modesD (n : ℕ) : ClassSpace (.real .D) where
  carrier := EuclideanSpace ℂ (Fin n)
  finiteDimensional := inferInstance
  timeReversalOp _ h := by simp [CartanLabel.timeReversalSquare] at h
  particleHoleOp _ _ := conjModes n
  chiralOp h := nomatch h
  timeReversalOp_sq _ h := by simp [CartanLabel.timeReversalSquare] at h
  particleHoleOp_sq ε h v := by
    obtain rfl : ε = 1 := by simpa [CartanLabel.particleHoleSquare, eq_comm] using h
    show conjModes n (conjModes n v) = _
    ext i
    simp [conjModes]
  commute_ops _ h := by simp [CartanLabel.timeReversalSquare] at h
  chiralOp_sq h := nomatch h

/-- The Hamiltonian `i A` of a Majorana matrix. -/
def majoranaOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : (modesD n).carrier →L[ℂ] (modesD n).carrier :=
  (LinearMap.toContinuousLinearMap (toEuclideanLin (Complex.I • A)) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))

/-- **Every Majorana Hamiltonian is admissible**: if `A(p)` is skew-Hermitian and invertible with
`A(p)* = A(-p)`, then `i A` is admissible in class D. -/
theorem majorana_admissible {K : Type} [Neg K] {n : ℕ} (A : K → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ k, (A k)ᴴ = -A k ∧ IsUnit (A k) ∧ (A k).map (starRingEnd ℂ) = A (-k)) :
    (modesD n).IsAdmissible fun k => majoranaOp (A k) := by
  refine ⟨fun k => ⟨?_, ?_⟩, ?_, fun ε h k v => ?_, fun h => nomatch h⟩
  · refine isSymmetric_toEuclideanLin_iff.2 ?_
    show (Complex.I • A k)ᴴ = Complex.I • A k
    simp [conjTranspose_smul, (hA k).1]
  · have hu : IsUnit (Complex.I • A k) := by
      rw [isUnit_iff_isUnit_det, det_smul]
      exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ Complex.I_ne_zero)).mul
        ((isUnit_iff_isUnit_det _).1 (hA k).2.1)
    have hi : Function.Injective (toEuclideanLin (Complex.I • A k)) := fun v w h =>
      WithLp.ofLp_injective 2 (mulVec_injective_iff_isUnit.2 hu
        (congrArg WithLp.ofLp h))
    exact ⟨hi, LinearMap.surjective_of_injective (V := EuclideanSpace ℂ (Fin n))
      (f := toEuclideanLin (Complex.I • A k)) hi⟩
  · intro ε h
    simp [CartanLabel.timeReversalSquare] at h
  · show conjModes n (toEuclideanLin (Complex.I • A k) v) =
      -toEuclideanLin (Complex.I • A (-k)) (conjModes n v)
    refine WithLp.ofLp_injective 2 (funext fun i => ?_)
    show star (((Complex.I • A k) *ᵥ v.ofLp) i) = -(((Complex.I • A (-k)) *ᵥ star v.ofLp) i)
    rw [← (hA k).2.2]
    simp [mulVec, dotProduct, mul_assoc]

/-- **Clifford generators**: three anticommuting real generators are a complex structure with
commuting antilinear `T` and `C`, and anticommuting with them is Kitaev's condition. -/
theorem clifford_form {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : ℤˣ)
    (e₁ e₂ e₃ : Module.End ℝ V)
    (h₁ : e₁ * e₁ = ((b : ℤ) : ℝ) • 1) (h₂ : e₂ * e₂ = ((b : ℤ) : ℝ) • 1)
    (h₃ : e₃ * e₃ = (-((a : ℤ) : ℝ) * ((b : ℤ) : ℝ)) • 1)
    (h₁₂ : e₁ * e₂ = -(e₂ * e₁)) (h₁₃ : e₁ * e₃ = -(e₃ * e₁)) (h₂₃ : e₂ * e₃ = -(e₃ * e₂)) :
    ∃ J T : Module.End ℝ V, J * J = -1 ∧ e₁ * J = -(J * e₁) ∧ T * J = -(J * T) ∧
      T * T = ((a : ℤ) : ℝ) • 1 ∧ T * e₁ = e₁ * T ∧ e₂ = J * e₁ ∧ e₃ = J * (T * e₁) ∧
      ∀ X : Module.End ℝ V,
        (X * e₁ = -(e₁ * X) ∧ X * e₂ = -(e₂ * X) ∧ X * e₃ = -(e₃ * X)) ↔
          (X * J = J * X ∧ X * T = T * X ∧ X * e₁ = -(e₁ * X)) :=
  exists_time_of_three_generators a b e₁ e₂ e₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃

/-- **Charge conservation**: the Majorana families that commute with the charge are the doubles of
the gapped families without `C`, as in class A. -/
theorem charge_form {K : Type} [InvolutiveNeg K] {n : Type} [Fintype n] [DecidableEq n]
    (X : K → Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    (∀ k, (X k)ᴴ = X k ∧ IsUnit (X k) ∧
      fromBlocks 0 1 1 0 * (X k).map (starRingEnd ℂ) = -(X (-k) * fromBlocks 0 1 1 0) ∧
      X k * fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) =
        fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) * X k) ↔
      ∃ H : K → Matrix n n ℂ, (∀ k, (H k)ᴴ = H k ∧ IsUnit (H k)) ∧ X = chargeDouble H :=
  chargeConserving_iff X

/-- **Spin rotation**: the operators commuting with the spin generators are the doubles, so that
`C² = -1` is `C² = 1` with these further generators. -/
theorem spin_form {n : Type} [Fintype n] [DecidableEq n] (X : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    (X * fromBlocks 0 (-1) 1 0 = fromBlocks 0 (-1) 1 0 * X ∧
      X * fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) =
        fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) * X) ↔
      ∃ H : Matrix n n ℂ, X = fromBlocks H 0 0 H :=
  spinDouble_iff X

/-- **Homotopy within `C₀(α)`**: a homotopy of pairs is the same as one with a common bound `α` at
all times and momenta. -/
theorem homotopic_iff_gap (P Q : MomentumPair L d) :
    P.Homotopic Q ↔ ∃ (V : ClassSpace L)
      (H : C(unitInterval × EuclideanSpace ℝ (Fin d), V.carrier →L[ℂ] V.carrier))
      (Hlim : C(unitInterval, V.carrier →L[ℂ] V.carrier))
      (h : ∀ t : unitInterval, V.IsAdmissible fun k => H (t, k))
      (h' : ∀ t : unitInterval, V.IsAdmissible fun _ : EuclideanSpace ℝ (Fin d) => Hlim t)
      (R : ℝ)
      (hR : ∀ (t : unitInterval) (k : EuclideanSpace ℝ (Fin d)), R < ‖k‖ → H (t, k) = Hlim t),
      (∃ α : ℝ, 0 < α ∧ ∀ (t : unitInterval) (v : V.carrier),
        (∀ k, α * ‖v‖ ^ 2 ≤ ‖H (t, k) v‖ ^ 2 ∧ ‖H (t, k) v‖ ^ 2 ≤ α⁻¹ * ‖v‖ ^ 2) ∧
          α * ‖v‖ ^ 2 ≤ ‖Hlim t v‖ ^ 2 ∧ ‖Hlim t v‖ ^ 2 ≤ α⁻¹ * ‖v‖ ^ 2) ∧
      P = ⟨V, H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)), Hlim 0, h 0, h' 0,
        R, hR 0⟩ ∧
      Q = ⟨V, H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)), Hlim 1, h 1, h' 1,
        R, hR 1⟩ :=
  MomentumPair.homotopic_iff_exists_gap P Q

end Majorana

/-! ### Entries of the periodic table -/

-- the degrees are read in `ZMod n` as a commutative ring, also when `n` is prime
section Table

attribute [local instance 2000] ZMod.commRing CommRing.toRing CommSemiring.toSemiring
  CommRing.toCommSemiring

open FreeFermion

/-- Insulators without symmetry: a Chern number in dimensions `0` and `2`, nothing in
dimension `1`; with a chiral symmetry, a winding number in dimension `1`. -/
theorem complex_classes_low_dimension :
    Nonempty (MomentumPhases .A 0 ≃+ ℤ) ∧ Nonempty (MomentumPhases .A 2 ≃+ ℤ) ∧
      Subsingleton (MomentumPhases .A 1) ∧ Nonempty (MomentumPhases .AIII 1 ≃+ ℤ) :=
  ⟨(momentumPhases_complex (L := .A) rfl 0).elim fun e =>
      ((pointPhases_complexClass _).1 rfl).map e.trans,
    (momentumPhases_complex (L := .A) rfl 2).elim fun e =>
      ((pointPhases_complexClass _).1 rfl).map e.trans,
    (momentumPhases_complex (L := .A) rfl 1).elim fun e =>
      have := (pointPhases_complexClass ((0 : ZMod 2) - ((1 : ℕ) : ZMod 2))).2 rfl
      e.toEquiv.subsingleton,
    (momentumPhases_complex (L := .AIII) rfl 1).elim fun e =>
      ((pointPhases_complexClass _).1 rfl).map e.trans⟩

/-- Chains of Majorana modes with a time reversal of square `1` have a winding number. -/
theorem bdi_line : Nonempty (MomentumPhases (.real .BDI) 1 ≃+ ℤ) :=
  (momentumPhases_real (L := .real .BDI) rfl 1).elim fun e =>
    ((pointPhases_realClass _).1 (Or.inl rfl)).map e.trans

/-- The Kitaev chain and the quantum spin Hall insulator: `ℤ/2` in class D on the line and in
class AII on the plane and in space. -/
theorem real_classes_low_dimension :
    Nonempty (MomentumPhases (.real .D) 1 ≃+ ZMod 2) ∧
      Nonempty (MomentumPhases (.real .AII) 2 ≃+ ZMod 2) ∧
      Nonempty (MomentumPhases (.real .AII) 3 ≃+ ZMod 2) ∧
      Subsingleton (MomentumPhases (.real .AII) 1) :=
  ⟨(momentumPhases_real (L := .real .D) rfl 1).elim fun e =>
      ((pointPhases_realClass _).2.1 (Or.inl rfl)).map e.trans,
    (momentumPhases_real (L := .real .AII) rfl 2).elim fun e =>
      ((pointPhases_realClass _).2.1 (Or.inr rfl)).map e.trans,
    (momentumPhases_real (L := .real .AII) rfl 3).elim fun e =>
      ((pointPhases_realClass _).2.1 (Or.inl rfl)).map e.trans,
    (momentumPhases_real (L := .real .AII) rfl 1).elim fun e =>
      have := (pointPhases_realClass ((4 : ZMod 8) - ((1 : ℕ) : ZMod 8))).2.2 (Or.inl rfl)
      e.toEquiv.subsingleton⟩

end Table

end AltlandZirnbauer.Sanity

end
