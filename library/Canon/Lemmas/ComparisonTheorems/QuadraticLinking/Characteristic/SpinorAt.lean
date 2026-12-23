/-
Spinors of an almost complex pair in the frames of a spin structure up to signs.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.RootedChange
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.SpinorLine

/-!
# Spinors of an almost complex pair

A diffeomorphism to a manifold with lifts of the changes of frames carries an almost complex pair
to complex structures of its tangent spaces.  At a point off the punctures a spinor of the pair is
one of the complex structure.  The spinors form a complex line in every frame, the lifts respect
these lines, and every spinor gives complex coordinates of the tangent space.

## Main definitions

* `ComparisonTheorems.QuadraticLinking.carriedJ`: the complex structures.
* `ComparisonTheorems.QuadraticLinking.IsSpinorAt`: the spinors.
* `ComparisonTheorems.QuadraticLinking.spinorMap`: the coordinates.

## Main results

* `ComparisonTheorems.QuadraticLinking.IsSpinorAt.injective_spinorMap`.
* `ComparisonTheorems.QuadraticLinking.IsSpinorAt.plus`: the lifts respect the lines.
* `ComparisonTheorems.QuadraticLinking.IsSpinorAt.exists_smul_eq`: they are lines.
-/

open Bundle Matrix Module Set PoleDegree FloerAnalysis
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

open Manifold.SpincStructureFour.Existence

/-- A quaternion acts by a number with the length of its vector as imaginary part exactly on the
spinors of the vector. -/
theorem isSpinor_pole_iff {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuaternion A) {ψ : Fin 2 → ℂ} :
    IsSpinor (pole A) (ψ 0, ψ 1) ↔
      A *ᵥ ψ = (((A 0 0).re : ℂ) + len (pole A) * Complex.I) • ψ := by
  refine ⟨mulVec_of_isSpinor hA, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hA
  have h00 := Complex.re_add_im (A 0 0)
  have h11 := congrArg (starRingEnd ℂ) h00
  have h01 : A 0 1 = -star (A 1 0) := by rw [h2]; simp
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I] at h11
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h1, Pi.smul_apply, smul_eq_mul,
    Complex.star_def] at e0 e1
  constructor
  · generalize len (pole A) = n at e0 ⊢
    simp only [pole, map_mul, map_neg, Complex.conj_I, Complex.ofReal_sub]
    linear_combination (-Complex.I) * e0 - Complex.I * ψ 0 * h00 +
      ((A 0 0).im - n) * ψ 0 * Complex.I_sq
  · generalize len (pole A) = n at e1 ⊢
    simp only [pole, Complex.ofReal_add]
    linear_combination (-Complex.I) * e1 - Complex.I * ψ 1 * h11 -
      ((A 0 0).im + n) * ψ 1 * Complex.I_sq

/-- The real part and the length of the vector of a quaternion do not change under conjugation. -/
theorem re_eq_and_len_pole_eq {A B P : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuaternion A)
    (hB : IsQuaternion B) (hP : IsUnit P.det) (h : A * P = P * B) :
    (A 0 0).re = (B 0 0).re ∧ len (pole A) = len (pole B) := by
  have hA' : A = P * B * P⁻¹ := by
    rw [← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
  have htr : A.trace = B.trace := by
    rw [hA', Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
  have hdet : A.det = B.det := by
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at h'
    exact hP.mul_left_cancel h'
  have hre : ∀ {C : Matrix (Fin 2) (Fin 2) ℂ}, IsQuaternion C →
      C.trace = ((2 * (C 0 0).re : ℝ) : ℂ) := fun {C} hC => by
    rw [Matrix.trace_fin_two, hC.1, Complex.star_def, Complex.add_conj]
  have hlen : ∀ {C : Matrix (Fin 2) (Fin 2) ℂ}, IsQuaternion C →
      C.det = (((C 0 0).re ^ 2 + len (pole C) ^ 2 : ℝ) : ℂ) := fun {C} hC => by
    have h01 : C 0 1 = -star (C 1 0) := by rw [hC.2]; simp
    rw [len_sq, Matrix.det_fin_two, hC.1, h01, pole, ← Complex.normSq_eq_norm_sq, Complex.star_def,
      Complex.mul_conj, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul, neg_mul,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_apply (C 0 0)]
    push_cast
    ring
  have h1 : (A 0 0).re = (B 0 0).re := by
    rw [hre hA, hre hB] at htr
    have := Complex.ofReal_injective htr
    linarith
  refine ⟨h1, ?_⟩
  rw [hlen hA, hlen hB, h1] at hdet
  have := Complex.ofReal_injective hdet
  exact (sq_eq_sq₀ (show 0 ≤ len (pole A) from Real.sqrt_nonneg _)
    (show 0 ≤ len (pole B) from Real.sqrt_nonneg _)).1 (by linarith)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} (S : AlmostComplexPair oX)
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M} {κ : Type} (L : FrameLifts g o κ)
  (φ : X ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ M)

/-- The differential of a diffeomorphism. -/
def diffEquiv (x : X) : TangentSpace (𝓡∂ 4) x ≃L[ℝ] TangentSpace (𝓡 4) (φ x) :=
  φ.mfderivToContinuousLinearEquiv (by simp) x

/-- The complex structure carried over by the diffeomorphism. -/
def carriedJ (x : X) : TangentSpace (𝓡 4) (φ x) →ₗ[ℝ] TangentSpace (𝓡 4) (φ x) :=
  (diffEquiv φ x).toLinearEquiv.conj (S.J x).toLinearMap

omit [IsManifold (𝓡 4) ∞ M] in
/-- The complex structure carried over, on an image. -/
theorem carriedJ_apply (x : X) (v : TangentSpace (𝓡∂ 4) x) :
    carriedJ S φ x (diffEquiv φ x v) = diffEquiv φ x (S.J x v) := by
  simp [carriedJ, LinearEquiv.conj_apply]

variable {φ} {x : X}

/-- The complex structure carried over induces the orientation. -/
theorem isPositiveComplex_carriedJ (hφ : oX.Preserves o φ) (hx : x ∉ S.punctures) :
    IsPositiveComplex o (carriedJ S φ x) := by
  set A := (diffEquiv φ x).toLinearEquiv with hA
  have hc : ∀ v, carriedJ S φ x v = A (S.J x (A.symm v)) := fun v => rfl
  refine ⟨fun v => ?_, fun b h₁ h₃ => ?_⟩
  · rw [hc, hc, A.symm_apply_apply, S.J_J hx, map_neg, A.apply_symm_apply]
  · obtain ⟨A', hA', ho⟩ := hφ x
    obtain rfl : A' = A := LinearEquiv.ext hA'
    have hb := (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x hx).2 (b.map A.symm)
      (by rw [Basis.map_apply, Basis.map_apply, h₁, hc, A.symm_apply_apply])
      (by rw [Basis.map_apply, Basis.map_apply, h₃, hc, A.symm_apply_apply])
    have hA₁ : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) A
        (oX.toFun x) = o.toFun (φ x) :=
      (congrArg (fun f => f (_root_.Orientation.map _ A (oX.toFun x)))
        (show _root_.Orientation.reindex ℝ (TangentSpace (𝓡 4) (φ x))
            (finCongr rfl : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) ≃ _) = Equiv.refl _ by
          rw [finCongr_refl, _root_.Orientation.reindex_refl])).symm.trans ho
    rw [IsPositiveBasis, ← hA₁, ← hb, ← Basis.orientation_map]
    congr 1
    ext i
    simp

variable (φ)

/-- The vector `ψ` is a spinor of the pair at `x` in the frame of index `i`. -/
structure IsSpinorAt (i : κ) (x : X) (ψ : Fin 2 → ℂ) : Prop where
  /-- It is not zero. -/
  ne_zero : ψ ≠ 0
  /-- It is one of the complex structure. -/
  isSpinor : ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (φ x)),
    (∀ k l, g.inner (φ x) (b k) (b l) = if k = l then 1 else 0) →
      IsSpinor (pole (cliffordForm (L.clifford i (φ x)) (carriedJ S φ x) b)) (ψ 0, ψ 1)

/-- The complex coordinates `γ(v) ψ - i γ(J v) ψ` of a tangent vector by a spinor. -/
def spinorMap (i : κ) (x : X) (ψ : Fin 2 → ℂ) : TangentSpace (𝓡∂ 4) x →ₗ[ℝ] (Fin 2 → ℂ) where
  toFun v := L.clifford i (φ x) (diffEquiv φ x v) *ᵥ ψ -
    Complex.I • (L.clifford i (φ x) (diffEquiv φ x (S.J x v)) *ᵥ ψ)
  map_add' u v := by
    simp only [map_add, Matrix.add_mulVec, smul_add]
    abel
  map_smul' r v := by
    simp only [map_smul, Matrix.smul_mulVec, smul_sub, RingHom.id_apply]
    rw [smul_comm r Complex.I]

variable {S L φ} {i j : κ} {ψ ψ' : Fin 2 → ℂ}

/-- The value of the coordinates. -/
theorem spinorMap_apply (v : TangentSpace (𝓡∂ 4) x) :
    spinorMap S L φ i x ψ v = L.clifford i (φ x) (diffEquiv φ x v) *ᵥ ψ -
      Complex.I • (L.clifford i (φ x) (diffEquiv φ x (S.J x v)) *ᵥ ψ) :=
  rfl

/-- The coordinates are complex linear. -/
theorem spinorMap_J (hx : x ∉ S.punctures) (v : TangentSpace (𝓡∂ 4) x) :
    spinorMap S L φ i x ψ (S.J x v) = Complex.I • spinorMap S L φ i x ψ v := by
  rw [spinorMap_apply, spinorMap_apply, S.J_J hx, map_neg, map_neg, Matrix.neg_mulVec, smul_sub,
    smul_smul, Complex.I_mul_I, smul_neg, neg_one_smul]
  abel

/-- The coordinates of a combination. -/
theorem spinorMap_complexComb (hx : x ∉ S.punctures) (v w : TangentSpace (𝓡∂ 4) x) (z : ℂ × ℂ) :
    spinorMap S L φ i x ψ (S.complexComb v w z) =
      z.1 • spinorMap S L φ i x ψ v + z.2 • spinorMap S L φ i x ψ w := by
  funext k
  simp only [combThrough, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, spinorMap_J hx,
    Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  linear_combination (spinorMap S L φ i x ψ v k) * (Complex.re_add_im z.1) +
    (spinorMap S L φ i x ψ w k) * (Complex.re_add_im z.2)

/-- The coordinates by a multiple of a spinor. -/
theorem spinorMap_smul (c : ℂ) (v : TangentSpace (𝓡∂ 4) x) :
    spinorMap S L φ i x (c • ψ) v = c • spinorMap S L φ i x ψ v := by
  rw [spinorMap_apply, spinorMap_apply, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub,
    smul_comm c Complex.I]

/-- The coordinates in two frames. -/
theorem spinorMap_plus (hx : φ x ∈ L.baseSet i ∩ L.baseSet j) (v : TangentSpace (𝓡∂ 4) x) :
    spinorMap S L φ i x (L.plus i j (φ x) *ᵥ ψ) v =
      L.minus i j (φ x) *ᵥ spinorMap S L φ j x ψ v := by
  rw [spinorMap_apply, spinorMap_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    L.clifford_change i j _ hx, L.clifford_change i j _ hx, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Spinors give coordinates.** -/
theorem IsSpinorAt.injective_spinorMap (h : IsSpinorAt S L φ i x ψ) (hφ : oX.Preserves o φ)
    (hx : x ∉ S.punctures) (hi : φ x ∈ L.baseSet i) :
    Function.Injective (spinorMap S L φ i x ψ) := by
  obtain ⟨U, e, -, hU, he⟩ := exists_isPositiveFrame g o (φ x)
  obtain ⟨b, hb, -⟩ := he.positive _ hU
  have hbo : ∀ k l, g.inner (φ x) (b k) (b l) = if k = l then 1 else 0 := fun k l => by
    rw [hb, hb]; exact he.ortho _ hU k l
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [spinorMap_apply, sub_eq_zero, ← carriedJ_apply] at hv
  exact (diffEquiv φ x).map_eq_zero_iff.1 ((isCliffordMap_clifford L hi).eq_zero_of_isSpinor
    (isPositiveComplex_carriedJ S hφ hx) hbo h.ne_zero (h.isSpinor b hbo) hv)

/-- **The lifts respect the spinors.** -/
theorem IsSpinorAt.plus (h : IsSpinorAt S L φ j x ψ) (hx : φ x ∈ L.baseSet i ∩ L.baseSet j) :
    IsSpinorAt S L φ i x (L.plus i j (φ x) *ᵥ ψ) := by
  obtain ⟨hP, hPd⟩ := L.plus_mem i j _ hx
  obtain ⟨hN, -⟩ := L.minus_mem i j _ hx
  set P := L.plus i j (φ x)
  set N := L.minus i j (φ x)
  have hPu : IsUnit P.det := hPd ▸ isUnit_one
  refine ⟨fun h0 => h.ne_zero ?_, fun b hb => ?_⟩
  · rw [← Matrix.one_mulVec ψ, ← Matrix.nonsing_inv_mul P hPu, ← Matrix.mulVec_mulVec, h0,
      Matrix.mulVec_zero]
  have hadj : ∀ v, (L.clifford i (φ x) v)ᴴ * N = P * (L.clifford j (φ x) v)ᴴ := fun v => by
    have h1 := congrArg conjTranspose (L.clifford_change i j _ hx v)
    rw [conjTranspose_mul, conjTranspose_mul] at h1
    calc (L.clifford i (φ x) v)ᴴ * N = P * Pᴴ * (L.clifford i (φ x) v)ᴴ * N := by
          rw [show P * Pᴴ = 1 from mem_unitaryGroup_iff.1 hP, Matrix.one_mul]
      _ = P * (L.clifford j (φ x) v)ᴴ * (Nᴴ * N) := by
          rw [Matrix.mul_assoc P, h1]
          simp only [Matrix.mul_assoc]
          rfl
      _ = _ := by rw [show Nᴴ * N = 1 from mem_unitaryGroup_iff'.1 hN, Matrix.mul_one]
  set A := cliffordForm (L.clifford i (φ x)) (carriedJ S φ x) b
  set B := cliffordForm (L.clifford j (φ x)) (carriedJ S φ x) b
  have hAB : A * P = P * B := by
    simp only [A, B, cliffordForm, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_assoc, L.clifford_change i j _ hx, ← Matrix.mul_assoc, hadj, Matrix.mul_assoc]
  have hA : IsQuaternion A := (isCliffordMap_clifford L hx.1).isQuaternion_cliffordForm b
  have hB : IsQuaternion B := (isCliffordMap_clifford L hx.2).isQuaternion_cliffordForm b
  obtain ⟨h1, h2⟩ := re_eq_and_len_pole_eq hA hB hPu hAB
  rw [isSpinor_pole_iff hA, Matrix.mulVec_mulVec, hAB, ← Matrix.mulVec_mulVec,
    (isSpinor_pole_iff hB).1 (h.isSpinor b hb), Matrix.mulVec_smul, h1, h2]

/-- **The spinors form a line.** -/
theorem IsSpinorAt.exists_smul_eq (h : IsSpinorAt S L φ i x ψ) (h' : IsSpinorAt S L φ i x ψ')
    (hφ : oX.Preserves o φ) (hx : x ∉ S.punctures) (hi : φ x ∈ L.baseSet i) :
    ∃ c : ℂ, c ≠ 0 ∧ ψ' = c • ψ := by
  obtain ⟨U, e, -, hU, he⟩ := exists_isPositiveFrame g o (φ x)
  obtain ⟨b, hb, -⟩ := he.positive _ hU
  have hbo : ∀ k l, g.inner (φ x) (b k) (b l) = if k = l then 1 else 0 := fun k l => by
    rw [hb, hb]; exact he.ortho _ hU k l
  have hψ : (ψ 0, ψ 1) ≠ 0 := fun h0 => h.ne_zero <| by
    funext k
    fin_cases k
    exacts [congrArg Prod.fst h0, congrArg Prod.snd h0]
  obtain ⟨c, hc⟩ : ∃ c, (ψ' 0, ψ' 1) = (c * ψ 0, c * ψ 1) :=
    ⟨_, exists_factor ((isCliffordMap_clifford L hi).pole_ne_zero
      (isPositiveComplex_carriedJ S hφ hx) hbo) (h.isSpinor b hbo) hψ (h'.isSpinor b hbo)⟩
  have hc' : ψ' = c • ψ := by
    funext k
    fin_cases k
    exacts [congrArg Prod.fst hc, congrArg Prod.snd hc]
  exact ⟨c, fun h0 => h'.ne_zero (by rw [hc', h0, zero_smul]), hc'⟩

/-- **The factor of two spinors is a root of the determinant of their frames.** -/
theorem IsSpinorAt.isRootedChange (h : IsSpinorAt S L φ i x ψ) (hφ : oX.Preserves o φ)
    (hx : x ∉ S.punctures) (hij : φ x ∈ L.baseSet i ∩ L.baseSet j) {a : ℂ} (ha : a ≠ 0)
    (hψ : L.plus i j (φ x) *ᵥ ψ' = a • ψ) {v w : Fin 2 → TangentSpace (𝓡∂ 4) x}
    (hv : ∀ k, spinorMap S L φ i x ψ (v k) = Pi.single k 1)
    (hw : ∀ k, spinorMap S L φ j x ψ' (w k) = Pi.single k 1) :
    IsRootedChange S (S.pairsAt x hx (v 0, v 1)) (S.pairsAt x hx (w 0, w 1)) a⁻¹ := by
  set T := spinorMap S L φ i x ψ with hT
  have hTv : ∀ z : ℂ × ℂ, T (S.complexComb (v 0) (v 1) z) = ![z.1, z.2] := fun z => by
    rw [hT, spinorMap_complexComb hx, hv, hv]
    funext k
    fin_cases k <;> simp
  have hTw : ∀ k l, T (w k) l = a⁻¹ * L.minus i j (φ x) l k := fun k l => by
    have h1 := spinorMap_plus (S := S) (L := L) (ψ := ψ') hij (w k)
    rw [hψ, spinorMap_smul, hw, Matrix.mulVec_single_one] at h1
    rw [eq_inv_mul_iff_mul_eq₀ ha]
    exact congrFun h1 l
  have hTi : Function.Injective T := h.injective_spinorMap hφ hx hij.1
  refine ⟨(mem_independentPairs_iff_injective S _).2 fun y z hyz => ?_, inv_ne_zero ha,
    ((T (w 0) 0, T (w 0) 1), (T (w 1) 0, T (w 1) 1)), ?_, ?_⟩
  · have h1 := (hTv y).symm.trans ((congrArg T hyz).trans (hTv z))
    exact Prod.ext (congrFun h1 0) (congrFun h1 1)
  · have hd := (L.minus_mem i j _ hij).2
    rw [Matrix.det_fin_two] at hd
    simp only [coordDet, ContinuousMap.coe_mk, hTw]
    linear_combination a⁻¹ ^ 2 * hd
  · have h2 : ∀ k, S.complexComb (v 0) (v 1) (T (w k) 0, T (w k) 1) = w k := fun k =>
      hTi ((hTv _).trans (by funext l; fin_cases l <;> rfl))
    exact congrArg (S.pairsAt x hx) (Prod.ext (h2 0) (h2 1))

end ComparisonTheorems.QuadraticLinking

end
