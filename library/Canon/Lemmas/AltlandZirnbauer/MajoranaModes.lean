import Canon.Lemmas.FreeFermion.MomentumModel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Majorana modes

Where particle-hole conjugation `C` squares to `1` a system has an orthonormal basis of vectors
fixed by `C`.  In such a basis of modes time reversal is a real orthogonal matrix `M` of square
`T²`, and a family `H` is admissible exactly if `A = -i H` is skew-Hermitian and invertible,
`A(k)* = A(-k)` entrywise and `M` anticommutes with every `A(k)`: Kitaev's form of a quadratic
Hamiltonian with a Clifford generator for a symmetry.

## Main results

* `FreeFermion.exists_fixed_orthonormalBasis`: a basis fixed by an antiunitary involution.
* `AltlandZirnbauer.ClassSpace.exists_majorana_basis`: the dictionary.
-/

namespace FreeFermion

open Matrix
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An antiunitary involution fixes an orthonormal basis. -/
theorem exists_fixed_orthonormalBasis [FiniteDimensional ℂ E] (C : E ≃ₗᵢ⋆[ℂ] E)
    (hC : ∀ v, C (C v) = v) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E, ∀ i, C (b i) = b i := by
  classical
  suffices h : ∀ m ≤ Module.finrank ℂ E, ∃ f : Fin m → E, Orthonormal ℂ f ∧ ∀ i, C (f i) = f i by
    obtain ⟨f, hf, hfix⟩ := h _ le_rfl
    refine ⟨OrthonormalBasis.mk hf
      (hf.linearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge,
      fun i => by simp [hfix]⟩
  intro m hm
  induction m with
  | zero => exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨f, hf, hfix⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨v, hv, hv0⟩ : ∃ v ∈ (Submodule.span ℂ (Set.range f))ᗮ, v ≠ 0 := by
      refine Submodule.exists_mem_ne_zero_of_ne_bot fun h => ?_
      have h₁ : (Module.finrank ℂ (Submodule.span ℂ (Set.range f))) = m := by
        simpa using finrank_span_eq_card hf.linearIndependent
      rw [Submodule.orthogonal_eq_bot_iff] at h
      rw [h, finrank_top] at h₁
      omega
    have horth : ∀ i, ⟪f i, v⟫_ℂ = 0 := fun i =>
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hv
    have horth' : ∀ i, ⟪f i, C v⟫_ℂ = 0 := fun i => by
      have h := inner_anti C.toLinearIsometry (f i) v
      simp only [LinearIsometryEquiv.coe_toLinearIsometry, hfix] at h
      rw [h, inner_eq_zero_symm]
      exact horth i
    obtain ⟨u, hu, hu0, huf⟩ : ∃ u, C u = u ∧ u ≠ 0 ∧ ∀ i, ⟪f i, u⟫_ℂ = 0 := by
      by_cases h : v + C v = 0
      · refine ⟨Complex.I • v, ?_, by simp [hv0], fun i => by simp [inner_smul_right, horth]⟩
        rw [LinearIsometryEquiv.map_smulₛₗ, ← neg_eq_of_add_eq_zero_right h]
        simp
      · exact ⟨v + C v, by rw [map_add, hC, add_comm], h,
          fun i => by simp [inner_add_right, horth, horth']⟩
    refine ⟨Fin.cons ((‖u‖⁻¹ : ℂ) • u) f, ?_, Fin.cases ?_ hfix⟩
    · rw [orthonormal_iff_ite]
      have h1 : ⟪(‖u‖⁻¹ : ℂ) • u, (‖u‖⁻¹ : ℂ) • u⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
        simp
      have h2 : ∀ i, ⟪(‖u‖⁻¹ : ℂ) • u, f i⟫_ℂ = 0 := fun i => by
        rw [inner_eq_zero_symm]
        simp [inner_smul_right, huf]
      refine Fin.cases (Fin.cases ?_ fun j => ?_) fun i => Fin.cases ?_ fun j => ?_
      · rw [Fin.cons_zero, h1, if_pos rfl]
      · rw [Fin.cons_zero, Fin.cons_succ, h2, if_neg (Fin.succ_ne_zero j).symm]
      · simp [inner_smul_right, huf, Fin.succ_ne_zero]
      · simpa [Fin.succ_inj] using orthonormal_iff_ite.1 hf i j
    · simp [LinearIsometryEquiv.map_smulₛₗ, hu]

variable {n : Type} [Fintype n] (b : OrthonormalBasis n ℂ E)

/-- An antiunitary fixing the basis conjugates coordinates. -/
theorem coord_fixed (C : E ≃ₗᵢ⋆[ℂ] E) (hb : ∀ i, C (b i) = b i) (v : E) :
    coord b (C v) = star (coord b v) := by
  funext i
  show ⟪b i, C v⟫_ℂ = star ⟪b i, v⟫_ℂ
  conv_lhs => rw [← hb i]
  exact (inner_anti C.toLinearIsometry _ _).trans (inner_conj_symm v (b i)).symm

/-- Every tuple is a coordinate vector. -/
theorem coord_surjective : Function.Surjective (coord b) := fun c => by
  classical
  exact ⟨∑ i, c i • b i, funext fun i => by
    simp [coord, inner_sum, inner_smul_right, b.inner_eq_ite]⟩

end FreeFermion

noncomputable section

namespace AltlandZirnbauer.ClassSpace

open FreeFermion Matrix
open scoped InnerProductSpace

variable {L : CartanLabel}

/-- In a basis fixed by particle-hole conjugation of square `1` time reversal is a real orthogonal
matrix `M` of square `T²`, and `H` is admissible exactly if `A = -i H` satisfies Kitaev's
conditions and anticommutes with `M`. -/
theorem exists_majorana_basis (V : ClassSpace L) (h1 : (1 : ℤˣ) ∈ L.particleHoleSquare) :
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
            -((-Complex.I • matOf b b (H k)) * matOf b b (V.timeReversalOp ε h)) := by
  classical
  have := V.finiteDimensional
  have hne : L ≠ .AIII := by
    rintro rfl
    exact absurd h1 (by decide)
  obtain ⟨b, hb⟩ := exists_fixed_orthonormalBasis (V.particleHoleOp 1 h1)
    fun v => by simpa using V.particleHoleOp_sq 1 h1 v
  have hc := fun v => coord_fixed b _ hb v
  have hT : ∀ ε h v, coord b (V.timeReversalOp ε h v) =
      matOf b b (V.timeReversalOp ε h) *ᵥ star (coord b v) := fun ε h v =>
    (matOf_mulVec_anti b b (V.timeReversalOp ε h).toLinearEquiv.toLinearMap v).symm
  have hH : ∀ (A : V.carrier →L[ℂ] V.carrier) v, coord b (A v) = matOf b b A *ᵥ coord b v :=
    fun A v => (matOf_mulVec b b A.toLinearMap v).symm
  have hs : ∀ (M : Matrix (Fin (Module.finrank ℂ V.carrier)) (Fin (Module.finrank ℂ V.carrier)) ℂ)
      (u : Fin (Module.finrank ℂ V.carrier) → ℂ),
      star (M *ᵥ u) = M.map (starRingEnd ℂ) *ᵥ star u := fun M u => by
    rw [star_mulVec_eq, cj_true]
  have hreal : ∀ ε h, (matOf b b (V.timeReversalOp ε h)).map (starRingEnd ℂ) =
      matOf b b (V.timeReversalOp ε h) := fun ε h => eq_of_coord b fun v => by
    obtain ⟨w, hw⟩ := coord_surjective b (coord b v)
    have e := congrArg (coord b) (V.commute_ops ε h 1 h1 w)
    rw [hc, hT, hT, hc, hw, star_star, hs, star_star] at e
    exact e.symm
  refine ⟨b, hb, fun ε h => ⟨hreal ε h, ?_, eq_of_coord b fun v => ?_⟩, fun {K} _ H => ?_⟩
  · have hu := matOf_unitary_anti b b (V.timeReversalOp ε h)
    rwa [conjTranspose, show (matOf b b (V.timeReversalOp ε h))ᵀ.map star =
      ((matOf b b (V.timeReversalOp ε h)).map (starRingEnd ℂ))ᵀ from rfl, hreal] at hu
  · obtain ⟨w, hw⟩ := coord_surjective b (coord b v)
    have e := congrArg (coord b) (V.timeReversalOp_sq ε h w)
    rw [hT, hT, hs, star_star, hreal, hw, mulVec_mulVec] at e
    rw [e, smul_mulVec, one_mulVec, ← hw]
    funext i
    simp [coord, inner_smul_right]
  have hsym : ∀ k, ((H k : V.carrier →ₗ[ℂ] V.carrier).IsSymmetric ↔
      (matOf b b (H k))ᴴ = matOf b b (H k)) := fun k => by
    refine ⟨fun h => ?_, fun h x y => ?_⟩
    · ext i j
      simp only [matOf, conjTranspose_apply, Matrix.of_apply, Complex.star_def, inner_conj_symm]
      exact h (b i) (b j)
    · have hip : ∀ x y : V.carrier, ⟪x, y⟫_ℂ = star (coord b x) ⬝ᵥ coord b y := fun x y => by
        rw [← b.sum_inner_mul_inner x y, dotProduct]
        exact Finset.sum_congr rfl fun i _ => by simp [coord, inner_conj_symm]
      simp only [ContinuousLinearMap.coe_coe]
      rw [hip, hip, hH, hH, star_mulVec, h, dotProduct_mulVec]
  have hbij : ∀ k, (Function.Bijective (H k) ↔ IsUnit (matOf b b (H k))) := fun k => by
    rw [← mulVec_injective_iff_isUnit]
    refine ⟨fun h x y hxy => ?_, fun h => ?_⟩
    · obtain ⟨v, rfl⟩ := coord_surjective b x
      obtain ⟨w, rfl⟩ := coord_surjective b y
      rw [← hH, ← hH] at hxy
      rw [h.1 (coord_injective b hxy)]
    · have hinj : Function.Injective (H k) := fun v w hvw =>
        coord_injective b (h (show matOf b b (H k) *ᵥ coord b v = matOf b b (H k) *ᵥ coord b w by
          rw [← hH, ← hH, hvw]))
      exact ⟨hinj, LinearMap.surjective_of_injective (f := (H k).toLinearMap) hinj⟩
  have hC : ∀ k, ((∀ v, V.particleHoleOp 1 h1 (H k v) = -H (-k) (V.particleHoleOp 1 h1 v)) ↔
      (matOf b b (H k)).map (starRingEnd ℂ) = -matOf b b (H (-k))) := fun k => by
    have hneg : ∀ x, coord b (-x) = -coord b x := fun x => funext fun i => by simp [coord]
    refine ⟨fun h => eq_of_coord b fun v => ?_, fun h v => coord_injective b ?_⟩
    · obtain ⟨w, hw⟩ := coord_surjective b (star (coord b v))
      have e := congrArg (coord b) (h w)
      rw [hc, hH, hneg, hH, hc, hs, hw, star_star] at e
      rw [neg_mulVec, e]
    · rw [hc, hH, hneg, hH, hc, hs, h, neg_mulVec]
  have hTlaw : ∀ k, (matOf b b (H k)).map (starRingEnd ℂ) = -matOf b b (H (-k)) → ∀ ε h,
      ((∀ v, V.timeReversalOp ε h (H k v) = H (-k) (V.timeReversalOp ε h v)) ↔
        matOf b b (V.timeReversalOp ε h) * matOf b b (H (-k)) =
          -(matOf b b (H (-k)) * matOf b b (V.timeReversalOp ε h))) := fun k hk ε h => by
    refine ⟨fun hv => eq_of_coord b fun v => ?_, fun hm v => coord_injective b ?_⟩
    · obtain ⟨w, hw⟩ := coord_surjective b (star (coord b v))
      have e := congrArg (coord b) (hv w)
      rw [hT, hH, hH, hT, hs, hw, star_star, hk, mulVec_mulVec, mulVec_mulVec, mul_neg] at e
      rw [neg_mulVec, ← e, neg_mulVec, neg_neg]
    · rw [hT, hH, hH, hT, hs, hk, mulVec_mulVec, mulVec_mulVec, mul_neg, hm, neg_neg]
  have hI : (-Complex.I) * (-Complex.I) = -1 := by simp
  have hunit : ∀ M : Matrix (Fin (Module.finrank ℂ V.carrier)) (Fin (Module.finrank ℂ V.carrier)) ℂ,
      (IsUnit (-Complex.I • M) ↔ IsUnit M) := fun M => by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_smul, isUnit_iff_ne_zero,
      isUnit_iff_ne_zero, mul_ne_zero_iff]
    simp
  have hmap : ∀ M : Matrix (Fin (Module.finrank ℂ V.carrier)) (Fin (Module.finrank ℂ V.carrier)) ℂ,
      (-Complex.I • M).map (starRingEnd ℂ) = Complex.I • M.map (starRingEnd ℂ) := fun M => by
    ext i j; simp
  have hherm : ∀ M : Matrix (Fin (Module.finrank ℂ V.carrier)) (Fin (Module.finrank ℂ V.carrier)) ℂ,
      ((-Complex.I • M)ᴴ = -(-Complex.I • M) ↔ Mᴴ = M) := fun M => by
    rw [conjTranspose_smul]
    simp [neg_smul, smul_right_injective _ Complex.I_ne_zero |>.eq_iff]
  simp only [hherm, hunit, hmap]
  refine ⟨fun hA k => ?_, fun hk => ⟨fun k => ⟨(hsym k).2 (hk k).1, (hbij k).2 (hk k).2.1⟩,
    fun ε h k v => ?_, fun ε h k v => ?_, fun h => absurd h hne⟩⟩
  · have hCk : ∀ k, (matOf b b (H k)).map (starRingEnd ℂ) = -matOf b b (H (-k)) :=
      fun k => (hC k).1 (hA.2.2.1 1 h1 k)
    refine ⟨(hsym k).1 (hA.1 k).1, (hbij k).1 (hA.1 k).2, by rw [hCk, smul_neg, neg_smul],
      fun ε h => ?_⟩
    have hk' : matOf b b (H k) = -(matOf b b (H (-k))).map (starRingEnd ℂ) := by
      rw [← Matrix.map_injective star_injective |>.eq_iff]
      rw [show (matOf b b (H k)).map star = _ from hCk k]
      ext i j; simp
    have hneg : ∀ A : Matrix (Fin (Module.finrank ℂ V.carrier)) (Fin (Module.finrank ℂ V.carrier))
        ℂ,
        (-A).map (starRingEnd ℂ) = -A.map (starRingEnd ℂ) := fun A => Matrix.map_neg _ (map_neg _) A
    have e := congrArg (fun A : Matrix _ _ ℂ => A.map (starRingEnd ℂ))
      ((hTlaw k (hCk k) ε h).1 (hA.2.1 ε h k))
    simp only [Matrix.map_mul, hneg, hreal] at e
    rw [mul_smul_comm, smul_mul_assoc, ← smul_neg, hk', mul_neg, neg_mul, neg_neg]
    rw [e, neg_neg]
  · have hCk : (matOf b b (H k)).map (starRingEnd ℂ) = -matOf b b (H (-k)) :=
      smul_right_injective _ Complex.I_ne_zero
        (show Complex.I • _ = Complex.I • _ by rw [(hk k).2.2.1, smul_neg, neg_smul])
    refine (hTlaw k hCk ε h).2 ?_ v
    have e := (hk (-k)).2.2.2 ε h
    rw [mul_smul_comm, smul_mul_assoc, ← smul_neg] at e
    exact smul_right_injective _ (neg_ne_zero.2 Complex.I_ne_zero) e
  · obtain rfl : ε = 1 := Option.some_injective _ (h.symm.trans h1)
    exact (hC k).2 (smul_right_injective _ Complex.I_ne_zero
      (show Complex.I • _ = Complex.I • _ by rw [(hk k).2.2.1, smul_neg, neg_smul])) v

end AltlandZirnbauer.ClassSpace

end
