/-
Tests for the orientation transport.
-/
import Canon.Analysis.Normed.Operator.FredholmDetLine
import Canon.Lemmas.FurtherNotions.OrientationTransport.Isomorphism
import Canon.Lemmas.FurtherNotions.OrientationTransport.Properties
import Canon.Lemmas.FurtherNotions.OrientationTransport.Values
import Canon.FurtherNotions.Agreement.OrientationTransport
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Tests for the orientation transport

Every continuous path of self-adjoint Fredholm operators has exactly one orientation transport, and
it is `1` or `-1`.  It has the properties which the source proves: it is one for a constant path,
multiplicative for direct sums and for paths one after the other, invariant under homotopies with
fixed ends, and the parity of the spectral flow.  The path `t`, `0 ≤ t ≤ 1`, of multiples of the
identity of a space of finite dimension has the transport one, which fixes the signs in the two
isomorphisms of lines; the path from `-1` to `1` has the transport `(-1)^n`.

For an unbounded operator in the space of square summable sequences the transport is `-1` on the way
past one simple eigenvalue.  There is no transport along a path that jumps, nor for a rotation,
which is not self-adjoint.
-/

noncomputable section

namespace FurtherNotions.OrientationTransportSanity

open Module Set Filter Topology OrientationTransport SpectralFlow SpectralFlow.CompactResolvent
open scoped RealInnerProductSpace TensorProduct

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗} {F : ℝ → X →L[ℝ] 𝓗} {α β γ : ℝ}
  {ε ε' : ℤ}

/-! ### The determinant line -/

/-- The line of an operator between Hilbert spaces is its determinant line, with the complement of
the range in place of the quotient by it. -/
theorem exists_equiv_fredholmDetLine {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] {T : H₁ →L[ℝ] 𝓗} [FiniteDimensional ℝ (LinearMap.ker (T : H₁ →ₗ[ℝ] 𝓗))]
    [FiniteDimensional ℝ (coker T)] (hT : IsClosed (LinearMap.range (T : H₁ →ₗ[ℝ] 𝓗) : Set 𝓗)) :
    ∃ (q : (𝓗 ⧸ LinearMap.range (T : H₁ →ₗ[ℝ] 𝓗)) ≃ₗ[ℝ] coker T)
      (L : OperatorLine T ≃ₗ[ℝ] T.fredholmDetLine),
      (∀ y : coker T, q (Submodule.Quotient.mk (y : 𝓗)) = y) ∧
        ∀ {p m : ℕ} (ξ : Basis (Fin p) ℝ (LinearMap.ker (T : H₁ →ₗ[ℝ] 𝓗)))
          (f : Basis (Fin m) ℝ (coker T)), L (gen ξ f) = gen ξ (f.map q.symm) := by
  have : CompleteSpace (LinearMap.range (T : H₁ →ₗ[ℝ] 𝓗)) := hT.completeSpace_coe
  have hc := Submodule.isCompl_orthogonal (LinearMap.range (T : H₁ →ₗ[ℝ] 𝓗))
  let q := Submodule.quotientEquivOfIsCompl _ _ hc
  let x := finBasis ℝ (LinearMap.ker (T : H₁ →ₗ[ℝ] 𝓗))
  let y := finBasis ℝ (coker T)
  obtain ⟨K, hK⟩ := exists_linearEquiv_gen x y
  obtain ⟨K', hK'⟩ := exists_linearEquiv_gen x (y.map q.symm)
  refine ⟨q, K.symm ≪≫ₗ K', Submodule.quotientEquivOfIsCompl_apply_mk_right hc,
    fun {p m} ξ f => ?_⟩
  obtain rfl := (finrank_eq_of_basis ξ).symm.trans (finrank_eq_of_basis x)
  obtain rfl := (finrank_eq_of_basis f).symm.trans (finrank_eq_of_basis y)
  have h1 : (f.map q.symm).det (y.map q.symm) = f.det y := by
    rw [Basis.det_map]
    exact congrArg f.det (funext fun i => by simp)
  rw [gen_eq_smul x ξ y f, gen_eq_smul x ξ (y.map q.symm) (f.map q.symm), h1, ← hK]
  exact (congrArg K' (K.symm_apply_apply _)).trans (hK' _)

/-- The natural isomorphism of the line with that of the stabilised operator is an isomorphism. -/
theorem exists_equiv_isStabilised (h : IsSelfAdjointFredholm j T) {V : Submodule ℝ 𝓗}
    [FiniteDimensional ℝ V] (hV : Function.Surjective (stabilised T V)) :
    ∃ L : OperatorLine T ≃ₗ[ℝ] detLine ℝ (stabilisedKer T V) ⊗[ℝ] Dual ℝ (detLine ℝ V),
      ∀ s s', IsStabilised T V s s' ↔ L s = s' :=
  exists_linearEquiv_isStabilised h.finiteDimensional_ker h.isClosed_range hV

/-- So is the canonical isomorphism of the line of a self-adjoint operator with the numbers. -/
theorem exists_equiv_hasCanonicalValue (h : IsSelfAdjointFredholm j T) :
    ∃ L : OperatorLine T ≃ₗ[ℝ] ℝ, ∀ s r, HasCanonicalValue j T s r ↔ L s = r :=
  exists_linearEquiv_hasCanonicalValue h

/-- The domain of a self-adjoint operator is complete for its norm. -/
theorem completeSpace_domain (h : IsSelfAdjointFredholm j T) : CompleteSpace X :=
  h.completeSpace

/-! ### Properties of the transport -/

/-- Every continuous path of self-adjoint Fredholm operators has exactly one transport. -/
theorem existsUnique_isOrientationTransport (h : α ≤ β) (hF : ContinuousOn F (Icc α β))
    (hreg : ∀ t ∈ Icc α β, IsSelfAdjointFredholm j (F t)) :
    ∃! ε, IsOrientationTransport j F h ε := by
  have := (hreg α (left_mem_Icc.2 h)).completeSpace
  obtain ⟨ε, hε⟩ := exists_isOrientationTransport h hF hreg
  exact ⟨ε, hε, fun ε' h' => h'.unique hε⟩

/-- It is a sign. -/
theorem eq_one_or_eq_neg_one {h : α ≤ β} (hε : IsOrientationTransport j F h ε) :
    ε = 1 ∨ ε = -1 := by
  have := (hε.2.1 α (left_mem_Icc.2 h)).completeSpace
  obtain ⟨_, _, _, _, r, -, -, hr, rfl⟩ := hε.exists_frame
  have h0 := mul_ne_zero (hr α (left_mem_Icc.2 h)).1 (hr β (right_mem_Icc.2 h)).1
  rcases h0.lt_or_gt with h1 | h1
  · exact .inr (by rw [sign_neg h1]; rfl)
  · exact .inl (by rw [sign_pos h1]; rfl)

/-- The transport along a constant path is one. -/
theorem transport_const_iff (hαβ : α ≤ β) (h : IsSelfAdjointFredholm j T) :
    IsOrientationTransport j (fun _ => T) hαβ ε ↔ ε = 1 :=
  isOrientationTransport_const_iff hαβ h

/-- The transport of a direct sum is the product. -/
theorem transport_directSum [CompleteSpace X] {X' 𝓗' : Type*} [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗']
    [CompleteSpace 𝓗'] {j' : X' →L[ℝ] 𝓗'} {F' : ℝ → X' →L[ℝ] 𝓗'} {hαβ : α ≤ β}
    (hreg : ∀ t ∈ Icc α β, CompactResolvent j (F t))
    (hreg' : ∀ t ∈ Icc α β, CompactResolvent j' (F' t)) (h : IsOrientationTransport j F hαβ ε)
    (h' : IsOrientationTransport j' F' hαβ ε') :
    IsOrientationTransport (pairOp j j') (fun t => pairOp (F t) (F' t)) hαβ (ε * ε') :=
  h.pairOp hreg hreg' h'

/-- The transport along two paths one after the other is the product. -/
theorem transport_append {hαβ : α ≤ β} {hβγ : β ≤ γ} (h : IsOrientationTransport j F hαβ ε)
    (h' : IsOrientationTransport j F hβγ ε') :
    IsOrientationTransport j F (hαβ.trans hβγ) (ε * ε') :=
  h.append h'

/-- Homotopic paths with the same ends have the same transport. -/
theorem transport_homotopy (hαβ : α ≤ β) {H : ℝ → ℝ → X →L[ℝ] 𝓗}
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ Icc α β))
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc α β, IsSelfAdjointFredholm j (H u t))
    (hα : ∀ u ∈ Icc (0 : ℝ) 1, H u α = H 0 α) (hβ : ∀ u ∈ Icc (0 : ℝ) 1, H u β = H 0 β) :
    IsOrientationTransport j (H 0) hαβ ε ↔ IsOrientationTransport j (H 1) hαβ ε :=
  isOrientationTransport_iff_of_homotopy hαβ hH hreg hα hβ

/-- The transport is the parity of the spectral flow. -/
theorem transport_spectralFlow [CompleteSpace X] (hαβ : α ≤ β) (hF : ContinuousOn F (Icc α β))
    (hreg : ∀ t ∈ Icc α β, CompactResolvent j (F t)) {m : ℤ}
    (hm : IsSpectralFlow (fun t => toPMap j (F t)) α β m) :
    IsOrientationTransport j F hαβ ε ↔ ε = m.negOnePow :=
  isOrientationTransport_iff hαβ hF hreg hm

/-! ### Spaces of finite dimension -/

/-- From zero to the identity the transport is one. -/
theorem transport_from_zero_iff (n : ℕ) (ε : ℤ) : IsOrientationTransport
    (.id ℝ (EuclideanSpace ℝ (Fin n))) (fun t => t • .id ℝ _) zero_le_one ε ↔ ε = 1 := by
  have h := isOrientationTransport_add_smul_iff_one (ε := ε) (compactResolvent_id
    (S := (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] _)) fun _ _ => by simp) zero_le_one fun t ht x y h =>
      smul_right_injective _ ht.1.ne' (by simpa using h)
  simpa using h

/-- From minus the identity to the identity it is the parity of the dimension. -/
theorem transport_through_zero_iff (n : ℕ) (ε : ℤ) : IsOrientationTransport
    (.id ℝ (EuclideanSpace ℝ (Fin n))) (fun t => t • .id ℝ _) (neg_le_self zero_le_one) ε ↔
      ε = (-1) ^ n := by
  have h := isOrientationTransport_crossing_iff (ε := ε) (compactResolvent_id
    (S := (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] _)) fun _ _ => by simp) zero_lt_one
      fun t _ ht x y h => smul_right_injective _ ht (by simpa using h)
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero, finrank_top,
    finrank_euclideanSpace_fin] at h
  simpa using h

/-- A path that jumps has no transport. -/
theorem not_transport_jump (ε : ℤ) : ¬ IsOrientationTransport (.id ℝ ℝ)
    (fun t => if t < 0 then -.id ℝ ℝ else .id ℝ ℝ) (neg_le_self zero_le_one) ε := by
  intro h
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (neg_le_self zero_le_one)
    (h.1.clm_apply continuousOn_const (g := fun _ => (1 : ℝ))) (show (0 : ℝ) ∈ _ by norm_num)
  by_cases h0 : t < 0 <;> simp [h0] at ht

/-- The quarter turn of the plane is not self-adjoint, so there is no transport along it. -/
theorem not_transport_quarterTurn (ε : ℤ) : ¬ IsOrientationTransport (.id ℝ ℂ)
    (fun _ => (Complex.I • .id ℂ ℂ : ℂ →L[ℂ] ℂ).restrictScalars ℝ) zero_le_one ε := by
  intro h
  have h1 := (h.2.1 0 (by simp)).symm 1 Complex.I
  norm_num [Complex.inner] at h1

/-! ### An unbounded operator -/

/-- Square summable sequences. -/
abbrev Sequences : Type := lp (fun _ : ℕ => ℝ) 2

/-- The projection to the `n`-th coordinate axis. -/
def axisProjection (n : ℕ) : Sequences →L[ℝ] Sequences :=
  (innerSL ℝ (lp.single 2 n (1 : ℝ))).smulRight (lp.single 2 n (1 : ℝ))

theorem axisProjection_apply (n : ℕ) (x : Sequences) (m : ℕ) :
    axisProjection n x m = if m = n then x m else 0 := by
  rw [axisProjection, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    lp.inner_single_left]
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply]
  split_ifs with h
  · simp [h]
  · simp

theorem summable_halving : Summable fun n => (2⁻¹ : ℝ) ^ n • axisProjection n :=
  .of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
    fun n => by
      rw [norm_smul, norm_pow, Real.norm_of_nonneg (by norm_num)]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [axisProjection, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
      simp [lp.norm_single]

/-- The compact operator which divides the coordinates by `1`, `2`, `4`, `8`, … -/
def halving : Sequences →L[ℝ] Sequences := ∑' n, (2⁻¹ : ℝ) ^ n • axisProjection n

theorem halving_apply (x : Sequences) (m : ℕ) : halving x m = (2⁻¹ : ℝ) ^ m * x m := by
  refine ((summable_halving.hasSum.mapL (ContinuousLinearMap.apply ℝ Sequences x)).mapL
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 m)).unique ?_
  have h (n : ℕ) : lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 m (ContinuousLinearMap.apply ℝ Sequences x
      ((2⁻¹ : ℝ) ^ n • axisProjection n)) = if n = m then (2⁻¹ : ℝ) ^ m * x m else 0 := by
    show (2⁻¹ : ℝ) ^ n * axisProjection n x m = _
    rw [axisProjection_apply, mul_ite, mul_zero]
    simp only [eq_comm (a := m)]
    split_ifs with h <;> simp [h]
  simp only [h]
  exact hasSum_ite_eq m _

theorem isCompactOperator_halving : IsCompactOperator halving := by
  refine isCompactOperator_of_tendsto summable_halving.hasSum (.of_forall fun s => ?_)
  induction s using Finset.induction_on with
  | empty => simpa using isCompactOperator_zero
  | insert n s hn h =>
    rw [Finset.sum_insert hn]
    exact (((isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (lp.single 2 n (1 : ℝ)) :
      Sequences →L[ℝ] ℝ)).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ _)).smul _).add h

/-- The self-adjoint operator with the eigenvalues `0`, `1`, `3`, `7`, …, whose domain is the range
of `halving`. -/
theorem compactResolvent_sub_halving : CompactResolvent halving (.id ℝ Sequences - halving) where
  isCompactOperator := isCompactOperator_halving
  injective x y h := lp.ext <| funext fun m => by
    have h1 := congrArg (fun z : Sequences => z m) h
    simpa [halving_apply] using h1
  symm a b := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, sub_left_inj, lp.inner_eq_tsum, halving_apply]
    exact tsum_congr fun m => by simp; ring
  exists_bijective := ⟨-1, by simpa using Function.bijective_id⟩

/-- Its spectrum passes zero once between the shifts by `-1/2` and by `1/2`. -/
theorem isOrientationTransport_halving_iff (ε : ℤ) :
    IsOrientationTransport halving (fun t => .id ℝ Sequences - halving + t • halving)
      (neg_le_self (by norm_num : (0 : ℝ) ≤ 1 / 2)) ε ↔ ε = -1 := by
  have key (t : ℝ) (x : Sequences) (m : ℕ) :
      (.id ℝ Sequences - halving + t • halving) x m = (1 - (1 - t) * 2⁻¹ ^ m) * x m := by
    show x m - halving x m + t * halving x m = _
    rw [halving_apply]
    ring
  have hpow (m : ℕ) : (2⁻¹ : ℝ) ^ (m + 1) ≤ 2⁻¹ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hinj : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), t ≠ 0 →
      Function.Injective (ContinuousLinearMap.id ℝ Sequences - halving + t • halving) := by
    refine fun t ht h0 => (injective_iff_map_eq_zero _).2 fun x hx => lp.ext <| funext fun m => ?_
    have h1 := key t x m
    rw [hx, lp.coeFn_zero, Pi.zero_apply, zero_eq_mul] at h1
    refine h1.resolve_left fun h2 => ?_
    cases m with
    | zero => exact h0 (by linarith [h2, pow_zero (2⁻¹ : ℝ)])
    | succ m => nlinarith [hpow m, ht.1, ht.2, pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (m + 1)]
  have hker : LinearMap.ker ((ContinuousLinearMap.id ℝ Sequences - halving : Sequences →L[ℝ] _) :
      Sequences →ₗ[ℝ] Sequences) = ℝ ∙ (lp.single 2 0 (1 : ℝ) : Sequences) := by
    ext x
    have h1 (m : ℕ) : (ContinuousLinearMap.id ℝ Sequences - halving) x m =
        (1 - 2⁻¹ ^ m) * x m := by simpa using key 0 x m
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · refine fun hx => ⟨x 0, lp.ext <| funext fun m => ?_⟩
      have h2 := (h1 m).symm.trans (congrArg (fun y : Sequences => y m) hx)
      cases m with
      | zero => simp
      | succ m =>
        have h3 : x (m + 1) = 0 := (mul_eq_zero.1 h2).resolve_left (by linarith [hpow m])
        simp [h3]
    · rintro ⟨c, rfl⟩
      refine lp.ext <| funext fun m => (h1 m).trans ?_
      cases m <;> simp
  rw [isOrientationTransport_crossing_iff compactResolvent_sub_halving (by norm_num) hinj, hker,
    finrank_span_singleton fun h => ?_, pow_one]
  simpa using congrArg (fun y : Sequences => y 0) h

end FurtherNotions.OrientationTransportSanity

end
