import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Canon.Lemmas.QuantumGroup.Corep.Averaging
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The compact operators tensor a C*-algebra

Bichon, De Rijdt and Vaes write `K(H) ⊗ A` for the minimal tensor product of the C*-algebra of
compact operators on a Hilbert space with a unital C*-algebra. `CStarMinTensor.compactTensor` takes
it inside `B(H) ⊗ A`, as the closed span of the `k ⊗ a` with `k` of rank one.

* `Checks.CompactQuantumGroup.coe_compactTensor`: it is the closed span of the `k ⊗ a` with `k`
  compact.
* `Checks.CompactQuantumGroup.isLUB_norm_sum_tmul`: its norm is the minimal one, the least upper
  bound of the norms in all pairs of representations of the compact operators and of `A`.
-/

noncomputable section

open CStarMinTensor InnerProductSpace QuantumCorep
open scoped InnerProductSpace TensorProduct

universe u

namespace Checks.CompactQuantumGroup

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A compact operator on a Hilbert space is a limit of sums of rank-one operators. -/
theorem mem_closure_span_rankOne {k : H →L[ℂ] H} (hk : IsCompactOperator k) :
    k ∈ closure (Submodule.span ℂ (Set.range fun p : H × H ↦ rankOne ℂ p.1 p.2) :
      Set (H →L[ℂ] H)) := by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1
    (hk.isCompact_closure_image_closedBall 1).totallyBounded (ε / 2) (half_pos hε)
  let K : Submodule ℂ H := Submodule.span ℂ t
  have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ ht
  let b := stdOrthonormalBasis ℂ K
  refine ⟨K.starProjection ∘L k, ?_, ?_⟩
  · rw [b.starProjection_eq_sum_rankOne, ContinuousLinearMap.finsetSum_comp]
    refine sum_mem fun i _ ↦ Submodule.subset_span ⟨(_, _), (rankOne_comp _ _ _).symm⟩
  · rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le fun x hx ↦ ?_).trans_lt
      (half_lt_self hε)
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov (subset_closure ⟨x, by simp [hx], rfl⟩))
    change ‖k x - K.starProjection (k x)‖ ≤ _
    rw [Submodule.starProjection_minimal]
    refine (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
      (⟨y, Submodule.subset_span hy⟩ : K)).trans ?_
    rw [← dist_eq_norm]
    exact hxy.le

variable (H) in
/-- The C*-algebra `K(H)` of the compact operators on a Hilbert space. -/
def compactOperators : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {k | IsCompactOperator k}
  add_mem' := IsCompactOperator.add
  zero_mem' := isCompactOperator_zero
  mul_mem' h _ := h.comp_clm _
  smul_mem' c _ h := h.smul c
  star_mem' {k} hk := isClosed_setOfPred_isCompactOperator.closure_subset <|
    map_mem_closure continuous_star (mem_closure_span_rankOne hk) fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨⟨x, y⟩, rfl⟩ := hz
        rw [star_rankOne]
        exact isCompactOperator_rankOne y x
      | zero => rw [star_zero]; exact isCompactOperator_zero
      | add z w _ _ hz hw => rw [star_add]; exact hz.add hw
      | smul c z _ hz => rw [star_smul]; exact hz.smul _

variable {A : Type u} [CStarAlgebra A]

/-- `K(H) ⊗ A` is the closed span of the `k ⊗ a` with `k` compact. -/
theorem coe_compactTensor : (compactTensor H A : Set (CStarMinTensor (H →L[ℂ] H) A)) =
    closure (Submodule.span ℂ {z | ∃ (k : compactOperators H) (a : A),
      z = tmul (k : H →L[ℂ] H) a} : Set (CStarMinTensor (H →L[ℂ] H) A)) := by
  refine subset_antisymm (closure_mono (Submodule.span_mono ?_)) (closure_minimal ?_
    (isClosed_compactSubmodule H A))
  · rintro _ ⟨⟨⟨x, y⟩, a⟩, rfl⟩
    exact ⟨⟨rankOne ℂ x y, isCompactOperator_rankOne x y⟩, a, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, a, rfl⟩
    refine map_mem_closure (f := tmulLeftCLM A a) (tmulLeftCLM A a).continuous
      (mem_closure_span_rankOne k.2) fun z hz ↦ ?_
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, rfl⟩ := hz
      exact Submodule.subset_span ⟨(p, a), rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
    | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz

section Units

variable {C D : Type u} [CStarAlgebra C] [CStarAlgebra D] {n : ℕ} {e : Fin n → Fin n → C}

/-- A system of matrix units in `C` and a homomorphism `A → D` give a homomorphism from the matrices
over `A` to `C ⊗ D`. -/
def unitsHom (he : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (hs : ∀ i j, star (e i j) = e j i) (ρ : A →⋆ₐ[ℂ] D) :
    CStarMatrix (Fin n) (Fin n) A →⋆ₙₐ[ℂ] CStarMinTensor C D where
  toFun w := ∑ i, ∑ j, tmul (e i j) (ρ (w i j))
  map_smul' c w := by
    simp [Finset.smul_sum, tmul_smul]
  map_zero' := by simp [tmul]
  map_add' w w' := by
    simp [tmul, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_mul' w w' := by
    have h0 (d : D) : tmul (0 : C) d = 0 := by simp [tmul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h (j : Fin n) : tmul (e i j) (ρ (w i j)) * ∑ k, ∑ l, tmul (e k l) (ρ (w' k l)) =
        ∑ l, tmul (e i l) (ρ (w i j) * ρ (w' j l)) := by
      rw [Finset.mul_sum, Finset.sum_eq_single j]
      · simp [Finset.mul_sum, tmul_mul_tmul, he]
      · intro k _ hk
        simp [Finset.mul_sum, tmul_mul_tmul, he, Ne.symm hk, h0]
      · simp
    rw [Finset.sum_mul]
    simp only [h]
    rw [Finset.sum_comm]
    simp [CStarMatrix.mul_apply, tmul, TensorProduct.tmul_sum]
  map_star' w := by
    simp only [star_sum, star_tmul, hs, CStarMatrix.star_apply, map_star]
    exact Finset.sum_comm

/-- The norm of a matrix in `C ⊗ D` is at most its norm in any other such algebra in which the
matrix units are not zero. -/
theorem norm_sum_units_le {C' D' : Type u} [CStarAlgebra C'] [CStarAlgebra D']
    {e' : Fin n → Fin n → C'} (he : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (hs : ∀ i j, star (e i j) = e j i)
    (he' : ∀ i j k l, e' i j * e' k l = if j = k then e' i l else 0)
    (hs' : ∀ i j, star (e' i j) = e' j i) (h0 : ∀ i, e i i ≠ 0) (ρ : A →⋆ₐ[ℂ] D)
    (hρ : Function.Injective ρ) (ρ' : A →⋆ₐ[ℂ] D') (w : Matrix (Fin n) (Fin n) A) :
    ‖∑ i, ∑ j, tmul (e' i j) (ρ' (w i j))‖ ≤ ‖∑ i, ∑ j, tmul (e i j) (ρ (w i j))‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hinj : Function.Injective (unitsHom he hs ρ) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ CStarMatrix.ext fun i j ↦ ?_
    have h0' (d : D) : tmul (0 : C) d = 0 := by simp [tmul]
    have h : tmul (e i i) (ρ (w i j)) = 0 := by
      have h := congrArg (fun z ↦ tmul (e i i) 1 * z * tmul (e j i) 1) hw
      change tmul (e i i) 1 * (∑ i, ∑ j, tmul (e i j) (ρ (w i j))) * tmul (e j i) 1 =
        tmul (e i i) 1 * 0 * tmul (e j i) 1 at h
      rw [mul_zero, zero_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i,
        Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j] at h
      · simpa [tmul_mul_tmul, he] using h
      · intro k _ hk
        simp [tmul_mul_tmul, he, hk, h0']
      · simp
      · intro k _ hk
        simp [Finset.mul_sum, tmul_mul_tmul, he, Ne.symm hk, h0']
      · simp
    have h' := congrArg norm h
    rw [norm_tmul, norm_zero, mul_eq_zero, norm_eq_zero, norm_eq_zero] at h'
    exact (map_eq_zero_iff ρ hρ).1 (h'.resolve_left (h0 i))
  exact (NonUnitalStarAlgHom.norm_apply_le (unitsHom he' hs' ρ') (CStarMatrix.ofMatrix w)).trans_eq
    (NonUnitalStarAlgHom.norm_map (unitsHom he hs ρ) hinj (CStarMatrix.ofMatrix w)).symm

end Units

instance : NonUnitalCStarAlgebra (compactOperators H) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _
    (h_closed := isClosed_setOfPred_isCompactOperator)

omit [CompleteSpace H] in
/-- A sum of rank-one operators lives on a finite-dimensional subspace. -/
theorem exists_support {z : H →L[ℂ] H}
    (hz : z ∈ Submodule.span ℂ (Set.range fun p : H × H ↦ rankOne ℂ p.1 p.2)) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ ∀ (W : Submodule ℂ H) [W.HasOrthogonalProjection],
      V ≤ W → W.starProjection ∘L z ∘L W.starProjection = z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hz
    refine ⟨Submodule.span ℂ {x, y}, FiniteDimensional.span_of_finite ℂ (Set.toFinite _),
      fun W _ hW ↦ ?_⟩
    have hx : x ∈ W := hW (Submodule.subset_span (by simp))
    have hy : y ∈ W := hW (Submodule.subset_span (by simp))
    ext v
    simp only [ContinuousLinearMap.comp_apply, rankOne_apply, map_smul,
      W.starProjection_eq_self_iff.2 hx, ← W.inner_starProjection_left_eq_right,
      W.starProjection_eq_self_iff.2 hy]
  | zero => exact ⟨⊥, inferInstance, fun W _ _ ↦ by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨V, _, hV⟩ := hz
    obtain ⟨V', _, hV'⟩ := hw
    refine ⟨V ⊔ V', inferInstance, fun W _ hW ↦ ?_⟩
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hV W (le_sup_left.trans hW),
      hV' W (le_sup_right.trans hW)]
  | smul c z _ hz =>
    obtain ⟨V, hV, hV'⟩ := hz
    refine ⟨V, hV, fun W _ hW ↦ ?_⟩
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hV' W hW]

variable {C D : Type u} [CStarAlgebra C] [CStarAlgebra D]

/-- For operators of finite rank, a homomorphism of `K(H)` and one of `A` do not increase the norm
of a sum of elementary tensors. -/
theorem norm_sum_tmul_le_of_mem_span (π : compactOperators H →⋆ₙₐ[ℂ] C) (ρ : A →⋆ₐ[ℂ] D) {n : ℕ}
    {k : Fin n → compactOperators H} (a : Fin n → A)
    (hk : ∀ i, (k i : H →L[ℂ] H) ∈
      Submodule.span ℂ (Set.range fun p : H × H ↦ rankOne ℂ p.1 p.2)) :
    ‖∑ i, tmul (π (k i)) (ρ (a i))‖ ≤ ‖∑ i, tmul (k i : H →L[ℂ] H) (a i)‖ := by
  choose V hV hVk using fun i ↦ exists_support (hk i)
  let W := ⨆ i, V i
  let b := stdOrthonormalBasis ℂ W
  let E (p q : Fin (Module.finrank ℂ W)) : compactOperators H :=
    ⟨rankOne ℂ (b p : H) (b q : H), isCompactOperator_rankOne _ _⟩
  have hb (p q) : ⟪(b p : H), (b q : H)⟫_ℂ = if p = q then 1 else 0 :=
    orthonormal_iff_ite.1 b.orthonormal p q
  have hm (p q r s) : E p q * E r s = if q = r then E p s else 0 := by
    refine Subtype.ext ((rankOne_comp_rankOne _ _ _ _).trans ?_)
    rw [hb]
    split_ifs <;> simp [E]
  have hs (p q) : star (E p q) = E q p := Subtype.ext (star_rankOne H _ _)
  have hE (i) : k i = ∑ p, ∑ q, ⟪(b p : H), (k i : H →L[ℂ] H) (b q : H)⟫_ℂ • E p q := by
    refine Subtype.ext ((hVk i W (le_iSup V i)).symm.trans ?_)
    rw [b.starProjection_eq_sum_rankOne]
    ext v
    simp only [E, sum_apply, ContinuousLinearMap.comp_apply, rankOne_apply, map_sum, map_smul,
      Finset.smul_sum, smul_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, smul_apply]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have key {C' D' : Type u} [CStarAlgebra C'] [CStarAlgebra D'] (g : compactOperators H →ₗ[ℂ] C')
      (r : A →ₗ[ℂ] D') : ∑ i, tmul (g (k i)) (r (a i)) = ∑ p, ∑ q, tmul (g (E p q))
        (r (∑ i, ⟪(b p : H), (k i : H →L[ℂ] H) (b q : H)⟫_ℂ • a i)) := by
    have h (i) : tmul (g (k i)) (r (a i)) = ∑ p, ∑ q,
        ⟪(b p : H), (k i : H →L[ℂ] H) (b q : H)⟫_ℂ • tmul (g (E p q)) (r (a i)) := by
      conv_lhs => rw [hE i]
      simp only [map_sum, map_smul, tmul, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
    simp only [h, map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    simp [tmul, TensorProduct.tmul_sum]
  have h := norm_sum_units_le (e := fun p q ↦ (E p q : H →L[ℂ] H)) (e' := fun p q ↦ π (E p q))
    (fun p q r s ↦ by simpa [apply_ite] using congrArg Subtype.val (hm p q r s))
    (fun p q ↦ congrArg Subtype.val (hs p q))
    (fun p q r s ↦ by rw [← map_mul, hm]; split_ifs <;> simp) (fun p q ↦ by rw [← map_star, hs])
    (fun p ↦ rankOne_ne_zero (by simpa using b.orthonormal.ne_zero p)
      (by simpa using b.orthonormal.ne_zero p))
    (StarAlgHom.id ℂ A) Function.injective_id ρ
    (Matrix.of fun p q ↦ ∑ i, ⟪(b p : H), (k i : H →L[ℂ] H) (b q : H)⟫_ℂ • a i)
  exact (congrArg norm (key (π : compactOperators H →ₗ[ℂ] C) (ρ : A →ₗ[ℂ] D))).trans_le (h.trans_eq
    (congrArg norm (key (compactOperators H).toNonUnitalSubalgebra.toSubmodule.subtype
      LinearMap.id)).symm)

/-- A homomorphism of `K(H)` and one of `A` do not increase the norm of a sum of elementary
tensors. -/
theorem norm_sum_tmul_le (π : compactOperators H →⋆ₙₐ[ℂ] C) (ρ : A →⋆ₐ[ℂ] D) {n : ℕ}
    (k : Fin n → compactOperators H) (a : Fin n → A) :
    ‖∑ i, tmul (π (k i)) (ρ (a i))‖ ≤ ‖∑ i, tmul (k i : H →L[ℂ] H) (a i)‖ := by
  let F : Set (compactOperators H) := {k | (k : H →L[ℂ] H) ∈
    Submodule.span ℂ (Set.range fun p : H × H ↦ rankOne ℂ p.1 p.2)}
  have hF : Dense F := fun k ↦ by
    rw [closure_subtype]
    refine closure_mono (fun z hz ↦ ?_) (mem_closure_span_rankOne k.2)
    have hz' : z ∈ compactOperators H := (Submodule.span_le
      (p := (compactOperators H).toNonUnitalSubalgebra.toSubmodule)).2 (by
        rintro _ ⟨p, rfl⟩
        exact isCompactOperator_rankOne p.1 p.2) hz
    exact ⟨⟨z, hz'⟩, hz, rfl⟩
  have hπ : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun x ↦ by
    simpa using NonUnitalStarAlgHom.norm_apply_le π x
  have hcl : IsClosed {k : Fin n → compactOperators H |
      ‖∑ i, tmul (π (k i)) (ρ (a i))‖ ≤ ‖∑ i, tmul (k i : H →L[ℂ] H) (a i)‖} := by
    refine isClosed_le (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ ?_))
      (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ ?_))
    · exact (tmulLeftCLM D (ρ (a i))).continuous.comp (hπ.comp (continuous_apply i))
    · exact (tmulLeftCLM A (a i)).continuous.comp
        (continuous_subtype_val.comp (continuous_apply i))
  have hsub : (Set.univ.pi fun _ : Fin n ↦ F) ⊆ {k : Fin n → compactOperators H |
      ‖∑ i, tmul (π (k i)) (ρ (a i))‖ ≤ ‖∑ i, tmul (k i : H →L[ℂ] H) (a i)‖} := fun k hk ↦
    norm_sum_tmul_le_of_mem_span π ρ a fun i ↦ hk i trivial
  exact closure_minimal hsub hcl (dense_pi Set.univ (fun _ _ ↦ hF) k)

/-- The norm of `K(H) ⊗ A` is that of the minimal tensor product: the least upper bound of the norms
of `(π ⊗ ρ) x` over all representations `π` of the compact operators and `ρ` of `A`. -/
theorem isLUB_norm_sum_tmul {n : ℕ} (k : Fin n → compactOperators H) (a : Fin n → A) :
    IsLUB {r : ℝ | ∃ (L M : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
        (_ : CompleteSpace L) (_ : NormedAddCommGroup M) (_ : InnerProductSpace ℂ M)
        (_ : CompleteSpace M) (π : compactOperators H →⋆ₙₐ[ℂ] (L →L[ℂ] L))
        (ρ : A →⋆ₐ[ℂ] (M →L[ℂ] M)),
        r = ‖∑ i, (π (k i)).rTensor M ∘L (ρ (a i)).lTensor L‖}
      ‖∑ i, tmul (k i : H →L[ℂ] H) (a i)‖ := by
  constructor
  · rintro _ ⟨L, M, _, _, _, _, _, _, π, ρ, rfl⟩
    refine le_trans ?_ (norm_sum_tmul_le π ρ k a)
    let P : CStarRepPair (L →L[ℂ] L) (M →L[ℂ] M) :=
      { H := L, K := M, left := StarAlgHom.id ℂ _, right := StarAlgHom.id ℂ _ }
    refine Eq.trans_le (congrArg norm ?_)
      ((norm_tensorHom_le P (∑ i, π (k i) ⊗ₜ[ℂ] ρ (a i))).trans_eq (congrArg norm (map_sum _ _ _)))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (Algebra.TensorProduct.lift_tmul P.leftHom P.rightHom _ (π (k i)) (ρ (a i))).symm
  · intro r hr
    have h : ∑ i, tmul (k i : H →L[ℂ] H) (a i) =
        ofAlgTensor _ _ (∑ i, (k i : H →L[ℂ] H) ⊗ₜ[ℂ] a i) := (map_sum _ _ _).symm
    rw [h, norm_ofAlgTensor]
    refine ciSup_le fun P ↦ hr ⟨P.H, P.K, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance,
      (P.left : (H →L[ℂ] H) →⋆ₙₐ[ℂ] (P.H →L[ℂ] P.H)).comp
        (NonUnitalStarSubalgebraClass.subtype (compactOperators H)), P.right, ?_⟩
    rw [map_sum]
    exact congrArg norm (Finset.sum_congr rfl fun i _ ↦ Algebra.TensorProduct.lift_tmul _ _ _ _ _)

end Checks.CompactQuantumGroup

end
