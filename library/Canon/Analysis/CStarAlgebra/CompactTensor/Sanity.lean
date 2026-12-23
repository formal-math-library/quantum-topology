import Canon.Analysis.CStarAlgebra.CompactTensor
import Canon.Lemmas.Analysis.CStarAlgebra.CompactTensorMatrices
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Tests of `K(H) ⊗ A` and of the extension of multipliers
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor CompactTensorWitnesses

namespace CompactTensorSanity

variable {H A B : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [CStarAlgebra A] [CStarAlgebra B]

/-- In finite dimension `K(H) ⊗ A` is all of `B(H) ⊗ A`. -/
theorem mem_compactTensor {m : ℕ} (z : CStarMinTensor (Vec m →L[ℂ] Vec m) A) :
    z ∈ compactTensor (Vec m) A :=
  mem_compactSubmodule z

/-- The elementary tensors with a rank-one operator lie in `K(H) ⊗ A`. -/
theorem rankOne_mem (x y : H) (a : A) : tmul (rankOne ℂ x y) a ∈ compactTensor H A :=
  tmul_rankOne_mem x y a

/-- An element of the span is annihilated by the projection on a line orthogonal to some
finite-dimensional subspace. -/
theorem exists_finiteDimensional {z : CStarMinTensor (H →L[ℂ] H) A}
    (hz : z ∈ Submodule.span ℂ (rankOneTensors H A)) :
    ∃ K : Submodule ℂ H, FiniteDimensional ℂ K ∧
      ∀ e ∈ Kᗮ, z * tmul (rankOne ℂ e e) 1 = 0 := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨⟨x, y⟩, a⟩, rfl⟩ := hw
    refine ⟨ℂ ∙ y, inferInstance, fun e he => ?_⟩
    have h : (⟪y, e⟫_ℂ : ℂ) = 0 := he y (Submodule.mem_span_singleton_self y)
    rw [tmul_mul_tmul, ContinuousLinearMap.mul_def, rankOne_comp_rankOne, h]
    simp [tmul]
  | zero => exact ⟨⊥, inferInstance, fun e _ => zero_mul _⟩
  | add w w' _ _ hw hw' =>
    obtain ⟨K, hK, hK'⟩ := hw
    obtain ⟨L, hL, hL'⟩ := hw'
    refine ⟨K ⊔ L, inferInstance, fun e he => ?_⟩
    rw [add_mul, hK' e (Submodule.orthogonal_le le_sup_left he),
      hL' e (Submodule.orthogonal_le le_sup_right he), add_zero]
  | smul c w _ hw =>
    obtain ⟨K, hK, hK'⟩ := hw
    exact ⟨K, hK, fun e he => by rw [smul_mul_assoc, hK' e he, smul_zero]⟩

/-- For an infinite-dimensional space and a nonzero algebra `K(H) ⊗ A` has no unit of
`B(H) ⊗ A`. -/
theorem one_notMem [Nontrivial A] (hH : ¬FiniteDimensional ℂ H) :
    (1 : CStarMinTensor (H →L[ℂ] H) A) ∉ compactTensor H A := by
  intro h
  have h' : (1 : CStarMinTensor (H →L[ℂ] H) A) ∈
      closure (Submodule.span ℂ (rankOneTensors H A) : Set (CStarMinTensor (H →L[ℂ] H) A)) := h
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 h' 1 one_pos
  obtain ⟨K, hK, hK'⟩ := exists_finiteDimensional hz
  have hne : Kᗮ ≠ ⊥ := by
    intro hbot
    rw [Submodule.orthogonal_eq_bot_iff] at hbot
    exact hH (Module.Finite.equiv (LinearEquiv.ofTop K hbot))
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set f : H := ((‖e‖⁻¹ : ℝ) : ℂ) • e with hf
  have hf1 : ‖f‖ = 1 := by
    rw [hf, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 he0)]
  have hp : ‖tmul (rankOne ℂ f f) (1 : A)‖ = 1 := by
    rw [norm_tmul, norm_rankOne, hf1, norm_one, one_mul, mul_one]
  have h0 := hK' f (Kᗮ.smul_mem _ he)
  have : (1 : ℝ) ≤ ‖1 - z‖ := by
    calc (1 : ℝ) = ‖(1 - z) * tmul (rankOne ℂ f f) (1 : A)‖ := by
          rw [sub_mul, one_mul, h0, sub_zero, hp]
      _ ≤ ‖1 - z‖ * ‖tmul (rankOne ℂ f f) (1 : A)‖ := norm_mul_le _ _
      _ = ‖1 - z‖ := by rw [hp, mul_one]
  rw [dist_eq_norm] at hd
  linarith

/-- The space `ℓ²(ℕ)` is infinite-dimensional, so its compact operators are not all operators. -/
theorem one_notMem_lp :
    (1 : CStarMinTensor (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) ℂ) ∉
      compactTensor (lp (fun _ : ℕ => ℂ) 2) ℂ :=
  one_notMem fun _ => by
    have := (HilbertBasis.ofRepr
      (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ => ℂ) 2))).orthonormal.linearIndependent.finite
    exact not_finite ℕ

/-- `K(H) ⊗ A` is closed in the norm of `B(H) ⊗ A`. -/
theorem isClosed_compactTensor :
    IsClosed (compactTensor H A : Set (CStarMinTensor (H →L[ℂ] H) A)) :=
  isClosed_compactSubmodule H A

/-- Over `ℓ²(ℕ)` the series `∑ 2⁻ⁿ |bₙ⟩⟨bₙ| ⊗ 1` lies in `K(H) ⊗ ℂ` and is no finite sum of rank-one
tensors: the algebra holds the compact operators, not only those of finite rank. -/
theorem exists_mem_ne_sum :
    ∃ z ∈ compactTensor (lp (fun _ : ℕ => ℂ) 2) ℂ, ∀ (n : ℕ)
      (x y : Fin n → lp (fun _ : ℕ => ℂ) 2) (a : Fin n → ℂ),
      z ≠ ∑ i, tmul (rankOne ℂ (x i) (y i)) (a i) := by
  set b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ => ℂ) 2))
  set f : ℕ → CStarMinTensor (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) ℂ :=
    fun k => (1 / 2 : ℂ) ^ k • tmul (rankOne ℂ (b k) (b k)) 1 with hf
  have hsum : Summable f := .of_norm_bounded summable_geometric_two fun k => by
    rw [norm_smul, norm_tmul, norm_rankOne, b.orthonormal.1 k]
    simp
  have hz : ∑' k, f k ∈ compactTensor (lp (fun _ : ℕ => ℂ) 2) ℂ :=
    isClosed_compactTensor.mem_of_tendsto hsum.hasSum <| .of_forall fun s =>
      Submodule.sum_mem (compactSubmodule _ ℂ) fun k _ =>
        Submodule.smul_mem _ _ (tmul_rankOne_mem_compactSubmodule _ ℂ _ _ _)
  refine ⟨_, hz, fun n x y a h => ?_⟩
  obtain ⟨K, hK, hK'⟩ := exists_finiteDimensional (H := lp (fun _ : ℕ => ℂ) 2) (A := ℂ)
    (z := ∑ i, tmul (rankOne ℂ (x i) (y i)) (a i))
    (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨((x i, y i), a i), rfl⟩)
  have hne : Kᗮ ≠ ⊥ := by
    intro hbot
    rw [Submodule.orthogonal_eq_bot_iff] at hbot
    have := (Module.Finite.equiv (LinearEquiv.ofTop K hbot) :
      FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2))
    have := b.orthonormal.linearIndependent.finite
    exact not_finite ℕ
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨m, hm⟩ : ∃ m, ⟪b m, e⟫_ℂ ≠ 0 := by
    by_contra hall
    refine he0 (b.repr.injective ?_)
    rw [map_zero]
    ext k
    rw [b.repr_apply_apply]
    exact not_not.1 fun h0 => hall ⟨k, h0⟩
  have hproj : tmul (rankOne ℂ (b m) (b m)) 1 * ∑' k, f k =
      (1 / 2 : ℂ) ^ m • tmul (rankOne ℂ (b m) (b m)) 1 := by
    refine (hsum.hasSum.mul_left _).unique ?_
    refine HasSum.congr_fun
      (hasSum_ite_eq m ((1 / 2 : ℂ) ^ m • tmul (rankOne ℂ (b m) (b m)) (1 : ℂ))) fun k => ?_
    rw [hf, mul_smul_comm, tmul_mul_tmul, ContinuousLinearMap.mul_def, rankOne_comp_rankOne,
      smul_tmul, one_mul, orthonormal_iff_ite.1 b.orthonormal]
    rcases eq_or_ne k m with rfl | hk
    · simp
    · simp [hk, Ne.symm hk]
  have hzero := congrArg (tmul (rankOne ℂ (b m) (b m)) 1 * ·) (h ▸ hK' e he)
  rw [← mul_assoc, hproj, mul_zero, smul_mul_assoc, tmul_mul_tmul, ContinuousLinearMap.mul_def,
    rankOne_comp_rankOne, smul_tmul, smul_smul, smul_eq_zero] at hzero
  refine hzero.elim (by simp [hm]) fun h0 => ?_
  have := congrArg norm h0
  rw [norm_tmul, norm_rankOne, b.orthonormal.1 m] at this
  simp [he0] at this

/-- `S ⊗ 1` on the left of a rank-one tensor. -/
theorem opMultiplier_fst (S : H →L[ℂ] H) (x y : H) (a : A) :
    (opMultiplier A S).fst (rankOneTmul x y a) = rankOneTmul (S x) y a :=
  Subtype.ext ((tmul_mul_rankOne H A S x y 1 a).trans (by rw [one_mul]; rfl))

/-- `S ⊗ 1` on the right of a rank-one tensor. -/
theorem opMultiplier_snd (S : H →L[ℂ] H) (x y : H) (a : A) :
    (opMultiplier A S).snd (rankOneTmul x y a) =
      rankOneTmul x (ContinuousLinearMap.adjoint S y) a :=
  Subtype.ext ((rankOne_mul_tmul H A S x y a 1).trans (by rw [mul_one]; rfl))

/-- `1 ⊗ 1` is the unit multiplier. -/
theorem opMultiplier_one : opMultiplier A (1 : H →L[ℂ] H) = 1 :=
  DoubleCentralizer.ext ℂ _ _ _ (Prod.ext
    (ContinuousLinearMap.ext fun x => Subtype.ext
      ((congrArg (· * (x : CStarMinTensor (H →L[ℂ] H) A)) tmul_one_one).trans (one_mul _)))
    (ContinuousLinearMap.ext fun x => Subtype.ext
      ((congrArg ((x : CStarMinTensor (H →L[ℂ] H) A) * ·) tmul_one_one).trans (mul_one _))))

/-- `id ⊗ φ` carries `S ⊗ 1` to `S ⊗ 1`. -/
theorem isMultiplierExtension_opMultiplier (φ : A →⋆ₐ[ℂ] B) (S : H →L[ℂ] H) :
    IsMultiplierExtension φ (opMultiplier A S) (opMultiplier B S) := by
  have h : mapRight (H →L[ℂ] H) φ (tmul S 1) = tmul S 1 := by rw [mapRight_tmul, map_one]
  intro x
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · change tmul S 1 * mapRight (H →L[ℂ] H) φ (x : CStarMinTensor (H →L[ℂ] H) A) =
      mapRight (H →L[ℂ] H) φ (tmul S 1 * (x : CStarMinTensor (H →L[ℂ] H) A))
    rw [map_mul, h]
  · change mapRight (H →L[ℂ] H) φ (x : CStarMinTensor (H →L[ℂ] H) A) * tmul S 1 =
      mapRight (H →L[ℂ] H) φ ((x : CStarMinTensor (H →L[ℂ] H) A) * tmul S 1)
    rw [map_mul, h]

/-- `id ⊗ φ` carries `S ⊗ a` to `S ⊗ φ a`. -/
theorem isMultiplierExtension_tmul {m : ℕ} (φ : A →⋆ₐ[ℂ] B) (S : Vec m →L[ℂ] Vec m) (a : A) :
    IsMultiplierExtension φ (ofElem (tmul S a)) (ofElem (tmul S (φ a))) :=
  (isMultiplierExtension_ofElem_iff φ _ _).2 (mapRight_tmul _ φ S a).symm

/-- On `ℂ^m` every multiplier has an image under `id ⊗ φ`. -/
theorem exists_isMultiplierExtension {m : ℕ} (φ : A →⋆ₐ[ℂ] B)
    (M : 𝓜(ℂ, compactTensor (Vec m) A)) : ∃ M', IsMultiplierExtension φ M M' := by
  obtain ⟨w, rfl⟩ := ofElem_surjective M
  exact ⟨_, (isMultiplierExtension_ofElem_iff φ w _).2 rfl⟩

/-- The left action of a multiplier is linear for multiplication on the right. -/
theorem fst_mul (M : 𝓜(ℂ, compactTensor H A)) (x y : compactTensor H A) :
    M.fst (x * y) = M.fst x * y := by
  rw [← sub_eq_zero, ← CStarRing.star_mul_self_eq_zero_iff]
  set z := star (M.fst (x * y) - M.fst x * y)
  rw [mul_sub, ← mul_assoc z (M.fst x) y, ← M.central, ← M.central, mul_assoc, sub_self]

/-- An element is determined by its products with all elements on the right. -/
theorem eq_of_mul_eq {x x' : compactTensor H A} (h : ∀ y, x * y = x' * y) : x = x' := by
  rw [← sub_eq_zero, ← CStarRing.mul_star_self_eq_zero_iff, sub_mul, h, sub_self]

/-- The image of a multiplier under `id ⊗ φ` is unique, on every Hilbert space. -/
theorem isMultiplierExtension_unique (φ : A →⋆ₐ[ℂ] B)
    {M : 𝓜(ℂ, compactTensor H A)} {M₁ M₂ : 𝓜(ℂ, compactTensor H B)}
    (h₁ : IsMultiplierExtension φ M M₁) (h₂ : IsMultiplierExtension φ M M₂) : M₁ = M₂ := by
  have hgen : ∀ u v b, M₁.fst (rankOneTmul u v b) = M₂.fst (rankOneTmul u v b) := by
    intro u v b
    rcases eq_or_ne v 0 with rfl | hv
    · have h0 : rankOneTmul u (0 : H) b = 0 := Subtype.ext (by
        change tmul (rankOne ℂ u (0 : H)) b = 0
        simp [tmul])
      rw [h0, map_zero, map_zero]
    set e : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v with he
    have he1 : ⟪e, e⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      simp
    have hfac : rankOneTmul u v b = mapCompact φ (rankOneTmul u e 1) * rankOneTmul e v b := by
      refine Subtype.ext ?_
      change tmul (rankOne ℂ u v) b =
        mapRight (H →L[ℂ] H) φ (tmul (rankOne ℂ u e) 1) * tmul (rankOne ℂ e v) b
      rw [mapRight_tmul, map_one, tmul_mul_tmul, ContinuousLinearMap.mul_def,
        rankOne_comp_rankOne, he1, one_smul, one_mul]
    rw [hfac, fst_mul, fst_mul, (h₁ _).1, (h₂ _).1]
  have hfst : ∀ x, M₁.fst x = M₂.fst x := by
    intro x
    let G : compactSubmodule H B →L[ℂ] compactTensor H B := M₁.fst - M₂.fst
    let C : Submodule ℂ (CStarMinTensor (H →L[ℂ] H) B) :=
      G.ker.map (compactSubmodule H B).subtype
    have hC : IsClosed (C : Set (CStarMinTensor (H →L[ℂ] H) B)) :=
      (isClosed_compactSubmodule H B).isClosedEmbedding_subtypeVal.isClosedMap _ G.isClosed_ker
    have hz : (x : CStarMinTensor (H →L[ℂ] H) B) ∈ C :=
      mapsTo_compactSubmodule H B (ContinuousLinearMap.id ℂ _) C hC
        (fun u v b => Submodule.mem_map.2 ⟨rankOneTmul u v b, sub_eq_zero.2 (hgen u v b), rfl⟩) x.2
    obtain ⟨w, hw, hwx⟩ := hz
    rw [← Subtype.ext (hwx : (w : CStarMinTensor (H →L[ℂ] H) B) = x)]
    exact sub_eq_zero.1 hw
  refine DoubleCentralizer.ext ℂ _ _ _ (Prod.ext (ContinuousLinearMap.ext hfst)
    (ContinuousLinearMap.ext fun x => eq_of_mul_eq fun y => ?_))
  rw [M₁.central, M₂.central, hfst]

/-- The unit is not carried to `-1`. -/
theorem not_isMultiplierExtension_neg_one :
    ¬IsMultiplierExtension (inl ℂ ℂ) (opMultiplier ℂ (1 : Vec 1 →L[ℂ] Vec 1))
      (opMultiplier (CStarMinTensor ℂ ℂ) (-1 : Vec 1 →L[ℂ] Vec 1)) := by
  intro h
  have h' := congrArg (fun M => M.fst (mk 1))
    (isMultiplierExtension_unique _ h (isMultiplierExtension_opMultiplier _ 1))
  have h'' := congrArg Subtype.val h'
  change tmul (-1) 1 * 1 = tmul (1 : Vec 1 →L[ℂ] Vec 1) (1 : CStarMinTensor ℂ ℂ) * 1 at h''
  rw [neg_tmul, mul_one, mul_one, neg_eq_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero] at h''
  rcases h'' with h'' | h''
  · exact absurd h'' two_ne_zero
  · have h1 := congrArg norm h''
    rw [norm_tmul, ← tmul_one_one, norm_tmul] at h1
    simp at h1

end CompactTensorSanity

end
