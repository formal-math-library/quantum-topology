import Canon.Lemmas.QuantumGroup.Corep.Coefficient
import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Intertwiners of multipliers as operators with `(S ⊗ 1) v = w (S ⊗ 1)`

For a bounded operator `S : H → K` the two sides of `(S ⊗ 1) v = w (S ⊗ 1)` lead from `H` to `K`,
so they are no elements of `K(H) ⊗ A`.  They are compared after multiplication by an element of
`K(H) ⊗ A` and by an operator `|e⟩⟨f|` from `K` to `H` on the right, which brings both sides into
`K(K) ⊗ A`.

* `Checks.sandwich S e f`: the bounded map `x ↦ (S ⊗ 1) x (|e⟩⟨f| ⊗ 1)` from `K(H) ⊗ A` to
  `K(K) ⊗ A`.
* `Checks.isIntertwiner_iff_sandwich`: `CompactMatrixQuantumGroup.IsIntertwiner` says that
  `(S ⊗ 1) v x (|e⟩⟨f| ⊗ 1) = w (S ⊗ 1) x (|e⟩⟨f| ⊗ 1)` for all `x`, `e`, `f`.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup
open scoped InnerProductSpace

universe u

namespace Checks

variable {A H K : Type u} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `‖T ⊗ 1‖ ≤ ‖T‖`. -/
theorem norm_tmul_one_le (T : H →L[ℂ] H) : ‖tmul T (1 : A)‖ ≤ ‖T‖ := by
  refine (norm_tmul_le T (1 : A)).trans (mul_le_of_le_one_right (norm_nonneg T) ?_)
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (1 : A) 0, norm_zero]
    exact zero_le_one
  · exact CStarRing.norm_one.le

section Columns

variable {ι : Type*} (s : Finset ι) (b : ι → A)

/-- The square of a sum of columns `|x p⟩⟨f| ⊗ b p`, with an operator `T` in the middle, is
`|f⟩⟨f| ⊗ ∑ ⟪x p, T x q⟫ (b p)* b q`. -/
theorem star_sum_column_mul (x : ι → H) (f : H) (T : H →L[ℂ] H) :
    star (∑ p ∈ s, tmul (rankOne ℂ (x p) f) (b p)) *
        (tmul T 1 * ∑ p ∈ s, tmul (rankOne ℂ (x p) f) (b p)) =
      tmul (rankOne ℂ f f) (∑ p ∈ s, ∑ q ∈ s, ⟪x p, T (x q)⟫_ℂ • (star (b p) * b q)) := by
  rw [← tmulRightCLM_apply (rankOne ℂ f f), map_sum, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [star_tmul, star_rankOne, tmul_mul_rankOne, tmul_mul_rankOne, one_mul, tmulRightCLM_apply,
    tmul_smul, ← smul_tmul]
  congr 1
  ext z
  simp

/-- The norm of a sum of columns `|x p⟩⟨f| ⊗ b p` in `B(H) ⊗ A`. -/
theorem norm_sum_column_sq (x : ι → H) (f : H) :
    ‖∑ p ∈ s, tmul (rankOne ℂ (x p) f) (b p)‖ ^ 2 =
      ‖f‖ ^ 2 * ‖∑ p ∈ s, ∑ q ∈ s, ⟪x p, x q⟫_ℂ • (star (b p) * b q)‖ := by
  have h := star_sum_column_mul s b x f 1
  rw [tmul_one_one, one_mul] at h
  rw [sq, ← CStarRing.norm_star_mul_self, h, norm_tmul, norm_rankOne, sq]
  rfl

/-- An operator `S ⊗ 1` is bounded on sums of columns, between any two spaces. -/
theorem norm_sum_column_map_le (S : H →L[ℂ] K) (x : ι → H) (e : H) (f : K) :
    ‖e‖ * ‖∑ p ∈ s, tmul (rankOne ℂ (S (x p)) f) (b p)‖ ≤
      ‖f‖ * ‖S‖ * ‖∑ p ∈ s, tmul (rankOne ℂ (x p) e) (b p)‖ := by
  set X := ∑ p ∈ s, tmul (rankOne ℂ (x p) e) (b p)
  set T : H →L[ℂ] H := (ContinuousLinearMap.adjoint S).comp S
  have hT : ‖T‖ = ‖S‖ ^ 2 := by
    rw [sq]
    exact ContinuousLinearMap.norm_adjoint_comp_self S
  have h1 := norm_sum_column_sq s b (fun p => S (x p)) f
  have h2 := congrArg norm (star_sum_column_mul s b x e T)
  rw [norm_tmul, norm_rankOne] at h2
  simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at h2
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  calc (‖e‖ * ‖∑ p ∈ s, tmul (rankOne ℂ (S (x p)) f) (b p)‖) ^ 2
      = ‖f‖ ^ 2 * (‖e‖ * ‖e‖ *
          ‖∑ p ∈ s, ∑ q ∈ s, ⟪S (x p), S (x q)⟫_ℂ • (star (b p) * b q)‖) := by
        rw [mul_pow, h1]; ring
    _ = ‖f‖ ^ 2 * ‖star X * (tmul T 1 * X)‖ := by rw [← h2]
    _ ≤ ‖f‖ ^ 2 * (‖X‖ * (‖T‖ * ‖X‖)) := by
        gcongr
        refine (norm_mul_le _ _).trans ?_
        rw [norm_star]
        gcongr
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_tmul_one_le T
    _ = (‖f‖ * ‖S‖ * ‖X‖) ^ 2 := by rw [hT]; ring

end Columns

/-- The formal sums of the triples `(x, y, a)` that stand for `|x⟩⟨y| ⊗ a`. -/
abbrev Triples (A H : Type u) : Type u := ((H × H) × A) →₀ ℂ

/-- The element of `K(H) ⊗ A` of a formal sum. -/
def ofTriples : Triples A H →ₗ[ℂ] compactTensor H A :=
  Finsupp.linearCombination ℂ fun p => rankOneTmul p.1.1 p.1.2 p.2

/-- The finite sums of the `|x⟩⟨y| ⊗ a` are dense in `K(H) ⊗ A`. -/
theorem denseRange_ofTriples : DenseRange (ofTriples (A := A) (H := H)) := by
  intro z
  have hz : (z : CStarMinTensor (H →L[ℂ] H) A) ∈
      closure (Submodule.span ℂ (rankOneTensors H A) : Set (CStarMinTensor (H →L[ℂ] H) A)) := z.2
  have hle : Submodule.span ℂ (rankOneTensors H A) ≤
      (LinearMap.range ofTriples).map (compactSubmodule H A).subtype := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨_, ⟨Finsupp.single p 1, rfl⟩, by simp [ofTriples, rankOneTmul]⟩
  rw [closure_subtype]
  exact closure_mono hle hz

variable (S : H →L[ℂ] K) (e : H) (f : K)

/-- The formal map `|x⟩⟨y| ⊗ a ↦ |S x⟩⟨f| ⊗ ⟪y, e⟫ a`. -/
def sandwichTriples : Triples A H →ₗ[ℂ] compactTensor K A :=
  Finsupp.linearCombination ℂ fun p => rankOneTmul (S p.1.1) f (⟪p.1.2, e⟫_ℂ • p.2)

/-- The formal map is bounded for the norm of `K(H) ⊗ A`. -/
theorem norm_sandwichTriples_le (z : Triples A H) :
    ‖sandwichTriples S e f z‖ ≤ ‖f‖ * ‖S‖ * ‖e‖ * ‖ofTriples z‖ := by
  let b : (H × H) × A → A := fun p => z p • ⟪p.1.2, e⟫_ℂ • p.2
  have hY : (sandwichTriples S e f z : CStarMinTensor (K →L[ℂ] K) A) =
      ∑ p ∈ z.support, tmul (rankOne ℂ (S p.1.1) f) (b p) := by
    simp [sandwichTriples, Finsupp.linearCombination_apply, Finsupp.sum, b, rankOneTmul, tmul_smul]
  have hX : (ofTriples z : CStarMinTensor (H →L[ℂ] H) A) * tmul (rankOne ℂ e e) 1 =
      ∑ p ∈ z.support, tmul (rankOne ℂ p.1.1 e) (b p) := by
    simp only [ofTriples, Finsupp.linearCombination_apply, Finsupp.sum, b, rankOneTmul,
      AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, tmul_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    change (z p • tmul (rankOne ℂ p.1.1 p.1.2) p.2) * _ = _
    rw [smul_mul_assoc, rankOne_mul_tmul, mul_one]
    refine congrArg (z p • ·) ?_
    rw [← smul_tmul]
    refine congrArg (fun T => tmul T p.2) ?_
    ext t
    simp [smul_smul, mul_comm]
  rcases eq_or_ne e 0 with rfl | he
  · have h0 : sandwichTriples S 0 f z = 0 := by
      apply Subtype.ext
      rw [hY]
      simp [b, tmul]
    rw [h0, norm_zero]
    positivity
  have h := norm_sum_column_map_le z.support b S (fun p => p.1.1) e f
  rw [← hY, ← hX] at h
  have h1 : ‖(ofTriples z : CStarMinTensor (H →L[ℂ] H) A) * tmul (rankOne ℂ e e) 1‖ ≤
      ‖ofTriples z‖ * (‖e‖ * ‖e‖) := by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (ofTriples z))
    rw [← norm_rankOne (𝕜 := ℂ) e e]
    exact norm_tmul_one_le _
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 he)
  calc ‖e‖ * ‖sandwichTriples S e f z‖
      ≤ ‖f‖ * ‖S‖ * (‖ofTriples z‖ * (‖e‖ * ‖e‖)) := h.trans (by gcongr)
    _ = ‖e‖ * (‖f‖ * ‖S‖ * ‖e‖ * ‖ofTriples z‖) := by ring

/-- The bounded map `x ↦ (S ⊗ 1) x (|e⟩⟨f| ⊗ 1)` from `K(H) ⊗ A` to `K(K) ⊗ A`. -/
def sandwich : compactTensor H A →L[ℂ] compactTensor K A :=
  (sandwichTriples S e f).extendOfNorm ofTriples

/-- The map takes `|x⟩⟨y| ⊗ a` to `S |x⟩⟨y| |e⟩⟨f| ⊗ a`, that is to `|S x⟩⟨f| ⊗ ⟪y, e⟫ a`. -/
theorem sandwich_rankOneTmul (x y : H) (a : A) :
    sandwich S e f (rankOneTmul x y a) = rankOneTmul (S x) f (⟪y, e⟫_ℂ • a) := by
  have h := LinearMap.extendOfNorm_eq (f := sandwichTriples (A := A) S e f) denseRange_ofTriples
    ⟨_, norm_sandwichTriples_le S e f⟩ (Finsupp.single ((x, y), a) 1)
  simpa [ofTriples, sandwichTriples, sandwich] using h

/-- From a space to itself the map is multiplication by `S ⊗ 1` and `|e⟩⟨f| ⊗ 1` in `B(H) ⊗ A`. -/
theorem coe_sandwich_self (S : H →L[ℂ] H) (e f : H) (x : compactTensor H A) :
    (sandwich S e f x : CStarMinTensor (H →L[ℂ] H) A) =
      tmul S 1 * (x : CStarMinTensor (H →L[ℂ] H) A) * tmul (rankOne ℂ e f) 1 := by
  refine DFunLike.congr_fun (compactTensor_clm_ext
    (S := (compactSubmodule H A).subtypeL.comp (sandwich S e f))
    (T := (ContinuousLinearMap.mulLeftRight ℂ _ (tmul S (1 : A)) (tmul (rankOne ℂ e f) 1)).comp
      (compactSubmodule H A).subtypeL) fun y z a => ?_) x
  change (sandwich S e f (rankOneTmul y z a) : CStarMinTensor (H →L[ℂ] H) A) =
    tmul S 1 * tmul (rankOne ℂ y z) a * tmul (rankOne ℂ e f) 1
  rw [sandwich_rankOneTmul, tmul_mul_rankOne, tmul_mul_rankOne, one_mul, mul_one]
  change tmul (rankOne ℂ (S y) f) (⟪z, e⟫_ℂ • a) = _
  rw [tmul_smul, ← smul_tmul]
  simp

/-- The entries of `(S ⊗ 1) x (|e⟩⟨f| ⊗ 1)` are the entries of the column of `x` at `e`. -/
theorem entry_sandwich {e₀ : H} (he₀ : ‖e₀‖ = 1) {f₀ : K} (hf₀ : ‖f₀‖ = 1) (p q : K)
    (x : compactTensor H A) :
    entry f₀ p q (sandwich S e f x : CStarMinTensor (K →L[ℂ] K) A) =
      ⟪f, q⟫_ℂ • entry e₀ (ContinuousLinearMap.adjoint S p) e
        (x : CStarMinTensor (H →L[ℂ] H) A) := by
  refine DFunLike.congr_fun (compactTensor_clm_ext
    (S := (entry f₀ p q).comp ((compactSubmodule K A).subtypeL.comp (sandwich S e f)))
    (T := ⟪f, q⟫_ℂ • (entry e₀ (ContinuousLinearMap.adjoint S p) e).comp
      (compactSubmodule H A).subtypeL) fun y z a => ?_) x
  change entry f₀ p q (sandwich S e f (rankOneTmul y z a) : CStarMinTensor (K →L[ℂ] K) A) =
    ⟪f, q⟫_ℂ • entry e₀ (ContinuousLinearMap.adjoint S p) e (tmul (rankOne ℂ y z) a)
  rw [sandwich_rankOneTmul]
  change entry f₀ p q (tmul (rankOne ℂ (S y) f) (⟪z, e⟫_ℂ • a)) = _
  rw [entry_tmul _ _ hf₀, entry_tmul _ _ he₀]
  simp [smul_smul, ContinuousLinearMap.adjoint_inner_left, inner_smul_right, mul_comm,
    mul_left_comm]

/-- The coefficient at `ξ`, `η` is `0` when one of the two vectors is. -/
theorem isMatrixCoefficient_iff_of_eq_zero (v : 𝓜(ℂ, compactTensor H A)) {ξ η : H}
    (h : ξ = 0 ∨ η = 0) (c : A) : IsMatrixCoefficient v ξ η c ↔ c = 0 := by
  have hz : ∀ x y : H, x = 0 ∨ y = 0 → rankOneTmul x y (1 : A) = 0 := by
    rintro x y (rfl | rfl) <;> exact Subtype.ext (by simp [rankOneTmul, tmul])
  have hl : ∀ e : H, rankOneTmul e ξ 1 * v.fst (rankOneTmul η e 1) = 0 := fun e => by
    rcases h with h | h
    · rw [hz e ξ (Or.inr h), zero_mul]
    · rw [hz η e (Or.inl h), map_zero, mul_zero]
  have hr : ∀ e : H, rankOneTmul e e c = 0 ↔ e = 0 ∨ c = 0 := fun e => by
    rw [← norm_eq_zero]
    change ‖tmul (rankOne ℂ e e) c‖ = 0 ↔ _
    simp [norm_tmul]
  constructor
  · rintro ⟨h1, h2⟩
    rcases subsingleton_or_nontrivial H with hH | hH
    · exact h2 (Subsingleton.elim _ _)
    · obtain ⟨e, he⟩ := exists_ne (0 : H)
      exact ((hr e).1 ((h1 e).symm.trans (hl e))).resolve_left he
  · rintro rfl
    exact ⟨fun e => (hl e).trans ((hr e).2 (Or.inr rfl)).symm, fun _ => rfl⟩

/-- **Agreement with the source.** A bounded operator `S : H → K` is an intertwiner of `v` and `w`
exactly if `(S ⊗ 1) v = w (S ⊗ 1)`: the two sides agree after multiplication on the right by every
`x` in `K(H) ⊗ A` and every `|e⟩⟨f| ⊗ 1`. -/
theorem isIntertwiner_iff_sandwich (v : 𝓜(ℂ, compactTensor H A)) (w : 𝓜(ℂ, compactTensor K A)) :
    IsIntertwiner v w S ↔ ∀ (e : H) (f : K) (x : compactTensor H A),
      sandwich S e f (v.fst x) = w.fst (sandwich S e f x) := by
  rcases eq_or_ne S 0 with rfl | hS
  · have h0 : ∀ (e : H) (f : K), sandwich (A := A) (0 : H →L[ℂ] K) e f = 0 := fun e f =>
      compactTensor_clm_ext fun y z a => by
        rw [sandwich_rankOneTmul]
        exact Subtype.ext (by simp [rankOneTmul, tmul])
    refine iff_of_true (fun ξ η c => ?_) fun e f x => by simp [h0]
    rw [isMatrixCoefficient_iff_of_eq_zero v (Or.inl (by simp)),
      isMatrixCoefficient_iff_of_eq_zero w (Or.inr (by simp))]
  obtain ⟨y₀, hy₀⟩ := DFunLike.ne_iff.1 hS
  have : Nontrivial K := ⟨⟨S y₀, 0, hy₀⟩⟩
  have : Nontrivial H := ⟨⟨y₀, 0, fun h => hy₀ (by simp [h])⟩⟩
  obtain ⟨e₀, he₀⟩ := exists_norm_eq H zero_le_one
  obtain ⟨f₀, hf₀⟩ := exists_norm_eq K zero_le_one
  constructor
  · intro h e f x
    have hc : ∀ ξ η, QuantumCorep.coeff e₀ v (ContinuousLinearMap.adjoint S ξ) η =
        QuantumCorep.coeff f₀ w ξ (S η) := fun ξ η =>
      QuantumCorep.eq_coeff_of_isMatrixCoefficient hf₀ ((h ξ η _).1
        (QuantumCorep.isMatrixCoefficient_coeff he₀ _ _))
    refine DFunLike.congr_fun (compactTensor_clm_ext (S := (sandwich S e f).comp v.fst)
      (T := w.fst.comp (sandwich S e f)) fun y z a => ?_) x
    change sandwich S e f (v.fst (rankOneTmul y z a)) = w.fst (sandwich S e f (rankOneTmul y z a))
    refine QuantumCorep.eq_of_entry hf₀ fun p q => ?_
    rw [entry_sandwich S e f he₀ hf₀, sandwich_rankOneTmul, QuantumCorep.rankOneTmul_eq_mul he₀ y,
      QuantumCorep.rankOneTmul_eq_mul hf₀ (S y), DoubleCentralizer.fst_mul_right,
      DoubleCentralizer.fst_mul_right]
    simp only [NonUnitalStarSubalgebra.coe_mul, QuantumCorep.coe_rankOneTmul,
      entry_mul_rankOne _ _ he₀, entry_mul_rankOne _ _ hf₀, ← QuantumCorep.coeff_apply, hc,
      mul_smul_comm]
  · intro h
    have hc : ∀ ξ η, QuantumCorep.coeff e₀ v (ContinuousLinearMap.adjoint S ξ) η =
        QuantumCorep.coeff f₀ w ξ (S η) := fun ξ η => by
      have h' := congrArg (fun Z : compactTensor K A => entry f₀ ξ f₀
        (Z : CStarMinTensor (K →L[ℂ] K) A)) (h e₀ f₀ (rankOneTmul η e₀ 1))
      simpa [entry_sandwich S e₀ f₀ he₀ hf₀, sandwich_rankOneTmul, QuantumCorep.coeff_apply,
        he₀, hf₀] using h'
    exact fun ξ η c => ⟨fun h1 => by
        rw [QuantumCorep.eq_coeff_of_isMatrixCoefficient he₀ h1, hc]
        exact QuantumCorep.isMatrixCoefficient_coeff hf₀ _ _,
      fun h1 => by
        rw [QuantumCorep.eq_coeff_of_isMatrixCoefficient hf₀ h1, ← hc]
        exact QuantumCorep.isMatrixCoefficient_coeff he₀ _ _⟩

end Checks
