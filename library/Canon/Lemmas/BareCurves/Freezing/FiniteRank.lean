/-
Operators of finite rank that keep a bijective operator injective.
-/
import Canon.Lemmas.Matrix.DetPosConnected
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# Perturbations of finite rank

Let `T` be a bijective operator of Banach spaces, and `K` an operator of finite rank such that
`T + K` is injective.  Then `T + K` is joined to `T`, or to each reflection of `T`, by a path of
injective operators of this kind.

## Main definition

* `BareCurves.finiteRank`: operators of finite rank with given functionals and values.

## Main result

* `BareCurves.exists_joinedIn_or`
-/

open Module Set
open ContinuousLinearMap (smulRight)

noncomputable section

namespace BareCurves

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V] (Q : Submodule ℝ (W →L[ℝ] ℝ)) (V₁ : Submodule ℝ V)

/-- The operators of finite rank with functionals in `Q` and values in `V₁`. -/
def finiteRank : Submodule ℝ (W →L[ℝ] V) :=
  Submodule.span ℝ (image2 smulRight (Q : Set (W →L[ℝ] ℝ)) (V₁ : Set V))

variable {Q V₁}

/-- Finitely many functionals and values give finitely many dimensions of operators. -/
theorem finiteDimensional_finiteRank [FiniteDimensional ℝ Q] [FiniteDimensional ℝ V₁] :
    FiniteDimensional ℝ (finiteRank Q V₁) := by
  have h : _ = finiteRank Q V₁ := Submodule.map₂_eq_span_image2 (LinearMap.mk₂ ℝ
    (fun (q : W →L[ℝ] ℝ) (v : V) => smulRight q v) (fun q q' v => by ext; simp [add_smul])
      (fun c q v => by ext; simp [mul_smul]) (fun q v v' => by ext; simp)
        fun c q v => by ext; simp [smul_comm c]) Q V₁
  rw [← h]
  exact Finite.iff_fg.2 (.map₂ _ (Finite.iff_fg.1 ‹_›) (Finite.iff_fg.1 ‹_›))

/-- An operator of finite rank is a sum over a basis of the functionals. -/
theorem exists_sum_smulRight_eq {ι : Type*} (b : Basis ι ℝ Q) {K : W →L[ℝ] V}
    (hK : K ∈ finiteRank Q V₁) :
    ∃ v : ι →₀ V₁, v.sum (fun i v => smulRight (b i : W →L[ℝ] ℝ) (v : V)) = K := by
  let f : (ι →₀ V₁) →ₗ[ℝ] W →L[ℝ] V := Finsupp.lsum ℝ fun i =>
    (ContinuousLinearMap.smulRightL ℝ W V (b i)).toLinearMap ∘ₗ V₁.subtype
  refine (Submodule.span_le (p := LinearMap.range f)).2 ?_ hK
  rintro _ ⟨q, hq, v, hv, rfl⟩
  refine ⟨(b.repr ⟨q, hq⟩).mapRange (· • ⟨v, hv⟩) (zero_smul ..), ?_⟩
  have h := congrArg Subtype.val (b.linearCombination_repr ⟨q, hq⟩)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at h
  ext w
  have h1 := congrArg (fun q : W →L[ℝ] ℝ => q w • v) h
  rw [Finsupp.lsum_apply, Finsupp.sum_mapRange_index (by simp)]
  simpa [Finsupp.sum, Finset.sum_smul, smul_smul, mul_comm] using h1

/-- Matrices whose determinants have the same sign are joined by invertible ones. -/
private theorem joinedIn_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (h : 0 < A.det * B.det) : JoinedIn {M : Matrix ι ι ℝ | M.det ≠ 0} A B := by
  have hB : B.det ≠ 0 := fun hB => by simp [hB] at h
  have hA : A * B⁻¹ ∈ Matrix.DetPos ι := by
    show 0 < (A * B⁻¹).det
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      show A.det * B.det⁻¹ = A.det * B.det / B.det ^ 2 by field_simp]
    positivity
  have h1 := (Matrix.joinedIn_detPos_one hA).map (f := (· * B)) (by fun_prop)
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB), mul_one, one_mul] at h1
  refine h1.mono ?_
  rintro _ ⟨M, hM, rfl⟩
  show (M * B).det ≠ 0
  rw [Matrix.det_mul]
  exact mul_ne_zero (show 0 < M.det from hM).ne' hB

section Operators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : W ≃L[ℝ] V) (a : ι → W →L[ℝ] ℝ)

/-- The matrix of `1 + T⁻¹ K`, where `K` has the values `v` and the functionals `a`. -/
private def operatorMatrix (v : ι → V) : Matrix ι ι ℝ :=
  1 + .of fun i j => a i (T.symm (v j))

/-- Operators of finite rank keep `T` injective when their determinant is not zero. -/
private theorem injective_add_iff (v : ι → V) :
    Function.Injective ((T : W →L[ℝ] V) + ∑ i, smulRight (a i) (v i)) ↔
      (operatorMatrix T a v).det ≠ 0 := by
  have h1 (c : ι → ℝ) (i : ι) : (operatorMatrix T a v).mulVec c i =
      c i + a i (T.symm (∑ j, c j • v j)) := by
    rw [operatorMatrix, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [injective_iff_map_eq_zero, ← not_iff_not, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨w, hw, hw0⟩
    have h2 : w = -T.symm (∑ i, a i w • v i) := by
      rw [← map_neg, T.eq_symm_apply]
      exact eq_neg_of_add_eq_zero_left (by simpa using hw)
    refine ⟨fun i => a i w, fun h => hw0 ?_, funext fun i => ?_⟩
    · rw [h2]
      simp [fun i => congrFun h i]
    · rw [h1, Pi.zero_apply]
      nth_rw 1 [h2]
      rw [map_neg, neg_add_cancel]
  · rintro ⟨c, hc0, hc⟩
    have h2 (i : ι) : a i (-T.symm (∑ j, c j • v j)) = c i := by
      have h3 := congrFun hc i
      rw [h1, Pi.zero_apply] at h3
      rw [map_neg]
      linarith
    refine ⟨-T.symm (∑ j, c j • v j), ?_, fun h => hc0 (funext fun i => ?_)⟩
    · rw [add_apply, sum_apply]
      simp only [ContinuousLinearMap.smulRight_apply, h2]
      rw [ContinuousLinearEquiv.coe_coe, map_neg, T.apply_symm_apply, neg_add_cancel]
    · rw [← h2, h, map_zero, Pi.zero_apply]

/-- Two operators whose determinants have the same sign are joined. -/
private theorem joinedIn_sum_smulRight {R : Submodule ℝ (W →L[ℝ] ℝ)} {G : Submodule ℝ V}
    (ha : ∀ i, a i ∈ R) {u : ι → V} (hu : ∀ i, u i ∈ G)
    (hau : ∀ i j, a i (T.symm (u j)) = if i = j then 1 else 0) {v v' : ι → V}
    (hv : ∀ i, v i ∈ G) (hv' : ∀ i, v' i ∈ G)
    (h : 0 < (operatorMatrix T a v).det * (operatorMatrix T a v').det) :
    JoinedIn {K | K ∈ finiteRank R G ∧ Function.Injective ((T : W →L[ℝ] V) + K)}
      (∑ i, smulRight (a i) (v i)) (∑ i, smulRight (a i) (v' i)) := by
  let S : Submodule ℝ (ι → V) := .pi univ fun _ => G
  have h1 : JoinedIn (S : Set (ι → V)) v v' :=
    (S.convex.isPathConnected ⟨v, fun i _ => hv i⟩).joinedIn v (fun i _ => hv i) v' fun i _ => hv' i
  let f (x : Matrix ι ι ℝ × (ι → V)) (j : ι) : V :=
    x.2 j + ∑ i, (x.1 - operatorMatrix T a x.2) i j • u i
  have hf (x) : operatorMatrix T a (f x) = x.1 := by
    ext i j
    simp [f, operatorMatrix, hau]
    ring
  have hc : Continuous fun x => ∑ i, smulRight (a i) (f x i) := by
    refine continuous_finsetSum _ fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ W V (a i)).continuous.comp ?_
    simp only [f, operatorMatrix, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
    fun_prop
  have h2 := ((joinedIn_det_ne_zero h).prod h1).map hc
  have hfv (v) : f (operatorMatrix T a v, v) = v := by
    ext i
    simp [f]
  rw [hfv, hfv] at h2
  refine h2.mono ?_
  rintro _ ⟨⟨M, c⟩, ⟨hM, hc⟩, rfl⟩
  refine ⟨sum_mem fun i _ => Submodule.subset_span ⟨_, ha i, _, ?_, rfl⟩, ?_⟩
  · exact G.add_mem (hc i trivial) (sum_mem fun j _ => G.smul_mem _ (hu j))
  · rw [injective_add_iff, hf]
    exact hM

/-- A reflection has a negative determinant. -/
private theorem det_operatorMatrix_smul (c : ι → ℝ) (e : W) :
    (operatorMatrix T a fun i => c i • T e).det = 1 + (∑ i, c i • a i) e := by
  have h : (.of fun i j => a i (T.symm (c j • T e))) =
      Matrix.replicateCol Unit (fun i => a i e) * Matrix.replicateRow Unit c := by
    ext
    simp [Matrix.mul_apply, mul_comm]
  rw [operatorMatrix, h, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]

/-- Independent functionals have a dual family of values. -/
private theorem exists_forall_apply_eq_ite (ha : LinearIndependent ℝ a) (haQ : ∀ i, a i ∈ Q)
    (hV : ∀ l : V →L[ℝ] ℝ, (∀ v ∈ V₁, l v = 0) → l.comp (T : W →L[ℝ] V) ∈ Q → l = 0) :
    ∃ u : ι → V, (∀ i, u i ∈ V₁) ∧ ∀ i j, a i (T.symm (u j)) = if i = j then 1 else 0 := by
  let L : (W →L[ℝ] ℝ) →ₗ[ℝ] V₁ → ℝ :=
    { toFun q v := q (T.symm v)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hL : Disjoint (Submodule.span ℝ (range a)) (LinearMap.ker L) := by
    rw [Submodule.disjoint_def]
    intro q hq hqL
    have h : (q.comp (T.symm : V →L[ℝ] W)).comp (T : W →L[ℝ] V) = q :=
      ContinuousLinearMap.ext fun w => congrArg q (T.symm_apply_apply w)
    have h1 := hV (q.comp (T.symm : V →L[ℝ] W)) (fun v hv => congrFun hqL ⟨v, hv⟩) (by
      rw [h]
      exact Submodule.span_le.2 (range_subset_iff.2 haQ) hq)
    rw [← h, h1, ContinuousLinearMap.zero_comp]
  let θ : V₁ →ₗ[ℝ] ι → ℝ := .pi fun i => (a i).toLinearMap ∘ₗ T.symm.toLinearMap ∘ₗ V₁.subtype
  have h1 : LinearIndependent ℝ (L ∘ a) := ha.map hL
  have h2 : range θ = range (flip (L ∘ a)) := rfl
  have hθ : LinearMap.range θ = ⊤ := by
    rw [← Submodule.span_eq (LinearMap.range θ), LinearMap.coe_range, h2]
    exact span_flip_eq_top_iff_linearIndependent.2 h1
  choose u hu using fun j => LinearMap.range_eq_top.1 hθ (Pi.single j 1)
  exact ⟨fun i => u i, fun i => (u i).2, fun i j => (congrFun (hu j) i).trans (Pi.single_apply ..)⟩

end Operators

variable [CompleteSpace W] [CompleteSpace V]

/-- **Perturbations of finite rank** that keep an operator injective are joined to zero, or to each
reflection. -/
theorem exists_joinedIn_or {T K : W →L[ℝ] V} (hT : Function.Bijective T)
    (hV : ∀ l : V →L[ℝ] ℝ, (∀ v ∈ V₁, l v = 0) → l.comp T ∈ Q → l = 0)
    (hK : K ∈ finiteRank Q V₁) (hTK : Function.Injective (T + K)) {q : W →L[ℝ] ℝ} (hq : q ∈ Q)
    {e : W} (he : T e ∈ V₁) (hqe : q e = 1) :
    ∃ 𝒦 ≤ finiteRank Q V₁, FiniteDimensional ℝ 𝒦 ∧
      (JoinedIn {K' | K' ∈ 𝒦 ∧ Function.Injective (T + K')} K 0 ∨
        JoinedIn {K' | K' ∈ 𝒦 ∧ Function.Injective (T + K')} K (-(2 : ℝ) • q.smulRight (T e))) := by
  classical
  obtain ⟨T, rfl⟩ : ∃ T' : W ≃L[ℝ] V, (T' : W →L[ℝ] V) = T :=
    ⟨.ofBijective T (LinearMap.ker_eq_bot.2 hT.1) (LinearMap.range_eq_top.2 hT.2),
      ContinuousLinearEquiv.coe_ofBijective ..⟩
  let b := Basis.ofVectorSpace ℝ Q
  obtain ⟨v, hv⟩ := exists_sum_smulRight_eq b hK
  let c := b.repr ⟨q, hq⟩
  let I := v.support ∪ c.support
  let a (i : I) : W →L[ℝ] ℝ := b i
  have hvK : ∑ i : I, smulRight (a i) (v i : V) = K := by
    rw [← hv, Finset.sum_coe_sort I fun i => smulRight (b i : W →L[ℝ] ℝ) (v i : V),
      Finsupp.sum_of_support_subset v Finset.subset_union_left _ (by simp)]
  have hcq : ∑ i : I, c i • a i = q := by
    have h := congrArg Subtype.val (b.linearCombination_repr ⟨q, hq⟩)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (s := I) c
      Finset.subset_union_right _ (by simp), Submodule.coe_sum] at h
    exact (Finset.sum_coe_sort I fun i => c i • (b i : W →L[ℝ] ℝ)).trans h
  obtain ⟨u, hu, hau⟩ := exists_forall_apply_eq_ite T a ((b.linearIndependent.comp _
    Subtype.val_injective).map' Q.subtype Q.ker_subtype) (fun i => (b i).2) hV
  let G := Submodule.span ℝ (range u ∪ range (fun i : I => (v i : V)) ∪ {T e})
  have : FiniteDimensional ℝ G := .span_of_finite ℝ (by simp [finite_range])
  have hG : G ≤ V₁ := Submodule.span_le.2 (union_subset (union_subset (range_subset_iff.2 hu)
    (range_subset_iff.2 fun i => (v i).2)) (singleton_subset_iff.2 he))
  let R := Submodule.span ℝ (range a)
  have : FiniteDimensional ℝ R := .span_of_finite ℝ (finite_range a)
  have hR : R ≤ Q := Submodule.span_le.2 (range_subset_iff.2 fun i => (b i).2)
  refine ⟨finiteRank R G, Submodule.span_mono (image2_subset hR hG), finiteDimensional_finiteRank,
    ?_⟩
  have hdet := (injective_add_iff T a fun i => v i).1 (hvK ▸ hTK)
  have key (s : ℝ) (h : 0 < (operatorMatrix T a fun i => v i).det * (1 + s)) :=
    joinedIn_sum_smulRight T a (R := R) (G := G) (fun i => Submodule.subset_span ⟨i, rfl⟩)
      (fun i => Submodule.subset_span (.inl (.inl ⟨i, rfl⟩))) hau
      (fun i => Submodule.subset_span (.inl (.inr ⟨i, rfl⟩)))
      (fun i => G.smul_mem (s * c i) (Submodule.subset_span (.inr rfl)))
      (by
        rw [det_operatorMatrix_smul]
        simp only [mul_smul]
        rwa [← Finset.smul_sum, hcq, smul_apply, hqe, smul_eq_mul, mul_one])
  rw [hvK] at key
  have h1 (s : ℝ) : ∑ i : I, smulRight (a i) ((s * c i) • T e) = s • smulRight q (T e) := by
    ext w
    simp only [← hcq, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Finset.sum_smul,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by module
  simp only [h1] at key
  rcases hdet.lt_or_gt with h | h
  · exact .inr (key (-2) (by norm_num [h]))
  · exact .inl (by simpa using key 0 (by simpa using h))

end BareCurves
