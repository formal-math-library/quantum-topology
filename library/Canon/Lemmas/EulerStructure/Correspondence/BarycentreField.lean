/-
The linear part of the singular field of a triangulation at the barycentres.
-/
import Canon.Lemmas.EulerStructure.CanonicalField
import Mathlib.LinearAlgebra.Determinant

/-!
# The singular field at the barycentres

At the barycentre of a face the field `TriangulationB.barycentreField` of the standard simplex has
a derivative which is a negative multiple of the identity in the directions of the face, and a
positive multiple of the identity modulo these directions.

## Main definitions

* `TriangulationB.faceDirection`: the directions of a face.

## Main results

* `TriangulationB.finrank_faceDirection_add_one`: their dimension.
* `TriangulationB.exists_reflection`: the linear fields with the same behaviour.
* `TriangulationB.eq_zero_of_segment_eq_zero`: they are nowhere opposite to the singular field, to
  the first order.
-/

open Set AbstractSimplicialComplex

noncomputable section

namespace TriangulationB

variable {n : ℕ}

/-- The directions of the face with vertices `s`: the vectors which vanish off `s` and whose
coordinates have sum zero. -/
def faceDirection (s : Finset (Fin n)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | (∀ i, i ∉ s → v i = 0) ∧ ∑ i, v i = 0}
  add_mem' := fun hv hw => ⟨fun i hi => by simp [hv.1 i hi, hw.1 i hi], by
    simp [Finset.sum_add_distrib, hv.2, hw.2]⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' := fun c v hv => ⟨fun i hi => by simp [hv.1 i hi], by
    simp [← Finset.mul_sum, hv.2]⟩

theorem mem_faceDirection {s : Finset (Fin n)} {v : Fin n → ℝ} :
    v ∈ faceDirection s ↔ (∀ i, i ∉ s → v i = 0) ∧ ∑ i, v i = 0 := Iff.rfl

theorem faceDirection_mono {s t : Finset (Fin n)} (h : s ⊆ t) : faceDirection s ≤ faceDirection t :=
  fun _ hv => ⟨fun i hi => hv.1 i fun hi' => hi (h hi'), hv.2⟩

/-- The dimension of the directions of a face. -/
theorem finrank_faceDirection_add_one {s : Finset (Fin n)} (hs : s.Nonempty) :
    Module.finrank ℝ (faceDirection s) + 1 = s.card := by
  let φ : Module.Dual ℝ (s → ℝ) := ∑ i, LinearMap.proj i
  have hφ : ∀ w, φ w = ∑ i, w i := fun w => by simp [φ]
  have h0 : φ ≠ 0 := fun h => by
    obtain ⟨i, hi⟩ := hs
    have := hφ (Pi.single ⟨i, hi⟩ 1)
    simp [h] at this
  let e : (s → ℝ) →ₗ[ℝ] Fin n → ℝ := Function.ExtendByZero.linearMap ℝ (Subtype.val : s → Fin n)
  have hsum : ∀ v : Fin n → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = ∑ i : s, v i := fun v hv => by
    rw [Finset.sum_coe_sort s v]
    exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hv i hi).symm
  have hoff : ∀ w : s → ℝ, ∀ i, i ∉ s → e w i = 0 := fun w i hi =>
    Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ j.2)
  have hon : ∀ w : s → ℝ, ∀ i : s, e w i = w i := fun w i =>
    Subtype.val_injective.extend_apply w 0 i
  have he : Function.Injective e := fun w w' h => funext fun i => by rw [← hon w, h, hon]
  have hmap : (LinearMap.ker φ).map e = faceDirection s := by
    refine le_antisymm ?_ fun v hv => ⟨fun i => v i, ?_, funext fun i => ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨hoff w, ?_⟩
      rw [hsum _ (hoff w), ← LinearMap.mem_ker.1 hw, hφ]
      exact Finset.sum_congr rfl fun i _ => hon w i
    · rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, ← hsum v hv.1, hv.2]
    · by_cases hi : i ∈ s
      · exact hon _ ⟨i, hi⟩
      · rw [hoff _ i hi, hv.1 i hi]
  rw [← hmap, ← (Submodule.equivMapOfInjective e he _).finrank_eq,
    φ.finrank_ker_add_one_of_ne_zero h0]
  simp

/-- A linear map which is minus the identity on a subspace, and the identity modulo this
subspace. -/
theorem exists_reflection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ E) : ∃ J : E →L[ℝ] E, (∀ h ∈ S, J h = -h) ∧
      (∀ h, J h - h ∈ S) ∧ J.det = (-1) ^ Module.finrank ℝ S := by
  obtain ⟨C, hC⟩ := S.exists_isCompl
  let e := Submodule.prodEquivOfIsCompl S C hC
  let J : E →ₗ[ℝ] E :=
    e.toLinearMap ∘ₗ ((-1 : S →ₗ[ℝ] S).prodMap (1 : C →ₗ[ℝ] C)) ∘ₗ e.symm.toLinearMap
  have hJ : ∀ p : S × C, J (p.1 + p.2) = -p.1 + p.2 := fun p => by
    simp [J, e]
  refine ⟨J.toContinuousLinearMap, fun h hh => ?_, fun h => ?_, ?_⟩
  · simpa using hJ (⟨h, hh⟩, 0)
  · obtain ⟨p, rfl⟩ := e.surjective h
    have h1 : e p = p.1 + p.2 := rfl
    rw [h1, LinearMap.coe_toContinuousLinearMap', hJ]
    have h2 : -(p.1 : E) + p.2 - (p.1 + p.2) = ((-2 : ℝ) • p.1 : S) := by
      push_cast
      module
    rw [h2]
    exact Subtype.mem _
  · rw [LinearMap.det_toContinuousLinearMap]
    refine (LinearMap.det_conj _ e).trans ?_
    rw [LinearMap.det_prodMap, map_one, mul_one, ← neg_one_smul ℝ (1 : S →ₗ[ℝ] S),
      LinearMap.det_smul, map_one, mul_one]

/-- The derivative of the field `barycentreField`. -/
theorem hasFDerivAt_barycentreField (y : Fin n → ℝ) : ∃ A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ,
    HasFDerivAt barycentreField A y ∧ ∀ h i, A h i =
      y i * (∑ j, 2 * y j * h j - h i) + h i * (∑ j, y j ^ 2 - y i) := by
  have hj : ∀ j, HasFDerivAt (fun y : Fin n → ℝ => y j) (ContinuousLinearMap.proj (R := ℝ) j) y :=
    fun j => hasFDerivAt_apply j _
  have hQ : HasFDerivAt (fun y : Fin n → ℝ => ∑ k, y k ^ 2)
      (∑ k, (2 * y k) • ContinuousLinearMap.proj (R := ℝ) k) y :=
    HasFDerivAt.fun_sum fun k _ => by simpa using (hj k).pow 2
  refine ⟨ContinuousLinearMap.pi fun i =>
    y i • ((∑ k, (2 * y k) • ContinuousLinearMap.proj (R := ℝ) k) -
      ContinuousLinearMap.proj (R := ℝ) i) +
        (∑ j, y j ^ 2 - y i) • ContinuousLinearMap.proj (R := ℝ) i,
    hasFDerivAt_pi.2 fun i => (hj i).mul (hQ.sub (hj i)), fun h i => ?_⟩
  simp
  ring

/-- The field `barycentreField` vanishes at the barycentres. -/
theorem barycentreField_eq_zero {s : Finset (Fin n)} {y : Fin n → ℝ}
    (hy : ∀ i, y i = if i ∈ s then (s.card : ℝ)⁻¹ else 0) : barycentreField y = 0 := by
  funext i
  by_cases hi : i ∈ s
  · have hm : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)
    have h1 : ∀ j, y j ^ 2 = if j ∈ s then ((s.card : ℝ)⁻¹) ^ 2 else 0 := fun j => by
      rw [hy]
      split_ifs <;> simp
    simp only [barycentreField, h1, hy i, if_pos hi, Pi.zero_apply]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  · simp [barycentreField, hy i, hi]

/-- **The linear part of the singular field at a barycentre.**  In the directions of a larger face
the linear part is nowhere opposite to a linear field which is minus the identity in the directions
of the face, and the identity modulo these directions. -/
theorem eq_zero_of_segment_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Finset (Fin n)} (hst : s ⊆ t) (hs : s.Nonempty) {y : Fin n → ℝ}
    (hy : ∀ i, y i = if i ∈ s then (s.card : ℝ)⁻¹ else 0) {A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    (hA : ∀ h i, A h i = y i * (∑ j, 2 * y j * h j - h i) + h i * (∑ j, y j ^ 2 - y i))
    {D : (Fin n → ℝ) →L[ℝ] E} (hD : ∀ v ∈ faceDirection t, D v = 0 → v = 0) {J : E →L[ℝ] E}
    (hJ : ∀ h ∈ faceDirection s, J (D h) = -D h)
    (hJ' : ∀ h, ∃ h' ∈ faceDirection s, J (D h) - D h = D h') {h : Fin n → ℝ}
    (hh : h ∈ faceDirection t) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (h0 : (1 - a) • D (A h) + a • J (D h) = 0) : h = 0 := by
  have hm : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  set m : ℝ := (s.card : ℝ)
  have hmm : m * m⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
  have hsum : ∑ i, y i = 1 := by
    simp only [hy]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hmm]
  have hQ : ∑ j, y j ^ 2 = m⁻¹ := by
    have h1 : ∀ j, y j ^ 2 = m⁻¹ * y j := fun j => by
      rw [hy]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, hsum, mul_one]
  have hAsum : ∀ h : Fin n → ℝ, ∑ i, h i = 0 → ∑ i, A h i = 0 := fun h h1 => by
    have h2 : ∀ i, A h i = (∑ j, 2 * y j * h j) * y i - 2 * y i * h i + (∑ j, y j ^ 2) * h i :=
      fun i => by rw [hA]; ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum, h1]
    ring
  have hoff : ∀ h : Fin n → ℝ, ∀ i ∉ s, m * A h i = h i := fun h i hi => by
    rw [hA, hQ, hy i, if_neg hi]
    linear_combination h i * hmm
  have h1 : m • A h - h ∈ faceDirection s := by
    refine ⟨fun i hi => by simp [hoff h i hi], ?_⟩
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hAsum h hh.2, hh.2]
  have h2 : ∀ h ∈ faceDirection s, m • A h = -h := fun h hh => by
    funext i
    by_cases hi : i ∈ s
    · have h3 : ∑ j, 2 * y j * h j = 0 := by
        have h4 : ∀ j, 2 * y j * h j = 2 * m⁻¹ * h j := fun j => by
          by_cases hj : j ∈ s
          · rw [hy j, if_pos hj]
          · rw [hh.1 j hj]
            ring
        rw [Finset.sum_congr rfl fun j _ => h4 j, ← Finset.mul_sum, hh.2, mul_zero]
      rw [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hA, h3, hQ, hy i, if_pos hi]
      linear_combination -h i * hmm
    · simp [hoff h i hi, hh.1 i hi]
  have hκ : 0 < (1 - a) + a * m := by
    rcases ha.1.eq_or_lt with rfl | ha0
    · simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 ha.2) (mul_pos ha0 hm)
  have h3 : (1 - a) • D (m • A h) + (a * m) • J (D h) = 0 := by
    have := congrArg (m • ·) h0
    simp only [smul_add, smul_zero, smul_smul] at this
    rw [map_smul, smul_smul, mul_comm (1 - a), mul_comm a]
    exact this
  -- the vector is a direction of the small face
  have h4 : h ∈ faceDirection s := by
    obtain ⟨h', hh', h5⟩ := hJ' h
    have h6 : D (((1 - a) + a * m) • h + ((1 - a) • (m • A h - h) + (a * m) • h')) = 0 := by
      rw [← h3]
      simp only [map_add, map_smul, map_sub, ← h5]
      module
    have h7 := add_mem (Submodule.smul_mem _ (1 - a) h1) (Submodule.smul_mem _ (a * m) hh')
    have h8 := hD _ (add_mem (Submodule.smul_mem _ _ hh) (faceDirection_mono hst h7)) h6
    rw [← Submodule.smul_mem_iff _ hκ.ne', eq_neg_of_add_eq_zero_left h8]
    exact neg_mem h7
  refine hD h hh ?_
  rw [h2 h h4, hJ h h4, map_neg, smul_neg, smul_neg, ← neg_add, ← add_smul, neg_eq_zero] at h3
  exact (smul_eq_zero.1 h3).resolve_left hκ.ne'

end TriangulationB
