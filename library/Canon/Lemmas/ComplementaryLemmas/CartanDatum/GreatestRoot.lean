/-
Cartan data with a greatest root.
-/
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.RootNorm

/-!
# Cartan data with a greatest root

An indecomposable Cartan datum of finite type has a greatest root.  Here is the converse: a datum
with a greatest root `θ` is indecomposable, since `θ` lies above every simple root, and it is of
finite type, since all coefficients of `θ` are positive and its weight is dominant.

## Main result

* `ComplementaryLemmas.CartanDatum.exists_isGreatest_roots_iff`
-/

namespace ComplementaryLemmas.CartanDatum

open QuantumGroup QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- If all Cartan integers between the indices in `S` and the others are zero, a root is a
combination of the simple roots outside `S` or of those in `S`. -/
theorem eq_zero_or_eq_zero_of_mem_roots {S : Finset I}
    (hS : ∀ i ∈ S, ∀ j ∉ S, C.cartan i j = 0) {β : I → ℤ} (hβ : β ∈ C.roots) :
    (∀ i ∈ S, β i = 0) ∨ ∀ i ∉ S, β i = 0 := by
  classical
  have hS' : ∀ i ∉ S, ∀ j ∈ S, C.cartan i j = 0 := fun i hi j hj => by
    have h := C.symm i j
    rw [hS j hj i hi, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast (C.d_pos i).ne')
  refine C.roots_induction (P := fun β => (∀ i ∈ S, β i = 0) ∨ ∀ i ∉ S, β i = 0) (fun i => ?_)
    (fun i β _ h => ?_) hβ
  · by_cases hi : i ∈ S
    · exact .inr fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj hi) _
    · exact .inl fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hi hj) _
  · have key : ∀ j, C.rootReflection i β j = 0 ↔ β j = C.toWeight β i * (Pi.single i 1 : I → ℤ) j :=
      fun j => by simp [rootReflection, sub_eq_zero]
    refine h.imp (fun h j hj => ?_) fun h j hj => ?_ <;> rw [key, h j hj] <;>
      obtain rfl | hji := eq_or_ne j i
    · rw [toWeight_apply, Finset.sum_eq_zero fun k _ => ?_, zero_mul]
      by_cases hk : k ∈ S
      · rw [h k hk, zero_mul]
      · rw [hS j hj k hk, mul_zero]
    · rw [Pi.single_eq_of_ne hji, mul_zero]
    · rw [toWeight_apply, Finset.sum_eq_zero fun k _ => ?_, zero_mul]
      by_cases hk : k ∈ S
      · rw [hS' j hj k hk, mul_zero]
      · rw [h k hk, zero_mul]
    · rw [Pi.single_eq_of_ne hji, mul_zero]

/-- An indecomposable datum is of finite type if some element of the root lattice has positive
coefficients and a dominant weight that is not zero. -/
theorem isFiniteType_of_toWeight_nonneg (hind : C.IsIndecomposable) {θ : I → ℤ}
    (hθ : ∀ i, 0 < θ i) (hw : ∀ i, 0 ≤ C.toWeight θ i) (h0 : C.toWeight θ ≠ 0) :
    C.IsFiniteType := by
  classical
  intro β hβ
  by_contra hneg
  set S : I → I → ℚ := fun i j => (C.d i : ℚ) * C.cartan i j with hS
  have hsymm : ∀ i j, S i j = S j i := fun i j => by
    simp only [hS]
    exact_mod_cast C.symm i j
  have hθ' : ∀ i, (0 : ℚ) < θ i := fun i => by exact_mod_cast hθ i
  set u : I → ℚ := fun i => β i / θ i with hu
  have hnorm : ((C.rootNorm β : ℤ) : ℚ) = ∑ i, ∑ j, θ i * θ j * S i j * (u i * u j) := by
    simp only [rootNorm, form, toWeight_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hu, hS]
    have := (hθ' i).ne'
    have := (hθ' j).ne'
    push_cast
    field_simp
  have hrow : ∀ i, ∑ j, (θ i : ℚ) * θ j * S i j * u i ^ 2 =
      (C.d i : ℚ) * (θ i * u i ^ 2) * C.toWeight θ i := fun i => by
    rw [toWeight_apply, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [hS]; push_cast; ring
  have hrow0 : ∀ i, 0 ≤ ∑ j, (θ i : ℚ) * θ j * S i j * u i ^ 2 := fun i => by
    rw [hrow]
    have := hθ' i
    have : (0 : ℚ) ≤ C.toWeight θ i := by exact_mod_cast hw i
    positivity
  have hdiff : ∀ i j, 0 ≤ -(θ i * θ j * S i j) * (u i - u j) ^ 2 := fun i j => by
    by_cases hij : i = j
    · simp [hij]
    · refine mul_nonneg (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (hθ' i).le (hθ' j).le) ?_)) (sq_nonneg _)
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (by exact_mod_cast C.cartan_nonpos i j hij)
  have hswap : ∑ i, ∑ j, (θ i : ℚ) * θ j * S i j * u j ^ 2 =
      ∑ i, ∑ j, (θ i : ℚ) * θ j * S i j * u i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hsymm j i]
      ring
  have hsum : 2 * ((C.rootNorm β : ℤ) : ℚ) = 2 * ∑ i, ∑ j, (θ i : ℚ) * θ j * S i j * u i ^ 2 +
      ∑ i, ∑ j, -(θ i * θ j * S i j) * (u i - u j) ^ 2 := by
    have h : ∑ i, ∑ j, -((θ i : ℚ) * θ j * S i j) * (u i - u j) ^ 2 =
        2 * ∑ i, ∑ j, θ i * θ j * S i j * (u i * u j) -
          ∑ i, ∑ j, (θ i : ℚ) * θ j * S i j * u i ^ 2 -
          ∑ i, ∑ j, (θ i : ℚ) * θ j * S i j * u j ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h, hswap, hnorm]
    ring
  have hle : 2 * ((C.rootNorm β : ℤ) : ℚ) ≤ 0 := by exact_mod_cast (by omega)
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hrow0 i
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hdiff i j
  have h3 : ∀ i, ∑ j, (θ i : ℚ) * θ j * S i j * u i ^ 2 = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hrow0 i).1 (by linarith) i (Finset.mem_univ i)
  have h4 : ∀ i j, -(θ i * θ j * S i j) * (u i - u j) ^ 2 = 0 := fun i j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hdiff i j).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hdiff i j).1
        (by linarith) i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hu0 : ∀ i, u i = 0 ↔ β i = 0 := fun i => by simp [hu, (hθ' i).ne']
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 h0
  have hT := hind.2 (Finset.univ.filter (β · = 0)) ⟨i₀, ?_⟩ fun i hi j hj => ?_
  · exact hβ (funext fun i => (Finset.mem_filter.1 (Finset.eq_univ_iff_forall.1 hT i)).2)
  · rw [Finset.mem_filter, ← hu0]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := h3 i₀
    rw [hrow] at h
    have h5 : (C.toWeight θ i₀ : ℚ) ≠ 0 := by exact_mod_cast hi₀
    have h6 : (C.d i₀ : ℚ) ≠ 0 := by exact_mod_cast (C.d_pos i₀).ne'
    simpa [h5, h6, (hθ' i₀).ne'] using h
  · rw [Finset.mem_filter, ← hu0] at hi hj
    have h := h4 i j
    have h5 : u j ≠ 0 := fun h => hj ⟨Finset.mem_univ j, h⟩
    have h6 : (C.d i : ℚ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
    simpa [hS, hi.2, h5, h6, (hθ' i).ne', (hθ' j).ne'] using h

/-- **Data with a greatest root.**  A Cartan datum has a greatest root exactly when it is
indecomposable and of finite type. -/
theorem exists_isGreatest_roots_iff :
    (∃ θ, IsGreatest C.roots θ) ↔ C.IsIndecomposable ∧ C.IsFiniteType := by
  classical
  refine ⟨fun ⟨θ, hθ⟩ => ?_, fun h => h.2.exists_isGreatest_roots h.1⟩
  have hpos : ∀ i, 0 < θ i := fun i => by
    have h : (Pi.single i 1 : I → ℤ) i ≤ θ i := hθ.2 (C.single_mem_roots i) i
    rwa [Pi.single_eq_same] at h
  have hind : C.IsIndecomposable := by
    obtain ⟨_, ⟨i, -, -⟩, -⟩ := id hθ.1
    refine ⟨⟨i⟩, fun S ⟨j, hj⟩ hS => Finset.eq_univ_iff_forall.2 fun k => ?_⟩
    by_contra hk
    rcases eq_zero_or_eq_zero_of_mem_roots hS hθ.1 with h | h
    · exact (hpos j).ne' (h j hj)
    · exact (hpos k).ne' (h k hk)
  refine ⟨hind, isFiniteType_of_toWeight_nonneg hind hpos (IsFiniteType.toWeight_nonneg_of_maximal
    (S := C.roots) (fun i _ h => C.rootReflection_mem_roots i h)
    ⟨hθ.1, fun _ h _ => hθ.2 h⟩) fun h => ?_⟩
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hθ.1
  rw [rootNorm, h, form_zero_right] at hi
  have := C.d_pos i
  omega

end ComplementaryLemmas.CartanDatum
