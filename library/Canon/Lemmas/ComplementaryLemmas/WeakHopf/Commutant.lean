import Canon.Lemmas.ComplementaryLemmas.WeakHopf.Antipode

/-!
# The commutant of a pair of weak Hopf algebras

Let `B` be a subalgebra of a weak Hopf algebra `A` that the comultiplication carries to `B ⊗ B`, and
`D` a multiplicative map from `A` to an algebra `T`. The elements `f` of `T` that are fixed by
`f ↦ D(1₁) f D(S(1₂))` and on which `D(b₁) f D(S(b₂))` depends on `ε_t(b)` only are those with
`f D(1) = f` that commute with `D(B)`.
-/

open Coalgebra TensorProduct WithConv WeakHopfAlgebra

namespace ComplementaryLemmas.WeakHopf

variable {R A T : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A] [Semiring T]
  [Algebra R T]

/-- The map `h ↦ D(h₁) f D(S(h₂))`. -/
noncomputable def conjugate (D : A →ₗ[R] T) (f : T) : A →ₗ[R] T :=
  LinearMap.mul' R T ∘ₗ TensorProduct.map (LinearMap.mulRight R f ∘ₗ D) (D ∘ₗ antipode R) ∘ₗ comul

variable {D : A →ₗ[R] T} (hD : ∀ a b, D (a * b) = D a * D b) {f : T}

include hD

theorem conjugate_of_mem_target {z : A} (hz : z ∈ LinearMap.range (targetCounitalMap R A)) :
    conjugate D f z = D z * conjugate D f 1 := by
  simp only [conjugate, LinearMap.comp_apply, comul_of_mem_target hz]
  generalize comul (R := R) (1 : A) = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul a b => simp [hD, mul_assoc]

theorem conjugate_of_mem_source {y : A} (hy : y ∈ LinearMap.range (sourceCounitalMap R A)) :
    conjugate D f y = conjugate D f 1 * D (antipode R y) := by
  simp only [conjugate, LinearMap.comp_apply, comul_of_mem_source hy]
  generalize comul (R := R) (1 : A) = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
  | tmul a b => simp [hD, mul_assoc, antipode_mul]

/-- `D(h₁) f D(S(h₂)) D(h₃) = D(h) (D(1₁) f D(S(1₂)))`. -/
theorem conjugate_conv (h : A) :
    LinearMap.mul' R T (TensorProduct.map (conjugate D f) D (comul h)) =
      D h * conjugate D f 1 := by
  let u : WithConv (A →ₗ[R] T) := toConv (LinearMap.mulRight R f ∘ₗ D)
  let s : WithConv (A →ₗ[R] T) := toConv (D ∘ₗ antipode R)
  let d : WithConv (A →ₗ[R] T) := toConv D
  have h1 : s * d = toConv (D ∘ₗ sourceCounitalMap R A) := by
    refine congrArg toConv (LinearMap.ext fun a => ?_)
    simp only [LinearMap.comp_apply, ← mul_antipode_rTensor_comul]
    change LinearMap.mul' R T (TensorProduct.map (D ∘ₗ antipode R) D (comul a)) = _
    generalize comul (R := R) a = t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [hD]
  have h2 : (u * s * d) h = (u * toConv (D ∘ₗ sourceCounitalMap R A)) h := by
    rw [mul_assoc, h1]
  refine h2.trans ?_
  change LinearMap.mul' R T (TensorProduct.map (LinearMap.mulRight R f ∘ₗ D)
    (D ∘ₗ sourceCounitalMap R A) (comul h)) = _
  have h3 : ∀ t : A ⊗[R] A, TensorProduct.map (LinearMap.mulRight R f ∘ₗ D)
      (D ∘ₗ sourceCounitalMap R A) t = TensorProduct.map (LinearMap.mulRight R f ∘ₗ D) D
        ((sourceCounitalMap R A).lTensor A t) := fun t =>
    (LinearMap.congr_fun (LinearMap.map_comp_lTensor _ _ _ _) t).symm
  rw [h3, lTensor_sourceCounitalMap_comul]
  simp only [conjugate, LinearMap.comp_apply]
  generalize comul (R := R) (1 : A) = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul a b => simp [hD, mul_assoc]

omit hD

/-- The comultiplication carries the subalgebra `B` to `B ⊗ B`. -/
def IsCoclosed (B : Subalgebra R A) : Prop :=
  ∀ b ∈ B, comul (R := R) b ∈
    LinearMap.range (TensorProduct.map B.val.toLinearMap B.val.toLinearMap)

theorem isCoclosed_top : IsCoclosed (⊤ : Subalgebra R A) := fun b _ => by
  generalize comul (R := R) b = t
  induction t with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul a b => exact ⟨⟨a, Algebra.mem_top⟩ ⊗ₜ ⟨b, Algebra.mem_top⟩, rfl⟩

variable {B : Subalgebra R A}

theorem IsCoclosed.exists_sum (hB : IsCoclosed B) {b : A} (hb : b ∈ B) :
    ∃ S : Finset (B × B), comul (R := R) b = ∑ i ∈ S, (i.1 : A) ⊗ₜ[R] (i.2 : A) := by
  obtain ⟨t, ht⟩ := hB b hb
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  exact ⟨S, by rw [← ht, map_sum]; rfl⟩

theorem IsCoclosed.sourceCounitalMap_mem (hB : IsCoclosed B) (a : A) :
    sourceCounitalMap R A a ∈ B := by
  obtain ⟨S, hS⟩ := hB.exists_sum B.one_mem
  rw [sourceCounitalMap_eq, hS, map_sum]
  refine sum_mem fun i _ => ?_
  rw [rightSlice_tmul]
  exact B.smul_mem i.1.2 _

theorem IsCoclosed.targetCounitalMap_mem (hB : IsCoclosed B) (a : A) :
    targetCounitalMap R A a ∈ B := by
  obtain ⟨S, hS⟩ := hB.exists_sum B.one_mem
  rw [targetCounitalMap_eq, hS, map_sum]
  refine sum_mem fun i _ => ?_
  rw [leftSlice_tmul]
  exact B.smul_mem i.2.2 _

/-- If `f` commutes with the pair, then `D(b₁) f D(S(b₂)) = f D(ε_t(b))`. -/
theorem conjugate_of_comm (hD : ∀ a b, D (a * b) = D a * D b) (hB : IsCoclosed B)
    (hf : ∀ b ∈ B, D b * f = f * D b) {b : A} (hb : b ∈ B) :
    conjugate D f b = f * D (targetCounitalMap R A b) := by
  obtain ⟨S, hS⟩ := hB.exists_sum hb
  have h4 := mul_antipode_lTensor_comul (R := R) b
  simp only [conjugate, LinearMap.comp_apply]
  rw [← h4, hS]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hf _ i.1.2, mul_assoc, hD]

/-- The conditions on cochains say that they commute with the pair. -/
theorem conjugate_iff (hD : ∀ a b, D (a * b) = D a * D b) (hB : IsCoclosed B) (f : T) :
    (conjugate D f 1 = f ∧
      ∀ b ∈ B, conjugate D f b = conjugate D f (targetCounitalMap R A b)) ↔
    f * D 1 = f ∧ ∀ b ∈ B, D b * f = f * D b := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : f * D 1 = f := by
      rw [← h1]
      simp only [conjugate, LinearMap.comp_apply]
      generalize comul (R := R) (1 : A) = t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [add_mul, map_add, hx, hy]
      | tmul a b => simp [mul_assoc, ← hD]
    refine ⟨h3, fun b hb => ?_⟩
    have h4 := conjugate_conv hD (f := f) b
    rw [h1] at h4
    rw [← h4]
    obtain ⟨S, hS⟩ := hB.exists_sum hb
    have h5 : TensorProduct.map (conjugate D f) D (comul b) = TensorProduct.map (conjugate D f) D
        ((targetCounitalMap R A).rTensor A (comul b)) := by
      rw [hS, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [h2 _ i.1.2]
    rw [h5, rTensor_targetCounitalMap_comul]
    obtain ⟨S₁, hS₁⟩ := hB.exists_sum B.one_mem
    have h6 : comul (R := R) (1 : A) =
        ∑ i ∈ S₁, sourceCounitalMap R A i.1 ⊗ₜ[R] (i.2 : A) := by
      rw [← comul_one_eq_rTensor, hS₁, map_sum]
      rfl
    have h7 : ∀ a : A, D (antipode R (sourceCounitalMap R A a)) * f =
        f * D (antipode R (sourceCounitalMap R A a)) := fun a => by
      have h8 := h2 _ (hB.sourceCounitalMap_mem a)
      rw [conjugate_of_mem_source hD (LinearMap.mem_range_self _ _), h1,
        targetCounitalMap_of_mem_source (LinearMap.mem_range_self _ _),
        conjugate_of_mem_target hD, h1] at h8
      · exact h8.symm
      · rw [← targetCounitalMap_of_mem_source (LinearMap.mem_range_self _ _)]
        exact LinearMap.mem_range_self _ _
    have h9 : ∑ i ∈ S₁, antipode R (sourceCounitalMap R A i.1) * (i.2 : A) = 1 := by
      have h10 := mul_antipode_rTensor_comul (R := R) (1 : A)
      rw [h6, sourceCounitalMap_one, map_sum, map_sum] at h10
      simpa using h10
    have h11 : ∀ a : A, conjugate D f (antipode R (sourceCounitalMap R A a)) =
        f * D (antipode R (sourceCounitalMap R A a)) := fun a => by
      rw [conjugate_of_mem_target hD, h1, h7]
      rw [← targetCounitalMap_of_mem_source (LinearMap.mem_range_self _ _)]
      exact LinearMap.mem_range_self _ _
    rw [h6, map_sum, Finset.sum_mul, map_sum, map_sum]
    have h12 : ∀ i ∈ S₁, LinearMap.mul' R T (TensorProduct.map (conjugate D f) D
        ((antipode R).rTensor A (sourceCounitalMap R A i.1 ⊗ₜ[R] (i.2 : A)) * (1 ⊗ₜ[R] b))) =
        f * (D (antipode R (sourceCounitalMap R A i.1) * i.2) * D b) := fun i _ => by
      simp [h11, hD, mul_assoc]
    rw [Finset.sum_congr rfl h12, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, h9, ← hD, one_mul]
  · rintro ⟨h1, h2⟩
    have h3 : ∀ b ∈ B, conjugate D f b = f * D (targetCounitalMap R A b) :=
      fun b hb => conjugate_of_comm hD hB h2 hb
    refine ⟨?_, fun b hb => ?_⟩
    · rw [h3 1 B.one_mem, targetCounitalMap_one, h1]
    · rw [h3 b hb, h3 _ (hB.targetCounitalMap_mem b),
        targetCounitalMap_eq_self (LinearMap.mem_range_self _ b)]

end ComplementaryLemmas.WeakHopf
