import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.ComplexTensor
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.Families
import Mathlib.LinearAlgebra.CliffordAlgebra.Even

/-!
# The special Clifford group of a quadratic form over an algebra

For a quadratic form `q` on `V` over `F` and a commutative `F`-algebra `T`: the group of the even
units `u` of `C(q) ⊗ T` with `u (V ⊗ T) u⁻¹ = V ⊗ T`, and the group functor that it defines over `ℚ`
by restriction of scalars.
-/

open TensorProduct CategoryTheory

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

section Units

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (q : QuadraticForm F V)
  (T : Type*) [CommRing T] [Algebra F T]

/-- The vectors `V ⊗ T` in `C(q) ⊗ T`. -/
abbrev vectors : Submodule F (CliffordAlgebra q ⊗[F] T) :=
  LinearMap.range ((CliffordAlgebra.ι q).rTensor T)

/-- The involution of `C(q) ⊗ T` that is `-1` on vectors. -/
abbrev involuteTensor : CliffordAlgebra q ⊗[F] T →ₐ[F] CliffordAlgebra q ⊗[F] T :=
  Algebra.TensorProduct.map CliffordAlgebra.involute (AlgHom.id F T)

variable {q T}

/-- `ι x ⊗ t` is a vector. -/
theorem ι_tmul_mem_vectors (x : V) (t : T) : CliffordAlgebra.ι q x ⊗ₜ t ∈ vectors q T :=
  ⟨x ⊗ₜ t, LinearMap.rTensor_tmul _ _ _ _⟩

/-- The elements of `T` are central in `C(q) ⊗ T`. -/
theorem one_tmul_comm {A : Type*} [Ring A] [Algebra F A] (t : T) (x : A ⊗[F] T) :
    (1 : A) ⊗ₜ[F] t * x = x * 1 ⊗ₜ t := by
  let := Algebra.TensorProduct.rightAlgebra (R := F) (A := A) (B := T)
  exact Algebra.commutes t x

/-- Vectors are closed under multiplication by `T`. -/
theorem mul_mem_vectors {v : CliffordAlgebra q ⊗[F] T} (hv : v ∈ vectors q T) (t : T) :
    v * 1 ⊗ₜ t ∈ vectors q T := by
  obtain ⟨y, rfl⟩ := hv
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | tmul x s =>
    rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact ι_tmul_mem_vectors _ _
  | add x y hx hy => rw [map_add, add_mul]; exact add_mem hx hy

/-- Conjugation by `u` preserves the vectors if it maps `V` to vectors. -/
theorem conj_mem_vectors {u u' : CliffordAlgebra q ⊗[F] T}
    (h : ∀ x, u * CliffordAlgebra.ι q x ⊗ₜ 1 * u' ∈ vectors q T) :
    ∀ v ∈ vectors q T, u * v * u' ∈ vectors q T := by
  rintro _ ⟨y, rfl⟩
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, mul_zero, zero_mul]; exact zero_mem _
  | tmul x t =>
    have h1 : CliffordAlgebra.ι q x ⊗ₜ[F] t = CliffordAlgebra.ι q x ⊗ₜ 1 * 1 ⊗ₜ t := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [LinearMap.rTensor_tmul, h1, ← mul_assoc, mul_assoc, one_tmul_comm, ← mul_assoc]
    exact mul_mem_vectors (h x) t
  | add x y hx hy => rw [map_add, mul_add, add_mul]; exact add_mem hx hy

variable (q T)

/-- The special Clifford group of `q` over `T`: the even units `u` with `u (V ⊗ T) u⁻¹ = V ⊗ T`. -/
def spinUnits : Subgroup (CliffordAlgebra q ⊗[F] T)ˣ where
  carrier := {u | involuteTensor q T u = u ∧ ∀ v ∈ vectors q T,
    u * v * (u⁻¹ : (CliffordAlgebra q ⊗[F] T)ˣ) ∈ vectors q T ∧
      (u⁻¹ : (CliffordAlgebra q ⊗[F] T)ˣ) * v * u ∈ vectors q T}
  one_mem' := ⟨by rw [Units.val_one, map_one], fun v hv => by simpa using hv⟩
  mul_mem' {u w} hu hw := ⟨by rw [Units.val_mul, map_mul, hu.1, hw.1], fun v hv => by
    have h1 := (hu.2 _ (hw.2 v hv).1).1
    have h2 := (hw.2 _ (hu.2 v hv).2).2
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc] at h1 h2 ⊢
    exact ⟨h1, h2⟩⟩
  inv_mem' {u} hu := ⟨by
    have h : involuteTensor q T (u⁻¹ : (CliffordAlgebra q ⊗[F] T)ˣ) * u = 1 := by
      conv_lhs => rw [← hu.1]
      rw [← map_mul, Units.inv_mul, map_one]
    exact Units.eq_inv_of_mul_eq_one_right h, fun v hv => by
      rw [inv_inv]; exact (hu.2 v hv).symm⟩

end Units

section Even

variable {F V : Type*} [Field F] [NeZero (2 : F)] [AddCommGroup V] [Module F V]
  {q : QuadraticForm F V} {T : Type*} [CommRing T] [Algebra F T]

/-- An element of `C(q)` that is fixed by the involution that is `-1` on vectors is even. -/
theorem mem_even_of_involute_eq {x : CliffordAlgebra q} (h : CliffordAlgebra.involute x = x) :
    x ∈ CliffordAlgebra.even q := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    ((CliffordAlgebra.evenOdd_isCompl q).sup_eq_top ▸ trivial :
      x ∈ CliffordAlgebra.evenOdd q 0 ⊔ CliffordAlgebra.evenOdd q 1)
  rw [map_add, CliffordAlgebra.involute_eq_of_mem_even ha,
    CliffordAlgebra.involute_eq_of_mem_odd hb, add_right_inj, neg_eq_iff_add_eq_zero,
    ← two_smul F] at h
  rw [(smul_eq_zero.1 h).resolve_left (NeZero.ne 2), add_zero]
  exact ha

/-- The even elements of `C(q) ⊗ T` are the fixed elements of the involution that is `-1` on
vectors. -/
theorem involuteTensor_eq_iff (x : CliffordAlgebra q ⊗[F] T) : involuteTensor q T x = x ↔
    x ∈ (Algebra.TensorProduct.map (CliffordAlgebra.even q).val (AlgHom.id F T)).range := by
  constructor
  · intro h
    have h1 : ∀ y, y + involuteTensor q T y ∈
        (Algebra.TensorProduct.map (CliffordAlgebra.even q).val (AlgHom.id F T)).range := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero, add_zero]; exact zero_mem _
      | tmul c t =>
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
          ((CliffordAlgebra.evenOdd_isCompl q).sup_eq_top ▸ trivial :
            c ∈ CliffordAlgebra.evenOdd q 0 ⊔ CliffordAlgebra.evenOdd q 1)
        refine ⟨(⟨a + a, add_mem ha ha⟩ : CliffordAlgebra.even q) ⊗ₜ t, ?_⟩
        have h1 : CliffordAlgebra.involute (a + b) = a - b := by
          rw [map_add, CliffordAlgebra.involute_eq_of_mem_even ha,
            CliffordAlgebra.involute_eq_of_mem_odd hb, sub_eq_add_neg]
        change (a + a) ⊗ₜ[F] t = (a + b) ⊗ₜ t + CliffordAlgebra.involute (a + b) ⊗ₜ t
        rw [h1, ← add_tmul]
        congr 1
        abel
      | add y z hy hz => rw [map_add, add_add_add_comm]; exact add_mem hy hz
    have h2 := Subalgebra.smul_mem _ (h1 x) (2⁻¹ : F)
    rwa [h, ← two_smul F, smul_smul, inv_mul_cancel₀ (NeZero.ne 2), one_smul] at h2
  · rintro ⟨y, rfl⟩
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul c t =>
      change CliffordAlgebra.involute (c : CliffordAlgebra q) ⊗ₜ[F] t = (c : CliffordAlgebra q) ⊗ₜ t
      rw [CliffordAlgebra.involute_eq_of_mem_even c.2]
    | add y z hy hz => rw [map_add, map_add, hy, hz]

end Even

/-- Conjugation by `α + β w₀ w₁` for anticommuting `w₀`, `w₁` with `w₀² w₁² = 1`, on an element `v`
whose anticommutators with `w₀` and `w₁` are scalars. -/
theorem rotor_identity {T M : Type*} [CommRing T] [Ring M] [Algebra T M] {w₀ w₁ v : M}
    {c₀ c₁ s₀ s₁ : T} (h01 : w₀ * w₁ + w₁ * w₀ = 0) (hs₀ : w₀ * w₀ = s₀ • 1)
    (hs₁ : w₁ * w₁ = s₁ • 1) (hs : s₀ * s₁ = 1) (hc₀ : w₀ * v + v * w₀ = c₀ • 1)
    (hc₁ : w₁ * v + v * w₁ = c₁ • 1) (α β : T) :
    (α • 1 + β • (w₀ * w₁)) * v * (α • 1 - β • (w₀ * w₁)) = (α * α + β * β) • v +
      (α * β * c₁ - β * β * c₀ * s₁) • w₀ - (α * β * c₀ + β * β * c₁ * s₀) • w₁ := by
  have h1 : w₀ * w₁ * v = c₁ • w₀ - c₀ • w₁ + v * (w₀ * w₁) := by
    rw [mul_assoc, eq_sub_of_add_eq hc₁, mul_sub, mul_smul_comm, mul_one, ← mul_assoc,
      eq_sub_of_add_eq hc₀, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
    abel
  have h10 : w₁ * w₀ = -(w₀ * w₁) := eq_neg_of_add_eq_zero_right h01
  have hJ : w₀ * w₁ * (w₀ * w₁) = -1 := by
    rw [mul_assoc, ← mul_assoc w₁, h10, neg_mul, mul_neg, mul_assoc, hs₁, mul_smul_comm, mul_one,
      mul_smul_comm, hs₀, smul_smul, mul_comm, hs, one_smul]
  have h2 : w₀ * w₁ * v * (w₀ * w₁) = (c₁ * s₀) • w₁ + (c₀ * s₁) • w₀ - v := by
    rw [h1, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, ← mul_assoc w₀ w₀, hs₀,
      ← mul_assoc w₁ w₀, h10, neg_mul, mul_assoc w₀ w₁ w₁, hs₁, mul_assoc v, hJ, smul_mul_assoc,
      mul_smul_comm]
    simp only [one_mul, mul_one, mul_neg, smul_neg, smul_smul]
    abel
  have h3 : (α • 1 + β • (w₀ * w₁)) * v * (α • 1 - β • (w₀ * w₁)) =
      (α * α) • v - (α * β) • (v * (w₀ * w₁)) + (α * β) • (w₀ * w₁ * v) -
        (β * β) • (w₀ * w₁ * v * (w₀ * w₁)) := by
    simp only [add_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    module
  rw [h3, h2, h1]
  module

section Rotor

variable {F V T : Type*} [Field F] [AddCommGroup V] [Module F V] {q : QuadraticForm F V}
  [CommRing T] [Algebra F T]

/-- `v w + w v` lies in `T` for vectors `v`, `w`. -/
theorem exists_mul_add_mul {v w : CliffordAlgebra q ⊗[F] T} (hv : v ∈ vectors q T)
    (hw : w ∈ vectors q T) : ∃ c : T, v * w + w * v = 1 ⊗ₜ c := by
  obtain ⟨y, rfl⟩ := hv
  obtain ⟨z, rfl⟩ := hw
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul x s =>
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul y t =>
      refine ⟨QuadraticMap.polar q x y • (s * t), ?_⟩
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_comm t, ← add_tmul,
        CliffordAlgebra.ι_mul_ι_add_swap, Algebra.algebraMap_eq_smul_one, smul_tmul]
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [map_add, mul_add, add_mul, tmul_add, ← ha, ← hb]; abel⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, mul_add, add_mul, tmul_add, ← ha, ← hb]; abel⟩

variable {w₀ w₁ : CliffordAlgebra q ⊗[F] T} (h₀ : w₀ ∈ vectors q T) (h₁ : w₁ ∈ vectors q T)
  (h01 : w₀ * w₁ + w₁ * w₀ = 0) {s₀ s₁ : T} (hs₀ : w₀ * w₀ = 1 ⊗ₜ s₀) (hs₁ : w₁ * w₁ = 1 ⊗ₜ s₁)
  (hs : s₀ * s₁ = 1)

include h01 hs₀ hs₁ hs in
/-- `(w₀ w₁)² = -1` for orthogonal vectors with `w₀² w₁² = 1`. -/
theorem rotor_mul_self : w₀ * w₁ * (w₀ * w₁) = -1 := by
  have h : w₁ * w₀ = -(w₀ * w₁) := eq_neg_of_add_eq_zero_right h01
  rw [mul_assoc, ← mul_assoc w₁, h, neg_mul, mul_neg, mul_assoc, hs₁, ← mul_assoc, hs₀,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, hs, Algebra.TensorProduct.one_def]

include h₀ h₁ h01 hs₀ hs₁ hs in
/-- Conjugation by `α + w₀ w₁ β` preserves the vectors. -/
theorem rotor_conj (α β : T) {v : CliffordAlgebra q ⊗[F] T} (hv : v ∈ vectors q T) :
    (1 ⊗ₜ α + w₀ * w₁ * 1 ⊗ₜ β) * v * (1 ⊗ₜ α - w₀ * w₁ * 1 ⊗ₜ β) ∈ vectors q T := by
  obtain ⟨c₀, hc₀⟩ := exists_mul_add_mul h₀ hv
  obtain ⟨c₁, hc₁⟩ := exists_mul_add_mul h₁ hv
  let := Algebra.TensorProduct.rightAlgebra (R := F) (A := CliffordAlgebra q) (B := T)
  have h1 : ∀ t : T, (1 : CliffordAlgebra q) ⊗ₜ[F] t = t • (1 : CliffordAlgebra q ⊗[F] T) :=
    fun t => Algebra.algebraMap_eq_smul_one (A := CliffordAlgebra q ⊗[F] T) t
  have h2 : ∀ (t : T) {x : CliffordAlgebra q ⊗[F] T}, x ∈ vectors q T → t • x ∈ vectors q T :=
    fun t x hx => by
      have h := mul_mem_vectors hx t
      rwa [h1, mul_smul_comm, mul_one] at h
  rw [h1] at hs₀ hs₁ hc₀ hc₁
  rw [h1, h1, mul_smul_comm, mul_one, rotor_identity h01 hs₀ hs₁ hs hc₀ hc₁]
  exact sub_mem (add_mem (h2 _ hv) (h2 _ h₀)) (h2 _ h₁)

/-- Vectors are odd. -/
theorem involuteTensor_vectors {v : CliffordAlgebra q ⊗[F] T} (hv : v ∈ vectors q T) :
    involuteTensor q T v = -v := by
  obtain ⟨y, rfl⟩ := hv
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, neg_zero]
  | tmul x t =>
    rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, CliffordAlgebra.involute_ι,
      TensorProduct.neg_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, neg_add]

include h₀ h₁ h01 hs₀ hs₁ hs in
/-- The unit `α + w₀ w₁ β` lies in the special Clifford group. -/
theorem rotor_mem_spinUnits {α β : T} {n : Tˣ} (hn : α * α + β * β = n)
    {x : (CliffordAlgebra q ⊗[F] T)ˣ} (hx : (x : CliffordAlgebra q ⊗[F] T) =
      1 ⊗ₜ α + w₀ * w₁ * 1 ⊗ₜ β) : x ∈ spinUnits q T := by
  have hJ : w₀ * w₁ * (w₀ * w₁) = -1 := rotor_mul_self h01 hs₀ hs₁ hs
  let := Algebra.TensorProduct.rightAlgebra (R := F) (A := CliffordAlgebra q) (B := T)
  have h1 : ∀ t : T, (1 : CliffordAlgebra q) ⊗ₜ[F] t = t • (1 : CliffordAlgebra q ⊗[F] T) :=
    fun t => Algebra.algebraMap_eq_smul_one (A := CliffordAlgebra q ⊗[F] T) t
  have h2 : (x : CliffordAlgebra q ⊗[F] T) *
      ((1 ⊗ₜ α - w₀ * w₁ * 1 ⊗ₜ β) * 1 ⊗ₜ ((n⁻¹ : Tˣ) : T)) = 1 := by
    have h3 : (α • 1 + β • (w₀ * w₁)) * (α • 1 - β • (w₀ * w₁)) =
        (α * α + β * β) • (1 : CliffordAlgebra q ⊗[F] T) := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ]
      module
    rw [← mul_assoc, hx]
    simp only [h1, mul_smul_comm, mul_one]
    rw [h3, hn, smul_smul, Units.inv_mul, one_smul]
  have h3 : ((x⁻¹ : (CliffordAlgebra q ⊗[F] T)ˣ) : CliffordAlgebra q ⊗[F] T) =
      (1 ⊗ₜ α - w₀ * w₁ * 1 ⊗ₜ β) * 1 ⊗ₜ ((n⁻¹ : Tˣ) : T) :=
    (Units.eq_inv_of_mul_eq_one_left h2).symm
  refine ⟨?_, fun v hv => ⟨?_, ?_⟩⟩
  · rw [hx, map_add, map_mul, map_mul, involuteTensor_vectors h₀, involuteTensor_vectors h₁,
      neg_mul_neg, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  · rw [h3, hx, ← mul_assoc]
    exact mul_mem_vectors (rotor_conj h₀ h₁ h01 hs₀ hs₁ hs α β hv) _
  · have h4 := mul_mem_vectors (rotor_conj h₀ h₁ h01 hs₀ hs₁ hs α (-β) hv) ((n⁻¹ : Tˣ) : T)
    rw [tmul_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, ← hx, ← one_tmul_comm, ← mul_assoc,
      ← mul_assoc, one_tmul_comm] at h4
    rwa [h3]

end Rotor

section Functor

variable {F V : Type} [Field F] [CharZero F] [AddCommGroup V] [Module F V] (q : QuadraticForm F V)

/-- The special Clifford group as a set of elements of `C(q) ⊗ (F ⊗ R)`. -/
def spinPoints (R : CommAlgCat.{0} ℚ) : Submonoid (CliffordAlgebra q ⊗[F] (F ⊗[ℚ] R)) :=
  (spinUnits q (F ⊗[ℚ] R)).toSubmonoid.map (Units.coeHom _)

/-- Maps of algebras carry vectors to vectors. -/
theorem map_mem_vectors {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) :
    ∀ v ∈ vectors q (F ⊗[ℚ] R), (AlgebraFamily.restriction F (CliffordAlgebra q)).map f v ∈
      vectors q (F ⊗[ℚ] S) := by
  rintro _ ⟨y, rfl⟩
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | tmul x t => exact ι_tmul_mem_vectors x _
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

/-- Maps of algebras preserve the special Clifford group. -/
theorem map_mem_spinPoints {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) : ∀ x ∈ spinPoints q R,
    (AlgebraFamily.restriction F (CliffordAlgebra q)).map f x ∈ spinPoints q S := by
  rintro _ ⟨u, hu, rfl⟩
  set φ := (AlgebraFamily.restriction F (CliffordAlgebra q)).map f
  have h1 : ∀ x, φ (involuteTensor q (F ⊗[ℚ] R) x) = involuteTensor q (F ⊗[ℚ] S) (φ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul c t => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ (w w' : CliffordAlgebra q ⊗[F] (F ⊗[ℚ] R)),
      (∀ v ∈ vectors q (F ⊗[ℚ] R), w * v * w' ∈ vectors q (F ⊗[ℚ] R)) →
        ∀ v ∈ vectors q (F ⊗[ℚ] S), φ w * v * φ w' ∈ vectors q (F ⊗[ℚ] S) := fun w w' h =>
    conj_mem_vectors fun x => by
      have h3 := map_mem_vectors q f _ (h _ (ι_tmul_mem_vectors x 1))
      have h4 : φ (CliffordAlgebra.ι q x ⊗ₜ 1) = CliffordAlgebra.ι q x ⊗ₜ 1 := by
        change _ ⊗ₜ Algebra.TensorProduct.map (AlgHom.id F F) f.hom 1 = _
        rw [map_one]
        rfl
      rwa [map_mul, map_mul, h4] at h3
  refine ⟨Units.map (φ : _ →* _) u, ⟨?_, fun v hv => ⟨?_, ?_⟩⟩, rfl⟩
  · exact (h1 _).symm.trans (congrArg φ hu.1)
  · exact h2 _ _ (fun v hv => (hu.2 v hv).1) v hv
  · exact h2 _ _ (fun v hv => (hu.2 v hv).2) v hv

/-- The inverse of an element of the special Clifford group lies in it. -/
theorem spinPoints_inv (R : CommAlgCat.{0} ℚ) : ∀ x ∈ spinPoints q R,
    ∃ y ∈ spinPoints q R, x * y = 1 ∧ y * x = 1 := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨_, ⟨u⁻¹, (spinUnits q _).inv_mem hu, rfl⟩, u.mul_inv, u.inv_mul⟩

/-- The group `Res_{F/ℚ} GSpin(q)`. -/
def spinGroup : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  (AlgebraFamily.restriction F (CliffordAlgebra q)).groupFunctor (spinPoints q)
    (map_mem_spinPoints q)

/-- The points of `spinGroup`. -/
def spinGroupPoints (R : CommAlgCat.{0} ℚ) : (spinGroup q).obj R ≃* spinPoints q R :=
  (AlgebraFamily.restriction F (CliffordAlgebra q)).groupFunctorPoints (map_mem_spinPoints q)
    (spinPoints_inv q) R

variable {q} {w₀ w₁ : CliffordAlgebra q ⊗[F] (F ⊗[ℚ] ℝ)} (h₀ : w₀ ∈ vectors q (F ⊗[ℚ] ℝ))
  (h₁ : w₁ ∈ vectors q (F ⊗[ℚ] ℝ)) (h01 : w₀ * w₁ + w₁ * w₀ = 0) {s₀ s₁ : F ⊗[ℚ] ℝ}
  (hs₀ : w₀ * w₀ = 1 ⊗ₜ s₀) (hs₁ : w₁ * w₁ = 1 ⊗ₜ s₁) (hs : s₀ * s₁ = 1) {e : F ⊗[ℚ] ℝ}
  (he : e * e = e)

include he in
/-- An idempotent of `F ⊗ ℝ` is one of `C(q) ⊗ (F ⊗ ℝ)`. -/
theorem one_tmul_idempotent :
    (1 : CliffordAlgebra q) ⊗ₜ[F] e * 1 ⊗ₜ e = (1 : CliffordAlgebra q) ⊗ₜ[F] e := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, he]

include h₀ h₁ in
/-- The homomorphism `a + b i ↦ a + b w₀ w₁`, on the part cut out by an idempotent of `F ⊗ ℝ`, has
values in the special Clifford group. -/
theorem torusHom_mem_spinPoints (R : Type) [CommRing R] [Algebra ℚ R] [Algebra ℝ R]
    (u : (ℂ ⊗[ℝ] R)ˣ) :
    (AlgebraFamily.restriction F (CliffordAlgebra q)).torusHom R (w₀ * w₁)
      (rotor_mul_self h01 hs₀ hs₁ hs) (1 ⊗ₜ e) (one_tmul_idempotent he) (one_tmul_comm e _) u ∈
        spinPoints q (.of ℚ R) := by
  obtain ⟨a, b, n, hu, hn⟩ := exists_re_im_unit u
  set 𝒜 := AlgebraFamily.restriction F (CliffordAlgebra q) with h𝒜
  set φ : F ⊗[ℚ] ℝ →ₐ[F] F ⊗[ℚ] R :=
    Algebra.TensorProduct.map (AlgHom.id F F) (AlgebraFamily.realMap R).hom with hφ
  have h2 : ∀ t : F ⊗[ℚ] ℝ, 𝒜.map (AlgebraFamily.realMap R) (1 ⊗ₜ t) = 1 ⊗ₜ φ t := fun t => rfl
  have he1 : φ e * φ e = φ e := by rw [← map_mul, he]
  let r : (F ⊗[ℚ] R)ˣ := Units.map (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] F ⊗[ℚ] R) n
  refine ⟨(𝒜.torusHom R (w₀ * w₁) (rotor_mul_self h01 hs₀ hs₁ hs) (1 ⊗ₜ e)
    (one_tmul_idempotent he) (one_tmul_comm e _)).toHomUnits u, ?_, rfl⟩
  refine rotor_mem_spinUnits (map_mem_vectors q (AlgebraFamily.realMap R) _ h₀)
    (map_mem_vectors q (AlgebraFamily.realMap R) _ h₁) (s₀ := φ s₀) (s₁ := φ s₁)
    (α := 1 ⊗ₜ a * φ e + (1 - φ e)) (β := 1 ⊗ₜ b * φ e) (n := partUnit r (φ e) he1)
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← map_mul, ← map_mul, ← map_add, h01, map_zero]
  · rw [← map_mul, hs₀]; rfl
  · rw [← map_mul, hs₁]; rfl
  · rw [← map_mul, hs, map_one]
  · have hr : (r : F ⊗[ℚ] R) = 1 ⊗ₜ a * 1 ⊗ₜ a + 1 ⊗ₜ b * 1 ⊗ₜ b := by
      change (1 : F) ⊗ₜ[ℚ] (n : R) = _
      rw [← hn, tmul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one]
    change _ = (r : F ⊗[ℚ] R) * φ e + (1 - φ e)
    rw [hr]
    linear_combination (((1 : F) ⊗ₜ[ℚ] a * 1 ⊗ₜ a + 1 ⊗ₜ b * 1 ⊗ₜ b) - 2 * 1 ⊗ₜ a + 1) * he1
  · change 𝒜.torusHom R (w₀ * w₁) _ (1 ⊗ₜ e) _ _ u = _
    have h3 : ∀ t : R, 𝒜.scalar (.of ℚ R) t = (1 : CliffordAlgebra q) ⊗ₜ[F] ((1 : F) ⊗ₜ[ℚ] t) :=
      fun t => rfl
    have h4 : ∀ J : CliffordAlgebra q ⊗[F] (F ⊗[ℚ] R),
        (1 ⊗ₜ (1 ⊗ₜ a) + J * 1 ⊗ₜ (1 ⊗ₜ 0) + (1 ⊗ₜ (1 ⊗ₜ 0) + J * 1 ⊗ₜ (1 ⊗ₜ b))) * 1 ⊗ₜ φ e +
          (1 - 1 ⊗ₜ φ e) = 1 ⊗ₜ (1 ⊗ₜ a * φ e + (1 - φ e)) + J * 1 ⊗ₜ (1 ⊗ₜ b * φ e) := fun J => by
      have h5 : ∀ t : F ⊗[ℚ] R, (1 : CliffordAlgebra q) ⊗ₜ[F] (t * φ e) = 1 ⊗ₜ t * 1 ⊗ₜ φ e :=
        fun t => by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [tmul_add, tmul_sub, ← Algebra.TensorProduct.one_def, h5, h5]
      simp only [tmul_zero, mul_zero, add_zero, zero_add, add_mul, mul_assoc]
      abel
    rw [AlgebraFamily.torusHom_apply, hu, map_add, AlgebraFamily.complexHom_tmul,
      AlgebraFamily.complexHom_tmul, h2]
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, map_one, map_zero,
      zero_mul, one_mul, h3]
    exact (h4 _).trans (by rw [map_mul])

/-- The homomorphism `h : 𝕊 → G_ℝ` into the special Clifford group with `h(a + b i) = a + b w₀ w₁`
on the part cut out by the idempotent `e` of `F ⊗ ℝ`, and `h = 1` on the other part. -/
def spinHom : ShimuraDatum.DeligneHom (spinGroup q) :=
  (AlgebraFamily.restriction F (CliffordAlgebra q)).deligneHom (w₀ * w₁)
    (rotor_mul_self h01 hs₀ hs₁ hs) (1 ⊗ₜ e) (one_tmul_idempotent he) (one_tmul_comm e _)
    (map_mem_spinPoints q) (torusHom_mem_spinPoints h₀ h₁ h01 hs₀ hs₁ hs he)

/-- `spinHom` on real points. -/
theorem spinGroupPoints_spinHom (z : ℂˣ) :
    (spinGroupPoints q (.of ℚ ℝ) ((spinHom h₀ h₁ h01 hs₀ hs₁ hs he).toFun z) :
      CliffordAlgebra q ⊗[F] (F ⊗[ℚ] ℝ)) =
        (1 ⊗ₜ (1 ⊗ₜ (z : ℂ).re) + w₀ * w₁ * 1 ⊗ₜ (1 ⊗ₜ (z : ℂ).im)) * 1 ⊗ₜ e + (1 - 1 ⊗ₜ e) :=
  (AlgebraFamily.restriction F (CliffordAlgebra q)).coe_deligneHom_toFun (w₀ * w₁)
    (rotor_mul_self h01 hs₀ hs₁ hs) (1 ⊗ₜ e) (one_tmul_idempotent he) (one_tmul_comm e _)
    (map_mem_spinPoints q) (torusHom_mem_spinPoints h₀ h₁ h01 hs₀ hs₁ hs he) z

end Functor

end ComplementaryLemmas.ShimuraClassical
