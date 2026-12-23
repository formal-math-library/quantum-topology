import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.BrauerClass

universe u v w

open scoped TensorProduct

namespace Algebra.SuperOpposite

section CommRing

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

local notation "π₁" => GradedAlgebra.proj 𝒜 1

/-- The identity of the `k`-module `A`, read as a map into `Aˢᵒᵖ`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
def toSuperOpposite : A ≃ₗ[k] SuperOpposite 𝒜 :=
  LinearEquiv.refl k A

/-- In `Aˢᵒᵖ` the product of `a` and `b` is `superMul a b`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem toSuperOpposite_mul (a b : A) :
    toSuperOpposite 𝒜 a * toSuperOpposite 𝒜 b = toSuperOpposite 𝒜 (superMul 𝒜 a b) :=
  rfl

/-- The unit of `Aˢᵒᵖ` is that of `A`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem toSuperOpposite_one : toSuperOpposite 𝒜 (1 : A) = 1 :=
  rfl

/-- The scalars of `Aˢᵒᵖ` are those of `A`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem algebraMap_eq (r : k) :
    algebraMap k (SuperOpposite 𝒜) r = toSuperOpposite 𝒜 (algebraMap k A r) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
    toSuperOpposite_one]

/-- On homogeneous elements, `a ∘ b = (−1)^{|a||b|} b a`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem superMul_of_mem {i j : ZMod 2} {a b : A} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) :
    superMul 𝒜 a b = ((-1 : k) ^ (i.val * j.val)) • (b * a) := by
  rw [superMul, proj_of_mem 𝒜 ha, proj_of_mem 𝒜 hb]
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i <;>
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
  · simp
  · simp
  · simp
  · rw [if_pos rfl, if_pos rfl, show ((1 : ZMod 2).val * (1 : ZMod 2).val) = 1 from rfl,
      pow_one, neg_one_smul, two_nsmul]
    abel

/-- The linear map `A ⊗ A → Aˢᵒᵖ ⊗ Aˢᵒᵖ`, `x ⊗ y ↦ y ⊗ x − 2 y₁ ⊗ x₁` (`x₁` the odd component):
the flip of `t − 2 t₁₁`. It carries a separability idempotent of `A` to one of `Aˢᵒᵖ`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def sepMap : A ⊗[k] A →ₗ[k] SuperOpposite 𝒜 ⊗[k] SuperOpposite 𝒜 :=
  _root_.TensorProduct.map (toSuperOpposite 𝒜).toLinearMap (toSuperOpposite 𝒜).toLinearMap ∘ₗ
    (_root_.TensorProduct.comm k A A).toLinearMap ∘ₗ
      (LinearMap.id - (2 : ℕ) • _root_.TensorProduct.map π₁ π₁)

/-- `sepMap (x ⊗ y) = y ⊗ x − 2 y₁ ⊗ x₁`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem sepMap_tmul (x y : A) :
    sepMap 𝒜 (x ⊗ₜ[k] y) = toSuperOpposite 𝒜 y ⊗ₜ[k] toSuperOpposite 𝒜 x -
      (2 : ℕ) • (toSuperOpposite 𝒜 (π₁ y) ⊗ₜ[k] toSuperOpposite 𝒜 (π₁ x)) := by
  simp only [sepMap, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_sub, map_nsmul, _root_.TensorProduct.map_tmul,
    _root_.TensorProduct.comm_tmul, LinearEquiv.coe_coe]

/-- The multiplication of `Aˢᵒᵖ` after `sepMap` is the multiplication of `A`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem mul'_sepMap (t : A ⊗[k] A) :
    LinearMap.mul' k (SuperOpposite 𝒜) (sepMap 𝒜 t) = toSuperOpposite 𝒜 (LinearMap.mul' k A t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [sepMap_tmul, map_sub, map_nsmul, LinearMap.mul'_apply, LinearMap.mul'_apply,
      LinearMap.mul'_apply, toSuperOpposite_mul, toSuperOpposite_mul, ← map_nsmul, ← map_sub]
    congr 1
    simp only [superMul, proj_one_proj_one]
    abel
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-- For even `a`: `(a ⊗ 1) · sepMap t = sepMap (t · (1 ⊗ a))`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tmul_one_mul_sepMap_of_even {a : A} (ha : a ∈ 𝒜 0) (t : A ⊗[k] A) :
    (toSuperOpposite 𝒜 a ⊗ₜ[k] (1 : SuperOpposite 𝒜)) * sepMap 𝒜 t =
      sepMap 𝒜 (t * ((1 : A) ⊗ₜ[k] a)) := by
  have ha1 : π₁ a = 0 := by rw [proj_of_mem 𝒜 ha, if_neg (by decide)]
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, mul_zero, zero_mul, map_zero]
  | tmul x y =>
    have h1 : superMul 𝒜 a y = y * a := by
      simp only [superMul, ha1, mul_zero, smul_zero, sub_zero]
    have h2 : superMul 𝒜 a (π₁ y) = π₁ (y * a) := by
      simp only [superMul, proj_one_mul, ha1, mul_zero, smul_zero, sub_zero, zero_add]
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, sepMap_tmul, sepMap_tmul, mul_sub,
      mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, one_mul, toSuperOpposite_mul, toSuperOpposite_mul, h1, h2]
  | add s t hs ht => rw [map_add, mul_add, hs, ht, add_mul, map_add]

/-- For even `a`: `sepMap t · (1 ⊗ a) = sepMap ((a ⊗ 1) · t)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem sepMap_mul_one_tmul_of_even {a : A} (ha : a ∈ 𝒜 0) (t : A ⊗[k] A) :
    sepMap 𝒜 t * ((1 : SuperOpposite 𝒜) ⊗ₜ[k] toSuperOpposite 𝒜 a) =
      sepMap 𝒜 ((a ⊗ₜ[k] (1 : A)) * t) := by
  have ha1 : π₁ a = 0 := by rw [proj_of_mem 𝒜 ha, if_neg (by decide)]
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, mul_zero, map_zero]
  | tmul x y =>
    have h1 : superMul 𝒜 x a = a * x := by
      simp only [superMul, ha1, zero_mul, smul_zero, sub_zero]
    have h2 : superMul 𝒜 (π₁ x) a = π₁ (a * x) := by
      simp only [superMul, proj_one_mul, ha1, zero_mul, smul_zero, sub_zero, add_zero]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, sepMap_tmul, sepMap_tmul, sub_mul,
      smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, mul_one, toSuperOpposite_mul, toSuperOpposite_mul, h1, h2]
  | add s t hs ht => rw [map_add, add_mul, hs, ht, mul_add, map_add]

/-- The linear map `A ⊗ A → Aˢᵒᵖ ⊗ Aˢᵒᵖ`, `x ⊗ y ↦ y ⊗ x − 2 y₀ ⊗ x₀` (`x₀` the even component):
the flip of `t − 2 t₀₀`. Through it, left and right multiplication by an odd element of `Aˢᵒᵖ`
on `sepMap t` are compared.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def sepMapOdd : A ⊗[k] A →ₗ[k] SuperOpposite 𝒜 ⊗[k] SuperOpposite 𝒜 :=
  _root_.TensorProduct.map (toSuperOpposite 𝒜).toLinearMap (toSuperOpposite 𝒜).toLinearMap ∘ₗ
    (_root_.TensorProduct.comm k A A).toLinearMap ∘ₗ
      (LinearMap.id - (2 : ℕ) • _root_.TensorProduct.map (LinearMap.id - π₁) (LinearMap.id - π₁))

/-- `sepMapOdd (x ⊗ y) = y ⊗ x − 2 (y − y₁) ⊗ (x − x₁)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem sepMapOdd_tmul (x y : A) :
    sepMapOdd 𝒜 (x ⊗ₜ[k] y) = toSuperOpposite 𝒜 y ⊗ₜ[k] toSuperOpposite 𝒜 x -
      (2 : ℕ) • (toSuperOpposite 𝒜 (y - π₁ y) ⊗ₜ[k] toSuperOpposite 𝒜 (x - π₁ x)) := by
  simp only [sepMapOdd, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_sub, map_nsmul, _root_.TensorProduct.map_tmul,
    _root_.TensorProduct.comm_tmul, LinearEquiv.coe_coe]

/-- For odd `a`: `(a ⊗ 1) · sepMap t = sepMapOdd (t · (1 ⊗ a))`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tmul_one_mul_sepMap_of_odd {a : A} (ha : a ∈ 𝒜 1) (t : A ⊗[k] A) :
    (toSuperOpposite 𝒜 a ⊗ₜ[k] (1 : SuperOpposite 𝒜)) * sepMap 𝒜 t =
      sepMapOdd 𝒜 (t * ((1 : A) ⊗ₜ[k] a)) := by
  have ha1 : π₁ a = a := by rw [proj_of_mem 𝒜 ha, if_pos rfl]
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, mul_zero, zero_mul, map_zero]
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, sepMap_tmul, sepMapOdd_tmul, mul_sub,
      mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, one_mul, toSuperOpposite_mul, toSuperOpposite_mul]
    simp only [superMul, proj_one_mul, proj_one_proj_one, ha1, sub_self, mul_zero, add_zero,
      sub_mul, two_nsmul, map_sub, map_add, _root_.TensorProduct.sub_tmul,
      _root_.TensorProduct.tmul_sub, _root_.TensorProduct.add_tmul]
    abel
  | add s t hs ht => rw [map_add, mul_add, hs, ht, add_mul, map_add]

/-- For odd `a`: `sepMap t · (1 ⊗ a) = sepMapOdd ((a ⊗ 1) · t)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem sepMap_mul_one_tmul_of_odd {a : A} (ha : a ∈ 𝒜 1) (t : A ⊗[k] A) :
    sepMap 𝒜 t * ((1 : SuperOpposite 𝒜) ⊗ₜ[k] toSuperOpposite 𝒜 a) =
      sepMapOdd 𝒜 ((a ⊗ₜ[k] (1 : A)) * t) := by
  have ha1 : π₁ a = a := by rw [proj_of_mem 𝒜 ha, if_pos rfl]
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, mul_zero, map_zero]
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, sepMap_tmul, sepMapOdd_tmul, sub_mul,
      smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, mul_one, toSuperOpposite_mul, toSuperOpposite_mul]
    simp only [superMul, proj_one_mul, proj_one_proj_one, ha1, sub_self, zero_mul, zero_add,
      mul_sub, two_nsmul, map_sub, map_add, _root_.TensorProduct.sub_tmul,
      _root_.TensorProduct.tmul_sub, _root_.TensorProduct.tmul_add]
    abel
  | add s t hs ht => rw [map_add, add_mul, hs, ht, mul_add, map_add]

end CommRing

section Field

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

/-- A separable superalgebra has a separable super-opposite: `sepMap` carries a separability
idempotent of `A` to one of `Aˢᵒᵖ`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isMultifusion (h : IsMultifusion k A) : IsMultifusion k (SuperOpposite 𝒜) := by
  obtain ⟨e, hc, hm⟩ := h
  have hc' : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w) := hc
  refine ⟨sepMap 𝒜 e, fun w => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a : A, toSuperOpposite 𝒜 a = w :=
      ⟨(toSuperOpposite 𝒜).symm w, LinearEquiv.apply_symm_apply _ w⟩
    have h0 : GradedAlgebra.proj 𝒜 0 a ∈ 𝒜 0 := SetLike.coe_mem _
    have h1 : GradedAlgebra.proj 𝒜 1 a ∈ 𝒜 1 := SetLike.coe_mem _
    rw [← proj_zero_add_proj_one 𝒜 a, map_add, _root_.TensorProduct.add_tmul,
      _root_.TensorProduct.tmul_add, add_mul, mul_add, tmul_one_mul_sepMap_of_even 𝒜 h0,
      ← hc', ← sepMap_mul_one_tmul_of_even 𝒜 h0, tmul_one_mul_sepMap_of_odd 𝒜 h1, ← hc',
      ← sepMap_mul_one_tmul_of_odd 𝒜 h1]
  · rw [mul'_sepMap, hm, toSuperOpposite_one]

/-- An element supercentral of parity `i` in `Aˢᵒᵖ` is supercentral of parity `i` in `A`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isSupercentral_of_superOpposite {i : ZMod 2} {z : A}
    (hz : IsSupercentral (grading 𝒜) i (toSuperOpposite 𝒜 z)) : IsSupercentral 𝒜 i z := by
  have hz1 : z ∈ 𝒜 i := hz.1
  refine ⟨hz1, fun j a ha => ?_⟩
  have h := hz.2 j (toSuperOpposite 𝒜 a) ha
  rw [toSuperOpposite_mul, toSuperOpposite_mul, ← map_smul] at h
  have h' := (toSuperOpposite 𝒜).injective h
  rw [superMul_of_mem 𝒜 hz1 ha, superMul_of_mem 𝒜 ha hz1, smul_smul, mul_comm j.val i.val,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h'
  exact h'.symm

/-- An element supercentral of parity `i` in `A` is supercentral of parity `i` in `Aˢᵒᵖ`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isSupercentral_superOpposite {i : ZMod 2} {z : A} (hz : IsSupercentral 𝒜 i z) :
    IsSupercentral (grading 𝒜) i (toSuperOpposite 𝒜 z) := by
  refine ⟨hz.1, fun j a ha => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b : A, toSuperOpposite 𝒜 b = a :=
    ⟨(toSuperOpposite 𝒜).symm a, LinearEquiv.apply_symm_apply _ a⟩
  have hb : b ∈ 𝒜 j := ha
  have hs : ((-1 : k) ^ (i.val * j.val)) * (-1) ^ (i.val * j.val) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [toSuperOpposite_mul, toSuperOpposite_mul, ← map_smul, superMul_of_mem 𝒜 hz.1 hb,
    superMul_of_mem 𝒜 hb hz.1, hz.2 j b hb, mul_comm j.val i.val, smul_smul, smul_smul, hs,
    one_mul]

/-- The supercentral elements of parity `i` of `A` and of `Aˢᵒᵖ` agree.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isSupercentral_superOpposite_iff {i : ZMod 2} {z : A} :
    IsSupercentral (grading 𝒜) i (toSuperOpposite 𝒜 z) ↔ IsSupercentral 𝒜 i z :=
  ⟨isSupercentral_of_superOpposite 𝒜, isSupercentral_superOpposite 𝒜⟩

/-- A superalgebra with trivial supercentre has a super-opposite with trivial supercentre.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem hasTrivialSupercenter (h : HasTrivialSupercenter 𝒜) :
    HasTrivialSupercenter (grading 𝒜) := by
  refine ⟨fun r s hrs => h.1 ?_, fun i z hz => ?_⟩
  · rw [algebraMap_eq, algebraMap_eq] at hrs
    exact (toSuperOpposite 𝒜).injective hrs
  · obtain ⟨r, hr⟩ := h.2 i ((toSuperOpposite 𝒜).symm z)
      (isSupercentral_of_superOpposite 𝒜 (by rwa [LinearEquiv.apply_symm_apply]))
    exact ⟨r, by rw [algebraMap_eq, hr, LinearEquiv.apply_symm_apply]⟩

/-- The super-opposite of a fermionic `(0+1)`-dimensional order (a central simple superalgebra)
is again one.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isFermionicTopologicalOrder (h : IsFermionicTopologicalOrder k 𝒜) :
    IsFermionicTopologicalOrder k (grading 𝒜) :=
  ⟨isMultifusion 𝒜 h.1, hasTrivialSupercenter 𝒜 h.2⟩

end Field

end Algebra.SuperOpposite

namespace Algebra

section EvenIdempotent

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

local notation "π₁" => GradedAlgebra.proj 𝒜 1

/-- The even part `t₀₀ + t₁₁` of `t ∈ A ⊗ A`, for the parity of both factors.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def tensorEvenPart : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  _root_.TensorProduct.map (LinearMap.id - π₁) (LinearMap.id - π₁) +
    _root_.TensorProduct.map π₁ π₁

/-- The odd part `t₀₁ + t₁₀` of `t ∈ A ⊗ A`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def tensorOddPart : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  _root_.TensorProduct.map (LinearMap.id - π₁) π₁ +
    _root_.TensorProduct.map π₁ (LinearMap.id - π₁)

/-- `tensorEvenPart (x ⊗ y) = x₀ ⊗ y₀ + x₁ ⊗ y₁`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tensorEvenPart_tmul (x y : A) :
    tensorEvenPart 𝒜 (x ⊗ₜ[k] y) = (x - π₁ x) ⊗ₜ[k] (y - π₁ y) + π₁ x ⊗ₜ[k] π₁ y := by
  simp only [tensorEvenPart, LinearMap.add_apply, _root_.TensorProduct.map_tmul,
    LinearMap.sub_apply, LinearMap.id_apply]

/-- `tensorOddPart (x ⊗ y) = x₀ ⊗ y₁ + x₁ ⊗ y₀`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tensorOddPart_tmul (x y : A) :
    tensorOddPart 𝒜 (x ⊗ₜ[k] y) = (x - π₁ x) ⊗ₜ[k] π₁ y + π₁ x ⊗ₜ[k] (y - π₁ y) := by
  simp only [tensorOddPart, LinearMap.add_apply, _root_.TensorProduct.map_tmul,
    LinearMap.sub_apply, LinearMap.id_apply]

/-- The even and odd parts add up to `t`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tensorEvenPart_add_tensorOddPart (t : A ⊗[k] A) :
    tensorEvenPart 𝒜 t + tensorOddPart 𝒜 t = t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, add_zero]
  | tmul x y =>
    rw [tensorEvenPart_tmul, tensorOddPart_tmul]
    simp only [_root_.TensorProduct.sub_tmul, _root_.TensorProduct.tmul_sub]
    abel
  | add s t hs ht => rw [map_add, map_add, add_add_add_comm, hs, ht]

/-- The even part is idempotent.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tensorEvenPart_tensorEvenPart (t : A ⊗[k] A) :
    tensorEvenPart 𝒜 (tensorEvenPart 𝒜 t) = tensorEvenPart 𝒜 t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x y =>
    rw [tensorEvenPart_tmul, map_add, tensorEvenPart_tmul, tensorEvenPart_tmul]
    simp only [map_sub, SuperOpposite.proj_one_proj_one, sub_self, sub_zero,
      _root_.TensorProduct.tmul_zero, add_zero, zero_add]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- The product of the even part of `t` is even.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem proj_one_mul'_tensorEvenPart (t : A ⊗[k] A) :
    π₁ (LinearMap.mul' k A (tensorEvenPart 𝒜 t)) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul x y =>
    rw [tensorEvenPart_tmul, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, map_add,
      SuperOpposite.proj_one_mul, SuperOpposite.proj_one_mul]
    simp only [map_sub, SuperOpposite.proj_one_proj_one, sub_self, mul_zero, zero_mul,
      add_zero]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, add_zero]

/-- The product of the odd part of `t` is odd.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem proj_one_mul'_tensorOddPart (t : A ⊗[k] A) :
    π₁ (LinearMap.mul' k A (tensorOddPart 𝒜 t)) = LinearMap.mul' k A (tensorOddPart 𝒜 t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul x y =>
    rw [tensorOddPart_tmul, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, map_add,
      SuperOpposite.proj_one_mul, SuperOpposite.proj_one_mul]
    simp only [map_sub, SuperOpposite.proj_one_proj_one, sub_self, sub_zero, mul_zero,
      add_zero, zero_add]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- For even `w`, left multiplication by `w ⊗ 1` commutes with the even part.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tmul_one_mul_tensorEvenPart_of_even {w : A} (hw : w ∈ 𝒜 0) (t : A ⊗[k] A) :
    (w ⊗ₜ[k] (1 : A)) * tensorEvenPart 𝒜 t = tensorEvenPart 𝒜 ((w ⊗ₜ[k] (1 : A)) * t) := by
  have hw1 : π₁ w = 0 := by rw [SuperOpposite.proj_of_mem 𝒜 hw, if_neg (by decide)]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, tensorEvenPart_tmul, tensorEvenPart_tmul,
      mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, one_mul]
    simp only [SuperOpposite.proj_one_mul, hw1, sub_zero, zero_mul, add_zero, mul_sub]
  | add s t hs ht => rw [map_add, mul_add, hs, ht, mul_add, map_add]

/-- For even `w`, right multiplication by `1 ⊗ w` commutes with the even part.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tensorEvenPart_mul_one_tmul_of_even {w : A} (hw : w ∈ 𝒜 0) (t : A ⊗[k] A) :
    tensorEvenPart 𝒜 t * ((1 : A) ⊗ₜ[k] w) = tensorEvenPart 𝒜 (t * ((1 : A) ⊗ₜ[k] w)) := by
  have hw1 : π₁ w = 0 := by rw [SuperOpposite.proj_of_mem 𝒜 hw, if_neg (by decide)]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, tensorEvenPart_tmul, tensorEvenPart_tmul,
      add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, mul_one]
    simp only [SuperOpposite.proj_one_mul, hw1, sub_zero, mul_zero, zero_add, sub_mul]
  | add s t hs ht => rw [map_add, add_mul, hs, ht, add_mul, map_add]

/-- For odd `w`, left multiplication by `w ⊗ 1` carries the even part to the odd part.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tmul_one_mul_tensorEvenPart_of_odd {w : A} (hw : w ∈ 𝒜 1) (t : A ⊗[k] A) :
    (w ⊗ₜ[k] (1 : A)) * tensorEvenPart 𝒜 t = tensorOddPart 𝒜 ((w ⊗ₜ[k] (1 : A)) * t) := by
  have hw1 : π₁ w = w := by rw [SuperOpposite.proj_of_mem 𝒜 hw, if_pos rfl]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, tensorEvenPart_tmul, tensorOddPart_tmul,
      mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, one_mul]
    simp only [SuperOpposite.proj_one_mul, hw1, sub_self, zero_mul, zero_add, mul_sub,
      _root_.TensorProduct.sub_tmul, _root_.TensorProduct.tmul_sub]
    abel
  | add s t hs ht => rw [map_add, mul_add, hs, ht, mul_add, map_add]

/-- For odd `w`, right multiplication by `1 ⊗ w` carries the even part to the odd part.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tensorEvenPart_mul_one_tmul_of_odd {w : A} (hw : w ∈ 𝒜 1) (t : A ⊗[k] A) :
    tensorEvenPart 𝒜 t * ((1 : A) ⊗ₜ[k] w) = tensorOddPart 𝒜 (t * ((1 : A) ⊗ₜ[k] w)) := by
  have hw1 : π₁ w = w := by rw [SuperOpposite.proj_of_mem 𝒜 hw, if_pos rfl]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, tensorEvenPart_tmul, tensorOddPart_tmul,
      add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, mul_one]
    simp only [SuperOpposite.proj_one_mul, hw1, sub_self, mul_zero, add_zero, sub_mul,
      _root_.TensorProduct.sub_tmul, _root_.TensorProduct.tmul_sub]
    abel
  | add s t hs ht => rw [map_add, add_mul, hs, ht, add_mul, map_add]

end EvenIdempotent

/-- A separable superalgebra has an *even* separability idempotent: the even part
`e₀₀ + e₁₁` of any separability idempotent `e` is one. No division by `2` is used.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem exists_even_separabilityIdempotent {k : Type u} [Field k] {A : Type v} [Ring A]
    [Algebra k A] (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜] (h : IsMultifusion k A) :
    ∃ e : A ⊗[k] A, Algebra.TensorProduct.IsBimoduleCentral e ∧ LinearMap.mul' k A e = 1 ∧
      tensorEvenPart 𝒜 e = e := by
  obtain ⟨e, hc, hm⟩ := h
  have hc' : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w) := hc
  refine ⟨tensorEvenPart 𝒜 e, fun w => ?_, ?_, tensorEvenPart_tensorEvenPart 𝒜 e⟩
  · have h0 : GradedAlgebra.proj 𝒜 0 w ∈ 𝒜 0 := SetLike.coe_mem _
    have h1 : GradedAlgebra.proj 𝒜 1 w ∈ 𝒜 1 := SetLike.coe_mem _
    rw [← SuperOpposite.proj_zero_add_proj_one 𝒜 w, _root_.TensorProduct.add_tmul,
      _root_.TensorProduct.tmul_add, add_mul, mul_add, tmul_one_mul_tensorEvenPart_of_even 𝒜 h0,
      hc', ← tensorEvenPart_mul_one_tmul_of_even 𝒜 h0, tmul_one_mul_tensorEvenPart_of_odd 𝒜 h1,
      hc', ← tensorEvenPart_mul_one_tmul_of_odd 𝒜 h1]
  · have hsum : LinearMap.mul' k A (tensorEvenPart 𝒜 e) +
        LinearMap.mul' k A (tensorOddPart 𝒜 e) = 1 := by
      rw [← map_add, tensorEvenPart_add_tensorOddPart, hm]
    have hodd : LinearMap.mul' k A (tensorOddPart 𝒜 e) = 0 := by
      have h' := congrArg (GradedAlgebra.proj 𝒜 1) hsum
      rwa [map_add, proj_one_mul'_tensorEvenPart, proj_one_mul'_tensorOddPart, zero_add,
        SuperOpposite.proj_one_one] at h'
    rwa [hodd, add_zero] at hsum

end Algebra

namespace GradedTensorProduct

section Separable

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  {B : Type w} [Ring B] [Algebra k B]
  (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

local notation "πA" => GradedAlgebra.proj 𝒜 1
local notation "πB" => GradedAlgebra.proj ℬ 1

/-- The product of two pure tensors of `A ⊗̂ B` with the Koszul sign written out:
`(x ⊗ u)(y ⊗ v) = xy ⊗ uv − 2 x y₁ ⊗ u₁ v`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tmul_mul_tmul_eq (x y : A) (u v : B) :
    (x ᵍ⊗ₜ[k] u : 𝒜 ᵍ⊗[k] ℬ) * (y ᵍ⊗ₜ[k] v) =
      (x * y) ᵍ⊗ₜ[k] (u * v) - (2 : ℕ) • ((x * πA y) ᵍ⊗ₜ[k] (πB u * v)) := by
  have hy := Algebra.SuperOpposite.proj_zero_add_proj_one 𝒜 y
  have hu := Algebra.SuperOpposite.proj_zero_add_proj_one ℬ u
  simp only [GradedAlgebra.proj_apply] at hy hu ⊢
  set y₀ := (DirectSum.decompose 𝒜 y 0)
  set y₁ := (DirectSum.decompose 𝒜 y 1)
  set u₀ := (DirectSum.decompose ℬ u 0)
  set u₁ := (DirectSum.decompose ℬ u 1)
  rw [← hy, ← hu]
  simp only [GradedTensorProduct.tmul, TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
    add_mul, mul_add]
  rw [tmul_coe_mul_coe_tmul, tmul_coe_mul_coe_tmul, tmul_coe_mul_coe_tmul, tmul_coe_mul_coe_tmul]
  simp only [mul_zero, mul_one, uzpow_zero, uzpow_one, one_smul, Units.neg_smul, two_nsmul,
    GradedTensorProduct.tmul]
  abel

/-- The linear map `(A ⊗ A) ⊗ (B ⊗ B) → (A ⊗̂ B) ⊗ (A ⊗̂ B)`,
`(x ⊗ y) ⊗ (u ⊗ v) ↦ (x ⊗ u) ⊗ (y ⊗ v) − 2 (x ⊗ u₁) ⊗ (y₁ ⊗ v)`: the Koszul sign
`(−1)^{|u||y|}` of the middle interchange. It carries `e ⊗ f`, for even separability idempotents
`e`, `f` of `A`, `B`, to a separability idempotent of `A ⊗̂ B`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def sepTensor :
    (A ⊗[k] A) ⊗[k] (B ⊗[k] B) →ₗ[k] (𝒜 ᵍ⊗[k] ℬ) ⊗[k] (𝒜 ᵍ⊗[k] ℬ) :=
  TensorProduct.map (GradedTensorProduct.of k 𝒜 ℬ).toLinearMap
      (GradedTensorProduct.of k 𝒜 ℬ).toLinearMap ∘ₗ
    (TensorProduct.tensorTensorTensorComm k A A B B).toLinearMap ∘ₗ
      (LinearMap.id - (2 : ℕ) • TensorProduct.map (TensorProduct.map LinearMap.id πA)
        (TensorProduct.map πB LinearMap.id))

/-- `sepTensor ((x ⊗ y) ⊗ (u ⊗ v)) = (x ⊗ u) ⊗ (y ⊗ v) − 2 (x ⊗ u₁) ⊗ (y₁ ⊗ v)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem sepTensor_tmul (x y : A) (u v : B) :
    sepTensor 𝒜 ℬ ((x ⊗ₜ[k] y) ⊗ₜ[k] (u ⊗ₜ[k] v)) =
      (x ᵍ⊗ₜ[k] u : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] (y ᵍ⊗ₜ[k] v : 𝒜 ᵍ⊗[k] ℬ) -
        (2 : ℕ) • ((x ᵍ⊗ₜ[k] πB u : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] (πA y ᵍ⊗ₜ[k] v : 𝒜 ᵍ⊗[k] ℬ)) := by
  simp only [sepTensor, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_sub, TensorProduct.map_tmul,
    TensorProduct.tensorTensorTensorComm_tmul, LinearEquiv.coe_coe]
  rfl

/-- The product of `A ⊗̂ B` after `sepTensor` is the product of `A` tensored with that of `B`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem mul'_sepTensor (T : (A ⊗[k] A) ⊗[k] (B ⊗[k] B)) :
    LinearMap.mul' k (𝒜 ᵍ⊗[k] ℬ) (sepTensor 𝒜 ℬ T) =
      GradedTensorProduct.of k 𝒜 ℬ
        (TensorProduct.map (LinearMap.mul' k A) (LinearMap.mul' k B) T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add S T hS hT => simp only [map_add, hS, hT]
  | tmul s t =>
    induction s using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add s₁ s₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | tmul x y =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add t₁ t₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | tmul u v =>
        rw [sepTensor_tmul, map_sub, map_nsmul, LinearMap.mul'_apply, LinearMap.mul'_apply,
          tmul_mul_tmul_eq, tmul_mul_tmul_eq, TensorProduct.map_tmul, LinearMap.mul'_apply,
          LinearMap.mul'_apply]
        simp only [Algebra.SuperOpposite.proj_one_proj_one, two_nsmul, GradedTensorProduct.tmul]
        abel

/-- Left multiplication by `a ⊗ 1` passes into the first factor.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem left_mul_sepTensor (a : A) (s : A ⊗[k] A) (t : B ⊗[k] B) :
    ((a ᵍ⊗ₜ[k] (1 : B) : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] (1 : 𝒜 ᵍ⊗[k] ℬ)) * sepTensor 𝒜 ℬ (s ⊗ₜ[k] t) =
      sepTensor 𝒜 ℬ (((a ⊗ₜ[k] (1 : A)) * s) ⊗ₜ[k] t) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, mul_zero]
  | add s₁ s₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, mul_add, h₁, h₂]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, mul_zero]
    | add t₁ t₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, mul_add, h₁, h₂]
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, sepTensor_tmul, sepTensor_tmul]
      simp only [mul_sub, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        tmul_mul_tmul_eq]
      simp only [Algebra.SuperOpposite.proj_one_one, zero_mul, sub_zero, two_nsmul,
        GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero, smul_zero]

/-- Right multiplication by `1 ⊗ b` passes into the second factor.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem sepTensor_mul_right (b : B) (s : A ⊗[k] A) (t : B ⊗[k] B) :
    sepTensor 𝒜 ℬ (s ⊗ₜ[k] t) * ((1 : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] ((1 : A) ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ)) =
      sepTensor 𝒜 ℬ (s ⊗ₜ[k] (t * ((1 : B) ⊗ₜ[k] b))) := by
  induction s using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, zero_mul]
  | add s₁ s₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, add_mul, h₁, h₂]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, zero_mul]
    | add t₁ t₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, add_mul, h₁, h₂]
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, sepTensor_tmul, sepTensor_tmul]
      simp only [sub_mul, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        tmul_mul_tmul_eq]
      simp only [Algebra.SuperOpposite.proj_one_one, mul_zero, sub_zero, two_nsmul,
        GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero, smul_zero]

/-- Right multiplication by `a ⊗ 1`, `a` even, passes into the first factor.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem sepTensor_mul_left_of_even {a : A} (ha : a ∈ 𝒜 0) (s : A ⊗[k] A) (t : B ⊗[k] B) :
    sepTensor 𝒜 ℬ (s ⊗ₜ[k] t) * ((1 : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] (a ᵍ⊗ₜ[k] (1 : B) : 𝒜 ᵍ⊗[k] ℬ)) =
      sepTensor 𝒜 ℬ ((s * ((1 : A) ⊗ₜ[k] a)) ⊗ₜ[k] t) := by
  have ha1 : πA a = 0 := by
    rw [Algebra.SuperOpposite.proj_of_mem 𝒜 ha, if_neg (by decide)]
  induction s using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, zero_mul]
  | add s₁ s₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, add_mul, h₁, h₂]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, zero_mul]
    | add t₁ t₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, add_mul, h₁, h₂]
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, sepTensor_tmul, sepTensor_tmul]
      simp only [sub_mul, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        tmul_mul_tmul_eq]
      simp only [ha1, Algebra.SuperOpposite.proj_one_mul, mul_zero, sub_zero, zero_add,
        two_nsmul, GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero, smul_zero]

/-- Right multiplication by `a ⊗ 1`, `a` odd, passes into the first factor when the second
factor is even (there the Koszul sign of `a` past the `B`-part is trivial).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem sepTensor_mul_left_of_odd {a : A} (ha : a ∈ 𝒜 1) (s : A ⊗[k] A) (t : B ⊗[k] B) :
    sepTensor 𝒜 ℬ (s ⊗ₜ[k] Algebra.tensorEvenPart ℬ t) *
        ((1 : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] (a ᵍ⊗ₜ[k] (1 : B) : 𝒜 ᵍ⊗[k] ℬ)) =
      sepTensor 𝒜 ℬ ((s * ((1 : A) ⊗ₜ[k] a)) ⊗ₜ[k] Algebra.tensorEvenPart ℬ t) := by
  have ha1 : πA a = a := by
    rw [Algebra.SuperOpposite.proj_of_mem 𝒜 ha, if_pos rfl]
  induction s using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, zero_mul]
  | add s₁ s₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, add_mul, h₁, h₂]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero, zero_mul]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, add_mul, h₁, h₂]
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Algebra.tensorEvenPart_tmul]
      simp only [TensorProduct.tmul_add, map_add, add_mul, sepTensor_tmul]
      simp only [sub_mul, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        tmul_mul_tmul_eq]
      simp only [ha1, Algebra.SuperOpposite.proj_one_proj_one, Algebra.SuperOpposite.proj_one_mul,
        mul_zero, sub_zero, add_zero, sub_self, sub_mul, two_nsmul, GradedTensorProduct.tmul,
        TensorProduct.tmul_sub, TensorProduct.sub_tmul, TensorProduct.tmul_add,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_sub, map_zero, smul_zero]
      abel

/-- Left multiplication by `1 ⊗ b`, `b` even, passes into the second factor.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem right_mul_sepTensor_of_even {b : B} (hb : b ∈ ℬ 0) (s : A ⊗[k] A) (t : B ⊗[k] B) :
    (((1 : A) ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] (1 : 𝒜 ᵍ⊗[k] ℬ)) * sepTensor 𝒜 ℬ (s ⊗ₜ[k] t) =
      sepTensor 𝒜 ℬ (s ⊗ₜ[k] ((b ⊗ₜ[k] (1 : B)) * t)) := by
  have hb1 : πB b = 0 := by
    rw [Algebra.SuperOpposite.proj_of_mem ℬ hb, if_neg (by decide)]
  induction s using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, mul_zero]
  | add s₁ s₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, mul_add, h₁, h₂]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, mul_zero]
    | add t₁ t₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, mul_add, h₁, h₂]
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, sepTensor_tmul, sepTensor_tmul]
      simp only [mul_sub, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        tmul_mul_tmul_eq]
      simp only [hb1, Algebra.SuperOpposite.proj_one_mul, zero_mul, sub_zero, add_zero, sub_self,
        mul_sub, two_nsmul, GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero,
        smul_zero]

/-- Left multiplication by `1 ⊗ b`, `b` odd, passes into the second factor when the first
factor is even.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem right_mul_sepTensor_of_odd {b : B} (hb : b ∈ ℬ 1) (s : A ⊗[k] A) (t : B ⊗[k] B) :
    (((1 : A) ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] (1 : 𝒜 ᵍ⊗[k] ℬ)) *
        sepTensor 𝒜 ℬ (Algebra.tensorEvenPart 𝒜 s ⊗ₜ[k] t) =
      sepTensor 𝒜 ℬ (Algebra.tensorEvenPart 𝒜 s ⊗ₜ[k] ((b ⊗ₜ[k] (1 : B)) * t)) := by
  have hb1 : πB b = b := by
    rw [Algebra.SuperOpposite.proj_of_mem ℬ hb, if_pos rfl]
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul, mul_zero]
  | add s₁ s₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, mul_add, h₁, h₂]
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, mul_zero]
    | add t₁ t₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, mul_add, h₁, h₂]
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.tensorEvenPart_tmul]
      simp only [TensorProduct.add_tmul, map_add, mul_add, sepTensor_tmul]
      simp only [mul_sub, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        tmul_mul_tmul_eq]
      simp only [hb1, Algebra.SuperOpposite.proj_one_proj_one, Algebra.SuperOpposite.proj_one_mul,
        zero_mul, sub_zero, zero_add, sub_self, mul_sub, two_nsmul, GradedTensorProduct.tmul,
        TensorProduct.tmul_sub, TensorProduct.sub_tmul, TensorProduct.add_tmul,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_sub, map_zero, smul_zero]
      abel

end Separable

/-- The graded tensor product `A ⊗̂ B` of two separable superalgebras is separable: its
separability idempotent is `sepTensor (e ⊗ f)` for even separability idempotents `e`, `f`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isMultifusion {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A] {B : Type w}
    [Ring B] [Algebra k B] (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (hA : Algebra.IsMultifusion k A)
    (hB : Algebra.IsMultifusion k B) : Algebra.IsMultifusion k (𝒜 ᵍ⊗[k] ℬ) := by
  obtain ⟨e, hce, hme, hee⟩ := Algebra.exists_even_separabilityIdempotent 𝒜 hA
  obtain ⟨f, hcf, hmf, hef⟩ := Algebra.exists_even_separabilityIdempotent ℬ hB
  have hce' : ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w) := hce
  have hcf' : ∀ w : B, (w ⊗ₜ[k] (1 : B)) * f = f * ((1 : B) ⊗ₜ[k] w) := hcf
  set g := sepTensor 𝒜 ℬ (e ⊗ₜ[k] f) with hg
  let P : (𝒜 ᵍ⊗[k] ℬ) → Prop := fun w =>
    (w ⊗ₜ[k] (1 : 𝒜 ᵍ⊗[k] ℬ)) * g = g * ((1 : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] w)
  have hadd : ∀ w w', P w → P w' → P (w + w') := fun w w' hw hw' => by
    simp only [P, TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul, mul_add, hw, hw']
  have hmul : ∀ w w', P w → P w' → P (w * w') := fun w w' hw hw' => by
    calc ((w * w') ⊗ₜ[k] (1 : 𝒜 ᵍ⊗[k] ℬ)) * g
        = ((w ⊗ₜ[k] (1 : 𝒜 ᵍ⊗[k] ℬ)) * (w' ⊗ₜ[k] (1 : 𝒜 ᵍ⊗[k] ℬ))) * g := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      _ = (w ⊗ₜ[k] (1 : 𝒜 ᵍ⊗[k] ℬ)) * (g * ((1 : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] w')) := by
          rw [mul_assoc, hw']
      _ = (g * ((1 : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] w)) * ((1 : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] w') := by
          rw [← mul_assoc, hw]
      _ = g * ((1 : 𝒜 ᵍ⊗[k] ℬ) ⊗ₜ[k] (w * w')) := by
          rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hL : ∀ a : A, P (a ᵍ⊗ₜ[k] (1 : B)) := by
    have h0 : ∀ a ∈ 𝒜 0, P (a ᵍ⊗ₜ[k] (1 : B)) := fun a ha => by
      simp only [P, hg]
      rw [left_mul_sepTensor, hce', sepTensor_mul_left_of_even 𝒜 ℬ ha]
    have h1 : ∀ a ∈ 𝒜 1, P (a ᵍ⊗ₜ[k] (1 : B)) := fun a ha => by
      simp only [P, hg]
      rw [left_mul_sepTensor, hce', ← hef, sepTensor_mul_left_of_odd 𝒜 ℬ ha]
    intro a
    have hsplit : (a ᵍ⊗ₜ[k] (1 : B) : 𝒜 ᵍ⊗[k] ℬ) =
        (GradedAlgebra.proj 𝒜 0 a ᵍ⊗ₜ[k] (1 : B) : 𝒜 ᵍ⊗[k] ℬ) +
          (GradedAlgebra.proj 𝒜 1 a ᵍ⊗ₜ[k] (1 : B) : 𝒜 ᵍ⊗[k] ℬ) := by
      simp only [GradedTensorProduct.tmul, ← map_add, ← TensorProduct.add_tmul,
        Algebra.SuperOpposite.proj_zero_add_proj_one]
    rw [hsplit]
    exact hadd _ _ (h0 _ (SetLike.coe_mem _)) (h1 _ (SetLike.coe_mem _))
  have hR : ∀ b : B, P ((1 : A) ᵍ⊗ₜ[k] b) := by
    have h0 : ∀ b ∈ ℬ 0, P ((1 : A) ᵍ⊗ₜ[k] b) := fun b hb => by
      simp only [P, hg]
      rw [right_mul_sepTensor_of_even 𝒜 ℬ hb, hcf', sepTensor_mul_right]
    have h1 : ∀ b ∈ ℬ 1, P ((1 : A) ᵍ⊗ₜ[k] b) := fun b hb => by
      simp only [P, hg]
      rw [← hee, right_mul_sepTensor_of_odd 𝒜 ℬ hb, hcf', sepTensor_mul_right]
    intro b
    have hsplit : ((1 : A) ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ) =
        ((1 : A) ᵍ⊗ₜ[k] GradedAlgebra.proj ℬ 0 b : 𝒜 ᵍ⊗[k] ℬ) +
          ((1 : A) ᵍ⊗ₜ[k] GradedAlgebra.proj ℬ 1 b : 𝒜 ᵍ⊗[k] ℬ) := by
      simp only [GradedTensorProduct.tmul, ← map_add, ← TensorProduct.tmul_add,
        Algebra.SuperOpposite.proj_zero_add_proj_one]
    rw [hsplit]
    exact hadd _ _ (h0 _ (SetLike.coe_mem _)) (h1 _ (SetLike.coe_mem _))
  have hall : ∀ w, P w := by
    intro w
    obtain ⟨z, rfl⟩ := (GradedTensorProduct.of k 𝒜 ℬ).surjective w
    induction z using TensorProduct.induction_on with
    | zero =>
      simp only [P, map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_mul,
        mul_zero]
    | add z₁ z₂ h₁ h₂ => rw [map_add]; exact hadd _ _ h₁ h₂
    | tmul a b =>
      have h := hmul _ _ (hL a) (hR b)
      rwa [GradedTensorProduct.tmul_one_mul_one_tmul] at h
  refine ⟨g, fun w => hall w, ?_⟩
  rw [hg, mul'_sepTensor, TensorProduct.map_tmul, hme, hmf]
  rfl

section Supercenter

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Type w} [Ring B] [Algebra k B]
  (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- A basis of `B` made of homogeneous elements: bases of `B₀` and `B₁` put together.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def homBasis :
    Module.Basis (Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) k B :=
  (DirectSum.Decomposition.isInternal ℬ).collectedBasis
    fun i => Module.Basis.ofVectorSpace k (ℬ i)

/-- The vector `β` of `homBasis` has degree `β.1`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem homBasis_mem (β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) :
    homBasis ℬ β ∈ ℬ β.1 :=
  (DirectSum.Decomposition.isInternal ℬ).collectedBasis_mem _ β

/-- A homogeneous element of degree `c` has no coordinate on basis vectors of other degree.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem homBasis_repr_of_mem {c : ZMod 2} {u : B} (hu : u ∈ ℬ c)
    (β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) (hβ : β.1 ≠ c) :
    (homBasis ℬ).repr u β = 0 := by
  obtain ⟨j, a⟩ := β
  exact (DirectSum.Decomposition.isInternal ℬ).collectedBasis_repr_of_mem_ne _ (Ne.symm hβ) hu

/-- The coordinates of the component `u_c` are those of `u` on basis vectors of degree `c`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem homBasis_repr_proj (c : ZMod 2) (u : B)
    (β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) :
    (homBasis ℬ).repr (GradedAlgebra.proj ℬ c u) β =
      if β.1 = c then (homBasis ℬ).repr u β else 0 := by
  split_ifs with h
  · have hu := Algebra.SuperOpposite.proj_zero_add_proj_one ℬ u
    conv_rhs => rw [← hu]
    rw [map_add, Finsupp.add_apply]
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) c
    · rw [homBasis_repr_of_mem ℬ (c := 1) (u := GradedAlgebra.proj ℬ 1 u) (SetLike.coe_mem _) β
        (by rw [h]; decide), add_zero]
    · rw [homBasis_repr_of_mem ℬ (c := 0) (u := GradedAlgebra.proj ℬ 0 u) (SetLike.coe_mem _) β
        (by rw [h]; decide), zero_add]
  · exact homBasis_repr_of_mem ℬ (SetLike.coe_mem _) β h

open Classical in
/-- The coefficient in `A` of `z ∈ A ⊗̂ B` at the vector `β` of `homBasis`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def coeff (β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) :
    (𝒜 ᵍ⊗[k] ℬ) →ₗ[k] A :=
  Finsupp.lapply β ∘ₗ (TensorProduct.equivFinsuppOfBasisRight (homBasis ℬ)).toLinearMap ∘ₗ
    (GradedTensorProduct.of k 𝒜 ℬ).symm.toLinearMap

open Classical in
/-- `coeff β (x ⊗ u) = u_β x`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem coeff_tmul (β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) (x : A) (u : B) :
    coeff 𝒜 ℬ β (x ᵍ⊗ₜ[k] u) = (homBasis ℬ).repr u β • x := by
  simp only [coeff, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
  exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply _ _ _ _

/-- `coeff β ((a ⊗ 1) z) = a · coeff β z`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem coeff_left_mul (β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) (a : A)
    (z : 𝒜 ᵍ⊗[k] ℬ) : coeff 𝒜 ℬ β ((a ᵍ⊗ₜ[k] (1 : B)) * z) = a * coeff 𝒜 ℬ β z := by
  obtain ⟨t, rfl⟩ := (GradedTensorProduct.of k 𝒜 ℬ).surjective z
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]
  | tmul x u =>
    change coeff 𝒜 ℬ β ((a ᵍ⊗ₜ[k] (1 : B)) * (x ᵍ⊗ₜ[k] u)) = a * coeff 𝒜 ℬ β (x ᵍ⊗ₜ[k] u)
    rw [GradedTensorProduct.tmul_mul_tmul_eq, Algebra.SuperOpposite.proj_one_one, zero_mul,
      map_sub, map_nsmul, coeff_tmul, coeff_tmul, coeff_tmul, one_mul, mul_smul_comm]
    simp

/-- For `a ∈ A_j`: `coeff β (z (a ⊗ 1)) = (−1)^{j |β|} coeff β z · a` (the Koszul sign of `a`
past the basis vector).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem coeff_mul_left (β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) {j : ZMod 2}
    {a : A} (ha : a ∈ 𝒜 j) (z : 𝒜 ᵍ⊗[k] ℬ) :
    coeff 𝒜 ℬ β (z * (a ᵍ⊗ₜ[k] (1 : B))) =
      ((-1 : k) ^ (j.val * β.1.val)) • (coeff 𝒜 ℬ β z * a) := by
  obtain ⟨t, rfl⟩ := (GradedTensorProduct.of k 𝒜 ℬ).surjective z
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul, smul_zero]
  | add s t hs ht => simp only [map_add, add_mul, hs, ht, smul_add]
  | tmul x u =>
    change coeff 𝒜 ℬ β ((x ᵍ⊗ₜ[k] u) * (a ᵍ⊗ₜ[k] (1 : B))) =
      ((-1 : k) ^ (j.val * β.1.val)) • (coeff 𝒜 ℬ β (x ᵍ⊗ₜ[k] u) * a)
    rw [GradedTensorProduct.tmul_mul_tmul_eq, map_sub, map_nsmul, coeff_tmul, coeff_tmul,
      coeff_tmul, mul_one, mul_one, homBasis_repr_proj, Algebra.SuperOpposite.proj_of_mem 𝒜 ha,
      smul_mul_assoc]
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j <;>
      rcases (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) β.1 with hβ | hβ
    · simp [hβ]
    · simp [hβ]
    · simp [hβ]
    · simp only [hβ, show ((1 : ZMod 2).val * (1 : ZMod 2).val) = 1 from rfl,
        pow_one, neg_one_smul, two_nsmul]
      simp

/-- An element of degree `i` of `A ⊗̂ B` has its coefficient at `β` in `A_{i − |β|}`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem coeff_mem {i : ZMod 2} {z : 𝒜 ᵍ⊗[k] ℬ} (hz : z ∈ TenfoldWay.tensorGrading 𝒜 ℬ i)
    (β : Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) :
    coeff 𝒜 ℬ β z ∈ 𝒜 (i - β.1) := by
  have hle : TenfoldWay.tensorGrading 𝒜 ℬ i ≤ (𝒜 (i - β.1)).comap (coeff 𝒜 ℬ β) := by
    refine iSup_le fun j => ?_
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a b =>
      change coeff 𝒜 ℬ β ((a : A) ᵍ⊗ₜ[k] (b : B)) ∈ 𝒜 (i - β.1)
      rw [coeff_tmul]
      by_cases h : β.1 = i - j
      · rw [show i - β.1 = j by rw [h]; ring]
        exact Submodule.smul_mem _ _ a.2
      · rw [homBasis_repr_of_mem ℬ b.2 β h, zero_smul]
        exact Submodule.zero_mem _
  exact hle hz

/-- The sign identity `(−1)^{ij} (−1)^{jb} = (−1)^{(i − b) j}` on `ZMod 2`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem neg_one_pow_sign (i b j : ZMod 2) :
    ((-1 : k) ^ (i.val * j.val)) * (-1) ^ (j.val * b.val) = (-1) ^ ((i - b).val * j.val) := by
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i <;>
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) b <;>
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j <;>
    simp [show (0 - 1 : ZMod 2) = 1 from rfl, show ((1 : ZMod 2).val) = 1 from rfl]

/-- `u ↦ 1 ⊗ u` is injective when `k → A` is.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem one_tmul_injective (hA : Function.Injective (algebraMap k A)) :
    Function.Injective fun u : B => ((1 : A) ᵍ⊗ₜ[k] u : 𝒜 ᵍ⊗[k] ℬ) := by
  intro u u' h
  refine (homBasis ℬ).repr.injective (Finsupp.ext fun β => hA ?_)
  have h' := congrArg (coeff 𝒜 ℬ β) h
  simp only [coeff_tmul] at h'
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact h'

/-- `a ⊗ 1` has degree `j` for `a ∈ A_j`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tmul_one_mem_tensorGrading {j : ZMod 2} {a : A} (ha : a ∈ 𝒜 j) :
    (a ᵍ⊗ₜ[k] (1 : B) : 𝒜 ᵍ⊗[k] ℬ) ∈ TenfoldWay.tensorGrading 𝒜 ℬ j := by
  have h1 : (1 : B) ∈ ℬ (j - j) := by rw [sub_self]; exact SetLike.GradedOne.one_mem
  exact Submodule.mem_iSup_of_mem j ⟨⟨a, ha⟩ ⊗ₜ ⟨1, h1⟩, rfl⟩

/-- `1 ⊗ b` has degree `j` for `b ∈ B_j`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem one_tmul_mem_tensorGrading {j : ZMod 2} {b : B} (hb : b ∈ ℬ j) :
    ((1 : A) ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ) ∈ TenfoldWay.tensorGrading 𝒜 ℬ j := by
  have h1 : (1 : A) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  have hb' : b ∈ ℬ (j - 0) := by rw [sub_zero]; exact hb
  exact Submodule.mem_iSup_of_mem 0 ⟨⟨1, h1⟩ ⊗ₜ ⟨b, hb'⟩, rfl⟩

/-- The graded tensor product of two superalgebras with trivial supercentre has trivial
supercentre: the coefficients of a supercentral `z` over a homogeneous basis of `B` are
supercentral in `A`, hence scalars, so `z = 1 ⊗ b` with `b` supercentral in `B`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem hasTrivialSupercenter (hA : Algebra.HasTrivialSupercenter 𝒜)
    (hB : Algebra.HasTrivialSupercenter ℬ) :
    Algebra.HasTrivialSupercenter (TenfoldWay.tensorGrading 𝒜 ℬ) := by
  have hinj := one_tmul_injective 𝒜 ℬ hA.1
  refine ⟨fun r s hrs => hB.1 (hinj ?_), fun i z hz => ?_⟩
  · rwa [GradedTensorProduct.algebraMap_def', GradedTensorProduct.algebraMap_def'] at hrs
  have hsc : ∀ β, Algebra.IsSupercentral 𝒜 (i - β.1) (coeff 𝒜 ℬ β z) := fun β => by
    refine ⟨coeff_mem 𝒜 ℬ hz.1 β, fun j a ha => ?_⟩
    have h := congrArg (coeff 𝒜 ℬ β) (hz.2 j _ (tmul_one_mem_tensorGrading 𝒜 ℬ ha))
    rw [coeff_mul_left 𝒜 ℬ β ha, map_smul, coeff_left_mul] at h
    have h' := congrArg (fun y => ((-1 : k) ^ (j.val * β.1.val)) • y) h
    simp only [smul_smul] at h'
    rw [← neg_one_pow_sign i β.1 j, mul_comm ((-1 : k) ^ (i.val * j.val)), ← h', ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul]
  have hscal : ∀ β, ∃ r : k, algebraMap k A r = coeff 𝒜 ℬ β z := fun β =>
    hA.2 _ _ (hsc β)
  have hvan : ∀ β, β.1 ≠ i → coeff 𝒜 ℬ β z = 0 := fun β hβ => by
    obtain ⟨r, hr⟩ := hscal β
    have h1 : coeff 𝒜 ℬ β z ∈ 𝒜 (i - β.1) := (hsc β).1
    have hodd : i - β.1 = 1 :=
      (show ∀ c d : ZMod 2, d ≠ c → c - d = 1 by decide) i β.1 hβ
    have h0 : coeff 𝒜 ℬ β z ∈ 𝒜 0 := hr ▸ SetLike.algebraMap_mem_graded 𝒜 r
    rw [hodd] at h1
    rw [← DirectSum.decompose_of_mem_same 𝒜 h0, DirectSum.decompose_of_mem_ne 𝒜 h1 (by decide)]
  classical
  set F := TensorProduct.equivFinsuppOfBasisRight (homBasis ℬ)
    ((GradedTensorProduct.of k 𝒜 ℬ).symm z) with hF
  have hFcoeff : ∀ β, F β = coeff 𝒜 ℬ β z := fun β => rfl
  have hz_eq : z = GradedTensorProduct.of k 𝒜 ℬ (F.sum fun β m => m ⊗ₜ[k] homBasis ℬ β) := by
    rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply, hF, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply]
  let r : (Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (ℬ i)) → k := fun β =>
    (hscal β).choose
  set b : B := F.sum fun β _ => r β • homBasis ℬ β with hb
  have hz1 : z = ((1 : A) ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ) := by
    rw [hz_eq, hb, Finsupp.sum, Finsupp.sum, GradedTensorProduct.tmul, TensorProduct.tmul_sum]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hFcoeff, ← (hscal β).choose_spec, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  have hbmem : b ∈ ℬ i := by
    rw [hb, Finsupp.sum]
    refine Submodule.sum_mem _ fun β hβ => ?_
    by_cases h : β.1 = i
    · exact Submodule.smul_mem _ _ (h ▸ homBasis_mem ℬ β)
    · exact absurd ((hFcoeff β).trans (hvan β h)) (Finsupp.mem_support_iff.mp hβ)
  have hbsc : Algebra.IsSupercentral ℬ i b := by
    refine ⟨hbmem, fun j b' hb' => hinj ?_⟩
    have h := hz.2 j _ (one_tmul_mem_tensorGrading 𝒜 ℬ hb')
    rw [hz1, GradedTensorProduct.tmul_mul_tmul_eq, GradedTensorProduct.tmul_mul_tmul_eq,
      Algebra.SuperOpposite.proj_one_one] at h
    simp only [GradedTensorProduct.tmul, mul_zero, TensorProduct.zero_tmul, map_zero, smul_zero,
      sub_zero, one_mul] at h
    simpa only [GradedTensorProduct.tmul, TensorProduct.tmul_smul, map_smul] using h
  obtain ⟨r₀, hr₀⟩ := hB.2 i b hbsc
  exact ⟨r₀, by rw [GradedTensorProduct.algebraMap_def', hr₀, ← hz1]⟩

/-- The graded tensor product of two fermionic `(0+1)`-dimensional orders, graded by
`TenfoldWay.tensorGrading`, is a fermionic order.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isFermionicTopologicalOrder (hA : Algebra.IsFermionicTopologicalOrder k 𝒜)
    (hB : Algebra.IsFermionicTopologicalOrder k ℬ) :
    Algebra.IsFermionicTopologicalOrder k (TenfoldWay.tensorGrading 𝒜 ℬ) :=
  ⟨isMultifusion 𝒜 ℬ hA.1 hB.1, hasTrivialSupercenter 𝒜 ℬ hA.2 hB.2⟩

end Supercenter

end GradedTensorProduct

namespace FermionicTopologicalOrder

variable {k : Type u} [Field k]

/-- The *super-opposite* `Aˢᵒᵖ` of a fermionic order `A`, as a fermionic order: the carrier of the
inverse of `[A]` in the super Brauer group (that it is the inverse is shown in
`Super/GroupLaw.lean`).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def superOpposite (A : FermionicTopologicalOrder.{u, v} k) :
    FermionicTopologicalOrder.{u, v} k where
  carrier := Algebra.SuperOpposite A.grading
  grading := Algebra.SuperOpposite.grading A.grading
  isFermionicTopologicalOrder :=
    Algebra.SuperOpposite.isFermionicTopologicalOrder A.grading A.isFermionicTopologicalOrder

/-- The *graded tensor product* `A ⊗̂ B` of two fermionic orders, as a fermionic order (graded by
`TenfoldWay.tensorGrading`), whose super Brauer class is the product of those of the factors.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def gradedTensor (A B : FermionicTopologicalOrder.{u, v} k) :
    FermionicTopologicalOrder.{u, v} k where
  carrier := A.grading ᵍ⊗[k] B.grading
  grading := TenfoldWay.tensorGrading A.grading B.grading
  isFermionicTopologicalOrder :=
    GradedTensorProduct.isFermionicTopologicalOrder A.grading B.grading
      A.isFermionicTopologicalOrder B.isFermionicTopologicalOrder

/-- `dim (A ⊗̂ B) = dim A · dim B`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem finrank_gradedTensor (A B : FermionicTopologicalOrder.{u, v} k) :
    Module.finrank k (A.gradedTensor B).carrier =
      Module.finrank k A.carrier * Module.finrank k B.carrier :=
  (GradedTensorProduct.of k A.grading B.grading).finrank_eq.symm.trans
    Module.finrank_tensorProduct

/-- `Aˢᵒᵖ` has the dimension of `A`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem finrank_superOpposite (A : FermionicTopologicalOrder.{u, v} k) :
    Module.finrank k A.superOpposite.carrier = Module.finrank k A.carrier :=
  (Algebra.SuperOpposite.toSuperOpposite A.grading).finrank_eq.symm

/-- `Aˢᵒᵖ` has the `dimTwoAdicParity` of `A`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem dimTwoAdicParity_superOpposite (A : FermionicTopologicalOrder.{u, v} k) :
    A.superOpposite.dimTwoAdicParity = A.dimTwoAdicParity := by
  rw [dimTwoAdicParity, dimTwoAdicParity, finrank_superOpposite]

end FermionicTopologicalOrder
