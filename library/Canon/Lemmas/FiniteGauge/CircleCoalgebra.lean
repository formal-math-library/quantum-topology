import Canon.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra

/-!
# The coalgebra of sections of a multiplicative line bundle

For a multiplicative line bundle `K` over a finite groupoid, the space of sections carries the
coproduct `comulTotal`, the counit `counit` and the conjugate-linear map `conj`.  This file proves
that they form a coalgebra with antiinvolution which is compatible with the `L²` inner product:

* `comulTotal_coassoc`, `rTensor_counit_comulTotal`, `lTensor_counit_comulTotal`: the coalgebra
  laws;
* `conj_conj`: the map `conj` is an involution;
* `comulTotal_conj`: the coproduct of a conjugate is the flipped conjugate of the coproduct;
* `inner_comulTotal_left`, `inner_comulTotal_right`: the two compatibilities with the inner
  product.

The laws on the lines which carry the proofs are stated for the relation `IsConj`: two vectors
`a ∈ L_f` and `b ∈ L_g` with `f ≫ g = 𝟙` are conjugate when `⟪a, a'⟫ = ⟪1, a' b⟫` for all `a'`.
-/

universe u v w

noncomputable section

namespace CategoryTheory.Groupoid.MultiplicativeLineBundle

open scoped TensorProduct

variable {N : Type u} [Groupoid.{v} N] (K : MultiplicativeLineBundle.{u, v, w} N)

section Lines

/-- The unit vector `K.unit X` of the line over the identity of `X` has norm `1`. -/
theorem norm_unit (X : N) : ‖K.unit X‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (K.unitVec X).2

/-- The inner product of the unit vector `K.unit X` with itself is `1`. -/
theorem inner_unit_unit (X : N) : inner ℂ (K.unit X) (K.unit X) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, K.norm_unit, RCLike.ofReal_one, one_pow]

/-- Every vector of a line is a multiple of a given nonzero vector. -/
theorem exists_smul_eq (L : MetrizedLine.{w}) {a : L} (ha : a ≠ 0) (b : L) : ∃ c : ℂ, c • a = b :=
  (finrank_eq_one_iff_of_nonzero' a ha).1 L.finrank_eq_one b

/-- The gluing isomorphisms preserve the inner product. -/
theorem inner_mul_mul {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (a a' : K.line f) (b b' : K.line g) :
    inner ℂ (K.mul e (a ⊗ₜ b)) (K.mul e (a' ⊗ₜ b')) = inner ℂ a a' * inner ℂ b b' := by
  by_cases ha : a = 0
  · rw [ha, TensorProduct.zero_tmul, map_zero, inner_zero_left, inner_zero_left, zero_mul]
  by_cases hb : b = 0
  · rw [hb, TensorProduct.tmul_zero, map_zero, inner_zero_left, inner_zero_left, mul_zero]
  obtain ⟨c, rfl⟩ := exists_smul_eq _ ha a'
  obtain ⟨d, rfl⟩ := exists_smul_eq _ hb b'
  rw [TensorProduct.smul_tmul_smul, map_smul, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, K.norm_mul]
  push_cast
  ring

/-- The gluing isomorphisms preserve the inner product of the tensor product. -/
theorem inner_mul_mul' {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (s t : K.line f ⊗[ℂ] K.line g) : inner ℂ (K.mul e s) (K.mul e t) = inner ℂ s t := by
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, inner_zero_left, inner_zero_left]
  | add s s' hs hs' => rw [map_add, inner_add_left, inner_add_left, hs, hs']
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, inner_zero_right, inner_zero_right]
    | add t t' ht ht' => rw [map_add, inner_add_right, inner_add_right, ht, ht']
    | tmul a' b' => rw [K.inner_mul_mul, TensorProduct.inner_tmul]

/-- The inverse of the gluing isomorphism `K.mul e` is its adjoint for the inner products: `⟪(K.mul
e).symm x, t⟫ = ⟪x, K.mul e t⟫`. -/
theorem inner_mul_symm {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (x : K.line h) (t : K.line f ⊗[ℂ] K.line g) :
    inner ℂ ((K.mul e).symm x) t = inner ℂ x (K.mul e t) := by
  rw [← K.inner_mul_mul' e, LinearEquiv.apply_symm_apply]

/-- A vector of the line over an identity is its coordinate times the unit. -/
theorem eq_inner_unit_smul {X : N} (x : K.line (𝟙 X)) :
    x = inner ℂ (K.unit X) x • K.unit X := by
  have h0 : K.unit X ≠ 0 := norm_ne_zero_iff.1 (by rw [K.norm_unit]; exact one_ne_zero)
  obtain ⟨c, rfl⟩ := exists_smul_eq _ h0 x
  rw [inner_smul_right, K.inner_unit_unit, mul_one]

/-- In a groupoid, a right inverse is a left inverse: `f ≫ g = 𝟙 X` implies `g ≫ f = 𝟙 Y`. -/
theorem comp_eq_id_symm {X Y : N} {f : X ⟶ Y} {g : Y ⟶ X} (e : f ≫ g = 𝟙 X) : g ≫ f = 𝟙 Y := by
  rw [← IsIso.inv_eq_of_hom_inv_id e, IsIso.inv_hom_id]

/-- Two vectors `a ∈ L_f` and `b ∈ L_g` over mutually inverse morphisms are conjugate: the
functional `⟪a, ·⟫` on `L_f` is `a' ↦ ⟪1, a' b⟫`, the coordinate of the product in the line over
the identity. -/
def IsConj {X Y : N} {f : X ⟶ Y} {g : Y ⟶ X} (e : f ≫ g = 𝟙 X) (a : K.line f) (b : K.line g) :
    Prop :=
  ∀ a' : K.line f, inner ℂ a a' = inner ℂ (K.unit X) (K.mul e (a' ⊗ₜ b))

/-- The inner product of `K.lineConj f b` with a vector `a` is the coordinate, along the unit of the
line over the identity of `X`, of the product of `a` and `b`. -/
theorem inner_lineConj {X Y : N} (f : X ⟶ Y) (b : K.line (Groupoid.inv f)) (a : K.line f) :
    inner ℂ (K.lineConj f b) a = inner ℂ (K.unit X) (K.mul (Groupoid.comp_inv f) (a ⊗ₜ b)) := by
  have : FiniteDimensional ℂ (K.line f) :=
    Module.finite_of_finrank_eq_succ (K.line f).finrank_eq_one
  have : CompleteSpace (K.line f) := FiniteDimensional.complete ℂ _
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := K.line f) (x := a)
    (y := LinearMap.toContinuousLinearMap (((TensorProduct.mk ℂ _ _).compr₂
      (innerₛₗ ℂ (K.unit X) ∘ₗ (K.mul (Groupoid.comp_inv f)).toLinearMap)).flip b))

/-- The vector `K.lineConj f b` is conjugate to `b` in the sense of `IsConj`. -/
theorem isConj_lineConj {X Y : N} (f : X ⟶ Y) (b : K.line (Groupoid.inv f)) :
    K.IsConj (Groupoid.comp_inv f) (K.lineConj f b) b :=
  K.inner_lineConj f b

variable {K}

namespace IsConj

variable {X Y : N} {f : X ⟶ Y} {g : Y ⟶ X} {e : f ≫ g = 𝟙 X} {a : K.line f} {b : K.line g}

/-- A vector has at most one conjugate: two vectors that are conjugate to the same vector `b` are
equal. -/
theorem unique {a₂ : K.line f} (h : K.IsConj e a b) (h₂ : K.IsConj e a₂ b) : a = a₂ :=
  ext_inner_right ℂ fun a' => (h a').trans (h₂ a').symm

/-- The product of a vector `a` with a vector `b` conjugate to it is `⟪a, a⟫` times the unit of the
line over the identity of `X`. -/
theorem mul_eq_aux (h : K.IsConj e a b) : K.mul e (a ⊗ₜ b) = (inner ℂ a a) • K.unit X := by
  rw [h a]
  exact K.eq_inner_unit_smul _

/-- Conjugate vectors have the same norm. -/
theorem norm_eq (h : K.IsConj e a b) : ‖a‖ = ‖b‖ := by
  by_cases ha : a = 0
  · have : Nontrivial (K.line f) :=
      Module.nontrivial_of_finrank_eq_succ (K.line f).finrank_eq_one
    obtain ⟨a', ha'⟩ := exists_ne (0 : K.line f)
    have h1 : K.mul e (a' ⊗ₜ b) = 0 := by
      rw [K.eq_inner_unit_smul (K.mul e (a' ⊗ₜ b)), ← h a', ha, inner_zero_left, zero_smul]
    have h2 := congrArg norm h1
    rw [K.norm_mul, norm_zero] at h2
    rw [ha, norm_zero]
    exact ((mul_eq_zero.1 h2).resolve_left (norm_ne_zero_iff.2 ha')).symm
  · have h1 := congrArg norm h.mul_eq_aux
    rw [K.norm_mul, norm_smul, K.norm_unit, mul_one, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _), sq] at h1
    exact (mul_left_cancel₀ (norm_ne_zero_iff.2 ha) h1).symm

/-- The product of a vector `a` with a vector `b` conjugate to it is `‖b‖ ^ 2` times the unit of the
line over the identity of `X`. -/
theorem mul_eq (h : K.IsConj e a b) : K.mul e (a ⊗ₜ b) = ((‖b‖ ^ 2 : ℝ) : ℂ) • K.unit X := by
  rw [h.mul_eq_aux, inner_self_eq_norm_sq_to_K, h.norm_eq, Complex.ofReal_pow]
  rfl

/-- The product, in the other order, of a vector `b` with a vector `a` conjugate to it is `‖b‖ ^ 2`
times the unit of the line over the identity of `Y`. -/
theorem mul_eq' (h : K.IsConj e a b) (e' : g ≫ f = 𝟙 Y) :
    K.mul e' (b ⊗ₜ a) = ((‖b‖ ^ 2 : ℝ) : ℂ) • K.unit Y := by
  by_cases ha : a = 0
  · have hb : b = 0 := norm_eq_zero.1 (by rw [← h.norm_eq, ha, norm_zero])
    rw [ha, hb, TensorProduct.zero_tmul, map_zero, norm_zero, zero_pow two_ne_zero,
      Complex.ofReal_zero, zero_smul]
  · have key := K.mul_assoc e e' (Category.id_comp f) (Category.comp_id f) a b a
    rw [h.mul_eq, ← TensorProduct.smul_tmul', map_smul, K.mul_unit_left,
      K.eq_inner_unit_smul (K.mul e' (b ⊗ₜ a)), TensorProduct.tmul_smul, map_smul,
      K.mul_unit_right] at key
    have hc : ((‖b‖ ^ 2 : ℝ) : ℂ) = inner ℂ (K.unit Y) (K.mul e' (b ⊗ₜ a)) :=
      smul_left_injective ℂ ha key
    rw [K.eq_inner_unit_smul (K.mul e' (b ⊗ₜ a)), ← hc]

/-- The relation `IsConj` is symmetric: if `a` is conjugate to `b`, then `b` is conjugate to `a`. -/
protected theorem symm (h : K.IsConj e a b) (e' : g ≫ f = 𝟙 Y) : K.IsConj e' b a := by
  intro b'
  by_cases hb : b = 0
  · have ha : a = 0 := norm_eq_zero.1 (by rw [h.norm_eq, hb, norm_zero])
    rw [ha, hb, TensorProduct.tmul_zero, map_zero, inner_zero_left, inner_zero_right]
  · obtain ⟨d, rfl⟩ := exists_smul_eq _ hb b'
    rw [← TensorProduct.smul_tmul', map_smul, h.mul_eq' e', inner_smul_right, inner_smul_right,
      inner_smul_right, K.inner_unit_unit, mul_one, inner_self_eq_norm_sq_to_K,
      Complex.ofReal_pow]
    rfl

/-- The functional of a conjugate pair, computed with the product in the other order. -/
theorem inner_eq' (h : K.IsConj e a b) (e' : g ≫ f = 𝟙 Y) (a' : K.line f) :
    inner ℂ a a' = inner ℂ (K.unit Y) (K.mul e' (b ⊗ₜ a')) := by
  by_cases ha : a = 0
  · have hb : b = 0 := norm_eq_zero.1 (by rw [← h.norm_eq, ha, norm_zero])
    rw [ha, hb, TensorProduct.zero_tmul, map_zero, inner_zero_left, inner_zero_right]
  · obtain ⟨d, rfl⟩ := exists_smul_eq _ ha a'
    rw [TensorProduct.tmul_smul, map_smul, h.mul_eq' e', inner_smul_right, inner_smul_right,
      inner_smul_right, K.inner_unit_unit, mul_one, inner_self_eq_norm_sq_to_K, h.norm_eq,
      Complex.ofReal_pow]
    rfl

/-- Multiplying on the right by a vector is adjoint to multiplying on the right by its
conjugate. -/
theorem inner_mul_right {Z : N} {p : Z ⟶ X} {q : Z ⟶ Y} (h : K.IsConj e a b) (e₁ : p ≫ f = q)
    (e₂ : q ≫ g = p) (x : K.line q) (z : K.line p) :
    inner ℂ (K.mul e₂ (x ⊗ₜ b)) z = inner ℂ x (K.mul e₁ (z ⊗ₜ a)) := by
  by_cases hb : b = 0
  · have ha : a = 0 := norm_eq_zero.1 (by rw [h.norm_eq, hb, norm_zero])
    rw [ha, hb, TensorProduct.tmul_zero, map_zero, TensorProduct.tmul_zero, map_zero,
      inner_zero_left, inner_zero_right]
  · have h1 : K.mul e₁ (K.mul e₂ (x ⊗ₜ b) ⊗ₜ a) = ((‖b‖ ^ 2 : ℝ) : ℂ) • x := by
      rw [K.mul_assoc e₂ (comp_eq_id_symm e) e₁ (Category.comp_id q), h.mul_eq' _,
        TensorProduct.tmul_smul, map_smul, K.mul_unit_right]
    have h2 := K.inner_mul_mul e₁ (K.mul e₂ (x ⊗ₜ b)) z a a
    rw [h1, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, h.norm_eq,
      mul_comm] at h2
    have hb0 : ((‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hb))
    refine (mul_right_cancel₀ hb0 ?_).symm
    rw [h2, Complex.ofReal_pow]
    rfl

/-- Multiplying on the left by a vector is adjoint to multiplying on the left by its
conjugate. -/
theorem inner_mul_left {Z : N} {p : Y ⟶ Z} {q : X ⟶ Z} (h : K.IsConj e a b) (e₁ : f ≫ p = q)
    (e₂ : g ≫ q = p) (x : K.line q) (z : K.line p) :
    inner ℂ (K.mul e₂ (b ⊗ₜ x)) z = inner ℂ x (K.mul e₁ (a ⊗ₜ z)) := by
  by_cases hb : b = 0
  · have ha : a = 0 := norm_eq_zero.1 (by rw [h.norm_eq, hb, norm_zero])
    rw [ha, hb, TensorProduct.zero_tmul, map_zero, TensorProduct.zero_tmul, map_zero,
      inner_zero_left, inner_zero_right]
  · have h1 : K.mul e₁ (a ⊗ₜ K.mul e₂ (b ⊗ₜ x)) = ((‖b‖ ^ 2 : ℝ) : ℂ) • x := by
      rw [← K.mul_assoc e e₂ (Category.id_comp q) e₁, h.mul_eq, ← TensorProduct.smul_tmul',
        map_smul, K.mul_unit_left]
    have h2 := K.inner_mul_mul e₁ a a (K.mul e₂ (b ⊗ₜ x)) z
    rw [h1, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, h.norm_eq] at h2
    have hb0 : ((‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hb))
    refine (mul_left_cancel₀ hb0 ?_).symm
    rw [h2, Complex.ofReal_pow]
    rfl

/-- The conjugate of a product is the product of the conjugates in the opposite order. -/
theorem mul {Z : N} {f' : Y ⟶ Z} {g' : Z ⟶ Y} {e' : f' ≫ g' = 𝟙 Y} {a' : K.line f'}
    {b' : K.line g'} (h : K.IsConj e a b) (h' : K.IsConj e' a' b') {k : X ⟶ Z} {l : Z ⟶ X}
    (ek : f ≫ f' = k) (el : g' ≫ g = l) (ekl : k ≫ l = 𝟙 X) :
    K.IsConj ekl (K.mul ek (a ⊗ₜ a')) (K.mul el (b' ⊗ₜ b)) := by
  intro c
  have e3 : k ≫ g' = f := by rw [← ek, Category.assoc, e', Category.comp_id]
  rw [← K.mul_assoc e3 el e ekl c b' b, ← h (K.mul e3 (c ⊗ₜ b'))]
  exact (h'.symm (comp_eq_id_symm e')).inner_mul_right e3 ek a c

end IsConj

end Lines

section Tensor

variable {ι κ V W : Type*} {V' : ι → Type*} {W' : κ → Type*} [Fintype ι] [Fintype κ]
  [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
  [∀ i, AddCommMonoid (V' i)] [∀ i, Module ℂ (V' i)]
  [∀ j, AddCommMonoid (W' j)] [∀ j, Module ℂ (W' j)]

/-- If two families of linear maps with sections resolve the identities of `V` and of `W`, their
tensor products resolve the identity of `V ⊗ W`. -/
theorem sum_map_map_apply (φ : ∀ i, V →ₗ[ℂ] V' i) (s : ∀ i, V' i →ₗ[ℂ] V)
    (ψ : ∀ j, W →ₗ[ℂ] W' j) (r : ∀ j, W' j →ₗ[ℂ] W) (hφ : ∀ x, ∑ i, s i (φ i x) = x)
    (hψ : ∀ y, ∑ j, r j (ψ j y) = y) (t : V ⊗[ℂ] W) :
    ∑ i, ∑ j, TensorProduct.map (s i) (r j) (TensorProduct.map (φ i) (ψ j) t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | add t t' ht ht' => simp only [map_add, Finset.sum_add_distrib, ht, ht']
  | tmul x y =>
    simp only [TensorProduct.map_tmul, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, hφ, hψ]

/-- Two tensors with the same components in a resolution of the identity are equal. -/
theorem tensor_ext_of_sum (φ : ∀ i, V →ₗ[ℂ] V' i) (s : ∀ i, V' i →ₗ[ℂ] V)
    (ψ : ∀ j, W →ₗ[ℂ] W' j) (r : ∀ j, W' j →ₗ[ℂ] W) (hφ : ∀ x, ∑ i, s i (φ i x) = x)
    (hψ : ∀ y, ∑ j, r j (ψ j y) = y) {t t' : V ⊗[ℂ] W}
    (h : ∀ i j, TensorProduct.map (φ i) (ψ j) t = TensorProduct.map (φ i) (ψ j) t') : t = t' := by
  rw [← sum_map_map_apply φ s ψ r hφ hψ t, ← sum_map_map_apply φ s ψ r hφ hψ t']
  simp only [h]

omit [Fintype ι] [Fintype κ] in
/-- The component of a tensor of single sections at the same pair of indices. -/
theorem map_proj_map_single [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ)
    (t : V' i ⊗[ℂ] W' j) :
    TensorProduct.map (LinearMap.proj (φ := V') i) (LinearMap.proj (φ := W') j)
      (TensorProduct.map (LinearMap.single ℂ V' i) (LinearMap.single ℂ W' j) t) = t := by
  rw [TensorProduct.map_map, LinearMap.proj_comp_single_same, LinearMap.proj_comp_single_same,
    TensorProduct.map_id, LinearMap.id_apply]

omit [Fintype ι] [Fintype κ] in
/-- The component of a tensor of single sections at another pair of indices is zero. -/
theorem map_proj_map_single_of_ne [DecidableEq ι] [DecidableEq κ] {i i' : ι} {j j' : κ}
    (h : i' ≠ i ∨ j' ≠ j) (t : V' i' ⊗[ℂ] W' j') :
    TensorProduct.map (LinearMap.proj (φ := V') i) (LinearMap.proj (φ := W') j)
      (TensorProduct.map (LinearMap.single ℂ V' i') (LinearMap.single ℂ W' j') t) = 0 := by
  rw [TensorProduct.map_map]
  rcases h with h | h
  · rw [LinearMap.proj_comp_single_ne ℂ V' i i' h.symm, TensorProduct.map_zero_left,
      LinearMap.zero_apply]
  · rw [LinearMap.proj_comp_single_ne ℂ W' j j' h.symm, TensorProduct.map_zero_right,
      LinearMap.zero_apply]

end Tensor

section Sections

variable [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)]

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The value of a section at a morphism, as a linear map. -/
abbrev eval (i : Σ X Y : N, X ⟶ Y) : K.Sections →ₗ[ℂ] K.line i.2.2 := LinearMap.proj i

omit [Fintype N] [∀ X Y : N, Fintype (X ⟶ Y)] in
/-- The section supported at one morphism, as a linear map. -/
abbrev single (i : Σ X Y : N, X ⟶ Y) : K.line i.2.2 →ₗ[ℂ] K.Sections :=
  LinearMap.single ℂ (fun j : Σ X Y : N, X ⟶ Y => K.line j.2.2) i

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The sections as vectors of the space of sections with its `L²` inner product. -/
abbrev toL2 : K.Sections ≃ₗ[ℂ] K.L2Sections := (WithLp.linearEquiv 2 ℂ K.Sections).symm

/-- Two tensors of sections with the same components are equal. -/
theorem sections_tensor_ext {t t' : K.Sections ⊗[ℂ] K.Sections}
    (h : ∀ i j, TensorProduct.map (K.eval i) (K.eval j) t =
      TensorProduct.map (K.eval i) (K.eval j) t') : t = t' :=
  tensor_ext_of_sum (fun i => K.eval i) (fun i => K.single i) (fun j => K.eval j)
    (fun j => K.single j)
    (LinearMap.sum_single_apply _) (LinearMap.sum_single_apply _) h

/-- The component of `Δa` at a composable pair is the value of `a` at the composite, read
through the gluing isomorphism. -/
theorem map_proj_comulTotal {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (a : K.Sections) :
    TensorProduct.map (K.eval ⟨X, Y, f⟩) (K.eval ⟨Y, Z, g⟩) (K.comulTotal a) =
      (K.mul e).symm (a ⟨X, Z, h⟩) := by
  subst e
  rw [comulTotal, LinearMap.sum_apply, map_sum, Finset.sum_eq_single ⟨X, Y, Z, (f, g)⟩]
  · exact map_proj_map_single _ _ _
  · rintro ⟨X', Y', Z', f', g'⟩ _ hp
    refine map_proj_map_single_of_ne ?_ _
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    apply hp
    cases h1
    cases h2
    rfl
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The component of `Δa` at a pair of morphisms which cannot be composed is zero. -/
theorem map_proj_comulTotal_of_ne (i j : Σ X Y : N, X ⟶ Y) (hij : i.2.1 ≠ j.1)
    (a : K.Sections) : TensorProduct.map (K.eval i) (K.eval j) (K.comulTotal a) = 0 := by
  rw [comulTotal, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero ?_
  rintro ⟨X', Y', Z', f', g'⟩ _
  refine map_proj_map_single_of_ne ?_ _
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  exact hij (by rw [← h1, ← h2])

/-- The component of the coproduct `K.comulTotal` at a composable pair `f`, `g` with composite `h`
is the evaluation at `h` followed by the inverse of the gluing isomorphism, as an equality of linear
maps. -/
theorem map_proj_comp_comulTotal {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) :
    TensorProduct.map (K.eval ⟨X, Y, f⟩) (K.eval ⟨Y, Z, g⟩) ∘ₗ K.comulTotal =
      (K.mul e).symm.toLinearMap ∘ₗ (K.eval ⟨X, Z, h⟩) :=
  LinearMap.ext (K.map_proj_comulTotal e)

/-- The component of the coproduct `K.comulTotal` at a pair of morphisms which cannot be composed is
the zero map. -/
theorem map_proj_comp_comulTotal_of_ne (i j : Σ X Y : N, X ⟶ Y) (hij : i.2.1 ≠ j.1) :
    TensorProduct.map (K.eval i) (K.eval j) ∘ₗ K.comulTotal = 0 :=
  LinearMap.ext (K.map_proj_comulTotal_of_ne i j hij)

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The associativity of the gluing isomorphisms, for their inverses. -/
theorem assoc_symm_mul {W X Y Z : N} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {fg : W ⟶ Y}
    {gh : X ⟶ Z} {fgh : W ⟶ Z} (efg : f ≫ g = fg) (egh : g ≫ h = gh) (e₁ : fg ≫ h = fgh)
    (e₂ : f ≫ gh = fgh) (x : K.line fgh) :
    TensorProduct.assoc ℂ _ _ _ ((K.mul efg).symm.toLinearMap.rTensor _ ((K.mul e₁).symm x)) =
      (K.mul egh).symm.toLinearMap.lTensor _ ((K.mul e₂).symm x) := by
  obtain ⟨t, rfl⟩ := (K.mul e₂).surjective x
  obtain ⟨t, rfl⟩ : ∃ t', (K.mul egh).toLinearMap.lTensor _ t' = t :=
    ⟨(K.mul egh).symm.toLinearMap.lTensor _ t, by
      rw [← LinearMap.lTensor_comp_apply, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.lTensor_id, LinearMap.id_apply]⟩
  rw [LinearEquiv.symm_apply_apply, ← LinearMap.lTensor_comp_apply, LinearEquiv.comp_coe,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.lTensor_id,
    LinearMap.id_apply]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul a s =>
    induction s using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add s s' hs hs' => simp only [TensorProduct.tmul_add, map_add, hs, hs']
    | tmul b c =>
      rw [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, ← K.mul_assoc efg egh e₁ e₂,
        LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, TensorProduct.assoc_tmul]

/-- The components of `(Δ ⊗ 1) t` at a composable pair in the first two places. -/
theorem map_proj_rTensor_comulTotal {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) (k : Σ X Y : N, X ⟶ Y) (t : K.Sections ⊗[ℂ] K.Sections) :
    TensorProduct.map (TensorProduct.map (K.eval ⟨X, Y, f⟩) (K.eval ⟨Y, Z, g⟩)) (K.eval k)
        (K.comulTotal.rTensor K.Sections t) =
      (K.mul e).symm.toLinearMap.rTensor _ (TensorProduct.map (K.eval ⟨X, Z, h⟩) (K.eval k) t) :=
  calc TensorProduct.map (TensorProduct.map (K.eval ⟨X, Y, f⟩) (K.eval ⟨Y, Z, g⟩)) (K.eval k)
        (K.comulTotal.rTensor K.Sections t)
      = TensorProduct.map (TensorProduct.map (K.eval ⟨X, Y, f⟩) (K.eval ⟨Y, Z, g⟩) ∘ₗ
          K.comulTotal) (K.eval k) t :=
        LinearMap.map_rTensor _ _ _ _ _
    _ = TensorProduct.map ((K.mul e).symm.toLinearMap ∘ₗ (K.eval ⟨X, Z, h⟩)) (K.eval k) t := by
        rw [K.map_proj_comp_comulTotal e]
    _ = _ := (LinearMap.rTensor_map _ _ _ _ _).symm

/-- The components of `(Δ ⊗ 1) t` at a pair which cannot be composed in the first two places. -/
theorem map_proj_rTensor_comulTotal_of_ne (i j k : Σ X Y : N, X ⟶ Y) (hij : i.2.1 ≠ j.1)
    (t : K.Sections ⊗[ℂ] K.Sections) :
    TensorProduct.map (TensorProduct.map (K.eval i) (K.eval j)) (K.eval k)
      (K.comulTotal.rTensor K.Sections t) = 0 :=
  calc TensorProduct.map (TensorProduct.map (K.eval i) (K.eval j)) (K.eval k)
        (K.comulTotal.rTensor K.Sections t)
      = TensorProduct.map (TensorProduct.map (K.eval i) (K.eval j) ∘ₗ K.comulTotal) (K.eval k) t :=
        LinearMap.map_rTensor _ _ _ _ _
    _ = 0 := by
        rw [K.map_proj_comp_comulTotal_of_ne i j hij, TensorProduct.map_zero_left,
          LinearMap.zero_apply]

/-- The components of `(1 ⊗ Δ) t` at a composable pair in the last two places. -/
theorem map_proj_lTensor_comulTotal {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) (i : Σ X Y : N, X ⟶ Y) (t : K.Sections ⊗[ℂ] K.Sections) :
    TensorProduct.map (K.eval i) (TensorProduct.map (K.eval ⟨X, Y, f⟩) (K.eval ⟨Y, Z, g⟩))
        (K.comulTotal.lTensor K.Sections t) =
      (K.mul e).symm.toLinearMap.lTensor _ (TensorProduct.map (K.eval i) (K.eval ⟨X, Z, h⟩) t) :=
  calc TensorProduct.map (K.eval i) (TensorProduct.map (K.eval ⟨X, Y, f⟩) (K.eval ⟨Y, Z, g⟩))
        (K.comulTotal.lTensor K.Sections t)
      = TensorProduct.map (K.eval i) (TensorProduct.map (K.eval ⟨X, Y, f⟩) (K.eval ⟨Y, Z, g⟩) ∘ₗ
          K.comulTotal) t :=
        LinearMap.map_lTensor _ _ _ _ _
    _ = TensorProduct.map (K.eval i) ((K.mul e).symm.toLinearMap ∘ₗ (K.eval ⟨X, Z, h⟩)) t := by
        rw [K.map_proj_comp_comulTotal e]
    _ = _ := (LinearMap.lTensor_map _ _ _ _ _).symm

/-- The components of `(1 ⊗ Δ) t` at a pair which cannot be composed in the last two places. -/
theorem map_proj_lTensor_comulTotal_of_ne (i j k : Σ X Y : N, X ⟶ Y) (hjk : j.2.1 ≠ k.1)
    (t : K.Sections ⊗[ℂ] K.Sections) :
    TensorProduct.map (K.eval i) (TensorProduct.map (K.eval j) (K.eval k))
      (K.comulTotal.lTensor K.Sections t) = 0 :=
  calc TensorProduct.map (K.eval i) (TensorProduct.map (K.eval j) (K.eval k))
        (K.comulTotal.lTensor K.Sections t)
      = TensorProduct.map (K.eval i) (TensorProduct.map (K.eval j) (K.eval k) ∘ₗ K.comulTotal) t :=
        LinearMap.map_lTensor _ _ _ _ _
    _ = 0 := by
        rw [K.map_proj_comp_comulTotal_of_ne j k hjk, TensorProduct.map_zero_right,
          LinearMap.zero_apply]

/-- Coassociativity of the coproduct of sections. -/
theorem comulTotal_coassoc (a : K.Sections) :
    TensorProduct.assoc ℂ K.Sections K.Sections K.Sections
        (K.comulTotal.rTensor K.Sections (K.comulTotal a)) =
      K.comulTotal.lTensor K.Sections (K.comulTotal a) := by
  refine tensor_ext_of_sum (fun i => K.eval i) (fun i => K.single i)
    (fun p : (Σ X Y : N, X ⟶ Y) × (Σ X Y : N, X ⟶ Y) => TensorProduct.map (K.eval p.1) (K.eval p.2))
    (fun p => TensorProduct.map (K.single p.1) (K.single p.2)) (LinearMap.sum_single_apply _)
    (fun y => ?_) (fun i p => ?_)
  · rw [Fintype.sum_prod_type]
    exact sum_map_map_apply (fun i => K.eval i) (fun i => K.single i) (fun j => K.eval j)
      (fun j => K.single j)
      (LinearMap.sum_single_apply _) (LinearMap.sum_single_apply _) y
  · obtain ⟨X, Y, f⟩ := i
    obtain ⟨⟨Y', Z, g⟩, ⟨Z', W, h⟩⟩ := p
    rw [TensorProduct.map_map_assoc]
    by_cases hZ : Z = Z'
    · subst hZ
      rw [K.map_proj_lTensor_comulTotal (rfl : g ≫ h = g ≫ h)]
      by_cases hY : Y = Y'
      · subst hY
        rw [K.map_proj_rTensor_comulTotal (rfl : f ≫ g = f ≫ g),
          K.map_proj_comulTotal (Category.assoc f g h),
          K.map_proj_comulTotal (rfl : f ≫ g ≫ h = f ≫ g ≫ h)]
        exact K.assoc_symm_mul rfl rfl (Category.assoc f g h) rfl _
      · rw [K.map_proj_rTensor_comulTotal_of_ne ⟨X, Y, f⟩ ⟨Y', Z, g⟩ _ hY,
          LinearEquiv.map_zero, K.map_proj_comulTotal_of_ne ⟨X, Y, f⟩ ⟨Y', W, g ≫ h⟩ hY,
          LinearMap.map_zero]
    · rw [K.map_proj_lTensor_comulTotal_of_ne _ ⟨Y', Z, g⟩ ⟨Z', W, h⟩ hZ]
      by_cases hY : Y = Y'
      · subst hY
        rw [K.map_proj_rTensor_comulTotal (rfl : f ≫ g = f ≫ g),
          K.map_proj_comulTotal_of_ne ⟨X, Z, f ≫ g⟩ ⟨Z', W, h⟩ hZ, LinearMap.map_zero,
          LinearEquiv.map_zero]
      · rw [K.map_proj_rTensor_comulTotal_of_ne ⟨X, Y, f⟩ ⟨Y', Z, g⟩ _ hY,
          LinearEquiv.map_zero]

omit [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The counit is the sum of the coordinates of the values at the identities. -/
theorem counit_apply (a : K.Sections) :
    K.counit a = ∑ X : N, inner ℂ (K.unit X) (a ⟨X, X, 𝟙 X⟩) := by
  rw [counit, LinearMap.sum_apply]
  rfl

omit [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The components of `(ε ⊗ 1) t`, read in the sections. -/
theorem lid_rTensor_counit_apply (j : Σ X Y : N, X ⟶ Y) (t : K.Sections ⊗[ℂ] K.Sections) :
    TensorProduct.lid ℂ K.Sections (K.counit.rTensor K.Sections t) j =
      ∑ X : N, TensorProduct.lid ℂ _ ((innerₛₗ ℂ (K.unit X)).rTensor _
        (TensorProduct.map (K.eval ⟨X, X, 𝟙 X⟩) (K.eval j) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply, Finset.sum_const_zero]
  | add t t' ht ht' => simp only [map_add, Pi.add_apply, ht, ht', Finset.sum_add_distrib]
  | tmul x y =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.map_tmul,
      Pi.smul_apply, LinearMap.proj_apply, K.counit_apply, Finset.sum_smul, innerₛₗ_apply_apply]

omit [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The components of `(1 ⊗ ε) t`, read in the sections. -/
theorem rid_lTensor_counit_apply (i : Σ X Y : N, X ⟶ Y) (t : K.Sections ⊗[ℂ] K.Sections) :
    TensorProduct.rid ℂ K.Sections (K.counit.lTensor K.Sections t) i =
      ∑ X : N, TensorProduct.rid ℂ _ ((innerₛₗ ℂ (K.unit X)).lTensor _
        (TensorProduct.map (K.eval i) (K.eval ⟨X, X, 𝟙 X⟩) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply, Finset.sum_const_zero]
  | add t t' ht ht' => simp only [map_add, Pi.add_apply, ht, ht', Finset.sum_add_distrib]
  | tmul x y =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.map_tmul,
      Pi.smul_apply, LinearMap.proj_apply, K.counit_apply, Finset.sum_smul, innerₛₗ_apply_apply]

/-- The left counit law: `(ε ⊗ 1)(Δa) = 1 ⊗ a`. -/
theorem rTensor_counit_comulTotal (a : K.Sections) :
    K.counit.rTensor K.Sections (K.comulTotal a) = (1 : ℂ) ⊗ₜ[ℂ] a := by
  apply (TensorProduct.lid ℂ K.Sections).injective
  rw [TensorProduct.lid_tmul, one_smul]
  funext ⟨X, Y, g⟩
  rw [K.lid_rTensor_counit_apply, Finset.sum_eq_single X]
  · rw [K.map_proj_comulTotal (Category.id_comp g),
      (K.mul _).symm_apply_eq.2 (K.mul_unit_left g _).symm, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul, innerₛₗ_apply_apply, K.inner_unit_unit, one_smul]
  · intro X' _ hX'
    rw [K.map_proj_comulTotal_of_ne ⟨X', X', 𝟙 X'⟩ ⟨X, Y, g⟩ hX', LinearMap.map_zero,
      LinearEquiv.map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The right counit law: `(1 ⊗ ε)(Δa) = a ⊗ 1`. -/
theorem lTensor_counit_comulTotal (a : K.Sections) :
    K.counit.lTensor K.Sections (K.comulTotal a) = a ⊗ₜ[ℂ] (1 : ℂ) := by
  apply (TensorProduct.rid ℂ K.Sections).injective
  rw [TensorProduct.rid_tmul, one_smul]
  funext ⟨X, Y, f⟩
  rw [K.rid_lTensor_counit_apply, Finset.sum_eq_single Y]
  · rw [K.map_proj_comulTotal (Category.comp_id f),
      (K.mul _).symm_apply_eq.2 (K.mul_unit_right f _).symm, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, innerₛₗ_apply_apply, K.inner_unit_unit, one_smul]
  · intro Y' _ hY'
    rw [K.map_proj_comulTotal_of_ne ⟨X, Y, f⟩ ⟨Y', Y', 𝟙 Y'⟩ (Ne.symm hY'), LinearMap.map_zero,
      LinearEquiv.map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The values of a section and of its conjugate at mutually inverse morphisms are conjugate. -/
theorem isConj_conj (a : K.Sections) {X Y : N} (f : X ⟶ Y) (g : Y ⟶ X) (e : f ≫ g = 𝟙 X) :
    K.IsConj e (K.conj a ⟨X, Y, f⟩) (a ⟨Y, X, g⟩) := by
  obtain rfl : Groupoid.inv f = g := (Groupoid.inv_eq_inv f).trans (IsIso.inv_eq_of_hom_inv_id e)
  exact K.isConj_lineConj f _

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The conjugation of sections is an involution. -/
theorem conj_conj (a : K.Sections) : K.conj (K.conj a) = a := by
  funext ⟨X, Y, f⟩
  exact (K.isConj_conj (K.conj a) f _ (Groupoid.comp_inv f)).unique
    ((K.isConj_conj a (Groupoid.inv f) f (Groupoid.inv_comp f)).symm _)

omit [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The counit of a conjugate section is the conjugate of the counit. -/
theorem counit_conj (a : K.Sections) : K.counit (K.conj a) = starRingEnd ℂ (K.counit a) := by
  rw [K.counit_apply, K.counit_apply, map_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  have h := K.isConj_conj a (𝟙 X) (𝟙 X) (Category.id_comp _) (K.unit X)
  rw [K.mul_unit_left] at h
  rw [← h, inner_conj_symm]

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The components of the flipped conjugate of a tensor of sections. -/
theorem map_proj_map_conj_comm {X Y Y' Z : N} (f : X ⟶ Y) (g : Y' ⟶ Z)
    (t : K.Sections ⊗[ℂ] K.Sections) :
    TensorProduct.map (K.eval ⟨X, Y, f⟩) (K.eval ⟨Y', Z, g⟩)
        (TensorProduct.map K.conj K.conj (TensorProduct.comm ℂ _ _ t)) =
      TensorProduct.map (K.lineConj f) (K.lineConj g) (TensorProduct.comm ℂ _ _
        (TensorProduct.map (K.eval ⟨Z, Y', Groupoid.inv g⟩) (K.eval ⟨Y, X, Groupoid.inv f⟩)
          t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul x y => rfl

omit [Fintype N] [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)]
  [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The conjugate of a product of lines, for the inverses of the gluing isomorphisms. -/
theorem map_lineConj_comm_symm_mul {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z)
    (e : Groupoid.inv g ≫ Groupoid.inv f = Groupoid.inv (f ≫ g))
    (c : K.line (Groupoid.inv (f ≫ g))) :
    TensorProduct.map (K.lineConj f) (K.lineConj g)
        (TensorProduct.comm ℂ _ _ ((K.mul e).symm c)) =
      (K.mul (rfl : f ≫ g = f ≫ g)).symm (K.lineConj (f ≫ g) c) := by
  obtain ⟨s, rfl⟩ := (K.mul e).surjective c
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.eq_symm_apply]
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add s s' hs hs' => simp only [map_add, hs, hs']
  | tmul u v =>
    rw [TensorProduct.comm_tmul, TensorProduct.map_tmul]
    exact ((K.isConj_lineConj f v).mul (K.isConj_lineConj g u) rfl e
      (Groupoid.comp_inv (f ≫ g))).unique (K.isConj_lineConj (f ≫ g) _)

/-- The coproduct of a conjugate section is the flipped conjugate of the coproduct:
`Δā = (¯ ⊗ ¯)(τ Δa)`. -/
theorem comulTotal_conj (a : K.Sections) :
    K.comulTotal (K.conj a) =
      TensorProduct.map K.conj K.conj (TensorProduct.comm ℂ _ _ (K.comulTotal a)) := by
  refine K.sections_tensor_ext fun i j => ?_
  obtain ⟨X, Y, f⟩ := i
  obtain ⟨Y', Z, g⟩ := j
  rw [K.map_proj_map_conj_comm]
  by_cases hY : Y = Y'
  · subst hY
    have e : Groupoid.inv g ≫ Groupoid.inv f = Groupoid.inv (f ≫ g) := by
      rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_comp]
    rw [K.map_proj_comulTotal (rfl : f ≫ g = f ≫ g), K.map_proj_comulTotal e]
    exact (K.map_lineConj_comm_symm_mul f g e _).symm
  · rw [K.map_proj_comulTotal_of_ne ⟨X, Y, f⟩ ⟨Y', Z, g⟩ hY,
      K.map_proj_comulTotal_of_ne ⟨Z, Y', Groupoid.inv g⟩ ⟨Y, X, Groupoid.inv f⟩ (Ne.symm hY),
      map_zero, map_zero]

omit [DecidableEq N] [∀ X Y : N, DecidableEq (X ⟶ Y)] in
/-- The `L²` inner product with a section supported at one morphism. -/
theorem inner_single_L2 [DecidableEq (Σ X Y : N, X ⟶ Y)] (i : Σ X Y : N, X ⟶ Y)
    (u : K.line i.2.2) (b : K.Sections) :
    inner ℂ (K.toL2 (Pi.single i u)) (K.toL2 b) = inner ℂ u (b i) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · change inner ℂ (Pi.single (M := fun j : Σ X Y : N, X ⟶ Y => K.line j.2.2) i u i) (b i) = _
    rw [Pi.single_eq_same]
  · intro j _ hj
    change inner ℂ (Pi.single (M := fun j : Σ X Y : N, X ⟶ Y => K.line j.2.2) i u j) (b j) = 0
    rw [Pi.single_eq_of_ne hj, inner_zero_left]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The `L²` inner product of a tensor of sections supported at one pair of morphisms with a
pure tensor. -/
theorem inner_map_single_tmul (i j : Σ X Y : N, X ⟶ Y) (s : K.line i.2.2 ⊗[ℂ] K.line j.2.2)
    (b c : K.Sections) :
    inner ℂ (TensorProduct.map (K.toL2.toLinearMap ∘ₗ K.single i)
          (K.toL2.toLinearMap ∘ₗ K.single j) s)
        (K.toL2 b ⊗ₜ[ℂ] K.toL2 c) = inner ℂ s (b i ⊗ₜ[ℂ] c j) := by
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, inner_zero_left, inner_zero_left]
  | add s s' hs hs' => rw [map_add, inner_add_left, inner_add_left, hs, hs']
  | tmul u v =>
    rw [TensorProduct.map_tmul, TensorProduct.inner_tmul, TensorProduct.inner_tmul]
    exact congrArg₂ (· * ·) (K.inner_single_L2 i u b) (K.inner_single_L2 j v c)

/-- The `L²` inner product of a coproduct with a pure tensor, as a sum over the composable
pairs. -/
theorem inner_comulTotal_tmul (a b c : K.Sections) :
    inner ℂ (TensorProduct.map K.toL2.toLinearMap K.toL2.toLinearMap (K.comulTotal a))
        (K.toL2 b ⊗ₜ[ℂ] K.toL2 c) =
      ∑ p : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z),
        inner ℂ (a ⟨p.1, p.2.2.1, p.2.2.2.1 ≫ p.2.2.2.2⟩)
          (K.mul rfl (b ⟨p.1, p.2.1, p.2.2.2.1⟩ ⊗ₜ[ℂ] c ⟨p.2.1, p.2.2.1, p.2.2.2.2⟩)) := by
  rw [comulTotal, LinearMap.sum_apply, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.comp_apply, TensorProduct.map_map, K.inner_map_single_tmul, comul,
    LinearMap.comp_apply, LinearEquiv.coe_coe, K.inner_mul_symm]
  rfl

/-- The first compatibility of the coproduct with the `L²` inner product:
`(Δa, b ⊗ c) = (a ⊗ c̄, Δb)`. -/
theorem inner_comulTotal_left (a b c : K.Sections) :
    inner ℂ (TensorProduct.map K.toL2.toLinearMap K.toL2.toLinearMap (K.comulTotal a))
        (K.toL2 b ⊗ₜ[ℂ] K.toL2 c) =
      inner ℂ (K.toL2 a ⊗ₜ[ℂ] K.toL2 (K.conj c))
        (TensorProduct.map K.toL2.toLinearMap K.toL2.toLinearMap (K.comulTotal b)) := by
  have hinv : Function.Involutive (fun p : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z) =>
      (⟨p.1, p.2.2.1, p.2.1, p.2.2.2.1 ≫ p.2.2.2.2, Groupoid.inv p.2.2.2.2⟩ :
        Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z))) := by
    rintro ⟨X, Y, Z, f, g⟩
    have h1 : (f ≫ g) ≫ Groupoid.inv g = f := by
      rw [Category.assoc, Groupoid.comp_inv, Category.comp_id]
    have h2 : Groupoid.inv (Groupoid.inv g) = g := by
      rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_inv]
    change (⟨X, Y, Z, (f ≫ g) ≫ Groupoid.inv g, Groupoid.inv (Groupoid.inv g)⟩ :
      Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z)) = ⟨X, Y, Z, f, g⟩
    rw [h1, h2]
  rw [← inner_conj_symm (K.toL2 a ⊗ₜ[ℂ] K.toL2 (K.conj c)), K.inner_comulTotal_tmul,
    K.inner_comulTotal_tmul, map_sum]
  refine Fintype.sum_bijective _ hinv.bijective _ _ ?_
  rintro ⟨X, Y, Z, f, g⟩
  rw [inner_conj_symm]
  have hc : K.IsConj (Groupoid.comp_inv g) (c ⟨Y, Z, g⟩) (K.conj c ⟨Z, Y, Groupoid.inv g⟩) :=
    (K.isConj_conj c (Groupoid.inv g) g (Groupoid.inv_comp g)).symm _
  have h1 : (f ≫ g) ≫ Groupoid.inv g = f := by
    rw [Category.assoc, Groupoid.comp_inv, Category.comp_id]
  have key : ∀ (f' : X ⟶ Y) (_ : f' = f) (e₁ : f' ≫ g = f ≫ g),
      K.mul e₁ (b ⟨X, Y, f'⟩ ⊗ₜ[ℂ] c ⟨Y, Z, g⟩) =
        K.mul (rfl : f ≫ g = f ≫ g) (b ⟨X, Y, f⟩ ⊗ₜ[ℂ] c ⟨Y, Z, g⟩) := by
    rintro f' rfl e₁
    rfl
  refine Eq.trans ?_ (hc.inner_mul_right (congrArg (· ≫ g) h1) rfl (a ⟨X, Z, f ≫ g⟩)
    (b ⟨X, Y, (f ≫ g) ≫ Groupoid.inv g⟩)).symm
  exact congrArg (inner ℂ (a ⟨X, Z, f ≫ g⟩)) (key _ h1 _).symm

/-- The second compatibility of the coproduct with the `L²` inner product:
`(Δa, b ⊗ c) = (b̄ ⊗ a, Δc)`. -/
theorem inner_comulTotal_right (a b c : K.Sections) :
    inner ℂ (TensorProduct.map K.toL2.toLinearMap K.toL2.toLinearMap (K.comulTotal a))
        (K.toL2 b ⊗ₜ[ℂ] K.toL2 c) =
      inner ℂ (K.toL2 (K.conj b) ⊗ₜ[ℂ] K.toL2 a)
        (TensorProduct.map K.toL2.toLinearMap K.toL2.toLinearMap (K.comulTotal c)) := by
  have hinv : Function.Involutive (fun p : Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z) =>
      (⟨p.2.1, p.1, p.2.2.1, Groupoid.inv p.2.2.2.1, p.2.2.2.1 ≫ p.2.2.2.2⟩ :
        Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z))) := by
    rintro ⟨X, Y, Z, f, g⟩
    have h1 : Groupoid.inv f ≫ f ≫ g = g := by
      rw [← Category.assoc, Groupoid.inv_comp, Category.id_comp]
    have h2 : Groupoid.inv (Groupoid.inv f) = f := by
      rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_inv]
    change (⟨X, Y, Z, Groupoid.inv (Groupoid.inv f), Groupoid.inv f ≫ f ≫ g⟩ :
      Σ X Y Z : N, (X ⟶ Y) × (Y ⟶ Z)) = ⟨X, Y, Z, f, g⟩
    rw [h1, h2]
  rw [← inner_conj_symm (K.toL2 (K.conj b) ⊗ₜ[ℂ] K.toL2 a), K.inner_comulTotal_tmul,
    K.inner_comulTotal_tmul, map_sum]
  refine Fintype.sum_bijective _ hinv.bijective _ _ ?_
  rintro ⟨X, Y, Z, f, g⟩
  rw [inner_conj_symm]
  have hb : K.IsConj (Groupoid.comp_inv f) (b ⟨X, Y, f⟩) (K.conj b ⟨Y, X, Groupoid.inv f⟩) :=
    (K.isConj_conj b (Groupoid.inv f) f (Groupoid.inv_comp f)).symm _
  have h1 : Groupoid.inv f ≫ f ≫ g = g := by
    rw [← Category.assoc, Groupoid.inv_comp, Category.id_comp]
  have key : ∀ (g' : Y ⟶ Z) (_ : g' = g) (e₁ : f ≫ g' = f ≫ g),
      K.mul e₁ (b ⟨X, Y, f⟩ ⊗ₜ[ℂ] c ⟨Y, Z, g'⟩) =
        K.mul (rfl : f ≫ g = f ≫ g) (b ⟨X, Y, f⟩ ⊗ₜ[ℂ] c ⟨Y, Z, g⟩) := by
    rintro g' rfl e₁
    rfl
  refine Eq.trans ?_ (hb.inner_mul_left (congrArg (f ≫ ·) h1) rfl (a ⟨X, Z, f ≫ g⟩)
    (c ⟨Y, Z, Groupoid.inv f ≫ f ≫ g⟩)).symm
  exact congrArg (inner ℂ (a ⟨X, Z, f ≫ g⟩)) (key _ h1 _).symm

end Sections

end CategoryTheory.Groupoid.MultiplicativeLineBundle
