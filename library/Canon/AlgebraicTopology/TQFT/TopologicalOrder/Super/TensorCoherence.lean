import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super.OrderOperations
import Canon.RingTheory.Frobenius.Basic

universe u v w x y

open scoped TensorProduct

namespace GradedTensorProduct

section Helpers

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  {B : Type w} [Ring B] [Algebra k B]
  (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- Induction over the degree-`i` part of the tensor grading of `A ⊗̂ B`: a property that holds at
`0`, is closed under sums and holds at every `a ⊗ b` with `a ∈ 𝒜 j`, `b ∈ ℬ (i − j)` holds on it.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tensorGrading_induction {i : ZMod 2} {motive : 𝒜 ᵍ⊗[k] ℬ → Prop} {z : 𝒜 ᵍ⊗[k] ℬ}
    (hz : z ∈ TenfoldWay.tensorGrading 𝒜 ℬ i)
    (tmul : ∀ (j : ZMod 2) (a : A) (b : B), a ∈ 𝒜 j → b ∈ ℬ (i - j) → motive (a ᵍ⊗ₜ[k] b))
    (zero : motive 0) (add : ∀ z z', motive z → motive z' → motive (z + z')) : motive z := by
  refine Submodule.iSup_induction _ (motive := motive) hz (fun j w hw => ?_) zero add
  obtain ⟨t, rfl⟩ := hw
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul a b => exact tmul j a b a.2 b.2
  | add s t hs ht => rw [map_add]; exact add _ _ hs ht

/-- `a ⊗ b` has degree `j + l` for `a ∈ 𝒜 j`, `b ∈ ℬ l`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tmul_mem_tensorGrading {j l : ZMod 2} {a : A} {b : B} (ha : a ∈ 𝒜 j) (hb : b ∈ ℬ l) :
    (a ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ) ∈ TenfoldWay.tensorGrading 𝒜 ℬ (j + l) := by
  have hb' : b ∈ ℬ (j + l - j) := by rw [add_sub_cancel_left]; exact hb
  exact Submodule.mem_iSup_of_mem j ⟨⟨a, ha⟩ ⊗ₜ ⟨b, hb'⟩, rfl⟩

/-- The Koszul rule on homogeneous generators: for `a ∈ 𝒜 i`, `b ∈ ℬ j`,
`(a ⊗ 1)(1 ⊗ b) = (−1)^{ji} (1 ⊗ b)(a ⊗ 1)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tmul_one_mul_one_tmul_eq_smul {i j : ZMod 2} {a : A} {b : B} (ha : a ∈ 𝒜 i)
    (hb : b ∈ ℬ j) :
    (a ᵍ⊗ₜ[k] (1 : B) * (1 : A) ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ) =
      (-1 : ℤˣ) ^ (j * i) • ((1 : A) ᵍ⊗ₜ[k] b * a ᵍ⊗ₜ[k] (1 : B) : 𝒜 ᵍ⊗[k] ℬ) := by
  have h := tmul_coe_mul_coe_tmul 𝒜 ℬ (1 : A) (⟨b, hb⟩ : ℬ j) (⟨a, ha⟩ : 𝒜 i) (1 : B)
  rw [tmul_one_mul_one_tmul, h, smul_smul, Int.units_mul_self, one_smul, one_mul, mul_one]

/-- A sign `u = ±1` passes out of the right factor of a pure tensor.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tmul_units_smul (u : ℤˣ) (a : A) (b : B) :
    (a ᵍ⊗ₜ[k] (u • b) : 𝒜 ᵍ⊗[k] ℬ) = u • (a ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [Units.neg_smul, Units.neg_smul, one_smul, one_smul, GradedTensorProduct.tmul,
      GradedTensorProduct.tmul, TensorProduct.tmul_neg, map_neg]

/-- `(x ⊗ u)(1 ⊗ v) = x ⊗ uv`: no sign, `1` being even.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem tmul_mul_one_tmul (x : A) (u v : B) :
    (x ᵍ⊗ₜ[k] u * (1 : A) ᵍ⊗ₜ[k] v : 𝒜 ᵍ⊗[k] ℬ) = x ᵍ⊗ₜ[k] (u * v) := by
  rw [tmul_mul_tmul_eq, Algebra.SuperOpposite.proj_one_one, mul_zero, mul_one,
    GradedTensorProduct.tmul, GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero,
    smul_zero, sub_zero]

end Helpers

section Map

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  {B : Type w} [Ring B] [Algebra k B] {A' : Type x} [Ring A'] [Algebra k A']
  {B' : Type y} [Ring B'] [Algebra k B']
  (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (𝒜' : ZMod 2 → Submodule k A') (ℬ' : ZMod 2 → Submodule k B')
  [GradedAlgebra 𝒜'] [GradedAlgebra ℬ']

/-- A graded algebra map commutes with the projections onto each degree.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem map_proj (f : A →ₐ[k] A') (hf : ∀ i, ∀ a ∈ 𝒜 i, f a ∈ 𝒜' i) (i : ZMod 2) (a : A) :
    f (GradedAlgebra.proj 𝒜 i a) = GradedAlgebra.proj 𝒜' i (f a) := by
  have h0 : GradedAlgebra.proj 𝒜 0 a ∈ 𝒜 0 := SetLike.coe_mem _
  have h1 : GradedAlgebra.proj 𝒜 1 a ∈ 𝒜 1 := SetLike.coe_mem _
  conv_rhs => rw [← Algebra.SuperOpposite.proj_zero_add_proj_one 𝒜 a]
  rw [map_add, map_add, Algebra.SuperOpposite.proj_of_mem 𝒜' (hf 0 _ h0),
    Algebra.SuperOpposite.proj_of_mem 𝒜' (hf 1 _ h1)]
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
  · rw [if_pos rfl, if_neg (by decide), add_zero]
  · rw [if_neg (by decide), if_pos rfl, zero_add]

/-- The inverse of a graded algebra isomorphism is graded: over `ZMod 2`, the components of
`f⁻¹ a` are carried by `f` to those of `a`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem symm_mem (f : A ≃ₐ[k] A') (hf : ∀ i, ∀ a ∈ 𝒜 i, f a ∈ 𝒜' i) :
    ∀ i, ∀ a ∈ 𝒜' i, f.symm a ∈ 𝒜 i := by
  intro i a ha
  have h : f (GradedAlgebra.proj 𝒜 i (f.symm a)) = GradedAlgebra.proj 𝒜' i (f (f.symm a)) :=
    map_proj 𝒜 𝒜' f.toAlgHom hf i (f.symm a)
  rw [f.apply_symm_apply, Algebra.SuperOpposite.proj_of_mem 𝒜' ha, if_pos rfl,
    ← f.apply_symm_apply a, f.symm_apply_apply] at h
  rw [← f.injective h]
  exact SetLike.coe_mem _

/-- The graded tensor product of graded algebra maps `f`, `g`: the algebra map
`A ⊗̂ B → A' ⊗̂ B'`, `a ⊗ b ↦ f a ⊗ g b`, built by `GradedTensorProduct.lift`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def map (f : A →ₐ[k] A') (g : B →ₐ[k] B') (hf : ∀ i, ∀ a ∈ 𝒜 i, f a ∈ 𝒜' i)
    (hg : ∀ i, ∀ b ∈ ℬ i, g b ∈ ℬ' i) : (𝒜 ᵍ⊗[k] ℬ) →ₐ[k] (𝒜' ᵍ⊗[k] ℬ') :=
  lift 𝒜 ℬ ((includeLeft 𝒜' ℬ').comp f) ((includeRight 𝒜' ℬ').comp g) fun i j a b =>
    tmul_one_mul_one_tmul_eq_smul 𝒜' ℬ' (hf i _ a.2) (hg j _ b.2)

/-- `map f g (a ⊗ b) = f a ⊗ g b`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem map_tmul (f : A →ₐ[k] A') (g : B →ₐ[k] B') (hf : ∀ i, ∀ a ∈ 𝒜 i, f a ∈ 𝒜' i)
    (hg : ∀ i, ∀ b ∈ ℬ i, g b ∈ ℬ' i) (a : A) (b : B) :
    map 𝒜 ℬ 𝒜' ℬ' f g hf hg (a ᵍ⊗ₜ[k] b) = f a ᵍ⊗ₜ[k] g b := by
  exact tmul_one_mul_one_tmul 𝒜' ℬ' (f a) (g b)

/-- `map f g` preserves the tensor grading.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem map_mem (f : A →ₐ[k] A') (g : B →ₐ[k] B') (hf : ∀ i, ∀ a ∈ 𝒜 i, f a ∈ 𝒜' i)
    (hg : ∀ i, ∀ b ∈ ℬ i, g b ∈ ℬ' i) {i : ZMod 2} {z : 𝒜 ᵍ⊗[k] ℬ}
    (hz : z ∈ TenfoldWay.tensorGrading 𝒜 ℬ i) :
    map 𝒜 ℬ 𝒜' ℬ' f g hf hg z ∈ TenfoldWay.tensorGrading 𝒜' ℬ' i := by
  refine tensorGrading_induction 𝒜 ℬ
    (motive := fun z => map 𝒜 ℬ 𝒜' ℬ' f g hf hg z ∈ TenfoldWay.tensorGrading 𝒜' ℬ' i) hz
    (fun j a b ha hb => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun z z' h h' => by rw [map_add]; exact add_mem h h')
  rw [map_tmul, show i = j + (i - j) by ring]
  exact tmul_mem_tensorGrading 𝒜' ℬ' (hf j a ha) (hg _ b hb)

/-- *Functoriality of `⊗̂`*: graded algebra isomorphisms `f : A ≃ A'`, `g : B ≃ B'` give the
algebra isomorphism `A ⊗̂ B ≃ A' ⊗̂ B'`, `a ⊗ b ↦ f a ⊗ g b` (graded: `congr_mem`). Its linear
map is that of `TensorProduct.congr`; it is multiplicative, agreeing with `map`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def congr (f : A ≃ₐ[k] A') (g : B ≃ₐ[k] B') (hf : ∀ i, ∀ a ∈ 𝒜 i, f a ∈ 𝒜' i)
    (hg : ∀ i, ∀ b ∈ ℬ i, g b ∈ ℬ' i) : (𝒜 ᵍ⊗[k] ℬ) ≃ₐ[k] (𝒜' ᵍ⊗[k] ℬ') :=
  have hk : ∀ z, ((of k 𝒜 ℬ).symm ≪≫ₗ TensorProduct.congr f.toLinearEquiv g.toLinearEquiv ≪≫ₗ
      of k 𝒜' ℬ') z = map 𝒜 ℬ 𝒜' ℬ' f.toAlgHom g.toAlgHom hf hg z := fun z => by
    obtain ⟨t, rfl⟩ := (of k 𝒜 ℬ).surjective z
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      exact (map_tmul 𝒜 ℬ 𝒜' ℬ' f.toAlgHom g.toAlgHom hf hg a b).symm
  AlgEquiv.ofLinearEquiv ((of k 𝒜 ℬ).symm ≪≫ₗ
      TensorProduct.congr f.toLinearEquiv g.toLinearEquiv ≪≫ₗ of k 𝒜' ℬ')
    (by rw [hk, map_one]) (fun z z' => by simp only [hk, map_mul])

/-- `congr f g (a ⊗ b) = f a ⊗ g b`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem congr_tmul (f : A ≃ₐ[k] A') (g : B ≃ₐ[k] B') (hf : ∀ i, ∀ a ∈ 𝒜 i, f a ∈ 𝒜' i)
    (hg : ∀ i, ∀ b ∈ ℬ i, g b ∈ ℬ' i) (a : A) (b : B) :
    congr 𝒜 ℬ 𝒜' ℬ' f g hf hg (a ᵍ⊗ₜ[k] b) = f a ᵍ⊗ₜ[k] g b :=
  rfl

/-- `congr f g` preserves the tensor grading.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem congr_mem (f : A ≃ₐ[k] A') (g : B ≃ₐ[k] B') (hf : ∀ i, ∀ a ∈ 𝒜 i, f a ∈ 𝒜' i)
    (hg : ∀ i, ∀ b ∈ ℬ i, g b ∈ ℬ' i) {i : ZMod 2} {z : 𝒜 ᵍ⊗[k] ℬ}
    (hz : z ∈ TenfoldWay.tensorGrading 𝒜 ℬ i) :
    congr 𝒜 ℬ 𝒜' ℬ' f g hf hg z ∈ TenfoldWay.tensorGrading 𝒜' ℬ' i := by
  refine tensorGrading_induction 𝒜 ℬ
    (motive := fun z => congr 𝒜 ℬ 𝒜' ℬ' f g hf hg z ∈ TenfoldWay.tensorGrading 𝒜' ℬ' i) hz
    (fun j a b ha hb => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun z z' h h' => by rw [map_add]; exact add_mem h h')
  rw [congr_tmul, show i = j + (i - j) by ring]
  exact tmul_mem_tensorGrading 𝒜' ℬ' (hf j a ha) (hg _ b hb)

end Map

section Assoc

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Type w} [Ring B] [Algebra k B] {C : Type x} [Ring C] [Algebra k C]
  (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B) (𝒞 : ZMod 2 → Submodule k C)
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]

/-- The algebra map `A ⊗̂ B → A ⊗̂ (B ⊗̂ C)`, `a ⊗ b ↦ a ⊗ (b ⊗ 1)`: the associator on the left
factor.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def assocLeft :
    (𝒜 ᵍ⊗[k] ℬ) →ₐ[k] (𝒜 ᵍ⊗[k] TenfoldWay.tensorGrading ℬ 𝒞) :=
  lift 𝒜 ℬ (includeLeft 𝒜 (TenfoldWay.tensorGrading ℬ 𝒞))
    ((includeRight 𝒜 (TenfoldWay.tensorGrading ℬ 𝒞)).comp (includeLeft ℬ 𝒞)) fun _ _ a b =>
    tmul_one_mul_one_tmul_eq_smul 𝒜 (TenfoldWay.tensorGrading ℬ 𝒞) a.2
      (tmul_one_mem_tensorGrading ℬ 𝒞 b.2)

/-- `assocLeft (a ⊗ b) = a ⊗ (b ⊗ 1)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem assocLeft_tmul (a : A) (b : B) :
    assocLeft 𝒜 ℬ 𝒞 (a ᵍ⊗ₜ[k] b) =
      (a ᵍ⊗ₜ[k] (b ᵍ⊗ₜ[k] (1 : C) : ℬ ᵍ⊗[k] 𝒞) : 𝒜 ᵍ⊗[k] TenfoldWay.tensorGrading ℬ 𝒞) :=
  tmul_one_mul_one_tmul 𝒜 (TenfoldWay.tensorGrading ℬ 𝒞) a _

/-- The Koszul rule between the two halves of the associator: for `z` of degree `i` in
`A ⊗̂ B` and `c ∈ 𝒞 j`, `assocLeft z · (1 ⊗ (1 ⊗ c)) = (−1)^{ji} (1 ⊗ (1 ⊗ c)) · assocLeft z`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem assocLeft_mul_comm {i j : ZMod 2} {z : 𝒜 ᵍ⊗[k] ℬ}
    (hz : z ∈ TenfoldWay.tensorGrading 𝒜 ℬ i) {c : C} (hc : c ∈ 𝒞 j) :
    assocLeft 𝒜 ℬ 𝒞 z * ((1 : A) ᵍ⊗ₜ[k] ((1 : B) ᵍ⊗ₜ[k] c : ℬ ᵍ⊗[k] 𝒞)) =
      (-1 : ℤˣ) ^ (j * i) • (((1 : A) ᵍ⊗ₜ[k] ((1 : B) ᵍ⊗ₜ[k] c : ℬ ᵍ⊗[k] 𝒞) :
        𝒜 ᵍ⊗[k] TenfoldWay.tensorGrading ℬ 𝒞) * assocLeft 𝒜 ℬ 𝒞 z) := by
  refine tensorGrading_induction 𝒜 ℬ (motive := fun z =>
    assocLeft 𝒜 ℬ 𝒞 z * ((1 : A) ᵍ⊗ₜ[k] ((1 : B) ᵍ⊗ₜ[k] c : ℬ ᵍ⊗[k] 𝒞)) =
      (-1 : ℤˣ) ^ (j * i) • (((1 : A) ᵍ⊗ₜ[k] ((1 : B) ᵍ⊗ₜ[k] c : ℬ ᵍ⊗[k] 𝒞) :
        𝒜 ᵍ⊗[k] TenfoldWay.tensorGrading ℬ 𝒞) * assocLeft 𝒜 ℬ 𝒞 z)) hz
    (fun l a b ha hb => ?_) (by rw [map_zero, zero_mul, mul_zero, smul_zero])
    (fun z z' h h' => by rw [map_add, add_mul, mul_add, h, h', smul_add])
  have hc' : ((1 : B) ᵍ⊗ₜ[k] c : ℬ ᵍ⊗[k] 𝒞) ∈ TenfoldWay.tensorGrading ℬ 𝒞 j :=
    one_tmul_mem_tensorGrading ℬ 𝒞 hc
  have e1 := tmul_coe_mul_coe_tmul 𝒜 (TenfoldWay.tensorGrading ℬ 𝒞) (1 : A)
    (⟨_, hc'⟩ : TenfoldWay.tensorGrading ℬ 𝒞 j) (⟨a, ha⟩ : 𝒜 l)
    ((b ᵍ⊗ₜ[k] (1 : C) : ℬ ᵍ⊗[k] 𝒞))
  have e2 := tmul_coe_mul_coe_tmul ℬ 𝒞 (1 : B) (⟨c, hc⟩ : 𝒞 j) (⟨b, hb⟩ : ℬ (i - l)) (1 : C)
  have hsign : (-1 : ℤˣ) ^ (j * i) * (-1) ^ (j * l) * (-1) ^ (j * (i - l)) = 1 := by
    rw [← uzpow_add, ← uzpow_add, show j * i + j * l + j * (i - l) = j * i + j * i by ring,
      uzpow_add, Int.units_mul_self]
  rw [assocLeft_tmul, tmul_mul_one_tmul, tmul_one_mul_one_tmul, e1, e2, one_mul, one_mul,
    mul_one, tmul_units_smul, smul_smul, smul_smul, hsign, one_smul]

/-- The algebra map `(A ⊗̂ B) ⊗̂ C → A ⊗̂ (B ⊗̂ C)`, `(a ⊗ b) ⊗ c ↦ a ⊗ (b ⊗ c)`, built by
`GradedTensorProduct.lift` from `assocLeft` and `c ↦ 1 ⊗ (1 ⊗ c)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def assocHom :
    (TenfoldWay.tensorGrading 𝒜 ℬ ᵍ⊗[k] 𝒞) →ₐ[k] (𝒜 ᵍ⊗[k] TenfoldWay.tensorGrading ℬ 𝒞) :=
  lift (TenfoldWay.tensorGrading 𝒜 ℬ) 𝒞 (assocLeft 𝒜 ℬ 𝒞)
    ((includeRight 𝒜 (TenfoldWay.tensorGrading ℬ 𝒞)).comp (includeRight ℬ 𝒞)) fun _ _ z c =>
    assocLeft_mul_comm 𝒜 ℬ 𝒞 z.2 c.2

/-- `assocHom ((a ⊗ b) ⊗ c) = a ⊗ (b ⊗ c)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem assocHom_tmul (a : A) (b : B) (c : C) :
    assocHom 𝒜 ℬ 𝒞 ((a ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ) ᵍ⊗ₜ[k] c) =
      (a ᵍ⊗ₜ[k] (b ᵍ⊗ₜ[k] c : ℬ ᵍ⊗[k] 𝒞) : 𝒜 ᵍ⊗[k] TenfoldWay.tensorGrading ℬ 𝒞) := by
  change assocLeft 𝒜 ℬ 𝒞 (a ᵍ⊗ₜ[k] b) * ((1 : A) ᵍ⊗ₜ[k] ((1 : B) ᵍ⊗ₜ[k] c : ℬ ᵍ⊗[k] 𝒞)) = _
  rw [assocLeft_tmul, tmul_mul_one_tmul, tmul_one_mul_one_tmul]

/-- *The graded associator* `(A ⊗̂ B) ⊗̂ C ≃ A ⊗̂ (B ⊗̂ C)`, `(a ⊗ b) ⊗ c ↦ a ⊗ (b ⊗ c)`, an
algebra isomorphism for the Koszul products (graded: `assoc_mem`). Its linear map is that of
`TensorProduct.assoc`; it is multiplicative, agreeing with `assocHom`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def assoc :
    (TenfoldWay.tensorGrading 𝒜 ℬ ᵍ⊗[k] 𝒞) ≃ₐ[k] (𝒜 ᵍ⊗[k] TenfoldWay.tensorGrading ℬ 𝒞) :=
  have hk : ∀ z, ((of k (TenfoldWay.tensorGrading 𝒜 ℬ) 𝒞).symm ≪≫ₗ
      TensorProduct.congr (of k 𝒜 ℬ).symm (LinearEquiv.refl k C) ≪≫ₗ
        TensorProduct.assoc k A B C ≪≫ₗ
          TensorProduct.congr (LinearEquiv.refl k A) (of k ℬ 𝒞) ≪≫ₗ
            of k 𝒜 (TenfoldWay.tensorGrading ℬ 𝒞)) z = assocHom 𝒜 ℬ 𝒞 z := fun z => by
    obtain ⟨t, rfl⟩ := (of k (TenfoldWay.tensorGrading 𝒜 ℬ) 𝒞).surjective z
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul w c =>
      obtain ⟨s, rfl⟩ := (of k 𝒜 ℬ).surjective w
      induction s using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, hs, hs']
      | tmul a b => exact (assocHom_tmul 𝒜 ℬ 𝒞 a b c).symm
  AlgEquiv.ofLinearEquiv ((of k (TenfoldWay.tensorGrading 𝒜 ℬ) 𝒞).symm ≪≫ₗ
      TensorProduct.congr (of k 𝒜 ℬ).symm (LinearEquiv.refl k C) ≪≫ₗ
        TensorProduct.assoc k A B C ≪≫ₗ
          TensorProduct.congr (LinearEquiv.refl k A) (of k ℬ 𝒞) ≪≫ₗ
            of k 𝒜 (TenfoldWay.tensorGrading ℬ 𝒞))
    (by rw [hk, map_one]) (fun z z' => by simp only [hk, map_mul])

/-- `assoc ((a ⊗ b) ⊗ c) = a ⊗ (b ⊗ c)`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem assoc_tmul (a : A) (b : B) (c : C) :
    assoc 𝒜 ℬ 𝒞 ((a ᵍ⊗ₜ[k] b : 𝒜 ᵍ⊗[k] ℬ) ᵍ⊗ₜ[k] c) =
      (a ᵍ⊗ₜ[k] (b ᵍ⊗ₜ[k] c : ℬ ᵍ⊗[k] 𝒞) : 𝒜 ᵍ⊗[k] TenfoldWay.tensorGrading ℬ 𝒞) :=
  rfl

/-- The associator preserves the tensor gradings.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem assoc_mem {i : ZMod 2} {z : TenfoldWay.tensorGrading 𝒜 ℬ ᵍ⊗[k] 𝒞}
    (hz : z ∈ TenfoldWay.tensorGrading (TenfoldWay.tensorGrading 𝒜 ℬ) 𝒞 i) :
    assoc 𝒜 ℬ 𝒞 z ∈ TenfoldWay.tensorGrading 𝒜 (TenfoldWay.tensorGrading ℬ 𝒞) i := by
  refine tensorGrading_induction (TenfoldWay.tensorGrading 𝒜 ℬ) 𝒞 (motive := fun z =>
    assoc 𝒜 ℬ 𝒞 z ∈ TenfoldWay.tensorGrading 𝒜 (TenfoldWay.tensorGrading ℬ 𝒞) i) hz
    (fun l w c hw hc => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun z z' h h' => by rw [map_add]; exact add_mem h h')
  refine tensorGrading_induction 𝒜 ℬ (motive := fun w =>
    assoc 𝒜 ℬ 𝒞 (w ᵍ⊗ₜ[k] c) ∈ TenfoldWay.tensorGrading 𝒜 (TenfoldWay.tensorGrading ℬ 𝒞) i) hw
    (fun m a b ha hb => ?_) ?_ (fun w w' h h' => ?_)
  · rw [assoc_tmul, show i = m + ((l - m) + (i - l)) by ring]
    exact tmul_mem_tensorGrading _ _ ha (tmul_mem_tensorGrading _ _ hb hc)
  · simp only [GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero]
    exact Submodule.zero_mem _
  · simp only [GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add] at h h' ⊢
    exact add_mem h h'

end Assoc

section Unitors

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

/-- In the purely even grading of `ULift k`, the odd part is `0`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem eq_zero_of_mem_pureEvenGrading_one {r : ULift.{w} k}
    (hr : r ∈ TenfoldWay.pureEvenGrading k (ULift.{w} k) 1) : r = 0 := by
  rw [TenfoldWay.pureEvenGrading, if_neg (by decide), Submodule.mem_bot] at hr
  exact hr

omit [GradedAlgebra 𝒜] in
/-- The Koszul rule for the scalars `ULift k` (purely even) against `A`, in the form that
`GradedTensorProduct.lift` asks: scalars commute with everything, and odd scalars are `0`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem scalars_mul_comm ⦃i j : ZMod 2⦄ (r : TenfoldWay.pureEvenGrading k (ULift.{w} k) i)
    (a : 𝒜 j) :
    ((Algebra.ofId k A).comp ULift.algEquiv.toAlgHom) (r : ULift.{w} k) * AlgHom.id k A a =
      (-1 : ℤˣ) ^ (j * i) •
        (AlgHom.id k A a *
          ((Algebra.ofId k A).comp ULift.algEquiv.toAlgHom) (r : ULift.{w} k)) := by
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
  · rw [mul_zero, uzpow_zero, one_smul]
    exact Algebra.commutes _ _
  · rw [eq_zero_of_mem_pureEvenGrading_one r.2, map_zero, zero_mul, mul_zero, smul_zero]

omit [GradedAlgebra 𝒜] in
/-- `A` against the scalars `ULift k`, the other order of `scalars_mul_comm`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem mul_scalars_comm ⦃i j : ZMod 2⦄ (a : 𝒜 i)
    (r : TenfoldWay.pureEvenGrading k (ULift.{w} k) j) :
    AlgHom.id k A a * ((Algebra.ofId k A).comp ULift.algEquiv.toAlgHom) (r : ULift.{w} k) =
      (-1 : ℤˣ) ^ (j * i) •
        (((Algebra.ofId k A).comp ULift.algEquiv.toAlgHom) (r : ULift.{w} k) *
          AlgHom.id k A a) := by
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
  · rw [zero_mul, uzpow_zero, one_smul]
    exact (Algebra.commutes _ _).symm
  · rw [eq_zero_of_mem_pureEvenGrading_one r.2, map_zero, zero_mul, mul_zero, smul_zero]

/-- *The left unitor* `k ⊗̂ A ≃ A`, `r ⊗ a ↦ r a`, `k = ULift k` purely even (graded:
`lid_mem`).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def lid : (TenfoldWay.pureEvenGrading k (ULift.{w} k) ᵍ⊗[k] 𝒜) ≃ₐ[k] A :=
  have hk : ∀ z, ((of k _ 𝒜).symm ≪≫ₗ
      TensorProduct.congr (ULift.moduleEquiv (R := k) (M := k)) (LinearEquiv.refl k A) ≪≫ₗ
        TensorProduct.lid k A) z = lift _ 𝒜 ((Algebra.ofId k A).comp ULift.algEquiv.toAlgHom)
          (AlgHom.id k A) (scalars_mul_comm 𝒜) z := fun z => by
    obtain ⟨t, rfl⟩ := (of k (TenfoldWay.pureEvenGrading k (ULift.{w} k)) 𝒜).surjective z
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul r a =>
      change r.down • a = algebraMap k A r.down * a
      exact Algebra.smul_def _ _
  AlgEquiv.ofLinearEquiv ((of k _ 𝒜).symm ≪≫ₗ
      TensorProduct.congr (ULift.moduleEquiv (R := k) (M := k)) (LinearEquiv.refl k A) ≪≫ₗ
        TensorProduct.lid k A)
    (by rw [hk, map_one]) (fun z z' => by simp only [hk, map_mul])

/-- `lid (r ⊗ a) = r a`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem lid_tmul (r : ULift.{w} k) (a : A) :
    lid 𝒜 (r ᵍ⊗ₜ[k] a : TenfoldWay.pureEvenGrading k (ULift.{w} k) ᵍ⊗[k] 𝒜) = r.down • a :=
  rfl

/-- *The right unitor* `A ⊗̂ k ≃ A`, `a ⊗ r ↦ r a`, `k = ULift k` purely even (graded:
`rid_mem`).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def rid : (𝒜 ᵍ⊗[k] TenfoldWay.pureEvenGrading k (ULift.{w} k)) ≃ₐ[k] A :=
  have hk : ∀ z, ((of k 𝒜 _).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl k A) (ULift.moduleEquiv (R := k) (M := k)) ≪≫ₗ
        TensorProduct.rid k A) z = lift 𝒜 _ (AlgHom.id k A)
          ((Algebra.ofId k A).comp ULift.algEquiv.toAlgHom) (mul_scalars_comm 𝒜) z := fun z => by
    obtain ⟨t, rfl⟩ := (of k 𝒜 (TenfoldWay.pureEvenGrading k (ULift.{w} k))).surjective z
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a r =>
      change r.down • a = a * algebraMap k A r.down
      rw [Algebra.smul_def, Algebra.commutes]
  AlgEquiv.ofLinearEquiv ((of k 𝒜 _).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl k A) (ULift.moduleEquiv (R := k) (M := k)) ≪≫ₗ
        TensorProduct.rid k A)
    (by rw [hk, map_one]) (fun z z' => by simp only [hk, map_mul])

/-- `rid (a ⊗ r) = r a`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem rid_tmul (a : A) (r : ULift.{w} k) :
    rid 𝒜 (a ᵍ⊗ₜ[k] r : 𝒜 ᵍ⊗[k] TenfoldWay.pureEvenGrading k (ULift.{w} k)) = r.down • a :=
  rfl

/-- The left unitor preserves the gradings.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem lid_mem {i : ZMod 2} {z : TenfoldWay.pureEvenGrading k (ULift.{w} k) ᵍ⊗[k] 𝒜}
    (hz : z ∈ TenfoldWay.tensorGrading (TenfoldWay.pureEvenGrading k (ULift.{w} k)) 𝒜 i) :
    lid 𝒜 z ∈ 𝒜 i := by
  refine tensorGrading_induction _ 𝒜 (motive := fun z => lid 𝒜 z ∈ 𝒜 i) hz
    (fun l r a hr ha => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun z z' h h' => by rw [map_add]; exact add_mem h h')
  rw [lid_tmul]
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) l
  · rw [sub_zero] at ha
    exact Submodule.smul_mem _ _ ha
  · rw [eq_zero_of_mem_pureEvenGrading_one hr, ULift.zero_down, zero_smul]
    exact Submodule.zero_mem _

/-- The right unitor preserves the gradings.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem rid_mem {i : ZMod 2} {z : 𝒜 ᵍ⊗[k] TenfoldWay.pureEvenGrading k (ULift.{w} k)}
    (hz : z ∈ TenfoldWay.tensorGrading 𝒜 (TenfoldWay.pureEvenGrading k (ULift.{w} k)) i) :
    rid 𝒜 z ∈ 𝒜 i := by
  refine tensorGrading_induction 𝒜 _ (motive := fun z => rid 𝒜 z ∈ 𝒜 i) hz
    (fun l a r ha hr => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun z z' h h' => by rw [map_add]; exact add_mem h h')
  rw [rid_tmul]
  by_cases h : i - l = 0
  · rw [show i = l by rw [← sub_eq_zero]; exact h]
    exact Submodule.smul_mem _ _ ha
  · have h1 : i - l = 1 := (show ∀ d : ZMod 2, d ≠ 0 → d = 1 by decide) _ h
    rw [h1] at hr
    rw [eq_zero_of_mem_pureEvenGrading_one hr, ULift.zero_down, zero_smul]
    exact Submodule.zero_mem _

end Unitors

section Comm

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Type w} [Ring B] [Algebra k B]
  (𝒜 : ZMod 2 → Submodule k A) (ℬ : ZMod 2 → Submodule k B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- Mathlib's braiding `A ⊗̂ B ≃ B ⊗̂ A`, `a ⊗ b ↦ (−1)^{|a||b|} b ⊗ a`, preserves the tensor
gradings.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem comm_mem {i : ZMod 2} {z : 𝒜 ᵍ⊗[k] ℬ} (hz : z ∈ TenfoldWay.tensorGrading 𝒜 ℬ i) :
    comm 𝒜 ℬ z ∈ TenfoldWay.tensorGrading ℬ 𝒜 i := by
  refine tensorGrading_induction 𝒜 ℬ
    (motive := fun z => comm 𝒜 ℬ z ∈ TenfoldWay.tensorGrading ℬ 𝒜 i) hz
    (fun l a b ha hb => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun z z' h h' => by rw [map_add]; exact add_mem h h')
  have e := comm_coe_tmul_coe 𝒜 ℬ (⟨a, ha⟩ : 𝒜 l) (⟨b, hb⟩ : ℬ (i - l))
  rw [e]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have h := tmul_mem_tensorGrading (k := k) ℬ 𝒜 hb ha
  rw [sub_add_cancel] at h
  exact h

end Comm

end GradedTensorProduct

namespace Algebra

section ParityInvolution

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

/-- The standing parity involution of a superalgebra is `π₀ − π₁`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityInvolution_apply (x : A) :
    LinearMap.parityInvolution 𝒜 x = GradedAlgebra.proj 𝒜 0 x - GradedAlgebra.proj 𝒜 1 x :=
  rfl

/-- On a superalgebra the parity involution is multiplicative: with `σ x = x − 2 x₁`, the odd
part of `xy` is `x₀ y₁ + x₁ y₀`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityInvolution_mul (x y : A) :
    LinearMap.parityInvolution 𝒜 (x * y) =
      LinearMap.parityInvolution 𝒜 x * LinearMap.parityInvolution 𝒜 y := by
  have h0 : ∀ z : A, GradedAlgebra.proj 𝒜 0 z = z - GradedAlgebra.proj 𝒜 1 z := fun z =>
    eq_sub_of_add_eq (SuperOpposite.proj_zero_add_proj_one 𝒜 z)
  rw [parityInvolution_apply, parityInvolution_apply, parityInvolution_apply, h0, h0, h0,
    SuperOpposite.proj_one_mul]
  noncomm_ring

/-- It twists the diagonal in `Mat_ε(k) ⊗̂ A ≅ Mat_ε(A)` (not shown).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def parityAlgHom : A →ₐ[k] A :=
  AlgHom.ofLinearMap (LinearMap.parityInvolution 𝒜)
    (by
      rw [parityInvolution_apply, SuperOpposite.proj_one_one, sub_zero,
        SuperOpposite.proj_of_mem 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜)), if_pos rfl])
    (parityInvolution_mul 𝒜)

/-- `σ a = a` for even `a` and `σ a = −a` for odd `a`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityAlgHom_of_mem {i : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) :
    parityAlgHom 𝒜 a = if i = 0 then a else -a := by
  change LinearMap.parityInvolution 𝒜 a = _
  rw [parityInvolution_apply, SuperOpposite.proj_of_mem 𝒜 ha, SuperOpposite.proj_of_mem 𝒜 ha]
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i
  · rw [if_pos rfl, if_neg (by decide), if_pos rfl, sub_zero]
  · rw [if_neg (by decide), if_pos rfl, if_neg (by decide), zero_sub]

end ParityInvolution

end Algebra

namespace Matrix

section ParityGrading

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]
  {n : Type w} (ε : n → ZMod 2)

/-- The *parity grading* of `Mat_n(A)` by a parity vector `ε : n → ZMod 2`: degree `d` holds the
matrices whose entry `(i, j)` lies in `𝒜 (d + ε i + ε j)` (so `a E_{ij}` has parity
`|a| + ε i + ε j`); for `A = k` purely even this is `Mat_{p|q}(k)`. The matrix superalgebras of
the standing `FermionicTopologicalOrder.IsSuperBrauerEquivalent` are graded so.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
def parityGrading (d : ZMod 2) : Submodule k (Matrix n n A) where
  carrier := {M | ∀ i j, M i j ∈ 𝒜 (d + ε i + ε j)}
  add_mem' hM hN i j := add_mem (hM i j) (hN i j)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' r _ hM i j := Submodule.smul_mem _ r (hM i j)

omit [GradedAlgebra 𝒜] in
/-- Membership in the parity grading, entry by entry.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem mem_parityGrading {d : ZMod 2} {M : Matrix n n A} :
    M ∈ parityGrading 𝒜 ε d ↔ ∀ i j, M i j ∈ 𝒜 (d + ε i + ε j) :=
  Iff.rfl

/-- The projection of `Mat_n(A)` onto parity `d`: entry `(i, j)` goes to its component of degree
`d + ε i + ε j`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
def parityProj (d : ZMod 2) : Matrix n n A →ₗ[k] Matrix n n A where
  toFun M := Matrix.of fun i j => GradedAlgebra.proj 𝒜 (d + ε i + ε j) (M i j)
  map_add' M N := by ext i j; simp only [add_apply, map_add, of_apply]
  map_smul' r M := by ext i j; simp only [smul_apply, map_smul, of_apply, RingHom.id_apply]

/-- `parityProj d M` has parity `d`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityProj_mem (d : ZMod 2) (M : Matrix n n A) :
    parityProj 𝒜 ε d M ∈ parityGrading 𝒜 ε d :=
  fun _ _ => SetLike.coe_mem _

/-- The two parity projections add up to the identity.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem sum_parityProj (M : Matrix n n A) : ∑ d, parityProj 𝒜 ε d M = M := by
  ext i j
  simp only [Matrix.sum_apply]
  refine (Fin.sum_univ_two (fun c : ZMod 2 => parityProj 𝒜 ε c M i j)).trans ?_
  change GradedAlgebra.proj 𝒜 (0 + ε i + ε j) (M i j) +
    GradedAlgebra.proj 𝒜 (1 + ε i + ε j) (M i j) = M i j
  obtain h | h := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (ε i + ε j)
  · rw [add_assoc, add_assoc, h, zero_add, add_zero]
    exact Algebra.SuperOpposite.proj_zero_add_proj_one 𝒜 (M i j)
  · rw [add_assoc, add_assoc, h, zero_add, show (1 + 1 : ZMod 2) = 0 by decide, add_comm]
    exact Algebra.SuperOpposite.proj_zero_add_proj_one 𝒜 (M i j)

/-- On a matrix of parity `d`, `parityProj d'` is the identity for `d' = d` and `0` otherwise.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem parityProj_of_mem {d d' : ZMod 2} {M : Matrix n n A} (hM : M ∈ parityGrading 𝒜 ε d) :
    parityProj 𝒜 ε d' M = if d' = d then M else 0 := by
  ext i j
  change GradedAlgebra.proj 𝒜 (d' + ε i + ε j) (M i j) = _
  rw [Algebra.SuperOpposite.proj_of_mem 𝒜 (hM i j)]
  by_cases h : d' = d
  · rw [if_pos (by rw [h]), if_pos h]
  · rw [if_neg (fun h' => h (by simpa only [add_assoc, add_left_inj] using h')), if_neg h,
      zero_apply]

variable [Fintype n] [DecidableEq n]

/-- The parity grading is multiplicative: `(MN)ᵢⱼ = ∑ₗ Mᵢₗ Nₗⱼ` has degree
`(d + εᵢ + εₗ) + (d' + εₗ + εⱼ) = d + d' + εᵢ + εⱼ`, and `1` is even.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
instance parityGrading.gradedMonoid : SetLike.GradedMonoid (parityGrading 𝒜 ε) where
  one_mem i j := by
    by_cases h : i = j
    · subst h
      rw [one_apply_eq, zero_add, (show ∀ a : ZMod 2, a + a = 0 by decide) (ε i)]
      exact SetLike.GradedOne.one_mem
    · rw [one_apply_ne h]
      exact Submodule.zero_mem _
  mul_mem d d' M N hM hN i j := by
    rw [mul_apply]
    refine Submodule.sum_mem _ fun l _ => ?_
    have h := SetLike.GradedMul.mul_mem (hM i l) (hN l j)
    have h2 : ε l + ε l = 0 := (show ∀ a : ZMod 2, a + a = 0 by decide) (ε l)
    rwa [show d + ε i + ε l + (d' + ε l + ε j) = d + d' + ε i + ε j by
      linear_combination h2] at h

/-- `Mat_n(A)` with the parity grading of `ε` is a superalgebra (`GradedAlgebra`): the
decomposition is given by the projections `parityProj`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
instance parityGrading.gradedAlgebra : GradedAlgebra (parityGrading 𝒜 ε) :=
  { (inferInstance : SetLike.GradedMonoid (parityGrading 𝒜 ε)),
    DirectSum.Decomposition.ofLinearMap _
      (∑ d, DirectSum.lof k (ZMod 2) (fun d => parityGrading 𝒜 ε d) d ∘ₗ
        LinearMap.codRestrict _ (parityProj 𝒜 ε d) (parityProj_mem 𝒜 ε d))
      (LinearMap.ext fun M => by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, DirectSum.lof_eq_of,
          DirectSum.coeLinearMap_of, LinearMap.codRestrict_apply, LinearMap.id_apply]
        exact sum_parityProj 𝒜 ε M)
      (DirectSum.linearMap_ext _ fun d => LinearMap.ext fun M => by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, DirectSum.lof_eq_of,
          DirectSum.coeLinearMap_of, LinearMap.id_apply]
        rw [Finset.sum_eq_single d (fun d' _ hd' => by
          convert map_zero (DirectSum.of (fun d => parityGrading 𝒜 ε d) d')
          exact Subtype.ext (by
            rw [LinearMap.codRestrict_apply, parityProj_of_mem 𝒜 ε M.2, if_neg hd']; rfl))
          (by simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff])]
        congr 1
        exact Subtype.ext (by
          rw [LinearMap.codRestrict_apply, parityProj_of_mem 𝒜 ε M.2, if_pos rfl])) with }

/-- The projection of the superalgebra `Mat_n(A)` onto parity `d` is `parityProj d`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem proj_parityGrading (d : ZMod 2) (M : Matrix n n A) :
    GradedAlgebra.proj (parityGrading 𝒜 ε) d M = parityProj 𝒜 ε d M := by
  conv_lhs => rw [← sum_parityProj 𝒜 ε M]
  rw [map_sum, Finset.sum_eq_single d (fun d' _ hd' => by
      rw [Algebra.SuperOpposite.proj_of_mem _ (parityProj_mem 𝒜 ε d' M), if_neg (Ne.symm hd')])
    (by simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]),
    Algebra.SuperOpposite.proj_of_mem _ (parityProj_mem 𝒜 ε d M), if_pos rfl]

/--
See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def twistDiag : A →ₐ[k] Matrix n n A :=
  (diagonalAlgHom k).comp
    (AlgHom.pi fun i => if ε i = 0 then AlgHom.id k A else Algebra.parityAlgHom 𝒜)

/-- The entries of `twistDiag a` for homogeneous `a`: `(−1)^{ε p |a|} a` on the diagonal.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem twistDiag_apply {j : ZMod 2} {a : A} (ha : a ∈ 𝒜 j) (p q : n) :
    twistDiag 𝒜 ε a p q = if p = q then (if ε p * j = 0 then a else -a) else 0 := by
  change diagonal _ p q = _
  rw [diagonal_apply]
  split_ifs with hpq h1
  · subst hpq
    change (if ε p = 0 then AlgHom.id k A else Algebra.parityAlgHom 𝒜) a = a
    by_cases he : ε p = 0
    · rw [if_pos he]; rfl
    · rw [if_neg he, Algebra.parityAlgHom_of_mem 𝒜 ha]
      have hj : j = 0 := by
        obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
        · rfl
        · exact absurd (by simpa using h1) he
      rw [if_pos hj]
  · subst hpq
    change (if ε p = 0 then AlgHom.id k A else Algebra.parityAlgHom 𝒜) a = -a
    have he : ε p = 1 ∧ j = 1 := by
      obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j <;>
        obtain h | h := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) (ε p) <;>
        simp_all
    rw [if_neg (by rw [he.1]; decide), Algebra.parityAlgHom_of_mem 𝒜 ha, he.2,
      if_neg (by decide)]
  · rfl

/-- `twistDiag a = diag((−1)^{ε p |a|} a)` for homogeneous `a`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem twistDiag_of_mem {j : ZMod 2} {a : A} (ha : a ∈ 𝒜 j) :
    twistDiag 𝒜 ε a = diagonal fun p => if ε p * j = 0 then a else -a := by
  ext p q
  rw [twistDiag_apply 𝒜 ε ha, diagonal_apply]

/-- The Koszul rule between `Mat_ε(k)` (carried into `Mat_n(A)` by `algebraMap`) and
`twistDiag`: for `M` of parity `i` and `a ∈ 𝒜 j`, `M · twistDiag a = (−1)^{ji} twistDiag a · M`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem mapMatrix_mul_twistDiag ⦃i j : ZMod 2⦄
    (M : parityGrading (TenfoldWay.pureEvenGrading k k) ε i) (a : 𝒜 j) :
    (Algebra.ofId k A).mapMatrix (M : Matrix n n k) * twistDiag 𝒜 ε a =
      (-1 : ℤˣ) ^ (j * i) •
        (twistDiag 𝒜 ε a * (Algebra.ofId k A).mapMatrix (M : Matrix n n k)) := by
  rw [twistDiag_of_mem 𝒜 ε a.2]
  ext p q
  rw [smul_apply, mul_diagonal, diagonal_mul]
  change algebraMap k A ((M : Matrix n n k) p q) * _ =
    _ • (_ * algebraMap k A ((M : Matrix n n k) p q))
  by_cases h0 : (M : Matrix n n k) p q = 0
  · rw [h0, map_zero, zero_mul, mul_zero, smul_zero]
  · have hdeg : i + ε p + ε q = 0 := by
      by_contra hne
      have hM := M.2 p q
      rw [TenfoldWay.pureEvenGrading, if_neg hne, Submodule.mem_bot] at hM
      exact h0 hM
    rw [← Algebra.commutes]
    generalize ε p = e₁ at hdeg ⊢
    generalize ε q = e₂ at hdeg ⊢
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i <;>
      obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j <;>
      obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) e₁ <;>
      obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) e₂ <;>
      simp_all (config := { decide := true })

/-- The algebra map `Mat_ε(k) ⊗̂ A → Mat_n(A)`, `M ⊗ a ↦ M · diag(σ^{ε p} a)` (`k` purely even),
built by `GradedTensorProduct.lift`: a map towards (bijectivity not shown)
`Mat_ε(k) ⊗̂ A ≅ Mat_ε(A)` (not shown).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
noncomputable def ofGradedTensor :
    (parityGrading (TenfoldWay.pureEvenGrading k k) ε ᵍ⊗[k] 𝒜) →ₐ[k] Matrix n n A :=
  GradedTensorProduct.lift _ 𝒜 (Algebra.ofId k A).mapMatrix (twistDiag 𝒜 ε)
    (mapMatrix_mul_twistDiag 𝒜 ε)

/-- `ofGradedTensor (M ⊗ a) = M · twistDiag a`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem ofGradedTensor_tmul (M : Matrix n n k) (a : A) :
    ofGradedTensor 𝒜 ε (M ᵍ⊗ₜ[k] a) = (Algebra.ofId k A).mapMatrix M * twistDiag 𝒜 ε a :=
  rfl

end ParityGrading

end Matrix

namespace FermionicTopologicalOrder

variable {k : Type u} [Field k]

/-- A graded algebra isomorphism `A ≃ B` of fermionic orders makes them super Brauer
equivalent (with `n = m = 1` and even parity vectors).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem IsSuperBrauerEquivalent.of_algEquiv {A B : FermionicTopologicalOrder.{u, v} k}
    (e : A.carrier ≃ₐ[k] B.carrier) (he : ∀ i, ∀ a ∈ A.grading i, e a ∈ B.grading i) :
    A.IsSuperBrauerEquivalent B :=
  ⟨1, 1, 0, 0, e.mapMatrix, one_ne_zero, one_ne_zero, fun _ _ hM i j => he _ _ (hM i j)⟩

/-- Super Brauer equivalence read through the parity gradings: `Mat_ε(A) ≅ Mat_δ(B)` as
superalgebras, i.e. by an algebra isomorphism carrying `Matrix.parityGrading A.grading ε d` into
`Matrix.parityGrading B.grading δ d`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isSuperBrauerEquivalent_iff {A B : FermionicTopologicalOrder.{u, v} k} :
    A.IsSuperBrauerEquivalent B ↔ ∃ (n m : ℕ) (ε : Fin n → ZMod 2) (δ : Fin m → ZMod 2)
      (e : Matrix (Fin n) (Fin n) A.carrier ≃ₐ[k] Matrix (Fin m) (Fin m) B.carrier),
      n ≠ 0 ∧ m ≠ 0 ∧ ∀ d, ∀ M ∈ Matrix.parityGrading A.grading ε d,
        e M ∈ Matrix.parityGrading B.grading δ d :=
  Iff.rfl

/-- Super Brauer equivalence is reflexive.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem IsSuperBrauerEquivalent.refl (A : FermionicTopologicalOrder.{u, v} k) :
    A.IsSuperBrauerEquivalent A :=
  IsSuperBrauerEquivalent.of_algEquiv AlgEquiv.refl fun _ _ h => h

/-- Super Brauer equivalence is symmetric: the inverse of a graded isomorphism of matrix
superalgebras is graded (`GradedTensorProduct.symm_mem` on the parity gradings).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem IsSuperBrauerEquivalent.symmetric {A B : FermionicTopologicalOrder.{u, v} k}
    (h : A.IsSuperBrauerEquivalent B) : B.IsSuperBrauerEquivalent A := by
  obtain ⟨n, m, ε, δ, e, hn, hm, he⟩ := isSuperBrauerEquivalent_iff.mp h
  exact isSuperBrauerEquivalent_iff.mpr ⟨m, n, δ, ε, e.symm, hm, hn,
    GradedTensorProduct.symm_mem (Matrix.parityGrading A.grading ε)
      (Matrix.parityGrading B.grading δ) e he⟩

/-- Functoriality of `⊗̂` on fermionic orders: graded isomorphisms `A ≃ A'`, `B ≃ B'` give a
graded isomorphism `A ⊗̂ B ≃ A' ⊗̂ B'`.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem exists_gradedTensor_congr {A A' B B' : FermionicTopologicalOrder.{u, v} k}
    (f : A.carrier ≃ₐ[k] A'.carrier) (g : B.carrier ≃ₐ[k] B'.carrier)
    (hf : ∀ i, ∀ a ∈ A.grading i, f a ∈ A'.grading i)
    (hg : ∀ i, ∀ b ∈ B.grading i, g b ∈ B'.grading i) :
    ∃ e : (A.gradedTensor B).carrier ≃ₐ[k] (A'.gradedTensor B').carrier,
      ∀ i, ∀ z ∈ (A.gradedTensor B).grading i, e z ∈ (A'.gradedTensor B').grading i :=
  ⟨GradedTensorProduct.congr A.grading B.grading A'.grading B'.grading f g hf hg,
    fun _ _ hz => GradedTensorProduct.congr_mem _ _ _ _ f g hf hg hz⟩

/-- The graded tensor product of fermionic orders is associative up to graded isomorphism.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem exists_gradedTensor_assoc (A B C : FermionicTopologicalOrder.{u, v} k) :
    ∃ e : ((A.gradedTensor B).gradedTensor C).carrier ≃ₐ[k]
        (A.gradedTensor (B.gradedTensor C)).carrier,
      ∀ i, ∀ z ∈ ((A.gradedTensor B).gradedTensor C).grading i,
        e z ∈ (A.gradedTensor (B.gradedTensor C)).grading i :=
  ⟨GradedTensorProduct.assoc A.grading B.grading C.grading,
    fun _ _ hz => GradedTensorProduct.assoc_mem _ _ _ hz⟩

/-- The graded tensor product of fermionic orders is commutative up to graded isomorphism (the
Koszul braiding).

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem exists_gradedTensor_comm (A B : FermionicTopologicalOrder.{u, v} k) :
    ∃ e : (A.gradedTensor B).carrier ≃ₐ[k] (B.gradedTensor A).carrier,
      ∀ i, ∀ z ∈ (A.gradedTensor B).grading i, e z ∈ (B.gradedTensor A).grading i :=
  ⟨GradedTensorProduct.comm A.grading B.grading,
    fun _ _ hz => GradedTensorProduct.comm_mem _ _ hz⟩

/-- The unit order is a left unit of `⊗̂` up to graded isomorphism.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem exists_unitOrder_gradedTensor (A : FermionicTopologicalOrder.{u, max u v} k) :
    ∃ e : ((unitOrder.{u, v} k).gradedTensor A).carrier ≃ₐ[k] A.carrier,
      ∀ i, ∀ z ∈ ((unitOrder.{u, v} k).gradedTensor A).grading i, e z ∈ A.grading i :=
  ⟨GradedTensorProduct.lid A.grading, fun _ _ hz => GradedTensorProduct.lid_mem A.grading hz⟩

/-- The unit order is a right unit of `⊗̂` up to graded isomorphism.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem exists_gradedTensor_unitOrder (A : FermionicTopologicalOrder.{u, max u v} k) :
    ∃ e : (A.gradedTensor (unitOrder.{u, v} k)).carrier ≃ₐ[k] A.carrier,
      ∀ i, ∀ z ∈ (A.gradedTensor (unitOrder.{u, v} k)).grading i, e z ∈ A.grading i :=
  ⟨GradedTensorProduct.rid A.grading, fun _ _ hz => GradedTensorProduct.rid_mem A.grading hz⟩

/-- `(A ⊗̂ B) ⊗̂ C` and `A ⊗̂ (B ⊗̂ C)` are super Brauer equivalent.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isSuperBrauerEquivalent_gradedTensor_assoc (A B C : FermionicTopologicalOrder.{u, v} k) :
    ((A.gradedTensor B).gradedTensor C).IsSuperBrauerEquivalent
      (A.gradedTensor (B.gradedTensor C)) :=
  let ⟨e, he⟩ := exists_gradedTensor_assoc A B C
  IsSuperBrauerEquivalent.of_algEquiv e he

/-- `A ⊗̂ B` and `B ⊗̂ A` are super Brauer equivalent.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isSuperBrauerEquivalent_gradedTensor_comm (A B : FermionicTopologicalOrder.{u, v} k) :
    (A.gradedTensor B).IsSuperBrauerEquivalent (B.gradedTensor A) :=
  let ⟨e, he⟩ := exists_gradedTensor_comm A B
  IsSuperBrauerEquivalent.of_algEquiv e he

/-- `[k] ⊗̂ A` and `A` are super Brauer equivalent.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isSuperBrauerEquivalent_unitOrder_gradedTensor
    (A : FermionicTopologicalOrder.{u, max u v} k) :
    ((unitOrder.{u, v} k).gradedTensor A).IsSuperBrauerEquivalent A :=
  let ⟨e, he⟩ := exists_unitOrder_gradedTensor A
  IsSuperBrauerEquivalent.of_algEquiv e he

/-- `A ⊗̂ [k]` and `A` are super Brauer equivalent.

See more: Johnson-Freyd, On the classification of topological orders, §V.A, unnumbered (pdf p. 22).
Catalogue: qt-def-super-brauer-group. -/
theorem isSuperBrauerEquivalent_gradedTensor_unitOrder
    (A : FermionicTopologicalOrder.{u, max u v} k) :
    (A.gradedTensor (unitOrder.{u, v} k)).IsSuperBrauerEquivalent A :=
  let ⟨e, he⟩ := exists_gradedTensor_unitOrder A
  IsSuperBrauerEquivalent.of_algEquiv e he

end FermionicTopologicalOrder
