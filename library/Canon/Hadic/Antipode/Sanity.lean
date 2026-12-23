/-
Tests of antipodes of topological Hopf algebras over a power series ring.
-/
import Canon.Hadic.Antipode
import Canon.Lemmas.Checks.Hadic.AntipodeProducts
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.Hadic.BialgebraLink
import Canon.Lemmas.Hadic.TakeuchiHopf
import Canon.Lemmas.QuantumGroup.UhHopf
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Tests for `Canon.Hadic.Antipode`

The map `Hadic.mulMap k f g` is the only linear map that sends `a ⊗̂ b` to `f(a) g(b)`.  For
`Hadic.IsAntipode`:

* the antipode of a Hopf algebra over `k⟦X⟧`, in Mathlib's sense, is an antipode for its
  coproduct followed by the map to the completed tensor square, as soon as it is bijective;
* the antipode of the Drinfeld–Jimbo algebra `U_h(𝔤)` is an antipode for its coproduct and its
  counit; for `U_h(𝔰𝔩₂)` it is not an involution, and it is not an antipode for the opposite
  coproduct;
* an antipode sends `1` to `1`, a primitive element to its negative and a group-like element to
  its inverse, so the zero map is not an antipode, and the values on the generators `H_i`, `K_i`,
  `E_i` of `U_h(𝔤)` follow from the axioms;
* two antipodes for the same coproduct and counit are equal, so the antipode of `U_h(𝔤)` is the
  only antipode for its coproduct and its counit;
* a matrix of coefficients of a comodule has an invertible transpose.  Takeuchi's free Hopf algebra
  on the coalgebra of matrices with two rows fails this, so its antipode is not an antipode here.
-/

namespace Hadic.AntipodeSanity

open PowerSeries TensorProduct

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-! ### The map `a ⊗̂ b ↦ f(a) g(b)` -/

/-- The value of `mulMap k f g` on `a ⊗̂ b` is `f(a) g(b)`. -/
theorem mulMap_tmul (f g : A →ₗ[k⟦X⟧] A) (a b : A) :
    mulMap k f g (tmul k a b) = f a * g b := by
  rw [mulMap, tmul, completionLinearLift_toCompletion]
  rfl

/-- `mulMap k f g` is the only linear map that sends `a ⊗̂ b` to `f(a) g(b)`. -/
theorem eq_mulMap (f g : A →ₗ[k⟦X⟧] A) (φ : completedTensor k A A →ₗ[k⟦X⟧] A)
    (h : ∀ a b, φ (tmul k a b) = f a * g b) : φ = mulMap k f g := by
  refine completionLinearLift_unique k _ φ fun s => ?_
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a b => exact h a b
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-! ### Examples -/

/-- The antipode of a Hopf algebra over `k⟦X⟧`, in Mathlib's sense, that is separated and
complete is an antipode for its coproduct, read in the completed tensor square, and its
counit, when it is bijective. -/
theorem isAntipode_hopfAlgebra {H : Type*} [Ring H] [HopfAlgebra k⟦X⟧ H]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H]
    (hS : Function.Bijective (HopfAlgebra.antipode k⟦X⟧ (A := H))) :
    IsAntipode k ((toCompletion k (H ⊗[k⟦X⟧] H)).comp (Bialgebra.comulAlgHom k⟦X⟧ H))
      (Bialgebra.counitAlgHom k⟦X⟧ H) (HopfAlgebra.antipode k⟦X⟧) := by
  refine ⟨isBialgebra_of_bialgebra k H, fun x => ⟨?_, ?_⟩, hS⟩
  · rw [AlgHom.comp_apply, mulMap, completionLinearLift_toCompletion]
    exact HopfAlgebra.mul_antipode_rTensor_comul_apply x
  · rw [AlgHom.comp_apply, mulMap, completionLinearLift_toCompletion]
    exact HopfAlgebra.mul_antipode_lTensor_comul_apply x

/-- The antipode of the Drinfeld–Jimbo algebra `U_h(𝔤)` is an antipode for its coproduct and
its counit. -/
theorem isAntipode_antipode [Algebra ℚ k] {I : Type*} (C : QuantumGroup.CartanDatum I)
    (t : k⟦X⟧) :
    IsAntipode k (QuantumGroup.UhB.comul k C t) (QuantumGroup.UhB.counit k C t)
      (QuantumGroup.UhB.antipode k C t) :=
  QuantumGroup.UhB.isAntipode_antipode k C t

/-- The antipode of `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` is bijective but not an involution:
`S(S(E)) = K⁻¹ E K` is not `E`. -/
theorem antipode_antipode_ne :
    Function.Bijective (QuantumGroup.UhB.antipode ℚ (QuantumGroup.CartanDatum.typeA 1) 1) ∧
      ¬ ∀ x, QuantumGroup.UhB.antipode ℚ (QuantumGroup.CartanDatum.typeA 1) 1
        (QuantumGroup.UhB.antipode ℚ (QuantumGroup.CartanDatum.typeA 1) 1 x) = x :=
  ⟨(isAntipode_antipode (QuantumGroup.CartanDatum.typeA 1) 1).bijective,
    fun h => QuantumGroup.UhB.antipode_antipode_E_ne (h _)⟩

/-! ### Consequences -/

variable {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- If `Δ x = a ⊗̂ b + c ⊗̂ d` then `S(a) b + S(c) d = ε(x) 1`. -/
theorem antipode_mul_add (h : IsAntipode k Δ ε S) {x a b c d : A}
    (hx : Δ x = tmul k a b + tmul k c d) :
    S a * b + S c * d = algebraMap k⟦X⟧ A (ε x) := by
  rw [← h.mul_antipode_comul, hx, map_add, mulMap_tmul, mulMap_tmul]
  rfl

/-- If `Δ x = a ⊗̂ b + c ⊗̂ d` then `a S(b) + c S(d) = ε(x) 1`. -/
theorem mul_antipode_add (h : IsAntipode k Δ ε S) {x a b c d : A}
    (hx : Δ x = tmul k a b + tmul k c d) :
    a * S b + c * S d = algebraMap k⟦X⟧ A (ε x) := by
  rw [← h.mul_comul_antipode, hx, map_add, mulMap_tmul, mulMap_tmul]
  rfl

/-- If `Δ x = a ⊗̂ b` then `S(a) b = ε(x) 1`. -/
theorem antipode_mul (h : IsAntipode k Δ ε S) {x a b : A} (hx : Δ x = tmul k a b) :
    S a * b = algebraMap k⟦X⟧ A (ε x) := by
  rw [← h.mul_antipode_comul, hx, mulMap_tmul]
  rfl

/-- If `Δ x = a ⊗̂ b` then `a S(b) = ε(x) 1`. -/
theorem mul_antipode (h : IsAntipode k Δ ε S) {x a b : A} (hx : Δ x = tmul k a b) :
    a * S b = algebraMap k⟦X⟧ A (ε x) := by
  rw [← h.mul_comul_antipode, hx, mulMap_tmul]
  rfl

/-- An antipode sends `1` to `1`. -/
theorem antipode_one (h : IsAntipode k Δ ε S) : S 1 = 1 := by
  have h1 := antipode_mul h (x := 1) (a := 1) (b := 1) (by rw [map_one, tmul_one_one])
  rwa [mul_one, map_one ε, map_one (algebraMap k⟦X⟧ A)] at h1

/-- An antipode sends a primitive element `x`, with `Δ x = x ⊗̂ 1 + 1 ⊗̂ x` and `ε x = 0`, to
`-x`. -/
theorem antipode_of_primitive (h : IsAntipode k Δ ε S) {x : A}
    (hx : Δ x = tmul k x 1 + tmul k 1 x) (h0 : ε x = 0) : S x = -x := by
  have h1 := antipode_mul_add h hx
  rw [mul_one, antipode_one h, one_mul, h0, map_zero] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- An antipode sends a group-like element `g`, with `Δ g = g ⊗̂ g` and `ε g = 1`, to its
inverse. -/
theorem antipode_mul_self_of_groupLike (h : IsAntipode k Δ ε S) {g : A}
    (hg : Δ g = tmul k g g) (h1 : ε g = 1) : S g * g = 1 ∧ g * S g = 1 := by
  refine ⟨?_, ?_⟩
  · rw [antipode_mul h hg, h1, map_one]
  · rw [mul_antipode h hg, h1, map_one]

/-- The axioms give the values on the generators of the Drinfeld–Jimbo algebra `U_h(𝔤)`: every
antipode for its coproduct and its counit sends `H_i` to `-H_i`, `K_i` to `K_i⁻¹` and `E_i` to
`-K_i⁻¹ E_i`. -/
theorem antipode_generators_of_isAntipode [Algebra ℚ k] {I : Type*}
    (C : QuantumGroup.CartanDatum I) (t : k⟦X⟧)
    {S : QuantumGroup.UhB k C t →ₗ[k⟦X⟧] QuantumGroup.UhB k C t}
    (h : IsAntipode k (QuantumGroup.UhB.comul k C t) (QuantumGroup.UhB.counit k C t) S) (i : I) :
    S (QuantumGroup.UhB.H k C t i) = -QuantumGroup.UhB.H k C t i ∧
      S (QuantumGroup.UhB.K k C t i : QuantumGroup.UhB k C t) =
        (((QuantumGroup.UhB.K k C t i)⁻¹ : (QuantumGroup.UhB k C t)ˣ) :
          QuantumGroup.UhB k C t) ∧
      S (QuantumGroup.UhB.E k C t i) =
        -((((QuantumGroup.UhB.K k C t i)⁻¹ : (QuantumGroup.UhB k C t)ˣ) :
          QuantumGroup.UhB k C t) * QuantumGroup.UhB.E k C t i) := by
  have hK : S (QuantumGroup.UhB.K k C t i : QuantumGroup.UhB k C t) =
      (((QuantumGroup.UhB.K k C t i)⁻¹ : (QuantumGroup.UhB k C t)ˣ) :
        QuantumGroup.UhB k C t) :=
    (Units.eq_inv_of_mul_eq_one_left (antipode_mul_self_of_groupLike h
      (QuantumGroup.UhB.comul_K k C t i) (QuantumGroup.UhB.counit_K k C t i)).2)
  refine ⟨antipode_of_primitive h (QuantumGroup.UhB.comul_H k C t i)
    (QuantumGroup.UhB.counit_H k C t i), hK, ?_⟩
  have h1 := antipode_mul_add h (QuantumGroup.UhB.comul_E k C t i)
  rw [mul_one, hK, QuantumGroup.UhB.counit_E, map_zero] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- The zero map is not an antipode of a nonzero algebra. -/
theorem not_isAntipode_zero [Nontrivial A] : ¬IsAntipode k Δ ε (0 : A →ₗ[k⟦X⟧] A) := fun h =>
  zero_ne_one (antipode_one h)

/-- The antipode of `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` is not an antipode for the opposite
coproduct: `S(1) E + S(E) K = E - K⁻¹ E K` is not `0`. -/
theorem not_isAntipode_comm_comul :
    ¬IsAntipode ℚ
      ((completedTensorComm ℚ _ _).comp
        (QuantumGroup.UhB.comul ℚ (QuantumGroup.CartanDatum.typeA 1) 1))
      (QuantumGroup.UhB.counit ℚ (QuantumGroup.CartanDatum.typeA 1) 1)
      (QuantumGroup.UhB.antipode ℚ (QuantumGroup.CartanDatum.typeA 1) 1) := by
  intro h
  have h1 := antipode_mul_add h (x := QuantumGroup.UhB.E ℚ (QuantumGroup.CartanDatum.typeA 1) 1 0)
    (by rw [AlgHom.comp_apply, QuantumGroup.UhB.comul_E, map_add, completedTensorComm_tmul,
      completedTensorComm_tmul])
  rw [QuantumGroup.UhB.antipode_one, one_mul, QuantumGroup.UhB.antipode_E,
    QuantumGroup.UhB.counit_E, map_zero, neg_mul, add_neg_eq_zero] at h1
  exact QuantumGroup.UhB.K_inv_mul_E_mul_K_ne h1.symm

/-! ### The antipode is invertible -/

open scoped Matrix in
/-- The coefficients of a comodule, with `Δ(z i j) = ∑ z i l ⊗̂ z l j` and `ε(z i j) = δ i j`, form
a matrix whose transpose is invertible: the inverse has the entries `S⁻¹(z j i)`. -/
theorem isUnit_transpose (h : IsAntipode k Δ ε S) {n : Type*} [Fintype n] [DecidableEq n]
    {z : Matrix n n A} (hz : ∀ i j, Δ (z i j) = ∑ l, tmul k (z i l) (z l j))
    (hε : ∀ i j, ε (z i j) = (1 : Matrix n n k⟦X⟧) i j) : IsUnit zᵀ := by
  let T := (LinearEquiv.ofBijective S h.bijective).symm
  have hT : ∀ x, S (T x) = x := (LinearEquiv.ofBijective S h.bijective).apply_symm_apply
  have hT' : ∀ x, T (S x) = x := (LinearEquiv.ofBijective S h.bijective).symm_apply_apply
  have hm : ∀ x y, T (x * y) = T y * T x := fun x y => h.bijective.1 (by
    rw [hT, Checks.HadicHopf.antipode_mul h, hT, hT])
  have h1 : ∀ i j, T (algebraMap k⟦X⟧ A ((1 : Matrix n n k⟦X⟧) i j)) =
      (1 : Matrix n n A) i j := fun i j => h.bijective.1 (by
    rw [hT, Matrix.one_apply, Matrix.one_apply]
    split <;> simp [antipode_one h])
  have hs : ∀ f g i j, T (mulMap k f g (Δ (z i j))) = ∑ l, T (g (z l j)) * T (f (z i l)) :=
    fun f g i j => by simp_rw [hz, map_sum, mulMap_tmul, hm]
  refine ⟨⟨zᵀ, zᵀ.map T, ?_, ?_⟩, rfl⟩ <;> ext i j
  · rw [← Matrix.transpose_one, Matrix.transpose_apply, ← h1, ← hε, ← (h.mul_comul _).2, hs]
    exact Finset.sum_congr rfl fun l _ => by rw [hT']; rfl
  · rw [← Matrix.transpose_one, Matrix.transpose_apply, ← h1, ← hε, ← (h.mul_comul _).1, hs]
    exact Finset.sum_congr rfl fun l _ => by rw [hT']; rfl

/-- The antipode of Takeuchi's free Hopf algebra on the coalgebra of matrices with two rows, over
`ℚ⟦X⟧` and in Mathlib's sense, is not an antipode in the sense of this file: it is not
invertible. -/
theorem not_isAntipode_takeuchiHopf :
    ¬IsAntipode ℚ ((toCompletion ℚ (TakeuchiHopf ℚ⟦X⟧ X ⊗[ℚ⟦X⟧] TakeuchiHopf ℚ⟦X⟧ X)).comp
      (Bialgebra.comulAlgHom ℚ⟦X⟧ (TakeuchiHopf ℚ⟦X⟧ X)))
      (Bialgebra.counitAlgHom ℚ⟦X⟧ (TakeuchiHopf ℚ⟦X⟧ X)) (HopfAlgebra.antipode ℚ⟦X⟧) := fun h =>
  not_isUnit_transpose_gen ℚ (isUnit_transpose h
    (fun i j => (congrArg (toCompletion ℚ _) (TakeuchiHopf.comul_gen ℚ⟦X⟧ X 0 i j)).trans
      (map_sum _ _ _)) (TakeuchiHopf.counit_gen ℚ⟦X⟧ X 0))

/-! ### Uniqueness -/

/-- The linear map `(A ⊗̂ A) ⊗̂ A → A` that sends `z ⊗̂ c` to `m(z) g(c)`. -/
noncomputable def tripleLeft (m : completedTensor k A A →ₗ[k⟦X⟧] A) (g : A →ₗ[k⟦X⟧] A) :
    completedTensor k (completedTensor k A A) A →ₗ[k⟦X⟧] A :=
  completionLinearLift k (LinearMap.mul' k⟦X⟧ A ∘ₗ TensorProduct.map m g)

/-- The linear map `A ⊗̂ (A ⊗̂ A) → A` that sends `a ⊗̂ z` to `f(a) m(z)`. -/
noncomputable def tripleRight (f : A →ₗ[k⟦X⟧] A) (m : completedTensor k A A →ₗ[k⟦X⟧] A) :
    completedTensor k A (completedTensor k A A) →ₗ[k⟦X⟧] A :=
  completionLinearLift k (LinearMap.mul' k⟦X⟧ A ∘ₗ TensorProduct.map f m)

variable (k) in
omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The linear map `b ↦ b ⊗̂ c` from `B` to `B ⊗̂ A`. -/
noncomputable def tmulRight (B : Type*) [Ring B] [Algebra k⟦X⟧ B] (c : A) :
    B →ₗ[k⟦X⟧] completedTensor k B A :=
  (toCompletion k (B ⊗[k⟦X⟧] A)).toLinearMap ∘ₗ (TensorProduct.mk k⟦X⟧ B A).flip c

/-- The element `∑ f(a) g(b) h(c)` of `A` attached to an element `∑ (a ⊗̂ b) ⊗̂ c` of
`(A ⊗̂ A) ⊗̂ A`, the product bracketed on the left. -/
noncomputable def tripleMulLeft (f g h : A →ₗ[k⟦X⟧] A)
    (w : completedTensor k (completedTensor k A A) A) : A :=
  tripleLeft (mulMap k f g) h w

/-- The element `∑ f(a) g(b) h(c)` of `A` attached to an element `∑ (a ⊗̂ b) ⊗̂ c` of
`(A ⊗̂ A) ⊗̂ A`, computed on its image `∑ a ⊗̂ (b ⊗̂ c)` under the associativity map, the product
bracketed on the right. -/
noncomputable def tripleMulRight (f g h : A →ₗ[k⟦X⟧] A)
    (w : completedTensor k (completedTensor k A A) A) : A :=
  tripleRight f (mulMap k g h) (completedTensorAssoc k A w)

/-- The value `m(z) g(c)` of `tripleLeft m g` on `z ⊗̂ c`. -/
noncomputable def tripleLeftOn (m : completedTensor k A A →ₗ[k⟦X⟧] A) (g : A →ₗ[k⟦X⟧] A)
    (z : completedTensor k A A) (c : A) : A :=
  tripleLeft m g (tmul k z c)

/-- The value `f(a) m(z)` of `tripleRight f m` on `a ⊗̂ z`. -/
noncomputable def tripleRightOn (f : A →ₗ[k⟦X⟧] A) (m : completedTensor k A A →ₗ[k⟦X⟧] A)
    (a : A) (z : completedTensor k A A) : A :=
  tripleRight f m (tmul k a z)

theorem tripleLeftOn_eq (m : completedTensor k A A →ₗ[k⟦X⟧] A) (g : A →ₗ[k⟦X⟧] A)
    (z : completedTensor k A A) (c : A) : tripleLeftOn m g z c = m z * g c := by
  have h1 : completionLinearLift k (LinearMap.mul' k⟦X⟧ A ∘ₗ TensorProduct.map m g)
        (toCompletion k (completedTensor k A A ⊗[k⟦X⟧] A) (z ⊗ₜ[k⟦X⟧] c)) =
      (LinearMap.mul' k⟦X⟧ A ∘ₗ TensorProduct.map m g) (z ⊗ₜ[k⟦X⟧] c) :=
    completionLinearLift_toCompletion k _ _
  have h2 : (LinearMap.mul' k⟦X⟧ A ∘ₗ TensorProduct.map m g) (z ⊗ₜ[k⟦X⟧] c) = m z * g c :=
    (LinearMap.comp_apply _ _ _).trans
      ((congrArg _ (TensorProduct.map_tmul m g z c)).trans (LinearMap.mul'_apply ..))
  exact h1.trans h2

theorem tripleRightOn_eq (f : A →ₗ[k⟦X⟧] A) (m : completedTensor k A A →ₗ[k⟦X⟧] A)
    (a : A) (z : completedTensor k A A) : tripleRightOn f m a z = f a * m z := by
  have h1 : completionLinearLift k (LinearMap.mul' k⟦X⟧ A ∘ₗ TensorProduct.map f m)
        (toCompletion k (A ⊗[k⟦X⟧] completedTensor k A A) (a ⊗ₜ[k⟦X⟧] z)) =
      (LinearMap.mul' k⟦X⟧ A ∘ₗ TensorProduct.map f m) (a ⊗ₜ[k⟦X⟧] z) :=
    completionLinearLift_toCompletion k _ _
  have h2 : (LinearMap.mul' k⟦X⟧ A ∘ₗ TensorProduct.map f m) (a ⊗ₜ[k⟦X⟧] z) = f a * m z :=
    (LinearMap.comp_apply _ _ _).trans
      ((congrArg _ (TensorProduct.map_tmul f m a z)).trans (LinearMap.mul'_apply ..))
  exact h1.trans h2

/-- The two ways of multiplying three factors agree. -/
theorem tripleMulRight_eq (f g h : A →ₗ[k⟦X⟧] A)
    (w : completedTensor k (completedTensor k A A) A) :
    tripleMulRight f g h w = tripleMulLeft f g h w := by
  have ext3 : ∀ {g₁ g₂ : completedTensor k (completedTensor k A A) A →ₗ[k⟦X⟧] A},
      (∀ a b c : A, g₁ (tmul k (tmul k a b) c) = g₂ (tmul k (tmul k a b) c)) → g₁ = g₂ := by
    intro g₁ g₂ h
    refine completedTensor_linearMap_ext k fun z c => ?_
    have e : g₁ ∘ₗ tmulRight k (completedTensor k A A) c =
        g₂ ∘ₗ tmulRight k (completedTensor k A A) c :=
      completedTensor_linearMap_ext k fun a b => h a b c
    exact LinearMap.congr_fun e z
  have key : tripleRight f (mulMap k g h) ∘ₗ (completedTensorAssoc k A).toLinearMap =
      tripleLeft (mulMap k f g) h := by
    refine ext3 fun a b c => ?_
    have e1 : completedTensorAssoc k A (tmul k (tmul k a b) c) = tmul k a (tmul k b c) :=
      completedTensorAssoc_tmul k A a b c
    have e2 : tripleRight f (mulMap k g h) (tmul k a (tmul k b c)) =
        f a * mulMap k g h (tmul k b c) := tripleRightOn_eq f _ a _
    have e3 : tripleLeft (mulMap k f g) h (tmul k (tmul k a b) c) =
        mulMap k f g (tmul k a b) * h c := tripleLeftOn_eq _ h _ c
    refine ((congrArg (tripleRight f (mulMap k g h)) e1).trans e2).trans (Eq.trans ?_ e3.symm)
    rw [mulMap_tmul, mulMap_tmul, mul_assoc]
  exact LinearMap.congr_fun key w

/-- The element `∑ f(a₁) g(a₂) h(c)` of `A` attached to an element `y = ∑ a ⊗̂ c` of `A ⊗̂ A`,
where `Δ a = ∑ a₁ ⊗ a₂`: the product of three factors on `(Δ ⊗̂ id)(y)`. -/
noncomputable def comulMulLeft (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (f g h : A →ₗ[k⟦X⟧] A)
    (y : completedTensor k A A) : A :=
  tripleLeft (mulMap k f g) h (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) y)

/-- The element `∑ f(a) g(c₁) h(c₂)` of `A` attached to an element `y = ∑ a ⊗̂ c` of `A ⊗̂ A`,
where `Δ c = ∑ c₁ ⊗ c₂`: the product of three factors on `(id ⊗̂ Δ)(y)`. -/
noncomputable def comulMulRight (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (f g h : A →ₗ[k⟦X⟧] A)
    (y : completedTensor k A A) : A :=
  tripleRight f (mulMap k g h) (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ y)

theorem comulMulLeft_eq (f g h : A →ₗ[k⟦X⟧] A) (y : completedTensor k A A) :
    comulMulLeft Δ f g h y = mulMap k (mulMap k f g ∘ₗ Δ.toLinearMap) h y := by
  have e : tripleLeft (mulMap k f g) h ∘ₗ
      (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)).toLinearMap =
        mulMap k (mulMap k f g ∘ₗ Δ.toLinearMap) h :=
    eq_mulMap _ _ _ fun a c =>
      (congrArg (tripleLeft (mulMap k f g) h)
        (completedTensorMap_tmul k Δ (AlgHom.id k⟦X⟧ A) a c)).trans
        (tripleLeftOn_eq (mulMap k f g) h (Δ a) c)
  exact LinearMap.congr_fun e y

theorem comulMulRight_eq (f g h : A →ₗ[k⟦X⟧] A) (y : completedTensor k A A) :
    comulMulRight Δ f g h y = mulMap k f (mulMap k g h ∘ₗ Δ.toLinearMap) y := by
  have e : tripleRight f (mulMap k g h) ∘ₗ
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ).toLinearMap =
        mulMap k f (mulMap k g h ∘ₗ Δ.toLinearMap) :=
    eq_mulMap _ _ _ fun a c =>
      (congrArg (tripleRight f (mulMap k g h))
        (completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) Δ a c)).trans
        (tripleRightOn_eq f (mulMap k g h) a (Δ c))
  exact LinearMap.congr_fun e y

/-- For a coassociative coproduct, `∑ f(x₁) g(x₂) h(x₃)` does not depend on the bracketing. -/
theorem comulMulRight_comul (hΔ : IsCoassociative k A Δ) (f g h : A →ₗ[k⟦X⟧] A) (x : A) :
    comulMulRight Δ f g h (Δ x) = comulMulLeft Δ f g h (Δ x) :=
  (congrArg (tripleRight f (mulMap k g h)) (IsCoassociative.apply k hΔ x)).symm.trans
    (tripleMulRight_eq f g h _)

/-- An antipode is unique: two antipodes for the same coproduct and counit are equal. -/
theorem eq_of_isAntipode {S S' : A →ₗ[k⟦X⟧] A} (h : IsAntipode k Δ ε S)
    (h' : IsAntipode k Δ ε S') : S = S' := by
  have hΔ : IsCoassociative k A Δ := h.isBialgebra.coassoc
  have hl := h.isBialgebra.mulMap_counit_comul
  have hr := h.isBialgebra.mulMap_comul_counit
  -- the antipode laws as equalities of linear maps
  have a1 : mulMap k S LinearMap.id ∘ₗ Δ.toLinearMap =
      Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap := LinearMap.ext h.mul_antipode_comul
  have a2 : mulMap k LinearMap.id S' ∘ₗ Δ.toLinearMap =
      Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap := LinearMap.ext h'.mul_comul_antipode
  -- `∑ S(x₁) ε(x₂) = S(x)` and `∑ ε(x₁) S'(x₂) = S'(x)`
  have e3 : mulMap k S (Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap) =
      S ∘ₗ mulMap k LinearMap.id (Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap) :=
    (eq_mulMap _ _ _ fun a b => by
      rw [LinearMap.comp_apply, mulMap_tmul, LinearMap.comp_apply, Algebra.linearMap_apply,
        LinearMap.id_apply, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
        ← Algebra.commutes, ← Algebra.smul_def]).symm
  have e4 : mulMap k (Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap) S' =
      S' ∘ₗ mulMap k (Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap) LinearMap.id :=
    (eq_mulMap _ _ _ fun a b => by
      rw [LinearMap.comp_apply, mulMap_tmul, LinearMap.comp_apply, Algebra.linearMap_apply,
        LinearMap.id_apply, ← Algebra.smul_def, map_smul, ← Algebra.smul_def]).symm
  ext x
  have s1 : S x = comulMulRight Δ S LinearMap.id S' (Δ x) := by
    rw [comulMulRight_eq, a2, e3, LinearMap.comp_apply, hr]
  have s2 : S' x = comulMulLeft Δ S LinearMap.id S' (Δ x) := by
    rw [comulMulLeft_eq, a1, e4, LinearMap.comp_apply, hl]
  exact s1.trans ((comulMulRight_comul hΔ S LinearMap.id S' x).trans s2.symm)

/-- The antipode of the Drinfeld–Jimbo algebra `U_h(𝔤)` is the only antipode for its coproduct
and its counit. -/
theorem eq_antipode_of_isAntipode [Algebra ℚ k] {I : Type*} (C : QuantumGroup.CartanDatum I)
    (t : k⟦X⟧) {S : QuantumGroup.UhB k C t →ₗ[k⟦X⟧] QuantumGroup.UhB k C t}
    (h : IsAntipode k (QuantumGroup.UhB.comul k C t) (QuantumGroup.UhB.counit k C t) S) :
    S = QuantumGroup.UhB.antipode k C t :=
  eq_of_isAntipode h (isAntipode_antipode C t)

end Hadic.AntipodeSanity
