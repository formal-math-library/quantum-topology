/-
Tests for the Hilbert space of the circle of a unitary surface theory.
-/
import Canon.Bordism.CircleHilbertSpace
import Canon.Lemmas.Bordism.CircleHilbertSpace
import Canon.Lemmas.Bordism.ColouringCoeff
import Canon.Lemmas.Bordism.EulerLoopSurface
import Canon.Lemmas.Bordism.EulerSurfaceTheory
import Canon.Lemmas.Bordism.PureTensor

/-!
# Tests for `circleSpace`
-/

namespace BordismB

open ClosedOrientedManifold
open scoped Manifold ContDiff ComplexConjugate TensorProduct

namespace UnitarySurfaceTheory

/-- **Value.**  In the rank-one theory of the Euler characteristic the Hilbert space of the
circle is the complex line with its usual inner product, and its form is the product. -/
theorem circleSpace_form_euler (κ : ℝ) (x y : ℂ) :
    (euler κ).circleSpace.1.2.1 x y = x * y ∧
      inner ℂ (x : (euler κ).H circle) y = y * conj x :=
  ⟨rfl, RCLike.inner_apply x y⟩

/-- **Value.**  In the rank-one theory the involution is the complex conjugation. -/
theorem circleSpace_star_euler (κ : ℝ) (x : ℂ) : (euler κ).circleSpace.1.2.2 x = conj x :=
  rfl

/-- **Value.**  In the rank-one theory every space is the complex line, and the identification
of the space of a circle with `H` is the identity of the line. -/
theorem circleSpace_ident_euler (κ : ℝ) (M : ClosedOrientedManifold 1) [ConnectedSpace M.carrier]
    (x : ℂ) : (euler κ).circleSpace.1.1.1 M x = x :=
  rfl

/-- **Non-example.**  The form is not the inner product: in the rank-one theory `(i, i) = -1`
and `⟨i, i⟩ = 1`. -/
theorem circleSpace_form_euler_I (κ : ℝ) :
    (euler κ).circleSpace.1.2.1 Complex.I Complex.I = -1 ∧
      inner ℂ (Complex.I : (euler κ).H circle) Complex.I = (1 : ℂ) := by
  refine ⟨((circleSpace_form_euler κ _ _).1).trans Complex.I_mul_I, ?_⟩
  exact (RCLike.inner_apply Complex.I Complex.I).trans (by simp)

/-- **Non-example.**  The involution is not the identity, and it is not linear: in the rank-one
theory `i* = -i`. -/
theorem circleSpace_star_euler_I (κ : ℝ) : (euler κ).circleSpace.1.2.2 Complex.I = -Complex.I :=
  (circleSpace_star_euler κ _).trans Complex.conj_I

/-- **Value.**  In the colouring theory with `n` colours the Hilbert space of the circle is
`ℂⁿ`, with the orthonormal basis `x` of the colours: the involution is the conjugation of the
coordinates, `(∑ k, c_k x_k)* = ∑ k, conj c_k x_k`, and the form is `(x_i, x_j) = δ_{ij}`. -/
theorem circleSpace_colouring (n : ℕ) (c : Fin n → ℂ) (i j : Fin n) :
    Module.finrank ℂ ((colouring n).H circle) = n ∧
      (colouring n).circleSpace.1.2.2 (∑ k, c k • colouringBasis n k) =
        ∑ k, conj (c k) • colouringBasis n k ∧
      (colouring n).circleSpace.1.2.1 (colouringBasis n i) (colouringBasis n j) =
        if i = j then 1 else 0 := by
  refine ⟨finrank_colouring_circle n, ?_, colouring_circleForm_basis n i j⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => (map_smulₛₗ _ _ _).trans
    (congrArg (conj (c k) • ·) (colouring_circleStar_basis n k))

variable (T : UnitarySurfaceTheory)

/-- **Property.**  The three facts that the value carries give the form from the involution and
the inner product, `(x, y) = ⟨x, y*⟩`, linear in `x`, and make the involution anti-unitary,
`⟨x*, y*⟩ = ⟨y, x⟩`. -/
theorem circleSpace_form_eq_inner (x y : T.H circle) :
    T.circleSpace.1.2.1 x y = inner ℂ (T.circleSpace.1.2.2 y) x ∧
      inner ℂ (T.circleSpace.1.2.2 x) (T.circleSpace.1.2.2 y) = inner ℂ y x := by
  obtain ⟨-, -, -, -, h₁, h₂, h₃⟩ := T.circleSpace.2
  refine ⟨by rw [← h₃, h₂], ?_⟩
  rw [← h₃, h₂, h₁, h₃]

/-- **Property.**  The form of the Hilbert space of the circle is symmetric and
non-degenerate. -/
theorem circleSpace_form_comm (x y : T.H circle) :
    T.circleSpace.1.2.1 x y = T.circleSpace.1.2.1 y x ∧
      ((∀ z, T.circleSpace.1.2.1 x z = 0) → x = 0) :=
  ⟨T.circleForm_symm x y, T.circleForm_left_injective x⟩

/-- **Property.**  The involution is conjugate-linear, and `x** = x`. -/
theorem circleSpace_star_conj_linear (c : ℂ) (x y : T.H circle) :
    T.circleSpace.1.2.2 (c • x + y) = conj c • T.circleSpace.1.2.2 x + T.circleSpace.1.2.2 y ∧
      T.circleSpace.1.2.2 (T.circleSpace.1.2.2 x) = x :=
  ⟨(T.circleStar_add (c • x) y).trans (congrArg (· + T.circleStar y) (T.circleStar_smul c x)),
    T.circleStar_circleStar x⟩

/-- **Property.**  The involution is determined by `(x, y*) = ⟨x, y⟩`, the inner product being
linear in `x`: it is the only map with this property. -/
theorem circleSpace_star_unique (y w : T.H circle) :
    (∀ z, T.circleSpace.1.2.1 z w = inner ℂ y z) ↔ w = T.circleSpace.1.2.2 y := by
  refine ⟨fun h => ?_, fun h z => h ▸ T.circleForm_circleStar z y⟩
  refine eq_of_sub_eq_zero (T.circleForm_left_injective _ fun z => ?_)
  rw [T.circleForm_symm, map_sub, sub_eq_zero]
  exact (h z).trans (T.circleForm_circleStar z y).symm

/-- **Property.**  The form does not depend on the identification of the circle with the
opposite orientation with the circle: every orientation-preserving diffeomorphism `g` from the
circle to its reverse gives the same form. -/
theorem circleSpace_form_independent
    (g : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.reverse.carrier)
    (hg : circle.orientation.Preserves circle.reverse.orientation g) (x y : T.H circle) :
    T.circleSpace.1.2.1 x y = T.pairing circle x (T.U g hg y) :=
  T.circleForm_eq_pairing_U g hg x y

/-- **Property.**  The forms of all circles descend to the form of `H`: for a connected `Σ`
the form `(x, y)_Σ` is the form of `H` at the vectors of `H` with which `x` and `y` are
identified. -/
theorem pairing_descends {M : ClosedOrientedManifold 1} [ConnectedSpace M.carrier] (x : T.H M)
    (y : T.H M.reverse) :
    T.pairing M x y =
      T.circleSpace.1.2.1 (T.circleSpace.1.1.1 M x) (T.circleSpace.1.1.1 M.reverse y) :=
  T.pairing_eq_circleForm_circleIdent x y

/-- **Property.**  The maps `y ↦ y*` of all circles descend to the involution of `H`. -/
theorem star_descends {M : ClosedOrientedManifold 1} [ConnectedSpace M.carrier] (x : T.H M) :
    T.circleSpace.1.2.2 (T.circleSpace.1.1.1 M x) = T.circleSpace.1.1.1 M.reverse (T.star M x) :=
  T.circleStar_circleIdent x

/-- **Property.**  The identification of the spaces of the circles with `H` is canonical: it is
the map of every orientation-preserving diffeomorphism from a connected `Σ` to the standard
circle, two such diffeomorphisms have the same map, and the map of a diffeomorphism of the
standard circle is the identity of `H`. -/
theorem circleSpace_ident_canonical {M : ClosedOrientedManifold 1} [ConnectedSpace M.carrier]
    (f g : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hf : M.orientation.Preserves circle.orientation f)
    (hg : M.orientation.Preserves circle.orientation g) (x : T.H M) :
    T.circleSpace.1.1.1 M x = T.U f hf x ∧ T.U f hf x = T.U g hg x ∧
      ∀ (d : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
        (hd : circle.orientation.Preserves circle.orientation d) (z : T.H circle),
        T.U d hd z = z :=
  ⟨T.circleIdent_eq f hf x, T.U_eq_of_connected f g hf hg x, fun d hd z => T.U_circle d hd z⟩

/-- **Property.**  The identifications are unitary, and they carry the map of every
orientation-preserving diffeomorphism between two circles to the identity of `H`: the circles
`Σ₁` and `Σ₂` have the same vectors of `H`. -/
theorem circleSpace_ident_U {M N : ClosedOrientedManifold 1} [ConnectedSpace M.carrier]
    [ConnectedSpace N.carrier] (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x y : T.H M) :
    T.circleSpace.1.1.1 N (T.U f hf x) = T.circleSpace.1.1.1 M x ∧
      inner ℂ (T.circleSpace.1.1.1 M x) (T.circleSpace.1.1.1 M y) = inner ℂ x y :=
  ⟨T.circleIdent_U f hf x, (T.circleIdent M).inner_map_map x y⟩

/-- **Value.**  In the rank-one theory the space of every closed one-manifold is the complex
line, and the identification of `H^{⊗n}` with the space of a manifold with `n` circles as
components carries `x₁ ⊗ ⋯ ⊗ xₙ` to the product of the numbers. -/
theorem circleSpace_tensorPower_euler (κ : ℝ) {n : ℕ} (M : ClosedOrientedManifold 1)
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ) (x : Fin n → ℂ) :
    (euler κ).circleSpace.1.1.2 n M φ hφ (PiTensorProduct.tprod ℂ x) = ∏ i, x i :=
  ((euler κ).circleSpace.2.2.2.1 n M φ hφ x).trans (euler_pureTensor κ x)

/-- **Property.**  For the `n` standard circles, listed by the identity, the identification of
`H^{⊗n}` is built from the isomorphisms of the theory: the empty tensor goes to the vector `1`
of the space of the empty manifold, and `x₀ ⊗ x₁ ⊗ ⋯ ⊗ xₙ` to the tensor product of `x₀` with
the image of `x₁ ⊗ ⋯ ⊗ xₙ`. -/
theorem circleSpace_tensorPower_succ {n : ℕ} (x₀ : Fin 0 → T.H circle)
    (x : Fin (n + 1) → T.H circle) :
    T.unit (T.circleSpace.1.1.2 0 (BraidRep.tensorPow circle 0) (Diffeomorph.refl (𝓡 1) _ ∞)
        (preserves_refl _) (PiTensorProduct.tprod ℂ x₀)) = 1 ∧
      T.circleSpace.1.1.2 (n + 1) (BraidRep.tensorPow circle (n + 1)) (Diffeomorph.refl (𝓡 1) _ ∞)
          (preserves_refl _) (PiTensorProduct.tprod ℂ x) =
        T.tensor circle (BraidRep.tensorPow circle n)
          (x 0 ⊗ₜ[ℂ] T.circleSpace.1.1.2 n (BraidRep.tensorPow circle n)
            (Diffeomorph.refl (𝓡 1) _ ∞) (preserves_refl _)
            (PiTensorProduct.tprod ℂ (Fin.tail x))) := by
  have key : ∀ {m : ℕ} (y : Fin m → T.H circle),
      T.circleSpace.1.1.2 m (BraidRep.tensorPow circle m) (Diffeomorph.refl (𝓡 1) _ ∞)
        (preserves_refl _) (PiTensorProduct.tprod ℂ y) = T.pureTensor y := fun {m} y =>
    (T.U_refl _ _).symm.trans (T.circleSpace.2.2.2.1 m _ _ (preserves_refl _) y)
  refine ⟨?_, ?_⟩
  · rw [key x₀]
    exact T.unit.apply_symm_apply 1
  · rw [key x, key (Fin.tail x)]
    rfl

/-- **Property.**  The identification of `H^{⊗n}` with the space of a manifold with `n` circles
as components carries the product of the inner products to the inner product. -/
theorem circleSpace_tensorPower_inner {n : ℕ} (M : ClosedOrientedManifold 1)
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ)
    (x y : Fin n → T.H circle) :
    inner ℂ (T.circleSpace.1.1.2 n M φ hφ (PiTensorProduct.tprod ℂ x))
        (T.circleSpace.1.1.2 n M φ hφ (PiTensorProduct.tprod ℂ y)) =
      ∏ i, inner ℂ (x i) (y i) := by
  rw [← (T.U φ hφ).inner_map_map, T.circleSpace.2.2.2.1, T.circleSpace.2.2.2.1]
  exact T.inner_pureTensor x y

/-- **Property.**  For one circle the two identifications agree: the identification of
`H^{⊗1}` with the space of a circle `M`, followed by the identification of the space of `M`
with `H`, carries the tensor `x` to the vector `x`. -/
theorem circleSpace_tensorPower_one (M : ClosedOrientedManifold 1) [ConnectedSpace M.carrier]
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle 1).carrier)
    (hφ : M.orientation.Preserves (BraidRep.tensorPow circle 1).orientation φ) (x : T.H circle) :
    T.circleSpace.1.1.1 M (T.circleSpace.1.1.2 1 M φ hφ (PiTensorProduct.tprod ℂ ![x])) = x := by
  rw [T.circleSpace.2.1 M (φ.trans (sumEmpty circle))
    (preserves_trans hφ (preserves_sumEmpty circle)),
    T.U_trans φ hφ (sumEmpty circle) (preserves_sumEmpty circle), T.circleSpace.2.2.2.1]
  exact T.U_sumEmpty_pureTensor x

/-- **Value.**  The standard circle is listed by the inverse of the diffeomorphism
`S¹ ⊔ ∅ ≃ S¹`, and the identification of `H^{⊗1}` with its space `H` carries the tensor `x` to
`x`. -/
theorem circleSpace_tensorPower_circle (x : T.H circle) :
    T.circleSpace.1.1.2 1 circle (sumEmpty circle).symm
      (preserves_symm _ (preserves_sumEmpty circle)) (PiTensorProduct.tprod ℂ ![x]) = x := by
  have h := congrArg (T.U (sumEmpty circle) (preserves_sumEmpty circle))
    (T.circleSpace.2.2.2.1 1 circle (sumEmpty circle).symm
      (preserves_symm _ (preserves_sumEmpty circle)) ![x])
  exact (T.U_apply_symm (sumEmpty circle) (preserves_sumEmpty circle) _).symm.trans
    (h.trans (T.U_sumEmpty_pureTensor x))

/-- **Property.**  Let the components of `M` be listed by `φ`.  Every permutation `σ` of the
`n` components is the permutation of some orientation-preserving diffeomorphism of `M`, whose
map permutes the tensor factors in the same way; and a diffeomorphism that carries every
component to itself acts as the identity of `H^{⊗n}`. -/
theorem circleSpace_perm {n : ℕ} (M : ClosedOrientedManifold 1)
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ)
    (σ : Equiv.Perm (Fin n)) (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier)
    (hf : M.orientation.Preserves M.orientation f)
    (h : ∀ i z, φ (f (φ.symm (circleIncl n i z))) ∈ Set.range (circleIncl n i))
    (x : Fin n → T.H circle) :
    (∃ (g : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier) (hg : M.orientation.Preserves M.orientation g),
        (∀ j z, φ (g (φ.symm (circleIncl n j z))) ∈ Set.range (circleIncl n (σ j))) ∧
          ∀ y : Fin n → T.H circle,
            T.U g hg (T.circleSpace.1.1.2 n M φ hφ (PiTensorProduct.tprod ℂ y)) =
              T.circleSpace.1.1.2 n M φ hφ (PiTensorProduct.tprod ℂ (y ∘ σ.symm))) ∧
      T.U f hf (T.circleSpace.1.1.2 n M φ hφ (PiTensorProduct.tprod ℂ x)) =
        T.circleSpace.1.1.2 n M φ hφ (PiTensorProduct.tprod ℂ x) := by
  obtain ⟨g, hg, h₁, -⟩ := T.exists_U_pureTensor_perm n σ
  have h₂ : ∀ j z, φ ((φ.trans (g.trans φ.symm)) (φ.symm (circleIncl n j z))) ∈
      Set.range (circleIncl n (σ j)) := fun j z => by
    simpa using h₁ j z
  exact ⟨⟨φ.trans (g.trans φ.symm), preserves_trans hφ (preserves_trans hg (preserves_symm φ hφ)),
    h₂, T.circleSpace.2.2.2.2.1 n M M φ hφ φ hφ _ _ σ h₂⟩,
    T.circleSpace.2.2.2.2.1 n M M φ hφ φ hφ f hf 1 h x⟩

/-- **Property.**  Let the components of `M` and of `M'` be listed by `φ` and `ψ`.  Every
orientation-preserving diffeomorphism from `M` to `M'` carries the components of `M` to those
of `M'` by a permutation, and its map permutes the tensor factors by the same permutation. -/
theorem circleSpace_perm_of_diffeomorph {n : ℕ} (M M' : ClosedOrientedManifold 1)
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ)
    (ψ : M'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hψ : M'.orientation.Preserves (BraidRep.tensorPow circle n).orientation ψ)
    (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier) (hf : M.orientation.Preserves M'.orientation f) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i z, ψ (f (φ.symm (circleIncl n i z))) ∈ Set.range (circleIncl n (σ i))) ∧
        ∀ x : Fin n → T.H circle,
          T.U f hf (T.circleSpace.1.1.2 n M φ hφ (PiTensorProduct.tprod ℂ x)) =
            T.circleSpace.1.1.2 n M' ψ hψ (PiTensorProduct.tprod ℂ (x ∘ σ.symm)) := by
  obtain ⟨σ, hσ⟩ := exists_perm_forall_circleIncl_mem_range (φ.symm.trans (f.trans ψ))
  exact ⟨σ, hσ, T.circleSpace.2.2.2.2.1 n M M' φ hφ ψ hψ f hf σ hσ⟩

/-- **Property.**  The identification of `H^{⊗n}` with the space of `M` depends on the listing
of the components only: if the `i`-th component for the listing `φ` is the `σ i`-th component
for the listing `ψ`, then the two identifications differ by the permutation `σ` of the tensor
factors; two listings with the same components in the same order give the same
identification. -/
theorem circleSpace_tensorPower_listing {n : ℕ} (M : ClosedOrientedManifold 1)
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ)
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hψ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation ψ)
    (σ : Equiv.Perm (Fin n))
    (h : ∀ i z, ψ (φ.symm (circleIncl n i z)) ∈ Set.range (circleIncl n (σ i)))
    (x : Fin n → T.H circle) :
    T.circleSpace.1.1.2 n M φ hφ (PiTensorProduct.tprod ℂ x) =
      T.circleSpace.1.1.2 n M ψ hψ (PiTensorProduct.tprod ℂ (x ∘ σ.symm)) :=
  (T.U_refl M _).symm.trans
    (T.circleSpace.2.2.2.2.1 n M M φ hφ ψ hψ _ (preserves_refl M) σ h x)

/-- **Property.**  The map of the diffeomorphism that exchanges the first two of `n + 2`
standard circles exchanges the first two tensor factors. -/
theorem circleSpace_swap_first {n : ℕ} (x y : T.H circle) (z : Fin n → T.H circle) :
    T.U (sumSwapFirst circle (BraidRep.tensorPow circle n))
        (preserves_sumSwapFirst circle (BraidRep.tensorPow circle n))
        (T.circleSpace.1.1.2 (n + 2) (BraidRep.tensorPow circle (n + 2))
          (Diffeomorph.refl (𝓡 1) _ ∞) (preserves_refl _) (PiTensorProduct.tprod ℂ
            (Fin.cons x (Fin.cons y z) : Fin (n + 2) → T.H circle))) =
      T.circleSpace.1.1.2 (n + 2) (BraidRep.tensorPow circle (n + 2))
        (Diffeomorph.refl (𝓡 1) _ ∞) (preserves_refl _) (PiTensorProduct.tprod ℂ
          (Fin.cons y (Fin.cons x z) : Fin (n + 2) → T.H circle)) := by
  have key : ∀ w : Fin (n + 2) → T.H circle,
      T.circleSpace.1.1.2 (n + 2) (BraidRep.tensorPow circle (n + 2))
        (Diffeomorph.refl (𝓡 1) _ ∞) (preserves_refl _) (PiTensorProduct.tprod ℂ w) =
        T.pureTensor w := fun w =>
    (T.U_refl _ _).symm.trans (T.circleSpace.2.2.2.1 (n + 2) _ _ (preserves_refl _) w)
  rw [key, key]
  exact T.U_sumSwapFirst circle (BraidRep.tensorPow circle n) x y (T.pureTensor z)

/-- **Value.**  In the colouring theory with `n` colours the real subspace
`H_R = {x | x* = x}` of the Hilbert space `ℂⁿ` of the circle is `ℝⁿ`: a vector is fixed by the
involution exactly when its coordinates in the basis of the colours are real. -/
theorem circleSpace_colouring_real (n : ℕ) (c : Fin n → ℂ) :
    (colouring n).circleSpace.1.2.2 (∑ k, c k • colouringBasis n k) =
        ∑ k, c k • colouringBasis n k ↔ ∀ k, (c k).im = 0 := by
  have h : (colouring n).circleSpace.1.2.2 (∑ k, c k • colouringBasis n k) =
      ∑ k, conj (c k) • colouringBasis n k := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smulₛₗ _ _ _).trans
      (congrArg (conj (c k) • ·) (colouring_circleStar_basis n k))
  rw [h]
  refine ⟨fun e k => ?_, fun hk => Finset.sum_congr rfl fun k _ => ?_⟩
  · have h₁ := (colouringBasis n).toBasis.repr_sum_self fun k => conj (c k)
    have h₂ := (colouringBasis n).toBasis.repr_sum_self c
    simp only [OrthonormalBasis.coe_toBasis] at h₁ h₂
    rw [e, h₂] at h₁
    exact Complex.conj_eq_iff_im.1 (congrFun h₁ k).symm
  · rw [Complex.conj_eq_iff_im.2 (hk k)]

/-- **Example.**  Every circle `M` has a listing, an orientation-preserving diffeomorphism onto
`S¹ ⊔ ∅`, for which the identification of `H^{⊗1}` with the space of `M`, followed by the
identification of the space of `M` with `H`, carries the tensor `x` to `x`. -/
theorem circleSpace_exists_listing (M : ClosedOrientedManifold 1) [ConnectedSpace M.carrier] :
    ∃ (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle 1).carrier)
      (hφ : M.orientation.Preserves (BraidRep.tensorPow circle 1).orientation φ),
      ∀ x : T.H circle, T.circleSpace.1.1.1 M
        (T.circleSpace.1.1.2 1 M φ hφ (PiTensorProduct.tprod ℂ ![x])) = x := by
  obtain ⟨f, hf⟩ := exists_diffeomorph_preserves_of_connectedSpace M circle
  exact ⟨f.trans (sumEmpty circle).symm,
    preserves_trans hf (preserves_symm _ (preserves_sumEmpty circle)),
    fun x => T.circleSpace_tensorPower_one M _ _ x⟩

/-- The vector `x₁ ⊗ ⋯ ⊗ xₙ` of the space of a closed one-manifold `M` whose components are
listed by `φ`: the image of the tensor under the identification of `H^{⊗n}` with the space of
`M`. -/
noncomputable def listedTensor {n : ℕ} (M : ClosedOrientedManifold 1)
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ)
    (x : Fin n → T.H circle) : T.H M :=
  T.circleSpace.1.1.2 n M φ hφ (PiTensorProduct.tprod ℂ x)

/-- **Property.**  Every orientation-preserving diffeomorphism `f` of a closed one-manifold
`M` whose components are listed by `φ` permutes the components, and its map permutes the tensor
factors by the same permutation: `U_f (x₁ ⊗ ⋯ ⊗ xₙ)` has `x_i` at the place `σ i`. -/
theorem listedTensor_perm {n : ℕ} (M : ClosedOrientedManifold 1)
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ)
    (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier) (hf : M.orientation.Preserves M.orientation f) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i z, φ (f (φ.symm (circleIncl n i z))) ∈ Set.range (circleIncl n (σ i))) ∧
        ∀ x : Fin n → T.H circle,
          T.U f hf (T.listedTensor M φ hφ x) = T.listedTensor M φ hφ (x ∘ σ.symm) :=
  T.circleSpace_perm_of_diffeomorph M M φ hφ φ hφ f hf

/-- **Property.**  Every permutation `σ` of the components of `M` is realised: some
orientation-preserving diffeomorphism `g` of `M` carries the `i`-th component to the `σ i`-th,
and then `U_g (x₁ ⊗ ⋯ ⊗ xₙ)` has `x_i` at the place `σ i`. -/
theorem listedTensor_exists_perm {n : ℕ} (M : ClosedOrientedManifold 1)
    (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (BraidRep.tensorPow circle n).carrier)
    (hφ : M.orientation.Preserves (BraidRep.tensorPow circle n).orientation φ)
    (σ : Equiv.Perm (Fin n)) :
    ∃ (g : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier) (hg : M.orientation.Preserves M.orientation g),
      (∀ i z, φ (g (φ.symm (circleIncl n i z))) ∈ Set.range (circleIncl n (σ i))) ∧
        ∀ x : Fin n → T.H circle,
          T.U g hg (T.listedTensor M φ hφ x) = T.listedTensor M φ hφ (x ∘ σ.symm) :=
  (T.circleSpace_perm M φ hφ σ (Diffeomorph.refl (𝓡 1) M.carrier ∞) (preserves_refl M)
    (fun _ z => ⟨z, (φ.apply_symm_apply _).symm⟩) fun _ => 0).1

end UnitarySurfaceTheory

end BordismB
