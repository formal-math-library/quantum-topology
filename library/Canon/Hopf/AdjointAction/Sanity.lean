/-
Tests for the adjoint action of a Hopf algebra on itself.
-/
import Canon.Hopf.AdjointAction
import Canon.Hopf.Adjoint.Sanity
import Canon.Hadic.Core.Sanity

/-!
# Tests for the adjoint action of a Hopf algebra on itself

Writing `x ▷ y` for the value of `Hopf.adjointAction I Δ S` on the image of `x ⊗ y`.

For every ideal `I`:

* the formula of the source: `x ▷ y = a y S(b)` when `Δ(x) = a ⊗ b`, and
  `x ▷ y = ∑ aᵢ y S(bᵢ)` when `Δ(x) = ∑ aᵢ ⊗ bᵢ` is a finite sum;
* convergence: if `Δ(x)` agrees with a finite sum `∑ aᵢ ⊗ bᵢ` modulo `Iⁿ`, then `x ▷ y` agrees
  with `∑ aᵢ y S(bᵢ)` modulo `Iⁿ` (`of_tmul_sub_mem`);
* continuity of `ad` on the completed square (`sub_mem`);
* for a Hopf algebra that is separated and complete, with its comultiplication read in the
  completed square, the value on elementary tensors is the bilinear map `Hopf.adjoint`
  (`of_comul_tmul_eq_adjoint`).

The algebraic case, `I = 0`, for a Hopf algebra `H`:

* the completed square is `H ⊗ H` (`bijective_of_bot`), and the values on elementary tensors
  determine the map (`eq_of_forall_tmul`);
* it is an action of the algebra `H` on itself: `1 ▷ y = y` and `(x x') ▷ y = x ▷ (x' ▷ y)`;
  every element acts on `1` through the counit; group-like elements act by conjugation; an
  element with `Δ(x) = x ⊗ g + 1 ⊗ x` acts by `x ▷ y = (x y - y x) g⁻¹`; the invariant elements
  are the central ones;
* values: in a group algebra group elements act by conjugation; in Sweedler's four-dimensional
  Hopf algebra `x ▷ g = 2 x`, `(g x) ▷ g = -2 x` and `g ▷ x = -x`; in a commutative Hopf algebra
  `x ▷ y = ε(x) y`;
* what the action is not: it is not the trivial action, it is not multiplication on the left,
  and the two factors may not be exchanged.

The topological case, `k⟦X⟧` with `I = (X)`:

* the value on elementary tensors is the adjoint action `Hadic.adjoint` of the `h`-adic theory,
  for a comultiplication with values in the completed tensor square of `Canon.Hadic.Completion`
  (`hadic_tmul_eq_adjoint`);
* if `Δ(x) = ∑ aᵢ ⊗̂ bᵢ`, a sum that converges in the completed tensor square, then
  `x ▷ y = ∑ aᵢ y S(bᵢ)`, the sum converging in the algebra (`hadic_hasSum`);
* a primitive element acts by the commutator;
* value: on the functions on `ℤ/2 × ℤ/2` with values in `k⟦X⟧`, `a ▷ x = a(0) x`.

The action on the tensor powers, writing `x ▷ₙ y` for the value of
`Hopf.adjointActionTensorPower I hI Δ ε S n` at `x` and `y`, for every finitely generated
ideal `I`:

* the iterated comultiplication: `Δ⁽⁰⁾ = ε`, `Δ⁽¹⁾ = id`, `Δ⁽²⁾ = Δ`, and its recursion;
* the formula of the source: `x ▷ₙ (y₁ ⊗ ⋯ ⊗ yₙ) = ∑ (aⱼ₁ ▷ y₁) ⊗ ⋯ ⊗ (aⱼₙ ▷ yₙ)` when the
  iterated comultiplication of `x` is the finite sum `∑ aⱼ₁ ⊗ ⋯ ⊗ aⱼₙ` (`tensorPower_tprod`),
  and modulo `Iᵐ` when it agrees with such a sum modulo `Iᵐ` (`tensorPower_tprod_sub_mem`);
* `x ▷₀ c = ε(x) c`, `x ▷₁ y = x ▷ y` and `x ▷₂ (y₁ ⊗ y₂) = ∑ (x₁ ▷ y₁) ⊗ (x₂ ▷ y₂)`;
* an element with `Δ(g) = g ⊗ g` and `ε(g) = 1` acts factor by factor, for every `n`;
* in a Hopf algebra a group-like element acts by conjugation in each factor, and a primitive
  element acts on the tensor square and on the tensor cube by the Leibniz rule for commutators;
  on elementary tensors the unit acts trivially, a product of group-like elements acts as the
  composite, and on the tensor square every product acts as the composite
  (`tensorPower_two_mul`);
* the topological case, `k⟦X⟧` with `I = (X)`: a primitive element acts on the completed tensor
  square by the Leibniz rule (`hadic_tensorPower_two_of_primitive`);
* values: in a group algebra `g ▷ₙ (h₁ ⊗ ⋯ ⊗ hₙ) = g h₁ g⁻¹ ⊗ ⋯ ⊗ g hₙ g⁻¹`; in Sweedler's Hopf
  algebra `x ▷₂ (x ⊗ g) = x ⊗ 2 x`, which is not the value `-x ⊗ 2 x` for the opposite
  comultiplication, `g ▷₀ c = c` and `x ▷₀ c = 0`.
-/

namespace Hopf

namespace AdjointActionSanity

open TensorProduct HopfAlgebra PowerSeries

section General

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (I : Ideal k) [IsAdicComplete I A]

/-- The formula of the source on elementary tensors, one term: if `Δ(x) = a ⊗ b`, then
`x ▷ y = a y S(b)`. -/
theorem of_tmul_of_comul_eq_tmul (Δ : A →ₗ[k] AdicCompletion I (A ⊗[k] A)) (S : A →ₗ[k] A)
    {x a b : A} (hx : Δ x = AdicCompletion.of I (A ⊗[k] A) (a ⊗ₜ[k] b)) (y : A) :
    adjointAction I Δ S (AdicCompletion.of I (A ⊗[k] A) (x ⊗ₜ[k] y)) = a * y * S b := by
  rw [adjointAction, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AdicCompletion.map_of, LinearEquiv.coe_coe, AdicCompletion.ofLinearEquiv_symm_of,
    TensorProduct.lift.tmul, adjointActionBilin, LinearMap.mk₂_apply, hx,
    AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of, TensorProduct.lift.tmul]
  rfl

/-- The formula of the source on elementary tensors: if `Δ(x) = ∑ aᵢ ⊗ bᵢ`, a finite sum, then
`x ▷ y = ∑ aᵢ y S(bᵢ)`. -/
theorem of_tmul_of_comul_eq_sum (Δ : A →ₗ[k] AdicCompletion I (A ⊗[k] A)) (S : A →ₗ[k] A)
    {ι : Type*} (s : Finset ι) (a b : ι → A) {x : A}
    (hx : Δ x = AdicCompletion.of I (A ⊗[k] A) (∑ i ∈ s, a i ⊗ₜ[k] b i)) (y : A) :
    adjointAction I Δ S (AdicCompletion.of I (A ⊗[k] A) (x ⊗ₜ[k] y)) =
      ∑ i ∈ s, a i * y * S (b i) := by
  rw [adjointAction, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AdicCompletion.map_of, LinearEquiv.coe_coe, AdicCompletion.ofLinearEquiv_symm_of,
    TensorProduct.lift.tmul, adjointActionBilin, LinearMap.mk₂_apply, hx,
    AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.lift.tmul]
  rfl

/-- Convergence of the sum `∑ x₁ y S(x₂)`: if `Δ(x)` agrees with the finite sum `∑ aᵢ ⊗ bᵢ`
modulo `Iⁿ`, then `x ▷ y` agrees with `∑ aᵢ y S(bᵢ)` modulo `Iⁿ`. -/
theorem of_tmul_sub_mem (Δ : A →ₗ[k] AdicCompletion I (A ⊗[k] A)) (S : A →ₗ[k] A)
    {ι : Type*} (s : Finset ι) (a b : ι → A) {x : A} {n : ℕ}
    (hx : AdicCompletion.eval I (A ⊗[k] A) n (Δ x) =
      AdicCompletion.eval I (A ⊗[k] A) n
        (AdicCompletion.of I (A ⊗[k] A) (∑ i ∈ s, a i ⊗ₜ[k] b i))) (y : A) :
    adjointAction I Δ S (AdicCompletion.of I (A ⊗[k] A) (x ⊗ₜ[k] y)) -
      ∑ i ∈ s, a i * y * S (b i) ∈ (I ^ n • ⊤ : Submodule k A) := by
  have h1 : ∑ i ∈ s, a i * y * S (b i) =
      TensorProduct.lift ((LinearMap.mul k A).compl₁₂ (LinearMap.mulRight k y) S)
        (∑ i ∈ s, a i ⊗ₜ[k] b i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.lift.tmul]
    rfl
  rw [adjointAction, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AdicCompletion.map_of, LinearEquiv.coe_coe, AdicCompletion.ofLinearEquiv_symm_of,
    TensorProduct.lift.tmul, adjointActionBilin, LinearMap.mk₂_apply, h1,
    ← AdicCompletion.ofLinearEquiv_symm_of I (TensorProduct.lift _ _),
    ← AdicCompletion.map_of, ← map_sub, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
    ← AdicCompletion.eval_of, AdicCompletion.of_ofLinearEquiv_symm, map_sub, sub_eq_zero]
  rw [AdicCompletion.eval_apply, AdicCompletion.eval_apply] at hx ⊢
  rw [AdicCompletion.map_val_apply, AdicCompletion.map_val_apply, hx]

/-- Continuity of the map `ad`: two elements of the completed square that agree modulo `Iⁿ`
have images that agree modulo `Iⁿ`. -/
theorem sub_mem (Δ : A →ₗ[k] AdicCompletion I (A ⊗[k] A)) (S : A →ₗ[k] A)
    {z z' : AdicCompletion I (A ⊗[k] A)} {n : ℕ}
    (h : AdicCompletion.eval I (A ⊗[k] A) n z = AdicCompletion.eval I (A ⊗[k] A) n z') :
    adjointAction I Δ S z - adjointAction I Δ S z' ∈ (I ^ n • ⊤ : Submodule k A) := by
  rw [adjointAction, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
    ← map_sub, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← AdicCompletion.eval_of,
    AdicCompletion.of_ofLinearEquiv_symm, map_sub, sub_eq_zero]
  rw [AdicCompletion.eval_apply, AdicCompletion.eval_apply] at h ⊢
  rw [AdicCompletion.map_val_apply, AdicCompletion.map_val_apply, h]

end General

section Algebraic

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The link, algebraic case. -/
theorem of_comul_tmul_eq_adjoint (I : Ideal k) [IsAdicComplete I H] (x y : H) :
    adjointAction I (AdicCompletion.of I (H ⊗[k] H) ∘ₗ Coalgebra.comul) (antipode k)
      (AdicCompletion.of I (H ⊗[k] H) (x ⊗ₜ[k] y)) = adjoint k x y := by
  rw [adjointAction, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AdicCompletion.map_of, LinearEquiv.coe_coe, AdicCompletion.ofLinearEquiv_symm_of,
    TensorProduct.lift.tmul, adjointActionBilin, LinearMap.mk₂_apply, LinearMap.comp_apply,
    AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]
  change _ = LinearMap.mul' k H (TensorProduct.map (LinearMap.mulRight k y) (antipode k)
    (Coalgebra.comul x))
  induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add u v hu hv => rw [map_add, hu, hv, map_add, map_add]

/-- For the ideal `0` the completed tensor square is the tensor square. -/
theorem bijective_of_bot :
    Function.Bijective (AdicCompletion.of (⊥ : Ideal k) (H ⊗[k] H)) :=
  AdicCompletion.of_bijective ⊥ (H ⊗[k] H)

/-- For the ideal `0`, the values on elementary tensors determine the map. -/
theorem eq_of_forall_tmul (f : AdicCompletion (⊥ : Ideal k) (H ⊗[k] H) →ₗ[k] H)
    (hf : ∀ x y : H, f (AdicCompletion.of ⊥ (H ⊗[k] H) (x ⊗ₜ[k] y)) = adjoint k x y) :
    f = adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (antipode k) := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨t, rfl⟩ := (bijective_of_bot (k := k) (H := H)).2 z
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul x y => rw [hf, of_comul_tmul_eq_adjoint]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

/-- Property. The unit acts trivially: `1 ▷ y = y`. -/
theorem one_tmul (y : H) :
    adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (antipode k)
      (AdicCompletion.of ⊥ (H ⊗[k] H) ((1 : H) ⊗ₜ[k] y)) = y := by
  rw [of_comul_tmul_eq_adjoint]
  exact AdjointSanity.adjoint_one y

/-- Property. A product acts as the composite: `(x x') ▷ y = x ▷ (x' ▷ y)`. -/
theorem mul_tmul (x x' y : H) :
    adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (antipode k)
        (AdicCompletion.of ⊥ (H ⊗[k] H) ((x * x') ⊗ₜ[k] y)) =
      adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (antipode k)
        (AdicCompletion.of ⊥ (H ⊗[k] H) (x ⊗ₜ[k]
          adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (antipode k)
            (AdicCompletion.of ⊥ (H ⊗[k] H) (x' ⊗ₜ[k] y)))) := by
  rw [of_comul_tmul_eq_adjoint, of_comul_tmul_eq_adjoint, of_comul_tmul_eq_adjoint]
  exact AdjointSanity.adjoint_mul x x' y

/-- Property. Every element acts on the unit through the counit: `x ▷ 1 = ε(x) 1`. -/
theorem tmul_one (x : H) :
    adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (antipode k)
        (AdicCompletion.of ⊥ (H ⊗[k] H) (x ⊗ₜ[k] (1 : H))) =
      algebraMap k H (Coalgebra.counit x) := by
  rw [of_comul_tmul_eq_adjoint]
  exact AdjointSanity.adjoint_unit x

/-- Property. A group-like element acts by conjugation, its inverse being its antipode:
`g ▷ y = g y S(g)`. -/
theorem tmul_of_isGroupLikeElem {g : H} (hg : IsGroupLikeElem k g) (y : H) :
    adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (antipode k)
        (AdicCompletion.of ⊥ (H ⊗[k] H) (g ⊗ₜ[k] y)) = g * y * antipode k g := by
  rw [of_comul_tmul_eq_adjoint]
  exact AdjointSanity.adjoint_groupLike hg y

/-- Property. An element with `Δ(x) = x ⊗ g + 1 ⊗ x`, for a group-like `g`, acts by the
commutator followed by multiplication by the inverse of `g`: `x ▷ y = (x y - y x) S(g)`. -/
theorem tmul_of_skewPrimitive {g x : H} (hg : IsGroupLikeElem k g)
    (hx : Coalgebra.comul (R := k) x = x ⊗ₜ[k] g + 1 ⊗ₜ[k] x) (y : H) :
    adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (antipode k)
        (AdicCompletion.of ⊥ (H ⊗[k] H) (x ⊗ₜ[k] y)) = (x * y - y * x) * antipode k g := by
  rw [of_comul_tmul_eq_adjoint]
  exact AdjointSanity.adjoint_skewPrimitive hg hx y

/-- Property. The elements on which every `x` acts through the counit are the central
elements. -/
theorem forall_tmul_eq_counit_smul_iff (y : H) :
    (∀ x : H, adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (antipode k)
        (AdicCompletion.of ⊥ (H ⊗[k] H) (x ⊗ₜ[k] y)) = Coalgebra.counit (R := k) x • y) ↔
      ∀ x : H, x * y = y * x := by
  simp only [of_comul_tmul_eq_adjoint]
  exact AdjointSanity.adjoint_invariant_iff_central y

/-- Property. The counit of `x ▷ y` is `ε(x) ε(y)`. -/
theorem counit_tmul (x y : H) :
    Coalgebra.counit (R := k)
        (adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (antipode k)
          (AdicCompletion.of ⊥ (H ⊗[k] H) (x ⊗ₜ[k] y))) =
      Coalgebra.counit (R := k) x * Coalgebra.counit (R := k) y := by
  rw [of_comul_tmul_eq_adjoint]
  exact AdjointSanity.counit_adjoint x y

end Algebraic

section Values

/-- Value. In a commutative Hopf algebra every element acts through the counit:
`x ▷ y = ε(x) y`. -/
theorem tmul_of_commutative {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] (x y : H) :
    adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (antipode k)
        (AdicCompletion.of ⊥ (H ⊗[k] H) (x ⊗ₜ[k] y)) = Coalgebra.counit (R := k) x • y := by
  rw [of_comul_tmul_eq_adjoint]
  exact adjoint_of_commutative x y

/-- Value. In a group algebra a group element acts on a group element by conjugation. -/
theorem group {k G : Type*} [CommRing k] [Group G] (g h : G) :
    adjointAction ⊥
        (AdicCompletion.of ⊥ (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) ∘ₗ Coalgebra.comul)
        (antipode k)
        (AdicCompletion.of ⊥ (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G)
          (MonoidAlgebra.of k G g ⊗ₜ[k] MonoidAlgebra.of k G h)) =
      MonoidAlgebra.of k G (g * h * g⁻¹) := by
  rw [of_comul_tmul_eq_adjoint]
  exact AdjointSanity.adjoint_group g h

/-- Value. In Sweedler's four-dimensional Hopf algebra, with `g² = 1`, `x² = 0`, `x g = -g x`,
`Δ(g) = g ⊗ g`, `Δ(x) = x ⊗ g + 1 ⊗ x`, `S(g) = g` and `S(x) = g x`: `x ▷ g = 2 x`,
`(g x) ▷ g = -2 x` and `g ▷ x = -x`. -/
theorem sweedler :
    adjointAction ⊥ (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ) ∘ₗ Coalgebra.comul)
          (antipode ℚ) (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ)
            ((Sweedler.x : Sweedler ℚ) ⊗ₜ[ℚ] Sweedler.g)) = (2 : ℚ) • Sweedler.x ∧
      adjointAction ⊥ (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ) ∘ₗ Coalgebra.comul)
          (antipode ℚ) (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ)
            ((Sweedler.g * Sweedler.x : Sweedler ℚ) ⊗ₜ[ℚ] Sweedler.g)) = (-2 : ℚ) • Sweedler.x ∧
      adjointAction ⊥ (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ) ∘ₗ Coalgebra.comul)
          (antipode ℚ) (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ)
            ((Sweedler.g : Sweedler ℚ) ⊗ₜ[ℚ] Sweedler.x)) = -Sweedler.x := by
  rw [of_comul_tmul_eq_adjoint, of_comul_tmul_eq_adjoint, of_comul_tmul_eq_adjoint]
  exact ⟨AdjointSanity.sweedler_x_g, AdjointSanity.sweedler_gx_g, AdjointSanity.sweedler_g_x⟩

/-- The action is not the trivial one, in which every `x` multiplies by `ε(x)`: in Sweedler's
Hopf algebra `g ▷ x = -x`, while `ε(g) x = x`, and `x` is not `-x`. -/
theorem sweedler_ne_counit_smul :
    adjointAction ⊥ (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ) ∘ₗ Coalgebra.comul)
        (antipode ℚ) (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ)
          ((Sweedler.g : Sweedler ℚ) ⊗ₜ[ℚ] Sweedler.x)) ≠
      Coalgebra.counit (R := ℚ) (Sweedler.g : Sweedler ℚ) • Sweedler.x := by
  rw [sweedler.2.2, Sweedler.isGroupLikeElem_g.counit_eq_one, one_smul]
  intro h
  have h1 := congrArg Sweedler.coeffX h
  norm_num at h1

/-- The action is not multiplication on the left: in Sweedler's Hopf algebra `g ▷ 1 = 1`,
which is not `g`. -/
theorem sweedler_ne_mul :
    adjointAction ⊥ (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ) ∘ₗ Coalgebra.comul)
        (antipode ℚ) (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ)
          ((Sweedler.g : Sweedler ℚ) ⊗ₜ[ℚ] 1)) ≠ Sweedler.g * 1 := by
  rw [tmul_one, Sweedler.isGroupLikeElem_g.counit_eq_one, map_one, mul_one]
  exact Sweedler.one_ne_g one_ne_zero

/-- The two factors may not be exchanged: in Sweedler's Hopf algebra `x ▷ g = 2 x` and
`g ▷ x = -x` are different. -/
theorem sweedler_x_tmul_g_ne :
    adjointAction ⊥ (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ) ∘ₗ Coalgebra.comul)
        (antipode ℚ) (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ)
          ((Sweedler.x : Sweedler ℚ) ⊗ₜ[ℚ] Sweedler.g)) ≠
      adjointAction ⊥ (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ) ∘ₗ Coalgebra.comul)
        (antipode ℚ) (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ)
          ((Sweedler.g : Sweedler ℚ) ⊗ₜ[ℚ] Sweedler.x)) := by
  rw [sweedler.1, sweedler.2.2]
  intro h
  have h1 := congrArg Sweedler.coeffX h
  norm_num at h1

end Values

section Topological

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The link, topological case. -/
theorem hadic_tmul_eq_adjoint (Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A) (S : A →ₗ[k⟦X⟧] A)
    (x y : A) :
    adjointAction (Ideal.span {(X : k⟦X⟧)})
        ((Hadic.completionEquivAdicCompletion k (A ⊗[k⟦X⟧] A)).toLinearMap ∘ₗ Δ.toLinearMap) S
        (AdicCompletion.of (Ideal.span {(X : k⟦X⟧)}) (A ⊗[k⟦X⟧] A) (x ⊗ₜ[k⟦X⟧] y)) =
      Hadic.adjoint k Δ S x y := by
  rw [adjointAction, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AdicCompletion.map_of, LinearEquiv.coe_coe, AdicCompletion.ofLinearEquiv_symm_of,
    TensorProduct.lift.tmul, adjointActionBilin, LinearMap.mk₂_apply]
  rfl

/-- The formula of the source, topological case: if `Δ(x) = ∑ aᵢ ⊗̂ bᵢ`, a sum that converges
in the completed tensor square, then `x ▷ y = ∑ aᵢ y S(bᵢ)`, the sum converging in the
algebra. -/
theorem hadic_hasSum (Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A) (S : A →ₗ[k⟦X⟧] A)
    {ι : Type*} {x : A} {a b : ι → A}
    (hx : Hadic.HasSum k (fun i => Hadic.tmul k (a i) (b i)) (Δ x)) (y : A) :
    Hadic.HasSum k (fun i => a i * y * S (b i))
      (adjointAction (Ideal.span {(X : k⟦X⟧)})
        ((Hadic.completionEquivAdicCompletion k (A ⊗[k⟦X⟧] A)).toLinearMap ∘ₗ Δ.toLinearMap) S
        (AdicCompletion.of (Ideal.span {(X : k⟦X⟧)}) (A ⊗[k⟦X⟧] A) (x ⊗ₜ[k⟦X⟧] y))) := by
  rw [hadic_tmul_eq_adjoint]
  exact Hadic.CoreSanity.adjoint_hasSum k Δ S hx y

/-- Property, topological case. A primitive element, with `Δ x = x ⊗̂ 1 + 1 ⊗̂ x`, `S(x) = -x`
and `S(1) = 1`, acts by the commutator. -/
theorem hadic_primitive (Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A) (S : A →ₗ[k⟦X⟧] A)
    {x : A} (hx : Δ x = Hadic.tmul k x 1 + Hadic.tmul k 1 x) (hS : S x = -x) (hS1 : S 1 = 1)
    (y : A) :
    adjointAction (Ideal.span {(X : k⟦X⟧)})
        ((Hadic.completionEquivAdicCompletion k (A ⊗[k⟦X⟧] A)).toLinearMap ∘ₗ Δ.toLinearMap) S
        (AdicCompletion.of (Ideal.span {(X : k⟦X⟧)}) (A ⊗[k⟦X⟧] A) (x ⊗ₜ[k⟦X⟧] y)) =
      x * y - y * x := by
  rw [hadic_tmul_eq_adjoint]
  exact Hadic.CoreSanity.adjoint_of_primitive k Δ S hx hS hS1 y

attribute [local instance] Hadic.QuadFun.isAdicComplete in
/-- Value, topological case. The algebra of functions on `ℤ/2 × ℤ/2` with values in `k⟦X⟧`,
with the coproduct of the group in the completed tensor square and the identity as antipode, is
commutative: `a ▷ x = ε(a) x`, where the counit `ε` is the evaluation at `0`. -/
theorem hadic_quadFun (k : Type) [CommRing k] (a x : Hadic.QuadFun k) :
    adjointAction (Ideal.span {(X : k⟦X⟧)})
        ((Hadic.completionEquivAdicCompletion k
            (Hadic.QuadFun k ⊗[k⟦X⟧] Hadic.QuadFun k)).toLinearMap ∘ₗ
          (Hadic.QuadFun.comul k).toLinearMap) LinearMap.id
        (AdicCompletion.of (Ideal.span {(X : k⟦X⟧)}) (Hadic.QuadFun k ⊗[k⟦X⟧] Hadic.QuadFun k)
          (a ⊗ₜ[k⟦X⟧] x)) = a 0 • x := by
  rw [hadic_tmul_eq_adjoint]
  exact Hadic.CoreSanity.adjoint_quadFun k a x

end Topological

section TensorPower

open PiTensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (I : Ideal k)

/-- The extension by continuity of a linear map `f : M → N` to the completion of `M` has the
value `f m` at the image of `m`. -/
theorem completionExtend_of {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] [IsAdicComplete I N] (f : M →ₗ[k] N) (m : M) :
    completionExtend I f (AdicCompletion.of I M m) = f m := by
  change (AdicCompletion.ofLinearEquiv I N).symm
    (AdicCompletion.map I f (AdicCompletion.of I M m)) = _
  rw [AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]

/-- Continuity of the extension: it sends an element of the completion of `M` that vanishes
modulo `Iᵐ` into `Iᵐ N`. -/
theorem completionExtend_mem {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] [IsAdicComplete I N] (f : M →ₗ[k] N) {z : AdicCompletion I M} {m : ℕ}
    (hz : AdicCompletion.eval I M m z = 0) :
    completionExtend I f z ∈ (I ^ m • ⊤ : Submodule k N) := by
  change (AdicCompletion.ofLinearEquiv I N).symm (AdicCompletion.map I f z) ∈ _
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← AdicCompletion.eval_of,
    AdicCompletion.of_ofLinearEquiv_symm]
  rw [AdicCompletion.eval_apply] at hz ⊢
  rw [AdicCompletion.map_val_apply, hz, map_zero]

/-- The map `a ⊗ -` puts `a` in the first place: `a ⊗ (w₁ ⊗ ⋯ ⊗ wₙ) = a ⊗ w₁ ⊗ ⋯ ⊗ wₙ`. -/
theorem tensorPowerCons_tprod (n : ℕ) (a : A) (w : Fin n → A) :
    tensorPowerCons n a (tprod k w) = tprod k (Fin.cons a w : Fin (n + 1) → A) := by
  rw [tensorPowerCons, LinearMap.comp_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_coe, subsingletonEquiv_symm_apply', LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod,
    TensorPower.cast_tprod, Fin.append_left_eq_cons]
  congr 1

variable (hI : I.FG) (Δ : A →ₗ[k] AdicCompletion I (A ⊗[k] A)) (ε : A →ₗ[k] k)

/-- The iterated comultiplication for `n = 0` is the counit: `Δ⁽⁰⁾(x) = ε(x)`. -/
theorem comulTensorPower_zero (x : A) :
    comulTensorPower I hI Δ ε 0 x =
      AdicCompletion.of I _ (ε x • tprod k (Fin.elim0 : Fin 0 → A)) := by
  rw [comulTensorPower, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorPower.algebraMap₀_eq_smul_one, TensorPower.gOne_def]

/-- The iterated comultiplication for `n = 1` is the identity: `Δ⁽¹⁾(x) = x`. -/
theorem comulTensorPower_one (x : A) :
    comulTensorPower I hI Δ ε 1 x = AdicCompletion.of I _ (tprod k fun _ : Fin 1 => x) := by
  rw [comulTensorPower, LinearMap.comp_apply, LinearEquiv.coe_coe, subsingletonEquiv_symm_apply']

/-- The recursion of the iterated comultiplication: if `Δ(x) = ∑ aⱼ ⊗ bⱼ`, a finite sum, and
`Δ⁽ⁿ⁺¹⁾(bⱼ) = wⱼ` lies in the tensor power, then `Δ⁽ⁿ⁺²⁾(x) = ∑ aⱼ ⊗ wⱼ`. -/
theorem comulTensorPower_add_two (n : ℕ) {x : A} {ι : Type*} (s : Finset ι) (a b : ι → A)
    (w : ι → ⨂[k]^(n + 1) A)
    (hx : Δ x = AdicCompletion.of I _ (∑ j ∈ s, a j ⊗ₜ[k] b j))
    (hb : ∀ j ∈ s, comulTensorPower I hI Δ ε (n + 1) (b j) = AdicCompletion.of I _ (w j)) :
    comulTensorPower I hI Δ ε (n + 2) x =
      AdicCompletion.of I _ (∑ j ∈ s, tensorPowerCons (n + 1) (a j) (w j)) := by
  have := AdicCompletion.isAdicComplete (M := ⨂[k]^(n + 2) A) hI
  rw [comulTensorPower, LinearMap.comp_apply, hx, completionExtend_of, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply, hb j hj]
  exact AdicCompletion.map_of I _ _

/-- The iterated comultiplication for `n = 2` is the comultiplication: if `Δ(x) = ∑ aⱼ ⊗ bⱼ`,
a finite sum, then `Δ⁽²⁾(x) = ∑ aⱼ ⊗ bⱼ` in the tensor power indexed by `{0, 1}`. -/
theorem comulTensorPower_two {x : A} {ι : Type*} (s : Finset ι) (a b : ι → A)
    (hx : Δ x = AdicCompletion.of I _ (∑ j ∈ s, a j ⊗ₜ[k] b j)) :
    comulTensorPower I hI Δ ε 2 x =
      AdicCompletion.of I _ (∑ j ∈ s, tprod k ![a j, b j]) := by
  rw [comulTensorPower_add_two I hI Δ ε 0 s a b (fun j => tprod k fun _ : Fin 1 => b j) hx
    fun j _ => comulTensorPower_one I hI Δ ε (b j)]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [tensorPowerCons_tprod]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The iterated comultiplication of a group-like element: if `Δ(g) = g ⊗ g` and `ε(g) = 1`,
then `Δ⁽ⁿ⁾(g) = g ⊗ ⋯ ⊗ g`. -/
theorem comulTensorPower_of_groupLike {g : A}
    (hg : Δ g = AdicCompletion.of I _ (g ⊗ₜ[k] g)) (hε : ε g = 1) (n : ℕ) :
    comulTensorPower I hI Δ ε n g = AdicCompletion.of I _ (tprod k fun _ : Fin n => g) := by
  rcases n with _ | n
  · rw [comulTensorPower_zero, hε, one_smul]
    congr 2
    funext i
    exact i.elim0
  · induction n with
    | zero => exact comulTensorPower_one I hI Δ ε g
    | succ n ih =>
      rw [comulTensorPower_add_two I hI Δ ε n (Finset.univ : Finset Unit) (fun _ => g)
        (fun _ => g) (fun _ => tprod k fun _ : Fin (n + 1) => g)
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, hg])
        fun _ _ => ih]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, tensorPowerCons_tprod]
      congr 2
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl

variable [IsAdicComplete I A] (S : A →ₗ[k] A)

/-- On the image of the tensor power the action is computed there: if the iterated
comultiplication of `x` is the image of `u`, then `x ▷ₙ y` is the image of the value at `(u, y)`
of the bilinear map `(a₁ ⊗ ⋯ ⊗ aₙ, y₁ ⊗ ⋯ ⊗ yₙ) ↦ (a₁ ▷ y₁) ⊗ ⋯ ⊗ (aₙ ▷ yₙ)`. -/
theorem tensorPower_of (n : ℕ) {x : A} {u : ⨂[k]^n A}
    (hx : comulTensorPower I hI Δ ε n x = AdicCompletion.of I _ u) (y : ⨂[k]^n A) :
    adjointActionTensorPower I hI Δ ε S n x (AdicCompletion.of I _ y) =
      AdicCompletion.of I _ (PiTensorProduct.map₂ (fun _ : Fin n => TensorProduct.curry
        (adjointAction I Δ S ∘ₗ AdicCompletion.of I (A ⊗[k] A))) u y) := by
  have := AdicCompletion.isAdicComplete (M := ⨂[k]^n A) hI
  rw [adjointActionTensorPower, LinearMap.comp_apply, hx, LinearMap.flip_apply,
    LinearMap.comp_apply, completionExtend_of, LinearMap.flip_apply, LinearMap.comp_apply]
  exact AdicCompletion.map_of I _ _

/-- The formula of the source on elementary tensors: if the iterated comultiplication of `x`
is the finite sum `∑ aⱼ₁ ⊗ ⋯ ⊗ aⱼₙ`, then
`x ▷ₙ (y₁ ⊗ ⋯ ⊗ yₙ) = ∑ (aⱼ₁ ▷ y₁) ⊗ ⋯ ⊗ (aⱼₙ ▷ yₙ)`. -/
theorem tensorPower_tprod (n : ℕ) {x : A} {ι : Type*} (s : Finset ι) (a : ι → Fin n → A)
    (hx : comulTensorPower I hI Δ ε n x = AdicCompletion.of I _ (∑ j ∈ s, tprod k (a j)))
    (y : Fin n → A) :
    adjointActionTensorPower I hI Δ ε S n x (AdicCompletion.of I _ (tprod k y)) =
      AdicCompletion.of I _ (∑ j ∈ s, tprod k fun i =>
        adjointAction I Δ S (AdicCompletion.of I (A ⊗[k] A) (a j i ⊗ₜ[k] y i))) := by
  rw [tensorPower_of I hI Δ ε S n hx, map_sum, LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [map₂_tprod_tprod]
  rfl

/-- Convergence of the sum `∑ (x₁ ▷ y₁) ⊗ ⋯ ⊗ (xₙ ▷ yₙ)`: if the iterated comultiplication
of `x` agrees with the finite sum `∑ aⱼ₁ ⊗ ⋯ ⊗ aⱼₙ` modulo `Iᵐ`, then `x ▷ₙ (y₁ ⊗ ⋯ ⊗ yₙ)`
agrees with `∑ (aⱼ₁ ▷ y₁) ⊗ ⋯ ⊗ (aⱼₙ ▷ yₙ)` modulo `Iᵐ`. -/
theorem tensorPower_tprod_sub_mem (n m : ℕ) {x : A} {ι : Type*} (s : Finset ι)
    (a : ι → Fin n → A)
    (hx : AdicCompletion.eval I _ m (comulTensorPower I hI Δ ε n x) =
      AdicCompletion.eval I _ m (AdicCompletion.of I _ (∑ j ∈ s, tprod k (a j))))
    (y : Fin n → A) :
    adjointActionTensorPower I hI Δ ε S n x (AdicCompletion.of I _ (tprod k y)) -
        AdicCompletion.of I _ (∑ j ∈ s, tprod k fun i =>
          adjointAction I Δ S (AdicCompletion.of I (A ⊗[k] A) (a j i ⊗ₜ[k] y i))) ∈
      (I ^ m • ⊤ : Submodule k (AdicCompletion I (⨂[k]^n A))) := by
  have := AdicCompletion.isAdicComplete (M := ⨂[k]^n A) hI
  obtain ⟨L, hL, hL'⟩ : ∃ L : ⨂[k]^n A →ₗ[k] AdicCompletion I (⨂[k]^n A),
      (∀ z, adjointActionTensorPower I hI Δ ε S n z (AdicCompletion.of I _ (tprod k y)) =
        completionExtend I L (comulTensorPower I hI Δ ε n z)) ∧
      ∀ b : Fin n → A, L (tprod k b) = AdicCompletion.of I _ (tprod k fun i =>
        adjointAction I Δ S (AdicCompletion.of I (A ⊗[k] A) (b i ⊗ₜ[k] y i))) := by
    refine ⟨((completionMapLinear I).comp (PiTensorProduct.map₂ fun _ : Fin n =>
      TensorProduct.curry (adjointAction I Δ S ∘ₗ AdicCompletion.of I (A ⊗[k] A)))).flip
        (AdicCompletion.of I _ (tprod k y)), fun z => rfl, fun b => ?_⟩
    rw [LinearMap.flip_apply, LinearMap.comp_apply]
    refine (AdicCompletion.map_of I _ _).trans (congrArg _ ?_)
    rw [map₂_tprod_tprod]
    rfl
  have h1 : AdicCompletion.of I _ (∑ j ∈ s, tprod k fun i =>
      adjointAction I Δ S (AdicCompletion.of I (A ⊗[k] A) (a j i ⊗ₜ[k] y i))) =
      completionExtend I L (AdicCompletion.of I _ (∑ j ∈ s, tprod k (a j))) := by
    rw [completionExtend_of, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => (hL' (a j)).symm
  rw [hL, h1, ← map_sub]
  exact completionExtend_mem I L (by rw [map_sub, hx, sub_self])

/-- The case `n = 0` of the source: `x ▷₀ c = ε(x) c`, the element `c` of the ground ring
being read in the tensor power with no factor. -/
theorem tensorPower_zero (x : A) (c : k) :
    adjointActionTensorPower I hI Δ ε S 0 x
        (AdicCompletion.of I _ (c • tprod k (Fin.elim0 : Fin 0 → A))) =
      AdicCompletion.of I _ ((ε x * c) • tprod k (Fin.elim0 : Fin 0 → A)) := by
  rw [tensorPower_of I hI Δ ε S 0 (comulTensorPower_zero I hI Δ ε x)]
  simp only [map_smul, LinearMap.smul_apply, map₂_tprod_tprod, smul_smul]
  rw [mul_comm c]
  congr 3
  funext i
  exact i.elim0

/-- The case `n = 1`: the action on the first tensor power is the adjoint action,
`x ▷₁ y = x ▷ y`. -/
theorem tensorPower_one (x y : A) :
    adjointActionTensorPower I hI Δ ε S 1 x (AdicCompletion.of I _ (tprod k fun _ : Fin 1 => y)) =
      AdicCompletion.of I _ (tprod k fun _ : Fin 1 =>
        adjointAction I Δ S (AdicCompletion.of I (A ⊗[k] A) (x ⊗ₜ[k] y))) := by
  rw [tensorPower_of I hI Δ ε S 1 (comulTensorPower_one I hI Δ ε x), map₂_tprod_tprod]
  rfl

/-- The case `n = 2`: if `Δ(x) = ∑ aⱼ ⊗ bⱼ`, a finite sum, then
`x ▷₂ (y₁ ⊗ y₂) = ∑ (aⱼ ▷ y₁) ⊗ (bⱼ ▷ y₂)`. -/
theorem tensorPower_two {x : A} {ι : Type*} (s : Finset ι) (a b : ι → A)
    (hx : Δ x = AdicCompletion.of I _ (∑ j ∈ s, a j ⊗ₜ[k] b j)) (y₁ y₂ : A) :
    adjointActionTensorPower I hI Δ ε S 2 x (AdicCompletion.of I _ (tprod k ![y₁, y₂])) =
      AdicCompletion.of I _ (∑ j ∈ s, tprod k
        ![adjointAction I Δ S (AdicCompletion.of I (A ⊗[k] A) (a j ⊗ₜ[k] y₁)),
          adjointAction I Δ S (AdicCompletion.of I (A ⊗[k] A) (b j ⊗ₜ[k] y₂))]) := by
  rw [tensorPower_tprod I hI Δ ε S 2 s (fun j => ![a j, b j])
    (comulTensorPower_two I hI Δ ε s a b hx)]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A group-like element acts on a tensor power factor by factor: if `Δ(g) = g ⊗ g` and
`ε(g) = 1`, then `g ▷ₙ (y₁ ⊗ ⋯ ⊗ yₙ) = (g ▷ y₁) ⊗ ⋯ ⊗ (g ▷ yₙ)`, for every `n`. -/
theorem tensorPower_of_groupLike {g : A} (hg : Δ g = AdicCompletion.of I _ (g ⊗ₜ[k] g))
    (hε : ε g = 1) (n : ℕ) (y : Fin n → A) :
    adjointActionTensorPower I hI Δ ε S n g (AdicCompletion.of I _ (tprod k y)) =
      AdicCompletion.of I _ (tprod k fun i =>
        adjointAction I Δ S (AdicCompletion.of I (A ⊗[k] A) (g ⊗ₜ[k] y i))) := by
  rw [tensorPower_of I hI Δ ε S n (comulTensorPower_of_groupLike I hI Δ ε hg hε n),
    map₂_tprod_tprod]
  rfl

end TensorPower

/-- The ideal `0` is finitely generated. -/
theorem fg_bot (k : Type*) [CommRing k] : (⊥ : Ideal k).FG :=
  ⟨∅, by simp⟩

section TensorPowerAlgebraic

open PiTensorProduct

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- Property, the algebraic case. A group-like element `g` of a Hopf algebra acts on every
tensor power by conjugation in each factor:
`g ▷ₙ (y₁ ⊗ ⋯ ⊗ yₙ) = g y₁ S(g) ⊗ ⋯ ⊗ g yₙ S(g)`. -/
theorem tensorPower_of_isGroupLikeElem {g : H} (hg : IsGroupLikeElem k g) (n : ℕ)
    (y : Fin n → H) :
    adjointActionTensorPower ⊥ (fg_bot _)
        (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) Coalgebra.counit (antipode k) n g
        (AdicCompletion.of ⊥ _ (tprod k y)) =
      AdicCompletion.of ⊥ _ (tprod k fun i => g * y i * antipode k g) := by
  rw [tensorPower_of_groupLike ⊥ (fg_bot _) _ _ _
    (by rw [LinearMap.comp_apply, hg.comul_eq_tmul_self]) hg.counit_eq_one]
  congr 2
  funext i
  exact tmul_of_isGroupLikeElem hg (y i)

/-- Property, the algebraic case. A primitive element `x` of a Hopf algebra, one with
`Δ(x) = x ⊗ 1 + 1 ⊗ x`, acts on the tensor square by the Leibniz rule for commutators:
`x ▷₂ (y₁ ⊗ y₂) = [x, y₁] ⊗ y₂ + y₁ ⊗ [x, y₂]`. -/
theorem tensorPower_two_of_primitive {x : H}
    (hx : Coalgebra.comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x) (y₁ y₂ : H) :
    adjointActionTensorPower ⊥ (fg_bot _)
        (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) Coalgebra.counit (antipode k) 2 x
        (AdicCompletion.of ⊥ _ (tprod k ![y₁, y₂])) =
      AdicCompletion.of ⊥ _ (tprod k ![x * y₁ - y₁ * x, y₂] + tprod k ![y₁, x * y₂ - y₂ * x]) := by
  rw [tensorPower_two ⊥ (fg_bot _) _ _ _ (Finset.univ : Finset (Fin 2)) ![x, 1] ![1, x]
    (by rw [LinearMap.comp_apply, hx, Fin.sum_univ_two]; rfl), Fin.sum_univ_two]
  have h1 : ∀ y : H, adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul)
      (antipode k) (AdicCompletion.of ⊥ (H ⊗[k] H) (x ⊗ₜ[k] y)) = x * y - y * x := fun y => by
    rw [tmul_of_skewPrimitive IsGroupLikeElem.one hx y, HopfAlgebra.antipode_one, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_tmul, h1]

end TensorPowerAlgebraic

section TensorPowerValues

open PiTensorProduct

/-- Value. In a group algebra a group element acts on a tensor of group elements by
conjugation in each factor: `g ▷ₙ (h₁ ⊗ ⋯ ⊗ hₙ) = g h₁ g⁻¹ ⊗ ⋯ ⊗ g hₙ g⁻¹`. -/
theorem tensorPower_group {k G : Type*} [CommRing k] [Group G] (g : G) (n : ℕ) (h : Fin n → G) :
    adjointActionTensorPower ⊥ (fg_bot _)
        (AdicCompletion.of ⊥ (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G) ∘ₗ Coalgebra.comul)
        Coalgebra.counit (antipode k) n (MonoidAlgebra.of k G g)
        (AdicCompletion.of ⊥ _ (tprod k fun i => MonoidAlgebra.of k G (h i))) =
      AdicCompletion.of ⊥ _ (tprod k fun i => MonoidAlgebra.of k G (g * h i * g⁻¹)) := by
  rw [tensorPower_of_groupLike ⊥ (fg_bot _) _ _ _
    (by rw [LinearMap.comp_apply, (MonoidAlgebra.isGroupLikeElem_of g).comul_eq_tmul_self])
    (MonoidAlgebra.isGroupLikeElem_of g).counit_eq_one]
  congr 2
  funext i
  exact group g (h i)

/-- Value. In Sweedler's four-dimensional Hopf algebra, where `Δ(x) = x ⊗ g + 1 ⊗ x`,
`x ▷₂ (x ⊗ g) = (x ▷ x) ⊗ (g ▷ g) + (1 ▷ x) ⊗ (x ▷ g) = x ⊗ 2 x`. -/
theorem tensorPower_sweedler :
    adjointActionTensorPower ⊥ (fg_bot _)
        (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ) ∘ₗ Coalgebra.comul) Coalgebra.counit
        (antipode ℚ) 2 (Sweedler.x : Sweedler ℚ)
        (AdicCompletion.of ⊥ _ (tprod ℚ ![(Sweedler.x : Sweedler ℚ), Sweedler.g])) =
      AdicCompletion.of ⊥ _ (tprod ℚ ![(Sweedler.x : Sweedler ℚ), (2 : ℚ) • Sweedler.x]) := by
  rw [tensorPower_two ⊥ (fg_bot _) _ _ _ (Finset.univ : Finset (Fin 2))
    ![(Sweedler.x : Sweedler ℚ), 1] ![(Sweedler.g : Sweedler ℚ), Sweedler.x]
    (by rw [LinearMap.comp_apply, Sweedler.comul_x, Fin.sum_univ_two]; rfl), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_tmul, sweedler.1,
    tmul_of_skewPrimitive Sweedler.isGroupLikeElem_g Sweedler.comul_x, sub_self, zero_mul]
  have h0 : ∀ z : Sweedler ℚ, tprod ℚ ![(0 : Sweedler ℚ), z] = 0 := fun z =>
    (PiTensorProduct.tprod ℚ).map_coord_zero (0 : Fin 2) rfl
  rw [h0, zero_add]

/-- The order of the two factors of the comultiplication matters: in Sweedler's Hopf algebra
`x ▷₂ (x ⊗ g)` is not `(g ▷ x) ⊗ (x ▷ g) + (x ▷ x) ⊗ (1 ▷ g) = -x ⊗ 2 x`, the value for the
opposite comultiplication `x ↦ g ⊗ x + x ⊗ 1`. -/
theorem tensorPower_sweedler_ne :
    adjointActionTensorPower ⊥ (fg_bot _)
        (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ) ∘ₗ Coalgebra.comul) Coalgebra.counit
        (antipode ℚ) 2 (Sweedler.x : Sweedler ℚ)
        (AdicCompletion.of ⊥ _ (tprod ℚ ![(Sweedler.x : Sweedler ℚ), Sweedler.g])) ≠
      AdicCompletion.of ⊥ _ (tprod ℚ ![-(Sweedler.x : Sweedler ℚ), (2 : ℚ) • Sweedler.x]) := by
  rw [tensorPower_sweedler]
  intro h
  have h1 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
    fun _ => Sweedler.coeffXLin)) ((AdicCompletion.of_bijective ⊥ _).injective h)
  simp [Fin.prod_univ_two] at h1
  norm_num at h1

/-- Value, the case `n = 0`. In Sweedler's Hopf algebra `g ▷₀ c = c` and `x ▷₀ c = 0`, since
`ε(g) = 1` and `ε(x) = 0`. -/
theorem tensorPower_zero_sweedler (c : ℚ) :
    adjointActionTensorPower ⊥ (fg_bot _)
          (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ) ∘ₗ Coalgebra.comul) Coalgebra.counit
          (antipode ℚ) 0 (Sweedler.g : Sweedler ℚ)
          (AdicCompletion.of ⊥ _ (c • tprod ℚ (Fin.elim0 : Fin 0 → Sweedler ℚ))) =
        AdicCompletion.of ⊥ _ (c • tprod ℚ (Fin.elim0 : Fin 0 → Sweedler ℚ)) ∧
      adjointActionTensorPower ⊥ (fg_bot _)
          (AdicCompletion.of ⊥ (Sweedler ℚ ⊗[ℚ] Sweedler ℚ) ∘ₗ Coalgebra.comul) Coalgebra.counit
          (antipode ℚ) 0 (Sweedler.x : Sweedler ℚ)
          (AdicCompletion.of ⊥ _ (c • tprod ℚ (Fin.elim0 : Fin 0 → Sweedler ℚ))) = 0 := by
  rw [tensorPower_zero, tensorPower_zero, Sweedler.isGroupLikeElem_g.counit_eq_one, one_mul]
  refine ⟨rfl, ?_⟩
  rw [Sweedler.counit_apply]
  simp

end TensorPowerValues


section TensorPowerLaws

open PiTensorProduct

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- Property, the algebraic case. The unit acts trivially on every tensor power:
`1 ▷ₙ (y₁ ⊗ ⋯ ⊗ yₙ) = y₁ ⊗ ⋯ ⊗ yₙ`. -/
theorem tensorPower_one_left (n : ℕ) (y : Fin n → H) :
    adjointActionTensorPower ⊥ (fg_bot _)
        (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) Coalgebra.counit (antipode k) n 1
        (AdicCompletion.of ⊥ _ (tprod k y)) = AdicCompletion.of ⊥ _ (tprod k y) := by
  rw [tensorPower_of_isGroupLikeElem IsGroupLikeElem.one]
  simp only [HopfAlgebra.antipode_one, one_mul, mul_one]

/-- Property, the algebraic case. On elementary tensors a product of group-like elements acts
as the composite: `(g g') ▷ₙ y = g ▷ₙ (g' ▷ₙ y)`. -/
theorem tensorPower_mul_of_isGroupLikeElem {g g' : H} (hg : IsGroupLikeElem k g)
    (hg' : IsGroupLikeElem k g') (n : ℕ) (y : Fin n → H) :
    adjointActionTensorPower ⊥ (fg_bot _)
        (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) Coalgebra.counit (antipode k) n
        (g * g') (AdicCompletion.of ⊥ _ (tprod k y)) =
      adjointActionTensorPower ⊥ (fg_bot _)
        (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) Coalgebra.counit (antipode k) n g
        (adjointActionTensorPower ⊥ (fg_bot _)
          (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) Coalgebra.counit (antipode k) n g'
          (AdicCompletion.of ⊥ _ (tprod k y))) := by
  rw [tensorPower_of_isGroupLikeElem (hg.mul hg'), tensorPower_of_isGroupLikeElem hg',
    tensorPower_of_isGroupLikeElem hg]
  congr 2
  funext i
  rw [← tmul_of_isGroupLikeElem (hg.mul hg'), mul_tmul, tmul_of_isGroupLikeElem hg',
    tmul_of_isGroupLikeElem hg]

end TensorPowerLaws

section TensorPowerThree

open PiTensorProduct

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- Property, the algebraic case. A primitive element `x` of a Hopf algebra acts on the tensor
cube by the Leibniz rule for commutators:
`x ▷₃ (y₁ ⊗ y₂ ⊗ y₃) = [x, y₁] ⊗ y₂ ⊗ y₃ + y₁ ⊗ [x, y₂] ⊗ y₃ + y₁ ⊗ y₂ ⊗ [x, y₃]`. -/
theorem tensorPower_three_of_primitive {x : H}
    (hx : Coalgebra.comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x) (y₁ y₂ y₃ : H) :
    adjointActionTensorPower ⊥ (fg_bot _)
        (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) Coalgebra.counit (antipode k) 3 x
        (AdicCompletion.of ⊥ _ (tprod k ![y₁, y₂, y₃])) =
      AdicCompletion.of ⊥ _ (tprod k ![x * y₁ - y₁ * x, y₂, y₃] +
        tprod k ![y₁, x * y₂ - y₂ * x, y₃] + tprod k ![y₁, y₂, x * y₃ - y₃ * x]) := by
  have hx' : (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) x =
      AdicCompletion.of ⊥ _ (∑ j : Fin 2, ![x, 1] j ⊗ₜ[k] ![1, x] j) := by
    rw [LinearMap.comp_apply, hx, Fin.sum_univ_two]; rfl
  have h1' : (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (1 : H) =
      AdicCompletion.of ⊥ _ (∑ _j : Fin 1, (1 : H) ⊗ₜ[k] (1 : H)) := by
    rw [LinearMap.comp_apply, Bialgebra.comul_one, Fin.sum_univ_one]; rfl
  have h3 : comulTensorPower ⊥ (fg_bot k)
      (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) Coalgebra.counit 3 x =
      AdicCompletion.of ⊥ _ (∑ j : Fin 3, tprod k (![![x, 1, 1], ![1, x, 1], ![1, 1, x]] j)) := by
    rw [comulTensorPower_add_two ⊥ (fg_bot k) _ _ 1 Finset.univ ![x, 1] ![1, x]
      ![tprod k ![(1 : H), 1], tprod k ![x, 1] + tprod k ![1, x]] hx' ?_]
    · rw [Fin.sum_univ_two, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, tensorPowerCons_tprod]
      exact (add_assoc _ _ _).symm
    · intro j _
      fin_cases j
      · exact (comulTensorPower_two ⊥ (fg_bot k) _ _ Finset.univ (fun _ : Fin 1 => (1 : H))
          (fun _ => 1) h1').trans (by rw [Fin.sum_univ_one]; rfl)
      · exact (comulTensorPower_two ⊥ (fg_bot k) _ _ Finset.univ ![x, 1] ![1, x] hx').trans
          (by rw [Fin.sum_univ_two]; rfl)
  have hc : ∀ y : H, adjointAction ⊥ (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul)
      (antipode k) (AdicCompletion.of ⊥ (H ⊗[k] H) (x ⊗ₜ[k] y)) = x * y - y * x := fun y => by
    rw [tmul_of_skewPrimitive IsGroupLikeElem.one hx y, HopfAlgebra.antipode_one, mul_one]
  rw [tensorPower_tprod ⊥ (fg_bot k) _ _ _ 3 Finset.univ _ h3, Fin.sum_univ_three]
  refine congrArg _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) <;>
  · congr 1
    funext i
    fin_cases i <;> simp [one_tmul, hc]

/-- Property, the algebraic case. On the tensor square a product acts as the composite:
`(x x') ▷₂ (y₁ ⊗ y₂) = x ▷₂ (x' ▷₂ (y₁ ⊗ y₂))`, for all elements `x`, `x'` of a Hopf algebra. -/
theorem tensorPower_two_mul (x x' y₁ y₂ : H) :
    adjointActionTensorPower ⊥ (fg_bot _)
        (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) Coalgebra.counit (antipode k) 2
        (x * x') (AdicCompletion.of ⊥ _ (tprod k ![y₁, y₂])) =
      adjointActionTensorPower ⊥ (fg_bot _)
        (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) Coalgebra.counit (antipode k) 2 x
        (adjointActionTensorPower ⊥ (fg_bot _)
          (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) Coalgebra.counit (antipode k) 2 x'
          (AdicCompletion.of ⊥ _ (tprod k ![y₁, y₂]))) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) x)
  obtain ⟨s', hs'⟩ := TensorProduct.exists_finset (Coalgebra.comul (R := k) x')
  have hx : (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) x =
      AdicCompletion.of ⊥ _ (∑ i ∈ s, i.1 ⊗ₜ[k] i.2) := by
    rw [LinearMap.comp_apply, ← hs]
  have hx' : (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) x' =
      AdicCompletion.of ⊥ _ (∑ i ∈ s', i.1 ⊗ₜ[k] i.2) := by
    rw [LinearMap.comp_apply, ← hs']
  have hxx' : (AdicCompletion.of ⊥ (H ⊗[k] H) ∘ₗ Coalgebra.comul) (x * x') =
      AdicCompletion.of ⊥ _ (∑ p ∈ s ×ˢ s', (p.1.1 * p.2.1) ⊗ₜ[k] (p.1.2 * p.2.2)) := by
    rw [LinearMap.comp_apply, Bialgebra.comul_mul, hs, hs', Finset.sum_mul_sum,
      Finset.sum_product]
    simp only [Algebra.TensorProduct.tmul_mul_tmul]
  rw [tensorPower_two ⊥ (fg_bot k) _ _ _ (s ×ˢ s') (fun p => p.1.1 * p.2.1)
      (fun p => p.1.2 * p.2.2) hxx',
    tensorPower_two ⊥ (fg_bot k) _ _ _ s' Prod.fst Prod.snd hx', map_sum, map_sum,
    Finset.sum_product, Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tensorPower_two ⊥ (fg_bot k) _ _ _ s Prod.fst Prod.snd hx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_tmul, mul_tmul]

end TensorPowerThree

section TensorPowerTopological

open PiTensorProduct

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The ideal `(X)` of the power series ring is finitely generated. -/
theorem fg_span_X (k : Type*) [CommRing k] : (Ideal.span {(X : k⟦X⟧)}).FG :=
  ⟨{X}, by simp⟩

/-- Property, topological case. A primitive element, with `Δ x = x ⊗̂ 1 + 1 ⊗̂ x`, `S(x) = -x`
and `S(1) = 1`, acts on the completed tensor square by the Leibniz rule for commutators:
`x ▷₂ (y₁ ⊗ y₂) = [x, y₁] ⊗ y₂ + y₁ ⊗ [x, y₂]`. -/
theorem hadic_tensorPower_two_of_primitive (Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A)
    (ε : A →ₗ[k⟦X⟧] k⟦X⟧) (S : A →ₗ[k⟦X⟧] A) {x : A}
    (hx : Δ x = Hadic.tmul k x 1 + Hadic.tmul k 1 x) (hS : S x = -x) (hS1 : S 1 = 1)
    (y₁ y₂ : A) :
    adjointActionTensorPower (Ideal.span {(X : k⟦X⟧)}) (fg_span_X k)
        ((Hadic.completionEquivAdicCompletion k (A ⊗[k⟦X⟧] A)).toLinearMap ∘ₗ Δ.toLinearMap)
        ε S 2 x (AdicCompletion.of _ _ (tprod k⟦X⟧ ![y₁, y₂])) =
      AdicCompletion.of _ _
        (tprod k⟦X⟧ ![x * y₁ - y₁ * x, y₂] + tprod k⟦X⟧ ![y₁, x * y₂ - y₂ * x]) := by
  rw [tensorPower_two _ (fg_span_X k) _ _ _ (Finset.univ : Finset (Fin 2)) ![x, 1] ![1, x]
    (by rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hx, map_add, Fin.sum_univ_two]; rfl),
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hadic_primitive Δ S hx hS hS1,
    hadic_tmul_eq_adjoint, Hadic.CoreSanity.adjoint_one k Δ S hS1]

end TensorPowerTopological

end AdjointActionSanity

end Hopf
