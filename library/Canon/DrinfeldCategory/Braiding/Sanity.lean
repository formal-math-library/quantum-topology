import Canon.DrinfeldCategory.Associator.Sanity
import Canon.DrinfeldCategory.Braiding
import Canon.Lemmas.DrinfeldCategory.AssociatorBridge
import Canon.Lemmas.DrinfeldCategory.Braided
import Canon.Lemmas.DrinfeldCategory.Standard
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for the braiding morphism of a tensor

The tests compute the braiding morphism of a tensor `t`: its constant term is the exchange of
the two factors, its coefficient of `ℏ` for an invariant tensor `t = ∑ i, a i ⊗ b i` sends `u ⊗ w`
to half of `∑ i, b i w ⊗ a i u`, and on modules whose actions are constant in `ℏ` all its
coefficients are those of the exponential series of the action of `t`, followed by the exchange;
on the modules of weights `c` and `d` of the one-dimensional Lie algebra it is the exchange of
the factors multiplied by `exp(ℏ c d / 2)`.  For the Lie algebra of all rational `n × n` matrices
and its invariant tensor `∑ i j, E i j ⊗ E j i`, on the column vectors, the coefficient of `ℏᴺ` is
`1 / (2ᴺ N!)` times the exchange of the factors (`N` even) or the identity (`N` odd), so the
morphism is not the braiding morphism of `0`.  The morphism is an isomorphism, it is natural in
both factors, and for `t = 0` and for tensors that are not invariant it is the exchange of the
two factors.  With the structure of the series `1`, the braiding morphisms of `t = 0`, and those
of any tensor of an abelian Lie algebra, make the category a braided monoidal category; so do
the braiding morphisms of a symmetric invariant tensor `t` with the structure of a series that
satisfies the pentagon and hexagon relations in the tensor powers of `U(g)`, for instance those
of the Casimir tensor of `𝔤𝔩₂`.
-/

namespace TopologicallyFreeLieModule

universe u

open CategoryTheory Finset
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

section Braid

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The constant term of the action of `(a ⊗ b)₁₂` on `u ⊗ w`: the first factor acts on `u`
and the second on `w`. -/
theorem coeff_zero_act₂_legPair_tmul (X Y : TopologicallyFreeLieModule k g) (a b : g)
    (u : X.V) (w : Y.V) :
    PowerSeries.coeff 0 (act₂ X Y (UniversalEnvelopingAlgebra.legPair k g 2 0 1 (a ⊗ₜ[k] b)))
        (u ⊗ₜ[k] w) =
      PowerSeries.coeff 0 (X.ρ a) u ⊗ₜ[k] PowerSeries.coeff 0 (Y.ρ b) w := by
  rw [UniversalEnvelopingAlgebra.legPair_tmul, map_mul, act₂_legι_zero, act₂_legι_one,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
    FormalHom.coeff_mapAlgHom_rTensor, FormalHom.coeff_mapAlgHom_lTensor]
  simp

variable [Algebra ℚ k]

theorem coeff_zero_actSeries₂_expHalf (X Y : TopologicallyFreeLieModule k g) (t : g ⊗[k] g) :
    PowerSeries.coeff 0 (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g t)) = 1 := by
  rw [actSeries₂, PowerSeries.coeff_extend, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    UniversalEnvelopingAlgebra.coeff_zero_expHalf]
  simp

theorem coeff_one_actSeries₂_expHalf (X Y : TopologicallyFreeLieModule k g) (t : g ⊗[k] g) :
    PowerSeries.coeff 1 (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g t)) =
      algebraMap ℚ k (1 / 2) •
        PowerSeries.coeff 0 (act₂ X Y (UniversalEnvelopingAlgebra.legPair k g 2 0 1 t)) := by
  rw [actSeries₂, PowerSeries.coeff_extend, Finset.Nat.antidiagonal_succ, Finset.sum_cons,
    Finset.Nat.antidiagonal_zero]
  simp only [Finset.map_singleton, Finset.sum_singleton, Function.Embedding.prodMap,
    Function.Embedding.coeFn_mk, Prod.map, Function.Embedding.refl_apply, Nat.succ_eq_add_one,
    zero_add, UniversalEnvelopingAlgebra.coeff_zero_expHalf,
    UniversalEnvelopingAlgebra.coeff_one_expHalf]
  change PowerSeries.coeff 1 (act₂ X Y 1) + PowerSeries.coeff 0 (act₂ X Y
    (algebraMap ℚ k (1 / 2) • UniversalEnvelopingAlgebra.legPair k g 2 0 1 t)) = _
  rw [map_one, PowerSeries.coeff_one, if_neg one_ne_zero, zero_add, map_smul,
    PowerSeries.coeff_smul]

/-- The constant term of the braiding morphism of every tensor is the exchange of the two
factors. -/
theorem braidHom_val_zero (t : g ⊗[k] g) (X Y : TopologicallyFreeLieModule k g) :
    (braidHom k g t X Y).1 0 = (TensorProduct.comm k X.V Y.V).toLinearMap := by
  change FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
    (FormalHom.ofSeries
      (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g (braidTensor t)))) 0 = _
  rw [FormalHom.const_comp]
  change (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ PowerSeries.coeff 0
    (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g (braidTensor t))) = _
  rw [coeff_zero_actSeries₂_expHalf]
  rfl

/-- The coefficient of `ℏ` of the braiding morphism of an invariant tensor `a ⊗ b`: it sends
`u ⊗ w` to half of `b w ⊗ a u`, where `a` and `b` act by the constant terms of their
actions. -/
theorem braidHom_val_one_tmul (a b : g) (ht : ∀ x : g, ⁅x, a ⊗ₜ[k] b⁆ = 0)
    (X Y : TopologicallyFreeLieModule k g) (u : X.V) (w : Y.V) :
    (braidHom k g (a ⊗ₜ[k] b) X Y).1 1 (u ⊗ₜ[k] w) =
      algebraMap ℚ k (1 / 2) •
        (PowerSeries.coeff 0 (Y.ρ b) w ⊗ₜ[k] PowerSeries.coeff 0 (X.ρ a) u) := by
  have hb : braidTensor (a ⊗ₜ[k] b) = a ⊗ₜ[k] b := if_pos ht
  change FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
    (FormalHom.ofSeries (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g
      (braidTensor (a ⊗ₜ[k] b))))) 1 (u ⊗ₜ[k] w) = _
  rw [FormalHom.const_comp, hb]
  change TensorProduct.comm k X.V Y.V (PowerSeries.coeff 1
    (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g (a ⊗ₜ[k] b))) (u ⊗ₜ[k] w)) = _
  rw [coeff_one_actSeries₂_expHalf, LinearMap.smul_apply, coeff_zero_act₂_legPair_tmul,
    map_smul, TensorProduct.comm_tmul]

/-- The coefficient of `ℏ` of the braiding morphism of any invariant tensor `t`, pure or not:
half of the constant term of the action of `t`, the first factor of `t` acting on `V` and the
second on `W`, followed by the exchange of the two factors. -/
theorem braidHom_val_one {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (X Y : TopologicallyFreeLieModule k g) (z : X.V ⊗[k] Y.V) :
    (braidHom k g t X Y).1 1 z =
      algebraMap ℚ k (1 / 2) • TensorProduct.comm k X.V Y.V
        (PowerSeries.coeff 0 (act₂ X Y (UniversalEnvelopingAlgebra.legPair k g 2 0 1 t)) z) := by
  have hb : braidTensor t = t := if_pos ht
  change FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
    (FormalHom.ofSeries (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g
      (braidTensor t)))) 1 z = _
  rw [FormalHom.const_comp, hb]
  change TensorProduct.comm k X.V Y.V (PowerSeries.coeff 1
    (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g t)) z) = _
  rw [coeff_one_actSeries₂_expHalf, LinearMap.smul_apply, map_smul]

/-- The coefficient of `ℏ` of the braiding morphism of an invariant sum of tensors
`∑ i, a i ⊗ b i`: it sends `u ⊗ w` to half of `∑ i, b i w ⊗ a i u`. -/
theorem braidHom_val_one_sum_tmul {ι : Type*} (s : Finset ι) (a b : ι → g)
    (ht : ∀ x : g, ⁅x, ∑ i ∈ s, a i ⊗ₜ[k] b i⁆ = 0)
    (X Y : TopologicallyFreeLieModule k g) (u : X.V) (w : Y.V) :
    (braidHom k g (∑ i ∈ s, a i ⊗ₜ[k] b i) X Y).1 1 (u ⊗ₜ[k] w) =
      algebraMap ℚ k (1 / 2) •
        ∑ i ∈ s, PowerSeries.coeff 0 (Y.ρ (b i)) w ⊗ₜ[k] PowerSeries.coeff 0 (X.ρ (a i)) u := by
  rw [braidHom_val_one ht, map_sum, map_sum, map_sum, LinearMap.sum_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_zero_act₂_legPair_tmul, TensorProduct.comm_tmul]

/-- The whole series on modules whose actions are constant in `ℏ`, for any invariant tensor `t`,
pure or not: the coefficient of `ℏᴺ` of the braiding morphism is `Tᴺ / (2ᴺ N!)` followed by the
exchange of the two factors, where `T` is the constant term of the action of `t`, the first
factor of `t` acting on `V` and the second on `W`; the morphism is `exp(ℏ T / 2)` followed by the
exchange. -/
theorem braidHom_val_of_constant {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (X Y : TopologicallyFreeLieModule k g)
    (hX : ∀ x, X.ρ x = PowerSeries.C (PowerSeries.constantCoeff (X.ρ x)))
    (hY : ∀ x, Y.ρ x = PowerSeries.C (PowerSeries.constantCoeff (Y.ρ x)))
    (N : ℕ) (z : X.V ⊗[k] Y.V) :
    (braidHom k g t X Y).1 N z = TensorProduct.comm k X.V Y.V
      ((algebraMap ℚ k ((2 ^ N * (N.factorial : ℚ))⁻¹) •
        PowerSeries.constantCoeff
          (act₂ X Y (UniversalEnvelopingAlgebra.legPair k g 2 0 1 t)) ^ N) z) :=
  braidHom_val_apply X Y hX hY ht N z

/-- The whole series: when `a` acts on `V[[ℏ]]` by the constant series of an endomorphism `α`
and `b` acts on `W[[ℏ]]` by the constant series of `β`, the coefficient of `ℏⁿ` of the braiding
morphism of the invariant tensor `a ⊗ b` sends `u ⊗ w` to `βⁿ w ⊗ αⁿ u` divided by `2ⁿ n!`: the
morphism is the series `exp(ℏ (α ⊗ β) / 2)` followed by the exchange of the two factors. -/
theorem braidHom_val_tmul_of_eq_C (a b : g) (ht : ∀ x : g, ⁅x, a ⊗ₜ[k] b⁆ = 0)
    (X Y : TopologicallyFreeLieModule k g) (α : Module.End k X.V) (β : Module.End k Y.V)
    (hα : X.ρ a = PowerSeries.C α) (hβ : Y.ρ b = PowerSeries.C β) (n : ℕ) (u : X.V) (w : Y.V) :
    (braidHom k g (a ⊗ₜ[k] b) X Y).1 n (u ⊗ₜ[k] w) =
      algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) • ((β ^ n) w ⊗ₜ[k] (α ^ n) u) := by
  have hb : braidTensor (a ⊗ₜ[k] b) = a ⊗ₜ[k] b := if_pos ht
  have hL : act₂ X Y (UniversalEnvelopingAlgebra.legPair k g 2 0 1 (a ⊗ₜ[k] b)) =
      PowerSeries.C (TensorProduct.map α β) := by
    rw [UniversalEnvelopingAlgebra.legPair_tmul, map_mul, act₂_legι_zero, act₂_legι_one, hα,
      hβ, PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply, PowerSeries.map_C,
      PowerSeries.map_C, ← map_mul]
    congr 1
    apply TensorProduct.ext'
    intro u w
    change (α.rTensor Y.V) ((β.lTensor X.V) (u ⊗ₜ[k] w)) = TensorProduct.map α β (u ⊗ₜ[k] w)
    rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.map_tmul]
  have hcoeff : PowerSeries.coeff n
      (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g (a ⊗ₜ[k] b))) =
      algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) • TensorProduct.map (α ^ n) (β ^ n) := by
    have hterm : ∀ i j : ℕ, PowerSeries.coeff j (act₂ X Y (PowerSeries.coeff i
        (UniversalEnvelopingAlgebra.expHalf k g (a ⊗ₜ[k] b)))) =
        if j = 0 then algebraMap ℚ k ((2 ^ i * (i.factorial : ℚ))⁻¹) •
          TensorProduct.map (α ^ i) (β ^ i) else 0 := by
      intro i j
      rw [UniversalEnvelopingAlgebra.coeff_expHalf, map_smul, map_pow, hL, ← map_pow,
        PowerSeries.coeff_smul, PowerSeries.coeff_C, TensorProduct.map_pow]
      split_ifs
      · rfl
      · exact smul_zero _
    rw [actSeries₂, PowerSeries.coeff_extend, Finset.sum_eq_single (n, 0)]
    · exact (hterm n 0).trans (if_pos rfl)
    · rintro ⟨i, j⟩ hij hne
      have hj : j ≠ 0 := by
        rintro rfl
        simp only [mem_antidiagonal, add_zero] at hij
        exact hne (by rw [hij])
      exact (hterm i j).trans (if_neg hj)
    · intro h
      simp at h
  change FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
    (FormalHom.ofSeries (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g
      (braidTensor (a ⊗ₜ[k] b))))) n (u ⊗ₜ[k] w) = _
  rw [FormalHom.const_comp, hb]
  change TensorProduct.comm k X.V Y.V (PowerSeries.coeff n
    (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g (a ⊗ₜ[k] b))) (u ⊗ₜ[k] w)) = _
  rw [hcoeff, LinearMap.smul_apply, TensorProduct.map_tmul, map_smul, TensorProduct.comm_tmul]

/-- For the tensor `0` the braiding morphism is the exchange of the two factors. -/
theorem braidHom_zero (X Y : TopologicallyFreeLieModule k g) :
    (braidHom k g 0 X Y).1 = FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap :=
  braidHom_zero_val X Y

/-- The convention: for a tensor that is not invariant the braiding morphism is the exchange of
the two factors, the braiding morphism of the tensor `0`. -/
theorem braidHom_of_not_invariant (t : g ⊗[k] g) (h : ¬ ∀ x : g, ⁅x, t⁆ = 0)
    (X Y : TopologicallyFreeLieModule k g) : braidHom k g t X Y = braidHom k g 0 X Y := by
  have ht : braidTensor t = braidTensor (0 : g ⊗[k] g) := by
    rw [braidTensor_zero]
    exact if_neg h
  refine Subtype.ext ?_
  change FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
      (FormalHom.ofSeries
        (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g (braidTensor t)))) =
    FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
      (FormalHom.ofSeries
        (actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g (braidTensor 0))))
  rw [ht]

/-- The braiding morphism of every tensor is an isomorphism: the series `exp(ℏ t / 2)` has
constant term `1`, hence is invertible, and the exchange of the two factors is invertible. -/
theorem isIso_braidHom (t : g ⊗[k] g) (X Y : TopologicallyFreeLieModule k g) :
    IsIso (braidHom k g t X Y) := by
  have hu : IsUnit (UniversalEnvelopingAlgebra.expHalf k g (braidTensor t)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      UniversalEnvelopingAlgebra.coeff_zero_expHalf]
    exact isUnit_one
  obtain ⟨e, he⟩ := hu
  have h1 : actSeries₂ X Y ((e⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
      actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g (braidTensor t)) = 1 := by
    rw [← he, ← map_mul, Units.inv_mul, map_one]
  have h2 : actSeries₂ X Y (UniversalEnvelopingAlgebra.expHalf k g (braidTensor t)) *
      actSeries₂ X Y ((e⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) = 1 := by
    rw [← he, ← map_mul, Units.mul_inv, map_one]
  have hc1 : (TensorProduct.comm k X.V Y.V).symm.toLinearMap ∘ₗ
      (TensorProduct.comm k X.V Y.V).toLinearMap = LinearMap.id := by
    ext v w
    simp
  have hc2 : (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ
      (TensorProduct.comm k X.V Y.V).symm.toLinearMap = LinearMap.id := by
    ext v w
    simp
  have hi1 : FormalHom.comp
      (FormalHom.comp (FormalHom.ofSeries (actSeries₂ X Y ((e⁻¹ : (PowerSeries _)ˣ) :
        PowerSeries _))) (FormalHom.const (TensorProduct.comm k X.V Y.V).symm.toLinearMap))
      (FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
        (FormalHom.ofSeries (actSeries₂ X Y
          (UniversalEnvelopingAlgebra.expHalf k g (braidTensor t))))) =
      FormalHom.const LinearMap.id := by
    rw [FormalHom.comp_assoc, ← FormalHom.comp_assoc (FormalHom.const _) (FormalHom.const _),
      FormalHom.const_comp_const, hc1, FormalHom.const_id_comp, ← FormalHom.ofSeries_mul, h1,
      FormalHom.ofSeries_one]
  have hi2 : FormalHom.comp
      (FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
        (FormalHom.ofSeries (actSeries₂ X Y
          (UniversalEnvelopingAlgebra.expHalf k g (braidTensor t)))))
      (FormalHom.comp (FormalHom.ofSeries (actSeries₂ X Y ((e⁻¹ : (PowerSeries _)ˣ) :
        PowerSeries _))) (FormalHom.const (TensorProduct.comm k X.V Y.V).symm.toLinearMap)) =
      FormalHom.const LinearMap.id := by
    rw [FormalHom.comp_assoc, ← FormalHom.comp_assoc (FormalHom.ofSeries _)
      (FormalHom.ofSeries _), ← FormalHom.ofSeries_mul, h2, FormalHom.ofSeries_one,
      FormalHom.const_id_comp, FormalHom.const_comp_const, hc2]
  exact ⟨⟨⟨_, fun x => FormalHom.comp_eq_comp_of_inverse ((braidHom k g t X Y).2 x) hi1 hi2⟩,
    Subtype.ext hi1, Subtype.ext hi2⟩⟩

/-- The braiding morphisms of a tensor are natural in the second factor. -/
theorem lTensorHom_comp_braidHom (t : g ⊗[k] g) (X : TopologicallyFreeLieModule k g)
    {Y Z : TopologicallyFreeLieModule k g} (f : Y ⟶ Z) :
    lTensorHom X f ≫ braidHom k g t X Z = braidHom k g t X Y ≫ rTensorHom f X :=
  Subtype.ext (braidSeries_comp_lTensor t X f.2)

/-- The braiding morphisms of a tensor are natural in the first factor. -/
theorem rTensorHom_comp_braidHom (t : g ⊗[k] g) {X Y : TopologicallyFreeLieModule k g}
    (f : X ⟶ Y) (Z : TopologicallyFreeLieModule k g) :
    rTensorHom f Z ≫ braidHom k g t Y Z = braidHom k g t X Z ≫ lTensorHom Z f :=
  Subtype.ext (braidSeries_comp_rTensor t f.2 Z)

/-- With the structure of the series `1`, the braiding morphisms of the tensor `0` make the
category a braided monoidal category. -/
theorem exists_braidedCategory_braidHom_zero :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      M.toMonoidalCategoryStruct = drinfeldStruct k g 1 ∧
        ∀ X Y : TopologicallyFreeLieModule k g,
          HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
            (braidHom k g 0 X Y) :=
  exists_braidedCategory_one_zero

/-- For an abelian Lie algebra, with the structure of the series `1`, the braiding morphisms of
any tensor `t`, symmetric or not, make the category a braided monoidal category. -/
theorem exists_braidedCategory_braidHom_of_isLieAbelian [IsLieAbelian g] (t : g ⊗[k] g) :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      M.toMonoidalCategoryStruct = drinfeldStruct k g 1 ∧
        ∀ X Y : TopologicallyFreeLieModule k g,
          HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
            (braidHom k g t X Y) :=
  exists_braidedCategory_one_of_isLieAbelian t

/-- The property that the braiding morphisms are made for: when `t` is symmetric and invariant
and the series `Φ` satisfies the axioms of an associator in the tensor powers of `U(g)`
(invariant coefficients, constant term `1`, the counits, `Φ⁻¹ = Φ^{321}`, the pentagon relation
and the hexagon relation `Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` with
`R = exp(ℏ t / 2)`), the braiding morphisms of `t` are the braiding of a braided monoidal
category with the structure of `Φ`. -/
theorem exists_braidedCategory_braidHom_of_isAlgAssociator {t : g ⊗[k] g}
    (ht : LieAlgebra.IsSymmInvariantTensor k t)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : LieAlgebra.IsAlgAssociator k g t Φ) :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      M.toMonoidalCategoryStruct = drinfeldStruct k g Φ ∧
        ∀ X Y : TopologicallyFreeLieModule k g,
          HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
            (braidHom k g t X Y) :=
  have hu : IsUnit Φ := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      h.coeff_zero]
    exact isUnit_one
  ⟨monoidalOfPentagon hu h.invariant h.pentagon (h.counit 1),
    braidedOfHexagon ht.2 hu h.invariant h.pentagon (h.counit 1) h.mul_swap h.swap_mul h.hexagon
      (LieAlgebra.hexagon_reverse_of_hexagon ht.1 h.hexagon),
    rfl, fun _ _ => HEq.rfl⟩

end Braid

section GeneralLinear

/-- An example for a Lie algebra that is not abelian: for `𝔤𝔩₂` over `ℚ`, the braiding morphisms
of the Casimir tensor `∑ E_{ij} ⊗ E_{ji}` are the braiding of a braided monoidal category, with
the structure of a series whose coefficient of `ℏ²` is not `0`. -/
theorem exists_braidedCategory_braidHom_gl_two :
    ∃ (Φ : PowerSeries
        (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
      (M : MonoidalCategory (TopologicallyFreeLieModule ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
      (B : @BraidedCategory (TopologicallyFreeLieModule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) _ M),
      PowerSeries.coeff 2 Φ ≠ 0 ∧
      M.toMonoidalCategoryStruct = drinfeldStruct ℚ (Matrix (Fin 2) (Fin 2) ℚ) Φ ∧
        ∀ X Y : TopologicallyFreeLieModule ℚ (Matrix (Fin 2) (Fin 2) ℚ),
          HEq (@BraidedCategory.braiding
              (TopologicallyFreeLieModule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) _ M B X Y).hom
            (braidHom ℚ (Matrix (Fin 2) (Fin 2) ℚ)
              (∑ i : Fin 2, ∑ j : Fin 2,
                Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) X Y) := by
  obtain ⟨Φ, h, h2⟩ := LieAlgebra.exists_isDrinfeldAssociator_gl_two
  obtain ⟨M, B, hM, hB⟩ := h.braided
  replace hM := hM.struct
  exact ⟨Φ, M, B, h2, hM, hB⟩

end GeneralLinear

section Matrices

attribute [local instance] LieAlgebra.ofAssociativeAlgebra

variable {n : Type} [Fintype n] [DecidableEq n]

/-- On a module of the Lie algebra of all rational `n × n` matrices whose constant terms are the
column vectors with the multiplication by matrices, the tensor `∑ i j, E i j ⊗ E j i` acts on
the tensor square by the exchange of the two factors. -/
theorem constantCoeff_act₂_sum_single_tmul (X : TopologicallyFreeLieModule ℚ (Matrix n n ℚ))
    (e : X.V ≃ₗ[ℚ] (n → ℚ))
    (hS : ∀ (A : Matrix n n ℚ) (v : X.V),
      e (PowerSeries.constantCoeff (X.ρ A) v) = A.mulVec (e v)) (u w : X.V) :
    PowerSeries.constantCoeff (act₂ X X
      (UniversalEnvelopingAlgebra.legPair ℚ (Matrix n n ℚ) 2 0 1
        (∑ i : n, ∑ j : n, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))))
      (u ⊗ₜ[ℚ] w) = w ⊗ₜ[ℚ] u := by
  have hf : ∀ v : X.V, v = ∑ i, e v i • e.symm (Pi.single i 1) := fun v => by
    apply e.injective
    rw [map_sum]
    simp_rw [map_smul, e.apply_symm_apply]
    exact pi_eq_sum_univ' (e v)
  have hact : ∀ (i j : n) (v : X.V),
      PowerSeries.constantCoeff (X.ρ (Matrix.single i j (1 : ℚ))) v =
        e v j • e.symm (Pi.single i 1) := by
    intro i j v
    apply e.injective
    rw [hS, map_smul, e.apply_symm_apply, Matrix.single_mulVec]
    ext l
    by_cases hl : l = i
    · subst hl
      simp
    · simp [hl]
  rw [map_sum, map_sum, map_sum, LinearMap.sum_apply]
  simp_rw [map_sum, LinearMap.sum_apply, constantCoeff_act₂_legPair_tmul, TensorProduct.map_tmul,
    hact]
  conv_rhs => rw [hf w, hf u]
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, mul_comm]

/-- The source's case, an invariant sum of tensors of a Lie algebra that is not abelian: for
the Lie algebra of all rational `n × n` matrices and the tensor `t = ∑ i j, E i j ⊗ E j i`, on
a module whose action is constant in `ℏ` and is the multiplication of column vectors by
matrices, `t` acts on the tensor square by the exchange `P` of the two factors and the
braiding morphism is `P exp(ℏ P / 2)`: its coefficient of `ℏᴺ` is `1 / (2ᴺ N!)` times the
exchange for even `N` and times the identity for odd `N`. -/
theorem braidHom_sum_single_tmul_val (X : TopologicallyFreeLieModule ℚ (Matrix n n ℚ))
    (e : X.V ≃ₗ[ℚ] (n → ℚ))
    (hC : ∀ A, X.ρ A = PowerSeries.C (PowerSeries.constantCoeff (X.ρ A)))
    (hS : ∀ (A : Matrix n n ℚ) (v : X.V),
      e (PowerSeries.constantCoeff (X.ρ A) v) = A.mulVec (e v)) (N : ℕ) (u w : X.V) :
    (braidHom ℚ (Matrix n n ℚ)
        (∑ i : n, ∑ j : n, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))
        X X).1 N (u ⊗ₜ[ℚ] w) =
      (2 ^ N * (N.factorial : ℚ))⁻¹ • (if Even N then w ⊗ₜ[ℚ] u else u ⊗ₜ[ℚ] w) := by
  have hpow : ∀ (N : ℕ) (u w : X.V),
      (PowerSeries.constantCoeff (act₂ X X
        (UniversalEnvelopingAlgebra.legPair ℚ (Matrix n n ℚ) 2 0 1
          (∑ i : n, ∑ j : n, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)))) ^ N)
        (u ⊗ₜ[ℚ] w) = if Even N then u ⊗ₜ[ℚ] w else w ⊗ₜ[ℚ] u := by
    intro N
    induction N with
    | zero =>
      intro u w
      simp
    | succ N ih =>
      intro u w
      rw [pow_succ, Module.End.mul_apply, constantCoeff_act₂_sum_single_tmul X e hS, ih]
      by_cases hN : Even N
      · rw [if_pos hN, if_neg (by rw [Nat.even_add_one]; exact not_not.2 hN)]
      · rw [if_neg hN, if_pos (by rw [Nat.even_add_one]; exact hN)]
  refine (braidHom_val_apply X X hC hC
    (LieAlgebra.isSymmInvariantTensor_sum_single_tmul_single n ℚ).2 N (u ⊗ₜ[ℚ] w)).trans ?_
  rw [LinearMap.smul_apply, hpow, map_smul]
  congr 1
  split_ifs <;> rfl

variable (n) in
/-- The homomorphism from the Lie algebra of all rational `n × n` matrices to the power series
of endomorphisms of the column vectors that sends a matrix `A` to the constant series of the
multiplication by `A`. -/
noncomputable def columnLieHom : Matrix n n ℚ →ₗ⁅ℚ⁆ PowerSeries (Module.End ℚ (n → ℚ)) where
  toFun := fun A => PowerSeries.C (Matrix.toLin' A)
  map_add' := fun A B => by rw [map_add, map_add]
  map_smul' := fun a A => by
    rw [RingHom.id_apply, map_smul]
    ext m
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs
    · rfl
    · rw [smul_zero]
  map_lie' := fun {A B} => by
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, map_sub,
      map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, map_mul, map_mul]

variable (n) in
/-- The module of column vectors of the Lie algebra of all rational `n × n` matrices: a matrix
acts by multiplication, constantly in `ℏ`. -/
noncomputable def columnModule : TopologicallyFreeLieModule ℚ (Matrix n n ℚ) :=
  ofFormalAction (n → ℚ) (columnLieHom n)

theorem columnModule_ρ (A : Matrix n n ℚ) :
    (columnModule n).ρ A = PowerSeries.C (Matrix.toLin' A) :=
  ρ_ofFormalAction_apply (n → ℚ) (columnLieHom n) A

/-- The braiding morphism of the column vectors of the Lie algebra of all rational `n × n`
matrices with themselves, for the tensor `∑ i j, E i j ⊗ E j i`: its coefficient of `ℏᴺ` sends
`u ⊗ w` to `w ⊗ u / (2ᴺ N!)` for even `N` and to `u ⊗ w / (2ᴺ N!)` for odd `N`. -/
theorem braidHom_columnModule_val (N : ℕ) (u w : n → ℚ) :
    (braidHom ℚ (Matrix n n ℚ)
        (∑ i : n, ∑ j : n, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))
        (columnModule n) (columnModule n)).1 N (u ⊗ₜ[ℚ] w) =
      (2 ^ N * (N.factorial : ℚ))⁻¹ • (if Even N then w ⊗ₜ[ℚ] u else u ⊗ₜ[ℚ] w) :=
  braidHom_sum_single_tmul_val (columnModule n) (LinearEquiv.refl ℚ (n → ℚ))
    (fun A => (columnModule_ρ A).trans (congrArg PowerSeries.C
      ((congrArg PowerSeries.constantCoeff (columnModule_ρ A)).trans
        (PowerSeries.constantCoeff_C _)).symm))
    (fun A v => (LinearMap.congr_fun ((congrArg PowerSeries.constantCoeff
      (columnModule_ρ A)).trans (PowerSeries.constantCoeff_C _)) v).trans
        (Matrix.toLin'_apply _ _)) N u w

/-- For the Lie algebra of all rational `2 × 2` matrices the braiding morphism of the tensor
`∑ i j, E i j ⊗ E j i` is not the exchange of the two factors, the braiding morphism of `0`. -/
theorem braidHom_columnModule_ne_braidHom_zero :
    braidHom ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))
        (columnModule (Fin 2)) (columnModule (Fin 2)) ≠
      braidHom ℚ (Matrix (Fin 2) (Fin 2) ℚ) 0 (columnModule (Fin 2)) (columnModule (Fin 2)) := by
  intro h
  have h1 := braidHom_columnModule_val (n := Fin 2) 1 (Pi.single 0 1) (Pi.single 0 1)
  have h0 : (braidHom ℚ (Matrix (Fin 2) (Fin 2) ℚ) 0 (columnModule (Fin 2))
      (columnModule (Fin 2))).1 1
      ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) = 0 := by
    rw [braidHom_zero]
    rfl
  rw [h, h0, if_neg (by decide)] at h1
  have h3 : (2 ^ 1 * ((Nat.factorial 1 : ℕ) : ℚ))⁻¹ •
      ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) = 0 := h1.symm
  have h2 := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (LinearMap.proj 0)
    (LinearMap.proj 0)) h3
  simp at h2

end Matrices

section Weight

/-- The homomorphism from the abelian Lie algebra of rational numbers to the power series of
endomorphisms of the rational numbers that sends `x` to the constant series of the
multiplication by `c x`. -/
noncomputable def weightLieHom (c : ℚ) : ℚ →ₗ⁅ℚ⁆ PowerSeries (Module.End ℚ ℚ) where
  toFun := fun x => PowerSeries.C (algebraMap ℚ (Module.End ℚ ℚ) (c * x))
  map_add' := fun x y => by rw [mul_add, map_add, map_add]
  map_smul' := fun a x => by
    rw [RingHom.id_apply, smul_eq_mul, mul_left_comm, map_mul, map_mul, Algebra.smul_def,
      PowerSeries.algebraMap_apply]
  map_lie' := fun {x y} => by
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
      mul_comm x y, sub_self, mul_zero, map_zero, map_zero, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, mul_comm (c * x) (c * y), sub_self]

/-- The module of rank one of the Lie algebra of rational numbers on which `x` acts by
multiplication by `c x`: the module of weight `c`. -/
noncomputable def weightModule (c : ℚ) : TopologicallyFreeLieModule ℚ ℚ :=
  ofFormalAction ℚ (weightLieHom c)

theorem weightModule_ρ (c x : ℚ) :
    (weightModule c).ρ x = PowerSeries.C (algebraMap ℚ (Module.End ℚ ℚ) (c * x)) :=
  ρ_ofFormalAction_apply ℚ (weightLieHom c) x

/-- The braiding of the modules of weights `c` and `d`, for the tensor `1 ⊗ 1`: the exchange of
the two factors multiplied by `exp(ℏ c d / 2)`, whose coefficient of `ℏⁿ` is
`(c d)ⁿ / (2ⁿ n!)`. -/
theorem braidHom_weightModule_val (c d : ℚ) (n : ℕ) :
    (braidHom ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) (weightModule c) (weightModule d)).1 n
        ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
      ((c * d) ^ n * (2 ^ n * (n.factorial : ℚ))⁻¹) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  have ht : ∀ x : ℚ, ⁅x, (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)⁆ = 0 := fun x => by
    rw [TensorProduct.LieModule.lie_tmul_right, LieRing.of_associative_ring_bracket, mul_comm,
      sub_self, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  have h := braidHom_val_tmul_of_eq_C (1 : ℚ) (1 : ℚ) ht (weightModule c) (weightModule d)
    (algebraMap ℚ (Module.End ℚ ℚ) (c * 1)) (algebraMap ℚ (Module.End ℚ ℚ) (d * 1))
    (weightModule_ρ c 1) (weightModule_ρ d 1) n (1 : ℚ) (1 : ℚ)
  refine h.trans ?_
  have hc : ((algebraMap ℚ (Module.End ℚ ℚ) (c * 1)) ^ n) (1 : ℚ) = c ^ n := by
    rw [← map_pow, Module.algebraMap_end_apply, mul_one, smul_eq_mul, mul_one]
  have hd : ((algebraMap ℚ (Module.End ℚ ℚ) (d * 1)) ^ n) (1 : ℚ) = d ^ n := by
    rw [← map_pow, Module.algebraMap_end_apply, mul_one, smul_eq_mul, mul_one]
  have hcd : (d ^ n : ℚ) ⊗ₜ[ℚ] (c ^ n : ℚ) = (c * d) ^ n • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
    calc (d ^ n : ℚ) ⊗ₜ[ℚ] (c ^ n : ℚ) = (d ^ n : ℚ) ⊗ₜ[ℚ] (c ^ n • (1 : ℚ)) := by
          rw [smul_eq_mul, mul_one]
      _ = (c ^ n • d ^ n : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := (TensorProduct.smul_tmul _ _ _).symm
      _ = ((c * d) ^ n : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by rw [smul_eq_mul, mul_pow]
      _ = (c * d) ^ n • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change algebraMap ℚ ℚ ((2 ^ n * (n.factorial : ℚ))⁻¹) •
    (((algebraMap ℚ (Module.End ℚ ℚ) (d * 1)) ^ n) (1 : ℚ) ⊗ₜ[ℚ]
      ((algebraMap ℚ (Module.End ℚ ℚ) (c * 1)) ^ n) (1 : ℚ)) = _
  rw [hc, hd, hcd, smul_smul, mul_comm]
  rfl

end Weight

end TopologicallyFreeLieModule
