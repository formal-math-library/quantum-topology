import Mathlib.Algebra.DualNumber
import Canon.Lemmas.DrinfeldCategory.Monoidal
import Canon.Lemmas.DrinfeldCategory.Structures
import Canon.Lemmas.Lie.AssociatorAxioms
import Canon.Lemmas.DrinfeldCategory.AssociatorTwistCounit
import Canon.Lemmas.DrinfeldCategory.AssociatorTwistHexagon
import Canon.Lemmas.DrinfeldCategory.AssociatorTwistPentagon
import Canon.Lemmas.Lie.TripleCocycle

/-!
# The twist of the series `1` by a constant twist

For `ε` in `k` with `ε² = 0` and an element `a` of an abelian Lie algebra, the constant series
`F = 1 + ε (a ⊗ a)²` of the tensor square of `U(g)` is a symmetric invariant twist.  The twist of
the series `1` by it is a constant series which gives, with the exchange of factors, a braided
monoidal category; its constant term is not `1` for the one-dimensional Lie algebra over the dual
numbers.

## Main definitions

* `UniversalEnvelopingAlgebra.constantTwist`: the series `F`.
* `UniversalEnvelopingAlgebra.constantTwistAssociator`: the twist of `1` by it.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing

universe u

namespace UniversalEnvelopingAlgebra

variable (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]

/-- The element `a² ⊗ a²` of the tensor square of `U(g)`. -/
noncomputable def squareTensor (a : g) : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g :=
  (legι k g 2 0 a * legι k g 2 1 a) * (legι k g 2 0 a * legι k g 2 1 a)

/-- The constant twist `1 + ε a² ⊗ a²`, for `ε² = 0`. -/
noncomputable def constantTwist {ε : k} (hε : ε * ε = 0) (a : g) :
    (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ where
  val := PowerSeries.C (1 + ε • squareTensor k g a)
  inv := PowerSeries.C (1 + ε • -squareTensor k g a)
  val_inv := by
    rw [← map_mul, one_add_smul_mul_one_add_smul hε, add_neg_cancel, smul_zero, add_zero,
      map_one]
  inv_val := by
    rw [← map_mul, one_add_smul_mul_one_add_smul hε, neg_add_cancel, smul_zero, add_zero,
      map_one]

/-- The twist of the series `1` by the constant twist. -/
noncomputable def constantTwistAssociator {ε : k} (hε : ε * ε = 0) (a : g) :
    PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :=
  twistedAssociator k g (constantTwist k g hε a)⁻¹ 1

variable {k g} {ε : k} (hε : ε * ε = 0) (a : g)

/-- The exchange of the two factors fixes the constant twist. -/
theorem map_swap_constantTwist [IsLieAbelian g] :
    PowerSeries.map
        (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (constantTwist k g hε a : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      constantTwist k g hε a := by
  have h0 : tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) (legι k g 2 0 a) =
      legι k g 2 1 a := by
    rw [tensorPowerMap_apply_legι, show (Finset.univ.filter fun i : Fin 2 =>
      (![some 1, some 0] : Fin 2 → Option (Fin 2)) i = some 0) = {1} by decide,
      Finset.sum_singleton]
  have h1 : tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) (legι k g 2 1 a) =
      legι k g 2 0 a := by
    rw [tensorPowerMap_apply_legι, show (Finset.univ.filter fun i : Fin 2 =>
      (![some 1, some 0] : Fin 2 → Option (Fin 2)) i = some 1) = {0} by decide,
      Finset.sum_singleton]
  change PowerSeries.map _ (PowerSeries.C _) = PowerSeries.C _
  rw [PowerSeries.map_C]
  refine congrArg PowerSeries.C ?_
  simp only [squareTensor, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_one, map_smul,
    map_mul, h0, h1, (commute_of_isLieAbelian (legι k g 2 1 a) (legι k g 2 0 a)).eq]

/-- The counit in either factor sends the constant twist to `1`. -/
theorem map_counitAt_constantTwist (i : Fin 2) :
    PowerSeries.map (counitAt k g i).toRingHom
      (constantTwist k g hε a : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      1 := by
  have h : counitAt k g i (legι k g 2 i a) = 0 := by
    rw [counitAt, tensorPowerMap_apply_legι,
      Finset.filter_eq_empty_iff.2 fun j _ => by simp [Fin.succAbove_ne], Finset.sum_empty]
  change PowerSeries.map _ (PowerSeries.C _) = 1
  rw [PowerSeries.map_C, ← map_one PowerSeries.C]
  refine congrArg PowerSeries.C ?_
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one] at h <;>
    simp [squareTensor, h]

/-- The twist of `1` by the constant twist is a constant series. -/
theorem coeff_succ_constantTwistAssociator (n : ℕ) :
    PowerSeries.coeff (n + 1) (constantTwistAssociator k g hε a) = 0 := by
  have hF : (constantTwist k g hε a : PowerSeries _) = PowerSeries.C (1 + ε • squareTensor k g a) :=
    rfl
  have hG : ((constantTwist k g hε a)⁻¹ : (PowerSeries _)ˣ) =
      (PowerSeries.C (1 + ε • -squareTensor k g a) : PowerSeries _) := rfl
  simp only [constantTwistAssociator, twistedAssociator, inv_inv, hF, hG, PowerSeries.map_C,
    mul_one, ← map_mul, PowerSeries.coeff_C, Nat.succ_ne_zero, if_false]

/-- The constant term of the twist of `1`, evaluated at a triple of characters. -/
theorem tensorChar_coeff_zero_constantTwistAssociator (χ : Fin 3 → g →ₗ[k] k)
    (hχ : ∀ i, ∀ x y : g, χ i ⁅x, y⁆ = 0) :
    tensorChar 3 χ hχ (PowerSeries.coeff 0 (constantTwistAssociator k g hε a)) =
      1 + ε * ((χ 1 a * χ 2 a) * (χ 1 a * χ 2 a) +
        (χ 0 a * (χ 1 a + χ 2 a)) * (χ 0 a * (χ 1 a + χ 2 a)) -
        ((χ 0 a + χ 1 a) * χ 2 a) * ((χ 0 a + χ 1 a) * χ 2 a) -
        (χ 0 a * χ 1 a) * (χ 0 a * χ 1 a)) := by
  have hF : (constantTwist k g hε a : PowerSeries _) = PowerSeries.C (1 + ε • squareTensor k g a) :=
    rfl
  have hG : ((constantTwist k g hε a)⁻¹ : (PowerSeries _)ˣ) =
      (PowerSeries.C (1 + ε • -squareTensor k g a) : PowerSeries _) := rfl
  simp only [constantTwistAssociator, twistedAssociator, inv_inv, hF, hG, PowerSeries.map_C,
    mul_one, ← map_mul, PowerSeries.coeff_zero_C]
  simp only [squareTensor, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_one, map_smul,
    map_mul, map_neg, legs_apply_legι, comulAt_zero_legι_zero, comulAt_zero_legι_one,
    comulAt_one_legι_zero, comulAt_one_legι_one, tensorChar_legι, smul_eq_mul,
    Fin.castSuccEmb_apply, Fin.coe_succEmb]
  simp only [show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
    show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
    show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
    show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl]
  have e : ∀ x y : k, (1 + ε * x) * (1 + ε * y) = 1 + ε * (x + y) := fun x y => by
    linear_combination (x * y) * hε
  rw [e, e, e]
  ring

variable [Algebra ℚ k] [IsLieAbelian g]

/-- The twist of `1` by the constant twist satisfies the pentagon relation, and, with the
exchange of factors, gives a braided monoidal category of topologically free modules in which it
is the associativity constraint. -/
theorem exists_braided_constantTwistAssociator :
    IsUnit (constantTwistAssociator k g hε a) ∧
    (∀ n, PowerSeries.coeff n (constantTwistAssociator k g hε a) ∈ invariants k g 3) ∧
    PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom (constantTwistAssociator k g hε a) *
        PowerSeries.map (comulAt k g 1).toRingHom (constantTwistAssociator k g hε a) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (constantTwistAssociator k g hε a) =
      PowerSeries.map (comulAt k g 2).toRingHom (constantTwistAssociator k g hε a) *
        PowerSeries.map (comulAt k g 0).toRingHom (constantTwistAssociator k g hε a) ∧
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      TopologicallyFreeLieModule.IsDrinfeldMonoidal k g (constantTwistAssociator k g hε a) M ∧
        ∀ X Y : TopologicallyFreeLieModule k g,
          HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
            (TopologicallyFreeLieModule.braidHom k g 0 X Y) := by
  set F := constantTwist k g hε a with hF
  have hinv : ∀ n, PowerSeries.coeff n
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2 :=
    fun n => coeff_C_mem_invariants_of_isLieAbelian k g _ n
  have h1 : ∀ n, PowerSeries.coeff n
      (1 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 3 :=
    TopologicallyFreeLieModule.coeff_one_mem_invariants
  have hsym := map_swap_constantTwist hε a
  have hi := coeff_twistedAssociator_mem_invariants k g (F := F) hinv h1
  have hp := pentagon_twistedAssociator k g F hinv h1 (by simp)
  have hc := map_counitAt_twistedAssociator k g F (map_counitAt_constantTwist hε a)
    (Φ := 1) (fun i => map_one _) 1
  have hm := twistedAssociator_mul_map_swap_twistedAssociator k g F hsym (Φ := 1) (by simp)
  have hs := map_swap_twistedAssociator_mul_twistedAssociator k g F hsym (Φ := 1) (by simp)
  have ht : LieAlgebra.IsSymmInvariantTensor k (0 : g ⊗[k] g) := ⟨map_zero _, fun x => lie_zero x⟩
  have hh := hexagon_twistedAssociator k g ht F hinv hsym (Φ := 1)
    (by simp [expHalf_zero])
  have hu : IsUnit (twistedAssociator k g F⁻¹ 1) := ⟨⟨_, _, hm, hs⟩, rfl⟩
  exact ⟨hu, hi, hp, TopologicallyFreeLieModule.monoidalOfPentagon hu hi hp hc,
    TopologicallyFreeLieModule.braidedOfHexagon ht.2 hu hi hp hc hm hs hh
      (LieAlgebra.hexagon_reverse_of_hexagon ht.1 hh),
    ⟨hi, hp, hc, hu, rfl⟩, fun _ _ => HEq.rfl⟩

end UniversalEnvelopingAlgebra

namespace UniversalEnvelopingAlgebra

attribute [local instance] LieAlgebra.ofAssociativeAlgebra

/-- Over the dual numbers, the constant term of the twist of `1` by the constant twist of the
one-dimensional Lie algebra and the element `1` is not `1`: on the characters `1`, `1` and `2`
it takes the value `1 - 4 ε`. -/
theorem coeff_zero_constantTwistAssociator_ne_one :
    PowerSeries.coeff 0 (constantTwistAssociator (DualNumber ℚ) (DualNumber ℚ)
      (DualNumber.eps_mul_eps (R := ℚ)) 1) ≠ 1 := by
  intro h
  let χ : Fin 3 → DualNumber ℚ →ₗ[DualNumber ℚ] DualNumber ℚ :=
    ![LinearMap.id, LinearMap.id, LinearMap.id + LinearMap.id]
  have hχ : ∀ i, ∀ x y : DualNumber ℚ, χ i ⁅x, y⁆ = 0 := fun i x y => by
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero]
  have h' := (congrArg (tensorChar 3 χ hχ) h).symm.trans
    (tensorChar_coeff_zero_constantTwistAssociator (DualNumber.eps_mul_eps (R := ℚ)) 1 χ hχ)
  rw [map_one] at h'
  have h0 : χ 0 1 = 1 := rfl
  have h1 : χ 1 1 = 1 := rfl
  have h2 : χ 2 1 = 1 + 1 := rfl
  rw [h0, h1, h2] at h'
  have h3 := congrArg TrivSqZeroExt.snd h'
  simp only [TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_sub, DualNumber.fst_eps, DualNumber.snd_eps, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h3
  norm_num at h3

end UniversalEnvelopingAlgebra
