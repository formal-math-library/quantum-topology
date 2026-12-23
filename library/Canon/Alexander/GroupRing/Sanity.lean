/-
Tests for abelianisation maps onto the infinite cyclic group and for the induced ring
homomorphism of the group ring.
-/
import Canon.Alexander.GroupRing
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Alexander.FoxCrowell
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Alexander.IsAbelianizationMap` and `Alexander.groupRingHom`

The knot group has an abelianisation map; an abelianisation map is the same as a homomorphism
inducing an isomorphism of the abelianised group with `⟨t⟩`, and there are just two of them.  The
exponent sum on the free group of rank two is onto with too large a kernel, and doubling is not
onto.  The induced ring homomorphism sends `∑ a_g g` to `∑ a_g t ^ φ g`, is `ℤ`-linear,
followed by `t ↦ 1` is the augmentation, and for the trefoil relator sends the first Fox
derivative to `t² - t + 1`.
-/

namespace AlexanderGroupRingSanity

open LaurentPolynomial
open scoped Manifold

open Alexander

/-- The identity of the infinite cyclic group is an abelianisation map, and so is inversion. -/
theorem isAbelianizationMap_id_and_inv :
    IsAbelianizationMap (MonoidHom.id (Multiplicative ℤ)) ∧
      IsAbelianizationMap (MonoidHom.id (Multiplicative ℤ))⁻¹ := by
  have h : commutator (Multiplicative ℤ) = ⊥ := (Subgroup.commutator_eq_bot_iff_le_centralizer).2 (fun a _ b _ => mul_comm b a)
  refine ⟨⟨fun z => ⟨z, rfl⟩, ?_⟩, fun z => ⟨z⁻¹, by simp⟩, ?_⟩
  · rw [h]; ext z; simp
  · rw [h]; ext z; simp

/-- Example of the source's kind: the group of every knot in the 3-sphere has an abelianisation
map. -/
theorem exists_isAbelianizationMap_knot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : ↥K.complement) :
    ∃ φ : FundamentalGroup ↥K.complement x →* Multiplicative ℤ, IsAbelianizationMap φ := by
  obtain ⟨φ, hφ⟩ := K.exists_surjective_fundamentalGroup_complement x
  have := K.isCyclic_abelianization_fundamentalGroup_complement x
  exact ⟨φ, hφ, MonoidHom.ker_eq_commutator_of_isCyclic_abelianization φ hφ⟩

/-- The source's form: `φ` is an abelianisation map exactly when it is the abelianisation
followed by an isomorphism onto `⟨t⟩`. -/
theorem isAbelianizationMap_iff_exists_mulEquiv {G : Type*} [Group G]
    (φ : G →* Multiplicative ℤ) :
    IsAbelianizationMap φ ↔
      ∃ e : Abelianization G ≃* Multiplicative ℤ, φ = e.toMonoidHom.comp Abelianization.of := by
  constructor
  · rintro ⟨hs, hk⟩
    refine ⟨MulEquiv.ofBijective (Abelianization.lift φ) ⟨?_, fun z => ?_⟩, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro a ha
      induction a using QuotientGroup.induction_on with | H g => ?_
      refine (QuotientGroup.eq_one_iff g).2 ?_
      rw [← hk, MonoidHom.mem_ker]
      exact ha
    · obtain ⟨g, rfl⟩ := hs z
      exact ⟨Abelianization.of g, rfl⟩
    · ext g; rfl
  · rintro ⟨e, rfl⟩
    refine ⟨e.surjective.comp QuotientGroup.mk_surjective, ?_⟩
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact (map_eq_one_iff e.toMonoidHom e.injective).trans (QuotientGroup.eq_one_iff g)

/-- Two abelianisation maps are equal or differ by `t ↦ t⁻¹`. -/
theorem isAbelianizationMap_unique {G : Type*} [Group G] {φ ψ : G →* Multiplicative ℤ}
    (hφ : IsAbelianizationMap φ) (hψ : IsAbelianizationMap ψ) : ψ = φ ∨ ψ = φ⁻¹ := by
  obtain ⟨e, rfl⟩ := (isAbelianizationMap_iff_exists_mulEquiv φ).1 hφ
  obtain ⟨f, rfl⟩ := (isAbelianizationMap_iff_exists_mulEquiv ψ).1 hψ
  set a : Multiplicative ℤ ≃* Multiplicative ℤ := e.symm.trans f with ha
  have hgen : ∀ z : Multiplicative ℤ, z = Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd z :=
    fun z => by rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  have hlin : ∀ z, Multiplicative.toAdd (a z) =
      Multiplicative.toAdd z * Multiplicative.toAdd (a (Multiplicative.ofAdd 1)) := fun z => by
    conv_lhs => rw [hgen z, map_zpow, toAdd_zpow, smul_eq_mul]
  obtain ⟨z, hz⟩ := a.surjective (Multiplicative.ofAdd 1)
  have h1 : Multiplicative.toAdd z * Multiplicative.toAdd (a (Multiplicative.ofAdd 1)) = 1 := by
    rw [← hlin, hz, toAdd_ofAdd]
  have hf : ∀ g, f (Abelianization.of g) = a (e (Abelianization.of g)) := fun g => by simp [ha]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, h⟩ | ⟨-, h⟩
  · left
    ext g
    refine Multiplicative.toAdd.injective ?_
    change Multiplicative.toAdd (f (Abelianization.of g)) =
      Multiplicative.toAdd (e (Abelianization.of g))
    rw [hf, hlin, h, mul_one]
  · right
    ext g
    refine Multiplicative.toAdd.injective ?_
    change Multiplicative.toAdd (f (Abelianization.of g)) =
      -Multiplicative.toAdd (e (Abelianization.of g))
    rw [hf, hlin, h, mul_neg, mul_one]

/-- Non-example: on the free group of rank two, whose abelianisation is `ℤ²`, the exponent sum is
onto but is not an abelianisation map. -/
theorem not_isAbelianizationMap_exponentSum :
    ¬ IsAbelianizationMap
      (FreeGroup.lift fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ)) := by
  rintro ⟨-, hk⟩
  let p : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun i => if i = 0 then Multiplicative.ofAdd 1 else 1
  have hmem : FreeGroup.of (0 : Fin 2) * (FreeGroup.of (1 : Fin 2))⁻¹ ∈
      commutator (FreeGroup (Fin 2)) := by
    rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, mul_inv_cancel]
  have h := MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker p hmem)
  simp [p] at h

/-- Non-example: doubling on the infinite cyclic group has trivial kernel but is not onto. -/
theorem not_isAbelianizationMap_double :
    ¬ IsAbelianizationMap (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ) := by
  rintro ⟨hs, -⟩
  obtain ⟨z, hz⟩ := hs (Multiplicative.ofAdd 1)
  have h := congrArg Multiplicative.toAdd hz
  rw [powMonoidHom_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at h
  omega

/-- Non-example: a group with finite abelianisation has no abelianisation map. -/
theorem not_isAbelianizationMap_finite {G : Type*} [Group G] [Finite (Abelianization G)]
    (φ : G →* Multiplicative ℤ) : ¬ IsAbelianizationMap φ := by
  intro h
  obtain ⟨e, -⟩ := (isAbelianizationMap_iff_exists_mulEquiv φ).1 h
  have : Finite (Multiplicative ℤ) := Finite.of_equiv _ e.toEquiv
  exact not_finite (Multiplicative ℤ)

/-- A group element goes to the power of `t` that `ψ` gives, and the homomorphism is `ℤ`-linear:
the finite sum `∑ a_g g` goes to `∑ a_g t ^ ψ g`. -/
theorem groupRingHom_sum {G : Type*} [Group G] (ψ : G →* Multiplicative ℤ) {ι : Type*}
    (s : Finset ι) (a : ι → ℤ) (g : ι → G) :
    groupRingHom ψ (∑ i ∈ s, a i • MonoidAlgebra.of ℤ G (g i)) =
      ∑ i ∈ s, a i • T (Multiplicative.toAdd (ψ (g i))) := by
  simp only [map_sum, map_zsmul, groupRingHom_of]

/-- The source's homomorphism to a field in which `t` is a unit `z`, such as the field of rational
functions: followed by `t ↦ z`, the sum `∑ a_g g` goes to `∑ a_g z ^ ψ g`. -/
theorem eval₂_groupRingHom_sum {G K : Type*} [Group G] [Field K] (ψ : G →* Multiplicative ℤ)
    (z : Kˣ) {ι : Type*} (s : Finset ι) (a : ι → ℤ) (g : ι → G) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) z
        (groupRingHom ψ (∑ i ∈ s, a i • MonoidAlgebra.of ℤ G (g i))) =
      ∑ i ∈ s, a i • ((z ^ Multiplicative.toAdd (ψ (g i)) : Kˣ) : K) := by
  simp only [map_sum, map_zsmul, groupRingHom_of, LaurentPolynomial.eval₂_T]

/-- A value: along the identity of `⟨t⟩` the element `2 [1] - 3 [-4]` goes to `2 t - 3 t⁻⁴`. -/
theorem groupRingHom_value :
    groupRingHom (MonoidHom.id (Multiplicative ℤ))
        ((2 : ℤ) • MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (1 : ℤ)) -
          (3 : ℤ) • MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-4 : ℤ))) =
      (2 : ℤ) • T 1 - (3 : ℤ) • T (-4) := by
  simp only [map_sub, map_zsmul, groupRingHom_of]
  rfl

/-- Following the induced homomorphism by `t ↦ 1` gives the augmentation. -/
theorem eval_one_groupRingHom {G : Type*} [Group G] (ψ : G →* Multiplicative ℤ) (g : G) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (groupRingHom ψ (MonoidAlgebra.of ℤ G g)) = 1 := by
  rw [groupRingHom_of, LaurentPolynomial.eval₂_T]
  simp

/-- The passage's use: for the trefoil relator `x y x (y x y)⁻¹`, with both generators sent to
`t`, the derivative in `x` goes to `t² - t + 1`, the Alexander polynomial. -/
theorem groupRingHom_foxDerivative_trefoil :
    groupRingHom (FreeGroup.lift fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ))
        (FreeGroup.foxDerivativeB 0 (MonoidAlgebra.of ℤ (FreeGroup (Fin 2))
          (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
            (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹))) =
      T 2 - T 1 + 1 := by
  change laurentRow _ _ 0 = _
  simp only [laurentRow_mul, laurentRow_inv, map_mul, map_inv, laurentRow_of,
    FreeGroup.lift_apply_of, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply,
    smul_eq_mul, toAdd_mul, toAdd_ofAdd, toAdd_inv]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
    mul_neg, ← T_add]
  norm_num
  ring

end AlexanderGroupRingSanity
