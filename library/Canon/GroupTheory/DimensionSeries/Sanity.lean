import Canon.GroupTheory.DimensionSeries
import Canon.GroupTheory.DimensionSubgroup
import Canon.GroupTheory.IntegralDimensionSubgroup
import Canon.Algebra.AugmentationIdeal
import Canon.Lemmas.GroupTheory.AugmentationSquare
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the dimension series of a group over a ring

The augmentation is the sum of the coefficients, and its kernel contains every `g - 1` and not
`1`. The dimension series starts with the whole group, decreases, consists of normal subgroups,
takes commutators of elements of its `p`th and `q`th terms into its `(p + q)`th term, and contains
the lower central series. The second term is killed by every homomorphism to the integers, read in
`R`. For the infinite cyclic group, every term from the second on is trivial over `ℤ`, while the
second term over `ZMod 2` is the subgroup of squares: the series depends on the ring. Over a
commutative ring, and over `ℤ`, the series agrees with the earlier definitions of the library.
-/

namespace Group.dimensionSeries

section Augmentation

variable (R : Type*) [Ring R] (G : Type*) [Group G]

/-- The augmentation sends `a g` to `a`. -/
theorem augmentation_single (g : G) (a : R) :
    augmentation R G (MonoidAlgebra.single g a) = a := by
  simp [augmentation]

/-- The augmentation of a group element is `1`. -/
theorem augmentation_of (g : G) : augmentation R G (MonoidAlgebra.of R G g) = 1 := by
  rw [MonoidAlgebra.of_apply, augmentation_single]

/-- The augmentation of an element of the group ring is the sum of its coefficients. -/
theorem augmentation_eq_sum (x : MonoidAlgebra R G) :
    augmentation R G x = x.coeff.sum fun _ a => a := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, hx, hy, MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => rfl)
      (fun _ _ _ => rfl)]
  | single g a =>
    rw [augmentation_single, MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]

/-- The augmentation ideal consists of the elements whose coefficients add up to zero. -/
theorem mem_augmentationIdeal_iff (x : MonoidAlgebra R G) :
    x ∈ augmentationIdeal R G ↔ (x.coeff.sum fun _ a => a) = 0 := by
  rw [augmentationIdeal, RingHom.mem_ker, augmentation_eq_sum]

/-- Every `g - 1` lies in the augmentation ideal. -/
theorem of_sub_one_mem (g : G) : MonoidAlgebra.of R G g - 1 ∈ augmentationIdeal R G := by
  rw [augmentationIdeal, RingHom.mem_ker, map_sub, augmentation_of, map_one, sub_self]

/-- The unit of the group ring is not in the augmentation ideal, unless `R` is the zero ring. -/
theorem one_notMem_augmentationIdeal [Nontrivial R] :
    (1 : MonoidAlgebra R G) ∉ augmentationIdeal R G := by
  rw [augmentationIdeal, RingHom.mem_ker, map_one]
  exact one_ne_zero

end Augmentation

section Series

variable (R : Type*) [Ring R] (G : Type*) [Group G]

/-- Membership in the `k`th term, spelled out. -/
theorem mem_iff (k : ℕ) (g : G) :
    g ∈ dimensionSeries R G k ↔ MonoidAlgebra.of R G g - 1 ∈ augmentationIdeal R G ^ k :=
  Iff.rfl

/-- The term of index `0` is the whole group. -/
theorem zero_eq_top : dimensionSeries R G 0 = ⊤ :=
  eq_top_iff.2 fun g _ => by
    rw [mem_iff, Submodule.pow_zero, Ideal.one_eq_top]
    trivial

/-- The first dimension subgroup is the whole group. -/
theorem one_eq_top : dimensionSeries R G 1 = ⊤ :=
  eq_top_iff.2 fun g _ => by
    rw [mem_iff, Submodule.pow_one]
    exact of_sub_one_mem R G g

/-- The dimension series decreases. -/
theorem antitone : Antitone (dimensionSeries R G) :=
  fun _ _ h _ hg => Ideal.pow_le_pow_right h hg

/-- Every term of the dimension series is a normal subgroup. -/
theorem normal (k : ℕ) : (dimensionSeries R G k).Normal where
  conj_mem n hn g := by
    rw [mem_iff, show MonoidAlgebra.of R G (g * n * g⁻¹) - 1 =
      MonoidAlgebra.of R G g * (MonoidAlgebra.of R G n - 1) * MonoidAlgebra.of R G g⁻¹ by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hn)

/-- The commutator `g * h * g⁻¹ * h⁻¹` of an element `g` of the `p`th term and an element `h` of
the `q`th term lies in the `(p + q)`th term. -/
theorem commutator_mem {p q : ℕ} {g h : G} (hg : g ∈ dimensionSeries R G p)
    (hh : h ∈ dimensionSeries R G q) : g * h * g⁻¹ * h⁻¹ ∈ dimensionSeries R G (p + q) := by
  rw [mem_iff] at hg hh ⊢
  have e : MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹) - 1 =
      ((MonoidAlgebra.of R G g - 1) * (MonoidAlgebra.of R G h - 1) -
        (MonoidAlgebra.of R G h - 1) * (MonoidAlgebra.of R G g - 1)) *
        MonoidAlgebra.of R G (g⁻¹ * h⁻¹) := by
    rw [show MonoidAlgebra.of R G (g * h * g⁻¹ * h⁻¹) - 1 =
      MonoidAlgebra.of R G g * MonoidAlgebra.of R G h * MonoidAlgebra.of R G (g⁻¹ * h⁻¹) -
        MonoidAlgebra.of R G h * MonoidAlgebra.of R G g * MonoidAlgebra.of R G (g⁻¹ * h⁻¹) by
      simp only [← map_mul, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, map_one]]
    noncomm_ring
  rw [e]
  refine Ideal.mul_mem_right _ _ (sub_mem ?_ ?_)
  · rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hg hh
  · rw [add_comm, Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hh hg

/-- The lower central series lies in the dimension series: the `n`th iterated commutator subgroup
of `G`, counted from `G` itself at `n = 0`, is contained in the `(n + 1)`st dimension subgroup. -/
theorem lowerCentralSeries_le (n : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries n ≤ dimensionSeries R G (n + 1) := by
  induction n with
  | zero => rw [zero_add, one_eq_top]; exact le_top
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    refine Subgroup.commutator_le.2 fun g hg h _ => ?_
    exact commutator_mem R G (ih hg) (by rw [one_eq_top]; trivial)

/-- Every homomorphism from `G` to the integers takes, on the second dimension subgroup, values
that are zero in `R`. -/
theorem intCast_eq_zero_of_mem_two (χ : G →* Multiplicative ℤ) {g : G}
    (hg : g ∈ dimensionSeries R G 2) : ((Multiplicative.toAdd (χ g) : ℤ) : R) = 0 :=
  MonoidAlgebra.intCast_eq_zero_of_of_sub_one_mem_sq (augmentation R G) (augmentation_single R G)
    χ hg

end Series

section Examples

/-- Over the integers, the second dimension subgroup of the infinite cyclic group is trivial. -/
theorem int_two_eq_bot : dimensionSeries ℤ (Multiplicative ℤ) 2 = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun g hg => by
    have h := intCast_eq_zero_of_mem_two ℤ (Multiplicative ℤ) (MonoidHom.id _) hg
    rw [MonoidHom.id_apply, Int.cast_id] at h
    exact Multiplicative.toAdd.injective h

/-- Over the integers, every dimension subgroup of the infinite cyclic group from the second on is
trivial, so the generator lies in the first dimension subgroup and in no later one. -/
theorem int_eq_bot (k : ℕ) (hk : 2 ≤ k) : dimensionSeries ℤ (Multiplicative ℤ) k = ⊥ :=
  le_bot_iff.1 (int_two_eq_bot ▸ antitone ℤ (Multiplicative ℤ) hk)

/-- Over `ZMod 2` every square lies in the second dimension subgroup, since
`g ^ 2 - 1 = (g - 1) ^ 2` there. -/
theorem zmodTwo_sq_mem_two (G : Type*) [Group G] (g : G) :
    g * g ∈ dimensionSeries (ZMod 2) G 2 := by
  have h2 : ∀ x : MonoidAlgebra (ZMod 2) G, x + x = 0 := fun x => by
    have h : ((1 : ZMod 2) + 1) • x = 0 := by
      rw [show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul]
    rwa [add_smul, one_smul] at h
  have e : MonoidAlgebra.of (ZMod 2) G (g * g) - 1 =
      (MonoidAlgebra.of (ZMod 2) G g - 1) * (MonoidAlgebra.of (ZMod 2) G g - 1) := by
    have e' : (MonoidAlgebra.of (ZMod 2) G g - 1) * (MonoidAlgebra.of (ZMod 2) G g - 1) =
        MonoidAlgebra.of (ZMod 2) G g * MonoidAlgebra.of (ZMod 2) G g - 1 -
          ((MonoidAlgebra.of (ZMod 2) G g - 1) + (MonoidAlgebra.of (ZMod 2) G g - 1)) := by
      noncomm_ring
    rw [map_mul, e', h2, sub_zero]
  rw [mem_iff, e, Ideal.IsTwoSided.pow_succ, Submodule.pow_one]
  exact Ideal.mul_mem_mul (of_sub_one_mem _ G g) (of_sub_one_mem _ G g)

/-- Over `ZMod 2`, the second dimension subgroup of the infinite cyclic group consists of the even
powers of the generator: it is neither trivial nor the whole group, and differs from the second
dimension subgroup over the integers. -/
theorem zmodTwo_mem_two_iff (n : ℤ) :
    Multiplicative.ofAdd n ∈ dimensionSeries (ZMod 2) (Multiplicative ℤ) 2 ↔ Even n := by
  constructor
  · intro h
    have h1 := intCast_eq_zero_of_mem_two (ZMod 2) (Multiplicative ℤ) (MonoidHom.id _) h
    rw [MonoidHom.id_apply, toAdd_ofAdd] at h1
    exact even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd n 2).1 h1)
  · rintro ⟨m, rfl⟩
    exact zmodTwo_sq_mem_two (Multiplicative ℤ) (Multiplicative.ofAdd m)

end Examples

section Earlier

/-- Over a commutative ring the augmentation ideal is the ideal `MonoidAlgebra.augmentationIdealB`
of the library. -/
theorem augmentationIdeal_eq (R : Type*) [CommRing R] (G : Type*) [Group G] :
    augmentationIdeal R G = MonoidAlgebra.augmentationIdealB R G := by
  ext x
  rw [MonoidAlgebra.augmentationIdealB, augmentationIdeal, RingHom.mem_ker, RingHom.mem_ker]
  suffices h : augmentation R G x = MonoidAlgebra.lift R R G (1 : G →* R) x by rw [h]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g a => rw [augmentation_single, MonoidAlgebra.lift_single, MonoidHom.one_apply,
      smul_eq_mul, mul_one]

/-- Over a commutative ring the dimension series is the family `dimensionSubgroup` of the
library. -/
theorem eq_dimensionSubgroup (R : Type*) [CommRing R] (G : Type*) [Group G] (k : ℕ) :
    dimensionSeries R G k = dimensionSubgroup R G k :=
  Subgroup.ext fun g => by
    rw [mem_iff, augmentationIdeal_eq]
    rfl

/-- Over the integers the dimension series consists of the dimension subgroups
`Group.dimensionSubgroupInt` of the library. -/
theorem eq_dimensionSubgroupInt (G : Type*) [Group G] (k : ℕ) :
    dimensionSeries ℤ G k = Group.dimensionSubgroupInt G k :=
  Subgroup.ext fun g => by
    rw [mem_iff, augmentationIdeal_eq]
    rfl

end Earlier

end Group.dimensionSeries
