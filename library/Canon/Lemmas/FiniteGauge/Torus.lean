/-
The partition function of untwisted finite gauge theory on the torus.
-/
import Canon.FiniteGauge.PartitionFunction
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.FiniteGauge.PartitionFunction
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Product
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Finite gauge theory on the torus

The fundamental group of the torus is `ℤ × ℤ`, so a homomorphism from it to a group `Γ` is a
pair of commuting elements of `Γ`.  For a finite group these pairs are `#Γ` times as many as the
conjugacy classes, and the partition function of the torus is the number of conjugacy classes.

## Main results

* `FiniteGauge.commutingPairEquiv`: homomorphisms `ℤ × ℤ →* Γ` are pairs of commuting elements;
* `FiniteGauge.card_monoidHom_fundamentalGroup_torus`: the count of the homomorphisms from the
  fundamental group of the torus;
* `FiniteGauge.partitionFunction_torus`: the partition function of the torus.
-/

universe v

namespace FiniteGauge

/-- Homomorphisms from `ℤ × ℤ` to a group are the pairs of commuting elements: the images of the
two generators. -/
noncomputable def commutingPairEquiv (Γ : Type v) [Group Γ] :
    (Multiplicative ℤ × Multiplicative ℤ →* Γ) ≃ {p : Γ × Γ // Commute p.1 p.2} where
  toFun f := ⟨(f (Multiplicative.ofAdd 1, 1), f (1, Multiplicative.ofAdd 1)),
    (MonoidHom.commute_inl_inr (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (1 : ℤ))).map f⟩
  invFun p := (zpowersHom Γ p.1.1).noncommCoprod (zpowersHom Γ p.1.2) fun m n => by
    rw [zpowersHom_apply, zpowersHom_apply]
    exact p.2.zpow_zpow _ _
  left_inv f := by
    refine MonoidHom.ext fun ⟨m, n⟩ => ?_
    rw [MonoidHom.noncommCoprod_apply, zpowersHom_apply, zpowersHom_apply, ← map_zpow, ← map_zpow,
      ← map_mul]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [← ofAdd_zsmul]
    · simp [← ofAdd_zsmul]
  right_inv p := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp [MonoidHom.noncommCoprod_apply, zpowersHom_apply]
    · simp [MonoidHom.noncommCoprod_apply, zpowersHom_apply]

/-- The homomorphisms from the fundamental group of the torus to a group `Γ` are `#Γ` times as
many as the conjugacy classes of `Γ`. -/
theorem card_monoidHom_fundamentalGroup_torus (Γ : Type v) [Group Γ] :
    Nat.card (FundamentalGroup (Circle × Circle) (1, 1) →* Γ) =
      Nat.card (ConjClasses Γ) * Nat.card Γ := by
  rw [← card_comm_eq_card_conjClasses_mul_card]
  exact Nat.card_congr (((FundamentalGroup.prodMulEquiv (1 : Circle) (1 : Circle)).trans
    ((Circle.fundamentalGroupEquiv 1).prodCongr
      (Circle.fundamentalGroupEquiv 1))).monoidHomCongrLeftEquiv.trans (commutingPairEquiv Γ))

/-- The partition function of the torus is the number of conjugacy classes of the group, for
every finite group. -/
theorem partitionFunction_torus (Γ : Type v) [Group Γ] [Finite Γ] :
    partitionFunction Γ (Circle × Circle) = (Nat.card (ConjClasses Γ) : ℚ) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin 1)) Circle
  have : LocallyPathConnectedSpace (Circle × Circle) :=
    ChartedSpace.locallyPathConnectedSpace
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle)
  have hX : SemilocallySimplyConnected (Circle × Circle) :=
    ChartedSpace.semilocallySimplyConnected
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle)
  have hΓ : (Nat.card Γ : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Γ)).ne'
  rw [partitionFunction_eq_card_div_card hX ((1, 1) : Circle × Circle),
    card_monoidHom_fundamentalGroup_torus, Nat.cast_mul, mul_div_assoc, div_self hΓ, mul_one]

end FiniteGauge
