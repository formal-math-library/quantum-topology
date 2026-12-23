/-
The Sinh class of a categorical group.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.UnitAutModule
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The Sinh class of a categorical group

A categorical group `C` has two invariants: the group `π₀ = Skeleton C` of isomorphism classes
of objects and the abelian group `π₁ = Aut (𝟙_ C)`, on which `π₀` acts by conjugation.  Its
associativity constraint gives a class in `H³(π₀, π₁)`, the Sinh class.

* `CategoryTheory.IsCategoricalGroup.sinhClass C`: the Sinh class of `C`.
* `CategoryTheory.IsCategoricalGroup.obstructionClass c`: its pullback along a homomorphism
  `c : G →* Skeleton C`.

The class is computed from one choice of representatives and of isomorphisms between their
products; `sinhClass_eq` says that every choice gives it.

Group cohomology is Mathlib's, over `ULift ℤ` so that the ring lies in the universe of the group.
-/

universe u

namespace CategoryTheory.IsCategoricalGroup

open MonoidalCategory groupCohomology

variable (C : Type u) [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C]

attribute [local instance] commGroupAutUnit groupSkeleton

variable {C}

/-- The isomorphisms between chosen representatives of classes and the representative of their
product. -/
noncomputable def skeletonTensorIso (x y : Skeleton C) :
    Quotient.out x ⊗ Quotient.out y ≅ Quotient.out (x * y) :=
  Nonempty.some (Quotient.exact (s := isIsomorphicSetoid C) (by
    change toSkeleton (Quotient.out x ⊗ Quotient.out y : C) = toSkeleton (Quotient.out (x * y))
    rw [Skeleton.toSkeleton_tensorObj]
    exact (congrArg₂ (fun a b : Skeleton C => a * b) (Quotient.out_eq x) (Quotient.out_eq y)).trans
      (Quotient.out_eq (x * y)).symm))

/-- The cochain of discrepancies of a family of isomorphisms between representatives. -/
noncomputable def discrepancyCochain {x : Skeleton C → C}
    (φ : ∀ g h, x g ⊗ x h ≅ x (g * h)) : (Fin 3 → Skeleton C) → unitAutModule C :=
  fun g => Additive.ofMul (discrepancy φ (g 0) (g 1) (g 2))

/-- The cochain of discrepancies is a cocycle. -/
theorem d_discrepancyCochain {x : Skeleton C → C} (hx : ∀ g, toSkeleton (x g) = g)
    (φ : ∀ g h, x g ⊗ x h ≅ x (g * h)) :
    inhomogeneousCochains.d (unitAutModule C) 3 (discrepancyCochain φ) = 0 := by
  funext g
  have h := congrArg Additive.ofMul (discrepancy_cocycle φ (g 0) (g 1) (g 2) (g 3))
  have hc : conjHom (g 0) = conj (x (g 0)) := by rw [← conjHom_toSkeleton (x (g 0)), hx]
  simp only [ofMul_mul, ← hc] at h
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_four]
  simp only [discrepancyCochain, Fin.contractNth, Fin.val_zero, Fin.val_one, Fin.val_two]
  change Additive.ofMul (conjHom (g 0) (discrepancy φ (g 1) (g 2) (g 3))) + _ = 0
  norm_num [Fin.succ, Fin.castSucc]
  simp only [Fin.castAdd, Fin.castLE_zero] at *
  change _ + ((-1 : ℤ) • Additive.ofMul (discrepancy φ (g 0 * g 1) (g 2) (g 3)) +
      (1 : ℤ) • Additive.ofMul (discrepancy φ (g 0) (g 1 * g 2) (g 3)) +
      (-1 : ℤ) • Additive.ofMul (discrepancy φ (g 0) (g 1) (g 2 * g 3)) +
      (1 : ℤ) • Additive.ofMul (discrepancy φ (g 0) (g 1) (g 2))) = (0 : Additive (Aut (𝟙_ C)))
  rw [← sub_eq_zero] at h
  rw [neg_one_zsmul, neg_one_zsmul, one_zsmul, one_zsmul, ← neg_eq_zero, ← h]
  abel

variable (C) in
/-- **The Sinh class** of a categorical group `C`, in the third cohomology of the group
`Skeleton C` with coefficients in the automorphisms of the unit object under conjugation.  It is
the class of the cocycle that measures the associativity constraint on a system of representatives
`x g` of the classes, with isomorphisms `φ g h : x g ⊗ x h ≅ x (g * h)`: the element by which
`φ (g * h) k` after `φ g h ▷ x k` differs from `φ g (h * k)` after `x g ◁ φ h k` and the associator.

Convention: the sign is the one for which the categorical group with associator `ω` on a skeleton has class `[ω]`.

See more: gjs-cyclic-extensions-fusion p.5 -/
noncomputable def sinhClass : groupCohomology (unitAutModule C) 3 :=
  groupCohomology.π (unitAutModule C) 3
    (cocyclesMk (discrepancyCochain skeletonTensorIso)
      (d_discrepancyCochain (fun g => Quotient.out_eq g) skeletonTensorIso))

/-- **The obstruction class** `c^* ω` of a homomorphism `c` from a group to the group of
isomorphism classes of a categorical group: the pullback of the Sinh class along `c`, in the third
cohomology with coefficients in the automorphisms of the unit object, on which the group acts
through `c`.

Convention: the group lies in the universe of the categorical group; an obstruction is defined for every group, finite or not.

See more: gjs-cyclic-extensions-fusion p.5 -/
noncomputable def obstructionClass {G : Type u} [Group G] (c : G →* Skeleton C) :
    groupCohomology (Rep.res c (unitAutModule C)) 3 :=
  groupCohomology.map c (𝟙 _) 3 (sinhClass C)

end CategoryTheory.IsCategoricalGroup
