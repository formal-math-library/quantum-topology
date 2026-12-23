/-
Points of the split torus with character lattice `ℤ^J`.
-/
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic

/-!
# Points of a split torus

The split torus `(G_m)^J` over a commutative ring `R` is the spectrum of the group algebra of
the lattice `ℤ^J`, with the group structure of the Hopf algebra. Its points with values in an
`R`-algebra `S` are the `R`-algebra homomorphisms from the group algebra to `S`, multiplied by
convolution, and these are the families of units of `S` indexed by `J`, multiplied pointwise:
a homomorphism is given by its values at the coordinates, the characters of the basis vectors.

## Main definitions

* `AddMonoidAlgebra.convAlgHomMulEquivPiUnits`: the algebra homomorphisms from the group algebra
  of `ℤ^J` to `S`, under convolution, are the families of units of `S`.
* `AlgebraicGeometry.splitTorusPointsMulEquiv`: the `S`-points of the spectrum of the group
  algebra of `ℤ^J` over `Spec R` are the families of units of `S`.
-/

open AlgebraicGeometry CategoryTheory WithConv MonObj

noncomputable section

namespace AddMonoidAlgebra

variable {R S G J : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The convolution product of two algebra homomorphisms out of a group algebra, at a group
element, is the product of their values: the group elements are group-like. -/
theorem convMul_apply_single [AddMonoid G] (f g : WithConv (AddMonoidAlgebra R G →ₐ[R] S))
    (v : G) : (f * g) (single v 1) = f (single v 1) * g (single v 1) := by
  rw [AlgHom.convMul_apply]
  simp

variable [Fintype J]

/-- The monomial map of a family `u` of units: the exponent `v` goes to the product of the
powers `u j ^ v j`. -/
def monomialHom (u : J → Sˣ) : Multiplicative (J → ℤ) →* Sˣ where
  toFun v := ∏ j, u j ^ (Multiplicative.toAdd v j)
  map_one' := by simp
  map_mul' v w := by
    rw [← Finset.prod_mul_distrib]
    simp [zpow_add]

variable [DecidableEq J]

/-- The monomial map of a family of units takes the basis vector `e_j` to the unit `u j`. -/
theorem monomialHom_single (u : J → Sˣ) (j : J) :
    monomialHom u (Multiplicative.ofAdd (Pi.single j 1)) = u j := by
  simp only [monomialHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- A homomorphism from the lattice `ℤ^J`, written multiplicatively, to a commutative group is
the monomial map of its values at the basis vectors. -/
theorem eq_monomialHom (φ : Multiplicative (J → ℤ) →* Sˣ) :
    φ = monomialHom fun j => φ (Multiplicative.ofAdd (Pi.single j 1)) := by
  refine MonoidHom.ext fun v => ?_
  have hv : v = ∏ j, Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) j (1 : ℤ)) ^
      (Multiplicative.toAdd v j) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [monomialHom, map_prod, map_zpow]

/-- The homomorphism from the lattice `ℤ^J`, written multiplicatively, to the units of `S` given
by an algebra homomorphism from the group algebra of the lattice to `S`. -/
def unitsHomOfAlgHom (f : AddMonoidAlgebra R (J → ℤ) →ₐ[R] S) : Multiplicative (J → ℤ) →* Sˣ :=
  ((f : AddMonoidAlgebra R (J → ℤ) →* S).comp (AddMonoidAlgebra.of R (J → ℤ))).toHomUnits

omit [Fintype J] [DecidableEq J] in
/-- The value of the homomorphism to the units given by an algebra homomorphism. -/
theorem unitsHomOfAlgHom_apply (f : AddMonoidAlgebra R (J → ℤ) →ₐ[R] S) (v : J → ℤ) :
    (unitsHomOfAlgHom f (Multiplicative.ofAdd v) : S) = f (single v 1) :=
  rfl

variable (R S J)

/-- The algebra homomorphisms from the group algebra of `ℤ^J` over `R` to an `R`-algebra `S`,
multiplied by convolution, are the families of units of `S` indexed by `J`, multiplied
pointwise: a homomorphism goes to its values at the characters of the basis vectors `e_j`. -/
def convAlgHomMulEquivPiUnits :
    WithConv (AddMonoidAlgebra R (J → ℤ) →ₐ[R] S) ≃* (J → Sˣ) where
  toFun f j := unitsHomOfAlgHom f.ofConv (Multiplicative.ofAdd (Pi.single j 1))
  invFun u := toConv
    (AddMonoidAlgebra.lift R S (J → ℤ) ((Units.coeHom S).comp (monomialHom u)))
  left_inv f := by
    apply WithConv.ofConv_injective
    change AddMonoidAlgebra.lift R S (J → ℤ) ((Units.coeHom S).comp (monomialHom fun j =>
      unitsHomOfAlgHom f.ofConv (Multiplicative.ofAdd (Pi.single j 1)))) = f.ofConv
    rw [← eq_monomialHom (unitsHomOfAlgHom f.ofConv), ← Equiv.eq_symm_apply]
    exact MonoidHom.ext fun v => rfl
  right_inv u := by
    funext j
    apply Units.ext
    rw [unitsHomOfAlgHom_apply]
    simp [monomialHom_single]
  map_mul' f g := by
    funext j
    apply Units.ext
    rw [Pi.mul_apply, Units.val_mul, unitsHomOfAlgHom_apply, unitsHomOfAlgHom_apply,
      unitsHomOfAlgHom_apply]
    exact convMul_apply_single f g _

/-- The family of units of an algebra homomorphism has the values at the coordinates. -/
theorem convAlgHomMulEquivPiUnits_apply (f : WithConv (AddMonoidAlgebra R (J → ℤ) →ₐ[R] S))
    (j : J) : (convAlgHomMulEquivPiUnits R S J f j : S) = f.ofConv (single (Pi.single j 1) 1) :=
  rfl

end AddMonoidAlgebra

namespace AlgebraicGeometry

universe u

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (J : Type u) [Fintype J]
  [DecidableEq J]

/-- The points with values in an `R`-algebra `S` of the split torus `(G_m)^J` over `R`, the
spectrum of the group algebra of `ℤ^J`, are the families of units of `S` indexed by `J`; the
group structure of the torus multiplies them pointwise. -/
def splitTorusPointsMulEquiv :
    ((Spec (.of S)).asOver (Spec (.of R)) ⟶
      (Spec (.of (AddMonoidAlgebra R (J → ℤ)))).asOver (Spec (.of R))) ≃* (J → Sˣ) :=
  (Spec.mapMulEquiv (R := R) (S := AddMonoidAlgebra R (J → ℤ)) (T := S)).symm.trans
    (AddMonoidAlgebra.convAlgHomMulEquivPiUnits R S J)

/-- The family of units of a point of the split torus: its `j`-th member is the value at the
point of the coordinate function of `j`, the character of the basis vector `e_j`. -/
theorem splitTorusPointsMulEquiv_apply
    (p : (Spec (.of S)).asOver (Spec (.of R)) ⟶
      (Spec (.of (AddMonoidAlgebra R (J → ℤ)))).asOver (Spec (.of R))) (j : J) :
    (splitTorusPointsMulEquiv R S J p j : S) =
      ((Spec.mapMulEquiv (R := R) (S := AddMonoidAlgebra R (J → ℤ)) (T := S)).symm p).ofConv
        (AddMonoidAlgebra.single (Pi.single j 1) 1) :=
  rfl

/-- A split torus of rank `n` has `(q - 1) ^ n` points with values in a finite commutative ring
with `q - 1` units. -/
theorem natCard_splitTorus_points [Finite S] :
    Nat.card ((Spec (.of S)).asOver (Spec (.of R)) ⟶
      (Spec (.of (AddMonoidAlgebra R (J → ℤ)))).asOver (Spec (.of R))) =
      Nat.card Sˣ ^ Nat.card J := by
  rw [Nat.card_congr (splitTorusPointsMulEquiv R S J).toEquiv, Nat.card_fun]

end AlgebraicGeometry
