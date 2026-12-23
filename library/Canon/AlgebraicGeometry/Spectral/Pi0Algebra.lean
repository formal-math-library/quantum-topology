import Canon.AlgebraicGeometry.Spectral.Cospectrum
import Canon.Lemmas.ComplementaryLemmas.Spectral.ComponentLaws
import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# The ordinary algebra of path components of an `E∞`-algebra

Let `R` be an `E∞`-ring space whose path components form a commutative ring. The path components of
an `R`-algebra `B` form a commutative algebra over this ring: sums and products are those of `B`,
and negatives exist because `-1` comes from `R`.

## Main definitions

* `ComplementaryLemmas.PathComponents`: the path components of an `R`-algebra, with their algebra
  structure.
* `ComplementaryLemmas.pathComponentsFunctor`: the functor from `R`-algebras to ordinary algebras.
* `EInfinityRingSpace.discretePi0`: an ordinary ring is the ring of its path components.
-/

universe u

open CategoryTheory EInfinityRingSpace

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}}

/-- The map that a map of ring spaces induces on path components. -/
abbrev componentsMap {A B : EInfinityRingSpace P} (f : EInfinityRingSpace.Hom A B) :
    ZerothHomotopy A.carrier → ZerothHomotopy B.carrier :=
  f.toContinuousMap.onPathComponents

section Laws

variable {A B : EInfinityRingSpace P} (f : EInfinityRingSpace.Hom A B)

private theorem componentsMap_add (x y : ZerothHomotopy A.carrier) :
    componentsMap f (A.pi0Add x y) = B.pi0Add (componentsMap f x) (componentsMap f y) := by
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  refine congrArg ZerothHomotopy.mk ((f.isHom_add _ _).trans (congrArg _ (funext fun i => ?_)))
  fin_cases i <;> rfl

private theorem componentsMap_mul (x y : ZerothHomotopy A.carrier) :
    componentsMap f (A.pi0Mul x y) = B.pi0Mul (componentsMap f x) (componentsMap f y) := by
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  refine congrArg ZerothHomotopy.mk ((f.isHom_mul _ _).trans (congrArg _ (funext fun i => ?_)))
  fin_cases i <;> rfl

private theorem componentsMap_zero : componentsMap f A.pi0Zero = B.pi0Zero :=
  congrArg ZerothHomotopy.mk ((f.isHom_add _ _).trans
    (congrArg _ (Subsingleton.elim _ _)))

private theorem componentsMap_one : componentsMap f A.pi0One = B.pi0One :=
  congrArg ZerothHomotopy.mk ((f.isHom_mul _ _).trans
    (congrArg _ (Subsingleton.elim _ _)))

variable (R₀ : A.Pi0Ring)

private theorem equiv_zero : R₀.equiv 0 = A.pi0Zero := by
  have h : (0 : R₀.ring) + R₀.equiv.symm A.pi0Zero = 0 := R₀.equiv.injective (by
    rw [R₀.map_add, Equiv.apply_symm_apply, pi0Add_pi0Zero])
  rw [zero_add] at h
  rw [← h, Equiv.apply_symm_apply]

private theorem equiv_one : R₀.equiv 1 = A.pi0One := by
  have h : (1 : R₀.ring) * R₀.equiv.symm A.pi0One = 1 := R₀.equiv.injective (by
    rw [R₀.map_mul, Equiv.apply_symm_apply, pi0Mul_pi0One])
  rw [one_mul] at h
  rw [← h, Equiv.apply_symm_apply]

end Laws

variable {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring)

/-- The set `π₀ B` of path components of an algebra `B` over `R`; a synonym that carries the algebra
structure over the ring `π₀ R`. -/
def PathComponents (_ : R.Pi0Ring) (B : Under R) : Type u := ZerothHomotopy B.right.carrier

namespace PathComponents

variable (B : Under R)

private theorem neg_add (x : ZerothHomotopy B.right.carrier) :
    B.right.pi0Add (B.right.pi0Mul (componentsMap B.hom (R₀.equiv (-1))) x) x =
      B.right.pi0Zero := by
  conv_lhs => arg 3; rw [← pi0Mul_pi0One _ x, ← componentsMap_one B.hom, ← equiv_one R₀]
  rw [pi0Mul_comm _ _ x, ← pi0Mul_pi0Add, ← componentsMap_add, ← R₀.map_add, neg_add_cancel,
    equiv_zero, componentsMap_zero, pi0Mul_pi0Zero]

noncomputable instance : CommRing (PathComponents R₀ B) :=
  letI : Add (PathComponents R₀ B) := ⟨B.right.pi0Add⟩
  letI : Mul (PathComponents R₀ B) := ⟨B.right.pi0Mul⟩
  letI : Zero (PathComponents R₀ B) := ⟨B.right.pi0Zero⟩
  letI : One (PathComponents R₀ B) := ⟨B.right.pi0One⟩
  letI : Neg (PathComponents R₀ B) := ⟨B.right.pi0Mul (componentsMap B.hom (R₀.equiv (-1)))⟩
  CommRing.ofMinimalAxioms (pi0Add_assoc _)
    (fun x => (pi0Add_comm _ _ _).trans (pi0Add_pi0Zero _ x)) (neg_add R₀ B) (pi0Mul_assoc _)
    (pi0Mul_comm _) (fun x => (pi0Mul_comm _ _ _).trans (pi0Mul_pi0One _ x)) (pi0Mul_pi0Add _)

/-- The structure map `π₀ R → π₀ B`. -/
noncomputable instance : Algebra R₀.ring (PathComponents R₀ B) :=
  RingHom.toAlgebra
    { toFun := fun x => componentsMap B.hom (R₀.equiv x)
      map_one' := (congrArg _ (equiv_one R₀)).trans (componentsMap_one B.hom)
      map_zero' := (congrArg _ (equiv_zero R₀)).trans (componentsMap_zero B.hom)
      map_add' := fun x y => (congrArg _ (R₀.map_add x y)).trans (componentsMap_add B.hom _ _)
      map_mul' := fun x y => (congrArg _ (R₀.map_mul x y)).trans (componentsMap_mul B.hom _ _) }

end PathComponents

/-- The functor `B ↦ π₀ B` from `E∞`-algebras over `R` to commutative algebras over `π₀ R`. -/
noncomputable def pathComponentsFunctor : Under R ⥤ CommAlgCat.{u} R₀.ring where
  obj B := CommAlgCat.of R₀.ring (PathComponents R₀ B)
  map {B C} f := CommAlgCat.ofHom
    { toFun := componentsMap f.right
      map_one' := componentsMap_one f.right
      map_zero' := componentsMap_zero f.right
      map_add' := componentsMap_add f.right
      map_mul' := componentsMap_mul f.right
      commutes' := fun x => by
        change componentsMap f.right (componentsMap B.hom (R₀.equiv x)) =
          componentsMap C.hom (R₀.equiv x)
        rw [← Under.w f]
        generalize R₀.equiv x = y
        induction y
        rfl }
  map_id B := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    change componentsMap (𝟙 B.right) (show ZerothHomotopy B.right.carrier from x) = x
    generalize (show ZerothHomotopy B.right.carrier from x) = y
    induction y
    rfl)
  map_comp f g := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    change componentsMap (f.right ≫ g.right) (show ZerothHomotopy _ from x) =
      componentsMap g.right (componentsMap f.right (show ZerothHomotopy _ from x))
    generalize (show ZerothHomotopy _ from x) = y
    induction y
    rfl)

end ComplementaryLemmas

variable (P : Operad.EInfinityPair.{u}) (R : Type u) [CommRing R]

/-- `π₀R = R` for a commutative ring `R` as the discrete `E∞`-ring `ofCommRing P R`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 3.0.3.
Catalogue: ht-def-deformation-of-a-p-divisible-group. -/
abbrev EInfinityRingSpace.discretePi0 : (ofCommRing P R).Pi0Ring where
  ring := CommRingCat.of R
  equiv :=
    haveI : DiscreteTopology (ofCommRing P R).carrier := ⟨rfl⟩
    { toFun := fun x => ZerothHomotopy.mk (show (ofCommRing P R).carrier from x)
      invFun := Quotient.lift (fun x => (show R from x)) fun _ _ ⟨γ⟩ => by
        have h := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
        simp only [Path.source, Path.target] at h; exact h
      left_inv := fun _ => rfl
      right_inv := fun x => by induction x; rfl }
  map_add x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] : (x + y : R) = ∑ i, ![x, y] i)
  map_mul x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    (by simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] : (x * y : R) = ∏ i, ![x, y] i)
