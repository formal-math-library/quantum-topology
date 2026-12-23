/-
Changes of coefficients for the skein algebra of oriented tangles.
-/
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Hecke
import Canon.Lemmas.Homfly.SkeinCategory.Coefficients

/-!
# Changes of coefficients in the skein algebra of oriented tangles

## Main definitions

* `ComparisonTheorems.TangleSkein.coefficientMap`: the homomorphism of skein algebras that a homomorphism
  of coefficient rings gives.

## Main results

* `ComparisonTheorems.TangleSkein.coefficientMap_heckeHom`: it is compatible with the one of the Hecke
  algebras.
-/

open CategoryTheory MonoidalCategory TangleB MixedLemmas.Homfly

universe w w'

noncomputable section

namespace ComparisonTheorems.TangleSkein

variable {R : Type w} [CommRing R] {S : Type w'} [CommRing S] (φ : R →+* S)

/-- The image of a unit under a homomorphism of coefficient rings. -/
abbrev mapUnit : Rˣ →* Sˣ := Units.map φ.toMonoidHom

variable (x v : Rˣ) (z : R) (n : ℕ)

/-- The homomorphism of skein algebras that a homomorphism of coefficient rings gives. -/
def coefficientMap :
    MixedLemmas.Homfly.TangleAlgebra R x v z n →+*
      MixedLemmas.Homfly.TangleAlgebra S (mapUnit φ x) (mapUnit φ v) (φ z) n :=
  letI : Algebra R (MixedLemmas.Homfly.TangleAlgebra S (mapUnit φ x) (mapUnit φ v) (φ z) n) :=
    Algebra.compHom _ φ
  (MixedLemmas.Homfly.TangleAlgebra.lift
    (A := MixedLemmas.Homfly.TangleAlgebra S (mapUnit φ x) (mapUnit φ v) (φ z) n)
    (MixedLemmas.Homfly.TangleAlgebra.ofTangle (mapUnit φ x) (mapUnit φ v) (φ z))
    (fun f g =>
      MixedLemmas.Homfly.TangleAlgebra.ofTangle_crossing (mapUnit φ x) (mapUnit φ v) (φ z) f g)
    (fun f g =>
      (MixedLemmas.Homfly.TangleAlgebra.ofTangle_kink (mapUnit φ x) (mapUnit φ v) (φ z) f g).trans
      (congrArg (· • MixedLemmas.Homfly.TangleAlgebra.ofTangle
          (mapUnit φ x) (mapUnit φ v) (φ z) (f ≫ g))
        (map_mul φ (x : R) (↑v⁻¹ : R)).symm))
    (fun f g =>
      (MixedLemmas.Homfly.TangleAlgebra.ofTangle_circle (mapUnit φ x) (mapUnit φ v) (φ z) f g).trans
      (congrArg (· • MixedLemmas.Homfly.TangleAlgebra.ofTangle
          (mapUnit φ x) (mapUnit φ v) (φ z) (f ≫ g))
        (map_sub φ (↑v⁻¹ : R) (v : R)).symm)) :
    MixedLemmas.Homfly.TangleAlgebra R x v z n →ₐ[R]
      MixedLemmas.Homfly.TangleAlgebra S (mapUnit φ x) (mapUnit φ v) (φ z) n).toRingHom

variable {n}

/-- The class of a tangle is kept. -/
theorem coefficientMap_ofTangle (T : End (upRow n)) :
    coefficientMap φ x v z n (MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z T) =
      MixedLemmas.Homfly.TangleAlgebra.ofTangle (mapUnit φ x) (mapUnit φ v) (φ z) T := by
  let _ : Algebra R (MixedLemmas.Homfly.TangleAlgebra S (mapUnit φ x) (mapUnit φ v) (φ z) n) :=
    Algebra.compHom _ φ
  exact MixedLemmas.Homfly.TangleAlgebra.lift_ofTangle
    (A := MixedLemmas.Homfly.TangleAlgebra S (mapUnit φ x) (mapUnit φ v) (φ z) n) _ _ _ _ T

/-- The class of a braid is kept. -/
theorem coefficientMap_ofBraid (b : Braid.BraidGroup n) :
    coefficientMap φ x v z n (MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z b) =
      MixedLemmas.Homfly.TangleAlgebra.ofBraid (mapUnit φ x) (mapUnit φ v) (φ z) b :=
  coefficientMap_ofTangle φ x v z _

/-- The change of coefficients is semilinear. -/
theorem coefficientMap_smul (r : R) (a : MixedLemmas.Homfly.TangleAlgebra R x v z n) :
    coefficientMap φ x v z n (r • a) = φ r • coefficientMap φ x v z n a := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  refine congrArg (· * _) ?_
  let _ : Algebra R (MixedLemmas.Homfly.TangleAlgebra S (mapUnit φ x) (mapUnit φ v) (φ z) n) :=
    Algebra.compHom _ φ
  exact AlgHom.commutes (MixedLemmas.Homfly.TangleAlgebra.lift _ _ _ _ :
    MixedLemmas.Homfly.TangleAlgebra R x v z n →ₐ[R]
      MixedLemmas.Homfly.TangleAlgebra S (mapUnit φ x) (mapUnit φ v) (φ z) n) r

/-- The change of coefficients is compatible with the one of the Hecke algebras. -/
theorem coefficientMap_heckeHom (h : HeckeAlgebraB R z 1 n) :
    coefficientMap φ x v z n (heckeHom x v z n h) =
      heckeHom (mapUnit φ x) (mapUnit φ v) (φ z) n (Homfly.heckeMap φ z n h) := by
  induction h using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [Algebra.algebraMap_eq_smul_one, Homfly.heckeMap_smul, map_one, map_smul, map_one,
      coefficientMap_smul, map_one, map_smul, map_one]
  | gen i =>
    rw [Homfly.heckeMap_T, heckeHom_T, heckeHom_T, coefficientMap_smul, coefficientMap_ofBraid]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, ha, hb]

end ComparisonTheorems.TangleSkein

end
