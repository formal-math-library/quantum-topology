import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.DerivedGeometry.DG.DifferentialsMap
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.SingularSupport
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Derived fibres over the origin of maps to affine space

For an ordinary algebra `R` and elements `φ₁, …, φ_m` the derived fibre over `0` of the map
`Spec R → 𝔸^m` is the spectrum of the derived tensor product `R ⊗_{k[t₁, …, t_m]} k`.  It is
presented by dg algebras: a semifree model `U` of `R` with the `t_i` among its free generators,
so that the derived tensor product is `U ⧸ (t₁, …, t_m)`, and a quasi-isomorphism from this to
the algebra of the fibre.  A presentation gives each coordinate of affine space a
class of maps from the cotangent complex of the fibre to the shift of its algebra.

## Main definitions

* `DerivedGeometry.DerivedFibrePresentation φ A θ`;
* `DerivedGeometry.DerivedFibrePresentation.IsCoordinateClass P i c`.
-/

universe u

open CategoryTheory Simplicial MvPolynomial CommDGAlgCat DerivedGeometry.DGModule

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A variable of a polynomial algebra, as a cycle of degree zero. -/
noncomputable def polynomialCycle {m : ℕ} (i : Fin m) :
    zeroCycles (polynomialDGAlgebra k m).1 :=
  ⟨(X i : MvPolynomial (Fin m) k), mem_degreeZeroDeg_zero _, rfl⟩

/-- The elements `v` of degree zero are among the free generators of a semifree algebra `U`. -/
def IsPartOfGenerators (U : CommDGAlgCat.{u} k) {m : ℕ} (v : Fin m → U.obj.carrier) : Prop :=
  ∃ (ι : Type u) (_ : LinearOrder ι) (x : ι → U.obj.carrier) (deg : ι → ℕ),
    (∀ i, x i ∈ U.obj.deg (deg i : ℤ)) ∧
    (∃ b : Module.Basis {e : ι →₀ ℕ // ∀ i, Odd (deg i) → e i ≤ 1} k U.obj.carrier,
      ∀ e, b e = orderedMonomial x e.1) ∧
    ∃ σ : Fin m → ι, Function.Injective σ ∧ ∀ l, x (σ l) = v l ∧ deg (σ l) = 0

/-- A presentation of a semifree algebra `A` as the derived fibre over `0` of the map
`φ : Spec R → 𝔸^m`, in which `θ : R → H₀(A)` is the map of functions: a semifree model `U` of `R`
with lifts `t_i` of the `φ_i` among its free generators, and a map `U → A` killing them that
induces an isomorphism on homology from `U ⧸ (t₁, …, t_m)` to `A`.

See more: arinkin-gaitsgory-singular-support p.17
Convention: the fibre product Spec R ×_{𝔸^m} {0} of derived schemes is the spectrum of the derived tensor product R ⊗_{k[t]} k, computed as U ⧸ (t) since the t_i are free generators of U; any ring k, algebra R and finite family are allowed, the source taking R smooth over a field. -/
structure DerivedFibrePresentation {R : Type u} [CommRing R] [Algebra k R] {m : ℕ}
    (φ : Fin m → R) (A : {A : CommDGAlgCat.{u} k // IsSemifree A})
    (θ : R →ₐ[k] A.1.zeroHomology) where
  /-- The model of `R`. -/
  model : {U : CommDGAlgCat.{u} k // IsSemifree U}
  /-- The homology of the model in degree zero is `R`. -/
  iso : model.1.zeroHomology ≃ₐ[k] R
  /-- The model has no other homology. -/
  vanishes : ∀ n : ℤ, n ≠ 0 → (DGModule.self model.1.obj).HomologyVanishes n
  /-- The map from the polynomial algebra to the model: the coordinates `t_i`. -/
  equations : (polynomialDGAlgebra k m).1 ⟶ model.1
  /-- The coordinates are lifts of the equations. -/
  equations_class : ∀ i, iso (toZeroHomology _ (zeroCyclesMap equations (polynomialCycle i))) = φ i
  /-- The coordinates are among the free generators of the model. -/
  equations_free : IsPartOfGenerators model.1 fun i =>
    equations.hom.toAlgHom (X i : MvPolynomial (Fin m) k)
  /-- The map from the model to the fibre. -/
  map : model.1 ⟶ A.1
  /-- It kills the coordinates. -/
  map_equations : ∀ i,
    map.hom.toAlgHom (equations.hom.toAlgHom (X i : MvPolynomial (Fin m) k)) = 0
  /-- On functions the map is `θ`. -/
  map_class : θ.comp iso.toAlgHom = zeroHomologyMap map
  /-- Every class of `A` comes from the quotient of the model by the coordinates. -/
  map_surjective : ∀ n : ℤ, ∀ y : A.1.obj.carrier, y ∈ (DGModule.self A.1.obj).cycles n →
    ∃ x ∈ model.1.obj.deg n,
      model.1.obj.d x ∈ Ideal.span (Set.range fun i =>
        equations.hom.toAlgHom (X i : MvPolynomial (Fin m) k)) ∧
      map.hom.toAlgHom x - y ∈ (DGModule.self A.1.obj).boundaries n
  /-- A class of the quotient that dies in `A` is zero. -/
  map_injective : ∀ n : ℤ, ∀ x ∈ model.1.obj.deg n,
    model.1.obj.d x ∈ Ideal.span (Set.range fun i =>
        equations.hom.toAlgHom (X i : MvPolynomial (Fin m) k)) →
    map.hom.toAlgHom x ∈ (DGModule.self A.1.obj).boundaries n →
    ∃ w ∈ model.1.obj.deg (n + 1),
      x - model.1.obj.d w ∈ Ideal.span (Set.range fun i =>
        equations.hom.toAlgHom (X i : MvPolynomial (Fin m) k))

namespace DerivedFibrePresentation

variable {R : Type u} [CommRing R] [Algebra k R] {m : ℕ} {φ : Fin m → R}
  {A : {A : CommDGAlgCat.{u} k // IsSemifree A}} {θ : R →ₐ[k] A.1.zeroHomology}

/-- The class `c` in `H¹` of the tangent complex of the fibre is the image of the `i`-th
coordinate vector of affine space: pulled back to the model it is the differential of a map of
degree zero that takes the values `δ_il` on the differentials of the equations.

See more: arinkin-gaitsgory-singular-support p.21
Convention: the connecting map from the tangent space of affine space to H¹(T) is given on classes of maps from the differentials to the algebra shifted by one; its overall sign does not affect the closed embedding it defines. -/
def IsCoordinateClass (P : DerivedFibrePresentation φ A θ) (i : Fin m)
    (c : DG.DegreeTwoClass A.1) : Prop :=
  ∃ g : homCycles (DG.differentials A.1) (DGModule.self A.1.obj) (-1), homClass g = c ∧
    ∃ s ∈ gradedHom (DG.differentials P.model.1)
        ((DGModule.self A.1.obj).restrictScalars P.map.hom) 0,
      (∀ x, homD (DG.differentials P.model.1)
          ((DGModule.self A.1.obj).restrictScalars P.map.hom) 0 s x =
        g.1 (DG.differentialsMap P.map x)) ∧
      ∀ l, s (DG.universalDerivation P.model.1
          (P.equations.hom.toAlgHom (X l : MvPolynomial (Fin m) k))) =
        ((if l = i then 1 else 0 : A.1.obj.carrier) :)

end DerivedFibrePresentation

end DerivedGeometry
