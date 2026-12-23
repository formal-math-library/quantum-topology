/-
Tests for the two-dimensional theory of a commutative Frobenius algebra.
-/
import Canon.Bordism.TwoDim.FrobeniusTheory
import Canon.Lemmas.Bordism.CircleAlgebraIso
import Canon.Lemmas.Bordism.CircleMorphisms
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Bordism.StateSumCircle
import Canon.Lemmas.Frobenius.Examples
import Canon.Lemmas.Frobenius.Handle
import Canon.Lemmas.Frobenius.OfTrace
import Canon.Lemmas.Frobenius.TruncatedPolynomial
import Canon.Lemmas.TensorCat.Coordinate

/-!
# Tests for the two-dimensional theory of a commutative Frobenius algebra

Throughout `A` is a commutative algebra over a commutative ring `R`, finitely generated and
projective as a module, with a linear form `Tr` whose pairing identifies `A` with its dual.

* The theory `F_A = BordismB.TQFT.ofFrobenius R A Tr hTr` has the algebra `A` with the trace
  `Tr` on the circle: the pair of pants goes to the multiplication, the disc to the unit map
  and the reversed disc to `Tr`.
* It is the only such theory up to isomorphism, and a theory isomorphic to it is such a theory,
  so that nothing depends on the choice made in the definition.
* A union of `n` circles goes to the `n`-th tensor power of `A`, the empty manifold to `R`.
* The reversed pair of pants goes to the coproduct `a ↦ ∑ (a * xᵢ) ⊗ yᵢ` of `A`, for every
  finite family of pairs dual to each other under the trace pairing; the closed surface of
  genus `g` goes to `Tr ((∑ xᵢ * yᵢ) ^ g)`, so the sphere to `Tr 1` and, when `A` is free, the
  torus to the rank of `A`.
* `F_A` and `F_{A'}` are isomorphic exactly when an isomorphism of algebras `A ≃ A'` carries
  `Tr` to `Tr'`.
* The hypotheses on `(A, Tr)` are those of a Frobenius algebra in the sense of the class
  `FrobeniusAlgebra`, and `F_A` is isomorphic to the state sum theory of `A`.
* Examples: for the dual numbers `A = k[X]/(X²)` with `Tr 1 = 0` and `Tr X = 1` the coproduct is
  `1 ↦ 1 ⊗ X + X ⊗ 1`, `X ↦ X ⊗ X`, and the closed surfaces have the values `0`, `2`, `0`, `0`, …;
  for `A = R` with the identity as trace every closed surface has the value `1`.
* What fails: the theories of `(ℚ, id)` and `(ℚ, 2 • id)` are not isomorphic; on `ℤ` the form
  `2 • id` is not a trace of a Frobenius algebra, nor is the coefficient of `1` on the dual
  numbers.
* The last section builds the examples with nothing assumed: `dualNumberTheory k` is the theory
  of `k[X]/(X²)`, for `k = ℤ` the functor of Khovanov, and its values are computed, as are those
  of the theories of `R` and of the two traces on `ℚ`.  The algebra `k[X]/(X²)` with this trace
  is also the simplest case of the two other examples of the source, the cohomology ring of the
  two-sphere and the local algebra of the map `z ↦ z²`.  The next case of both is built as well:
  `truncatedTheory k` is the theory of `k[X]/(X³)` with the coefficient of `X²` as trace, the
  cohomology ring of the complex projective plane with the evaluation on its fundamental class
  and the local algebra of the map `z ↦ z³` with its residue; its closed surfaces have the
  values `0`, `3`, `0`, `0`, ….  No cohomology ring of a general manifold and no local algebra
  of a general map is built here.
-/

namespace BordismB.FrobeniusTheorySanity

open scoped TensorProduct Manifold ContDiff

open CategoryTheory MonoidalCategory TQFT

universe u

/-! ### The algebra on the circle, and uniqueness -/

/-- The theory `F_A` has the algebra `A` with the trace `Tr` on the circle. -/
theorem hasCircleAlgebra_ofFrobenius {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) :
    (ofFrobenius R A Tr hTr).HasCircleAlgebra A Tr :=
  Classical.choose_spec (exists_hasCircleAlgebra R A Tr hTr)

/-- The three values that define `F_A`, written with the bordisms themselves.  There is a linear
isomorphism `φ` of the value of `F_A` on the circle onto `A` such that the pair of pants,
preceded by the identification of `F_A(S¹) ⊗ F_A(S¹)` with the value on two circles, goes to the
multiplication of `A`; the disc, preceded by the identification of `R` with the value on the
empty manifold, goes to the unit map `r ↦ r • 1`; and the reversed disc, followed by the
identification of the value on the empty manifold with `R`, goes to `Tr`. -/
theorem exists_linearEquiv_map_ofFrobenius {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) :
    ∃ φ : (ofFrobenius R A Tr hTr).obj circle ≃ₗ[R] A,
      (∀ x y, φ (((ofFrobenius R A Tr hTr).map (Hom.mk pants)).hom
        ((Functor.LaxMonoidal.μ (ofFrobenius R A Tr hTr).toFunctor circle circle).hom
          (x ⊗ₜ[R] y))) = φ x * φ y) ∧
      (∀ r : R, φ (((ofFrobenius R A Tr hTr).map (Hom.mk disc)).hom
        ((Functor.LaxMonoidal.ε (ofFrobenius R A Tr hTr).toFunctor).hom r)) = algebraMap R A r) ∧
      ∀ x, (Functor.OplaxMonoidal.η (ofFrobenius R A Tr hTr).toFunctor).hom
        (((ofFrobenius R A Tr hTr).map (Hom.mk cap)).hom x) = Tr (φ x) := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := hasCircleAlgebra_ofFrobenius hTr
  refine ⟨φ, h₁, fun r => ?_, h₃⟩
  have h : (ofFrobenius R A Tr hTr).circleUnit r = r • (ofFrobenius R A Tr hTr).circleUnit 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  exact (congrArg φ h).trans (by rw [map_smul, h₂, Algebra.algebraMap_eq_smul_one])

/-- A theory with the algebra `A` and the trace `Tr` on the circle is isomorphic to `F_A`: the
three values determine the theory up to isomorphism. -/
theorem nonempty_iso_ofFrobenius {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) (Z : TQFT 1 (ModuleCat.{u} R))
    (hZ : Z.HasCircleAlgebra A Tr) : Nonempty (Z ≅ ofFrobenius R A Tr hTr) := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := hZ
  obtain ⟨φ', h₁', h₂', h₃'⟩ := hasCircleAlgebra_ofFrobenius hTr
  exact nonempty_iso_of_linearEquiv_algebra φ h₁ h₂ h₃ φ' h₁' h₂' h₃'

/-- The theories with the algebra `A` and the trace `Tr` on the circle are exactly the theories
isomorphic to `F_A`. -/
theorem hasCircleAlgebra_iff_nonempty_iso {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) (Z : TQFT 1 (ModuleCat.{u} R)) :
    Z.HasCircleAlgebra A Tr ↔ Nonempty (Z ≅ ofFrobenius R A Tr hTr) := by
  refine ⟨nonempty_iso_ofFrobenius hTr Z, ?_⟩
  rintro ⟨i⟩
  obtain ⟨φ', h₁', h₂', h₃'⟩ := hasCircleAlgebra_ofFrobenius hTr
  exact exists_linearEquiv_algebra_of_iso i φ' h₁' h₂' h₃'

/-! ### The values on the objects -/

/-- A one-manifold identified with the union of `n` circles goes to the `n`-th tensor power of
`A`. -/
theorem nonempty_linearEquiv_obj_ofFrobenius {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) (n : ℕ)
    {M : ClosedOrientedManifold 1} (ψ : BraidRep.tensorPow circle n ≅ M) :
    Nonempty ((ofFrobenius R A Tr hTr).obj M ≃ₗ[R] ⨂[R]^n A) := by
  obtain ⟨φ, -⟩ := hasCircleAlgebra_ofFrobenius hTr
  exact ⟨(TensorCat.coordinate (ofFrobenius R A Tr hTr).toFunctor ψ).trans
    (PiTensorProduct.congr fun _ => φ)⟩

/-- A one-manifold diffeomorphic, with its orientation, to the union of `n` circles goes to the
`n`-th tensor power of `A`. -/
theorem nonempty_linearEquiv_obj_of_diffeomorph {R : Type u} [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) (n : ℕ)
    (M : ClosedOrientedManifold 1)
    (d : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier)
    (hd : (BraidRep.tensorPow circle n).orientation.Preserves M.orientation d) :
    Nonempty ((ofFrobenius R A Tr hTr).obj M ≃ₗ[R] ⨂[R]^n A) :=
  nonempty_linearEquiv_obj_ofFrobenius hTr n (ClosedOrientedManifold.isoOfDiffeo d hd)

/-- Every closed oriented one-manifold goes to a tensor power of `A`. -/
theorem exists_nonempty_linearEquiv_obj {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) (M : ClosedOrientedManifold 1) :
    ∃ n : ℕ, Nonempty ((ofFrobenius R A Tr hTr).obj M ≃ₗ[R] ⨂[R]^n A) := by
  obtain ⟨n, ψ, -⟩ := exists_isGeometric_labeling M
  exact ⟨n, nonempty_linearEquiv_obj_ofFrobenius hTr n ψ⟩

/-- The empty one-manifold goes to `R`. -/
theorem nonempty_linearEquiv_obj_empty {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) :
    Nonempty ((ofFrobenius R A Tr hTr).obj (ClosedOrientedManifold.empty 1) ≃ₗ[R] R) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_obj_ofFrobenius hTr 0 (Iso.refl (BraidRep.tensorPow circle 0))
  exact ⟨e.trans (PiTensorProduct.isEmptyEquiv (Fin 0))⟩

/-! ### The other surfaces -/

/-- For a Frobenius algebra `A` in the sense of the class `FrobeniusAlgebra` whose counit is
`Tr`, the value of `F_A` on the circle is `A` with its product, unit, coproduct and counit: the
reversed pair of pants goes to the coproduct of `A`. -/
theorem exists_isHom_ofFrobenius {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) [Coalgebra R A]
    [FrobeniusAlgebra R A] (hc : (Coalgebra.counit : A →ₗ[R] R) = Tr) :
    ∃ φ : (ofFrobenius R A Tr hTr).obj circle ≃ₗ[R] A,
      FrobeniusAlgebra.IsHom (ofFrobenius R A Tr hTr).circleMul
        (ofFrobenius R A Tr hTr).circleUnit (ofFrobenius R A Tr hTr).circleComul
        (ofFrobenius R A Tr hTr).circleCounit (LinearMap.mul' R A) (Algebra.linearMap R A)
        Coalgebra.comul Coalgebra.counit φ.toLinearMap := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := hasCircleAlgebra_ofFrobenius hTr
  exact ⟨φ, isHom_of_linearEquiv_algebra φ h₂ h₁ fun x => by rw [hc, h₃]⟩

/-- The reversed pair of pants goes to the coproduct dual to the multiplication under the trace
pairing: for every finite family of pairs `(xᵢ, yᵢ)` with `∑ Tr (a * xᵢ) • yᵢ = a` for all `a`,
the coproduct that `F_A` induces on `A` is `a ↦ ∑ (a * xᵢ) ⊗ yᵢ`. -/
theorem exists_linearEquiv_circleComul_ofFrobenius {R : Type u} [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) {ι : Type} (s : Finset ι)
    (x y : ι → A) (h : ∀ a, ∑ i ∈ s, Tr (a * x i) • y i = a) :
    ∃ φ : (ofFrobenius R A Tr hTr).obj circle ≃ₗ[R] A,
      (∀ a b, φ ((ofFrobenius R A Tr hTr).circleMul (a ⊗ₜ[R] b)) = φ a * φ b) ∧
      ∀ a, TensorProduct.map φ.toLinearMap φ.toLinearMap
        ((ofFrobenius R A Tr hTr).circleComul a) = ∑ i ∈ s, (φ a * x i) ⊗ₜ[R] y i := by
  obtain ⟨c, hc, hF⟩ := FrobeniusAlgebra.exists_coalgebra_of_bijective Tr hTr
  let _ := c
  have _ := hF
  obtain ⟨φ, hφ⟩ := exists_isHom_ofFrobenius hTr hc
  refine ⟨φ, fun a b => LinearMap.congr_fun hφ.map_mul (a ⊗ₜ[R] b), fun a => ?_⟩
  have h' : ∀ a, ∑ i ∈ s, (Coalgebra.counit (a * x i) : R) • y i = a := by
    rw [hc]
    exact h
  rw [← FrobeniusAlgebra.comul_apply_of_copairing s x y h' (φ a)]
  exact (LinearMap.congr_fun hφ.map_comul a).symm

/-- The sphere, a disc followed by a reversed disc, goes to `Tr 1`. -/
theorem circleCounit_circleUnit_ofFrobenius {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) :
    (ofFrobenius R A Tr hTr).circleCounit ((ofFrobenius R A Tr hTr).circleUnit 1) = Tr 1 := by
  obtain ⟨φ, -, h₂, h₃⟩ := hasCircleAlgebra_ofFrobenius hTr
  rw [h₃, h₂]

/-- The closed surface of genus `g`, a disc followed by `g` handles and a reversed disc, goes to
`Tr (α ^ g)`, where `α = ∑ xᵢ * yᵢ` for any finite family of pairs `(xᵢ, yᵢ)` with
`∑ Tr (a * xᵢ) • yᵢ = a` for all `a`.  A handle is a reversed pair of pants followed by a pair
of pants. -/
theorem circleCounit_handle_pow_ofFrobenius {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) {ι : Type} (s : Finset ι)
    (x y : ι → A) (h : ∀ a, ∑ i ∈ s, Tr (a * x i) • y i = a) (g : ℕ) :
    (ofFrobenius R A Tr hTr).circleCounit
        ((((ofFrobenius R A Tr hTr).circleMul ∘ₗ (ofFrobenius R A Tr hTr).circleComul) ^ g)
          ((ofFrobenius R A Tr hTr).circleUnit 1)) = Tr ((∑ i ∈ s, x i * y i) ^ g) := by
  obtain ⟨c, hc, hF⟩ := FrobeniusAlgebra.exists_coalgebra_of_bijective Tr hTr
  let _ := c
  have _ := hF
  obtain ⟨φ, hφ⟩ := exists_isHom_ofFrobenius hTr hc
  have h' : ∀ a, ∑ i ∈ s, (Coalgebra.counit (a * x i) : R) • y i = a := by
    rw [hc]
    exact h
  rw [circleCounit_handle_pow hφ g, FrobeniusAlgebra.handleElement,
    FrobeniusAlgebra.mul'_comul_one_eq_sum_mul s x y h', hc]

/-- When `A` is a free module, the torus, a disc followed by one handle and a reversed disc,
goes to the rank of `A`. -/
theorem circleCounit_circleMul_circleComul_ofFrobenius {R : Type u} [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A] [Module.Free R A]
    {Tr : A →ₗ[R] R} (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) :
    (ofFrobenius R A Tr hTr).circleCounit ((ofFrobenius R A Tr hTr).circleMul
      ((ofFrobenius R A Tr hTr).circleComul ((ofFrobenius R A Tr hTr).circleUnit 1))) =
        (Module.finrank R A : R) := by
  obtain ⟨c, hc, hF⟩ := FrobeniusAlgebra.exists_coalgebra_of_bijective Tr hTr
  let _ := c
  have _ := hF
  obtain ⟨φ, hφ⟩ := exists_isHom_ofFrobenius hTr hc
  have h := circleCounit_handle_pow hφ 1
  rw [pow_one, pow_one, FrobeniusAlgebra.handleElement,
    FrobeniusAlgebra.counit_mul'_comul_one_eq_finrank] at h
  exact h

/-! ### The theory determines the algebra with its trace, and conversely -/

/-- The theories of two commutative Frobenius algebras are isomorphic exactly when an
isomorphism of algebras carries one trace to the other. -/
theorem nonempty_iso_ofFrobenius_iff {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) {A' : Type u} [CommRing A']
    [Algebra R A'] [Module.Finite R A'] [Module.Projective R A'] {Tr' : A' →ₗ[R] R}
    (hTr' : Function.Bijective ((LinearMap.mul R A').compr₂ Tr')) :
    Nonempty (ofFrobenius R A Tr hTr ≅ ofFrobenius R A' Tr' hTr') ↔
      ∃ e : A ≃ₐ[R] A', ∀ a, Tr' (e a) = Tr a := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := hasCircleAlgebra_ofFrobenius hTr
  obtain ⟨φ', h₁', h₂', h₃'⟩ := hasCircleAlgebra_ofFrobenius hTr'
  constructor
  · rintro ⟨i⟩
    exact exists_algEquiv_of_iso i φ h₁ h₂ h₃ φ' h₁' h₂' h₃'
  · rintro ⟨e, he⟩
    have hZ : (ofFrobenius R A' Tr' hTr').HasCircleAlgebra A Tr := by
      refine ⟨φ'.trans e.symm.toLinearEquiv, fun x y => ?_, ?_, fun x => ?_⟩
      · change e.symm (φ' _) = e.symm (φ' x) * e.symm (φ' y)
        rw [h₁', map_mul]
      · change e.symm (φ' _) = 1
        rw [h₂', map_one]
      · change _ = Tr (e.symm (φ' x))
        rw [h₃', ← he, e.apply_symm_apply]
    obtain ⟨i⟩ := nonempty_iso_ofFrobenius hTr _ hZ
    exact ⟨i.symm⟩

/-! ### Frobenius algebras as a class, and the state sum theory -/

/-- The hypotheses on `A` and `Tr` make `A` a Frobenius algebra in the sense of the class
`FrobeniusAlgebra`: there is a coalgebra structure on `A` with counit `Tr` which satisfies the
Frobenius laws. -/
theorem exists_coalgebra_counit_eq {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) :
    ∃ c : Coalgebra R A, @Coalgebra.counit R A _ _ _ c.toCoalgebraStruct = Tr ∧
      @FrobeniusAlgebra R A _ _ _ c :=
  FrobeniusAlgebra.exists_coalgebra_of_bijective Tr hTr

/-- Conversely a commutative Frobenius algebra in the sense of the class `FrobeniusAlgebra` is a
finitely generated projective module, and the pairing of its counit identifies it with its
dual. -/
theorem bijective_of_frobeniusAlgebra (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] [Coalgebra R A] [FrobeniusAlgebra R A] :
    Module.Finite R A ∧ Module.Projective R A ∧
      Function.Bijective ((LinearMap.mul R A).compr₂ (Coalgebra.counit : A →ₗ[R] R)) :=
  ⟨FrobeniusAlgebra.moduleFinite R A, FrobeniusAlgebra.moduleProjective R A,
    FrobeniusAlgebra.bijective_mul_compr₂_counit⟩

/-- For a Frobenius algebra `A` in the sense of the class `FrobeniusAlgebra` whose counit is
`Tr`, the theory `F_A` is isomorphic to the state sum theory `BordismB.stateSumTQFT` of `A`. -/
theorem nonempty_iso_stateSumTQFT {R : Type u} [CommRing R] {A : Type u} [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Projective R A] {Tr : A →ₗ[R] R}
    (hTr : Function.Bijective ((LinearMap.mul R A).compr₂ Tr)) [Coalgebra R A]
    [FrobeniusAlgebra R A] (hc : (Coalgebra.counit : A →ₗ[R] R) = Tr) :
    Nonempty (stateSumTQFT genusData R A ≅ ofFrobenius R A Tr hTr) := by
  obtain ⟨φ, hφ⟩ := exists_isHom_stateSumTQFT genusData R A
  refine nonempty_iso_ofFrobenius hTr _ ⟨φ, fun x y => ?_, ?_, fun x => ?_⟩
  · exact LinearMap.congr_fun hφ.map_mul (x ⊗ₜ y)
  · exact (LinearMap.congr_fun hφ.map_unit 1).trans (map_one (algebraMap R A))
  · rw [← hc]
    exact (LinearMap.congr_fun hφ.map_counit x).symm

/-! ### Examples -/

/-- The dual numbers over `k` are a finitely generated module. -/
theorem finite_dualNumber (k : Type u) [CommRing k] : Module.Finite k (DualNumber k) :=
  inferInstanceAs (Module.Finite k (k × k))

/-- The dual numbers over `k` are a projective module. -/
theorem projective_dualNumber (k : Type u) [CommRing k] : Module.Projective k (DualNumber k) :=
  inferInstanceAs (Module.Projective k (k × k))

/-- On the dual numbers `k[X]/(X²)` the coefficient of `X` is a trace whose pairing identifies
them with their dual. -/
theorem bijective_dualNumberForm (k : Type u) [CommRing k] :
    Function.Bijective
      ((LinearMap.mul k (DualNumber k)).compr₂ (Frobenius.dualNumberForm k)) := by
  let _ := Frobenius.dualNumberCoalgebra k
  have : FrobeniusAlgebra k (DualNumber k) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  exact FrobeniusAlgebra.bijective_mul_compr₂_counit

/-- The theory of the dual numbers `A = k[X]/(X²)` with the trace `Tr 1 = 0`, `Tr X = 1`; for
`k = ℤ` this is the functor used by Khovanov.  Its value on the circle is `A`, the reversed disc
sends `1` to `0` and `X` to `1`, and the reversed pair of pants sends `1` to `1 ⊗ X + X ⊗ 1` and
`X` to `X ⊗ X`. -/
theorem exists_linearEquiv_ofFrobenius_dualNumber (k : Type u) [CommRing k]
    [Module.Finite k (DualNumber k)] [Module.Projective k (DualNumber k)]
    (h : Function.Bijective
      ((LinearMap.mul k (DualNumber k)).compr₂ (Frobenius.dualNumberForm k))) :
    ∃ φ : (ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).obj circle ≃ₗ[k]
        DualNumber k,
      (∀ x y, φ ((ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleMul
        (x ⊗ₜ[k] y)) = φ x * φ y) ∧
      φ ((ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleUnit 1) = 1 ∧
      (ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleCounit (φ.symm 1) = 0 ∧
      (ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleCounit
        (φ.symm DualNumber.eps) = 1 ∧
      TensorProduct.map φ.toLinearMap φ.toLinearMap
          ((ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleComul
            (φ.symm 1)) =
        (1 : DualNumber k) ⊗ₜ[k] DualNumber.eps + DualNumber.eps ⊗ₜ[k] 1 ∧
      TensorProduct.map φ.toLinearMap φ.toLinearMap
          ((ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleComul
            (φ.symm DualNumber.eps)) =
        (DualNumber.eps : DualNumber k) ⊗ₜ[k] DualNumber.eps := by
  let _ := Frobenius.dualNumberCoalgebra k
  have : FrobeniusAlgebra k (DualNumber k) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  obtain ⟨φ, hφ⟩ := exists_isHom_ofFrobenius h rfl
  have c1 : Coalgebra.comul (1 : DualNumber k) =
      (1 : DualNumber k) ⊗ₜ[k] DualNumber.eps + DualNumber.eps ⊗ₜ[k] 1 := by
    refine (Frobenius.copairingComul_apply _ _ _ _).trans ?_
    simp [Fin.sum_univ_two, Frobenius.dualNumberLeft, Frobenius.dualNumberRight]
  have c2 : Coalgebra.comul (DualNumber.eps : DualNumber k) =
      (DualNumber.eps : DualNumber k) ⊗ₜ[k] DualNumber.eps := by
    refine (Frobenius.copairingComul_apply _ _ _ _).trans ?_
    simp [Fin.sum_univ_two, Frobenius.dualNumberLeft, Frobenius.dualNumberRight]
  have hcomul : ∀ a : DualNumber k, TensorProduct.map φ.toLinearMap φ.toLinearMap
      ((ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleComul (φ.symm a)) =
        Coalgebra.comul a := fun a => by
    have h' := LinearMap.congr_fun hφ.map_comul (φ.symm a)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h'
    exact h'.symm
  refine ⟨φ, fun x y => LinearMap.congr_fun hφ.map_mul (x ⊗ₜ[k] y),
    (LinearMap.congr_fun hφ.map_unit 1).trans (map_one (algebraMap k (DualNumber k))), ?_, ?_,
    (hcomul 1).trans c1, (hcomul DualNumber.eps).trans c2⟩
  · rw [circleCounit_symm_apply hφ]
    exact (TrivSqZeroExt.snd_one : (1 : DualNumber k).snd = 0)
  · rw [circleCounit_symm_apply hφ]
    exact DualNumber.snd_eps

/-- In the theory of the dual numbers `k[X]/(X²)` with the trace `Tr 1 = 0`, `Tr X = 1` the
closed surfaces have the values `0` for the sphere, `2` for the torus and `0` for every genus
`g ≥ 2`. -/
theorem closedSurface_ofFrobenius_dualNumber (k : Type u) [CommRing k]
    [Module.Finite k (DualNumber k)] [Module.Projective k (DualNumber k)]
    (h : Function.Bijective
      ((LinearMap.mul k (DualNumber k)).compr₂ (Frobenius.dualNumberForm k))) :
    (ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleCounit
        ((ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleUnit 1) = 0 ∧
      (ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleCounit
        ((ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleMul
          ((ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleComul
            ((ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleUnit 1))) = 2 ∧
      ∀ g : ℕ, 2 ≤ g →
        (ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleCounit
          ((((ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleMul ∘ₗ
            (ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleComul) ^ g)
              ((ofFrobenius k (DualNumber k) (Frobenius.dualNumberForm k) h).circleUnit 1)) =
            0 := by
  have hg := circleCounit_handle_pow_ofFrobenius h Finset.univ (Frobenius.dualNumberLeft k)
    (Frobenius.dualNumberRight k) (Frobenius.dualNumber_left k)
  have hsum : ∑ i : Fin 2, Frobenius.dualNumberLeft k i * Frobenius.dualNumberRight k i =
      2 • (DualNumber.eps : DualNumber k) := by
    simp [Fin.sum_univ_two, Frobenius.dualNumberLeft, Frobenius.dualNumberRight, two_smul]
  rw [hsum] at hg
  have hsq : (2 • (DualNumber.eps : DualNumber k)) ^ 2 = 0 := by
    rw [smul_pow, sq (DualNumber.eps : DualNumber k), DualNumber.eps_mul_eps, smul_zero]
  refine ⟨?_, ?_, fun g hg2 => ?_⟩
  · refine (circleCounit_circleUnit_ofFrobenius h).trans ?_
    exact (TrivSqZeroExt.snd_one : (1 : DualNumber k).snd = 0)
  · have h1 := hg 1
    rw [pow_one, pow_one] at h1
    refine h1.trans ?_
    change (2 • (DualNumber.eps : DualNumber k)).snd = 2
    rw [TrivSqZeroExt.snd_smul, DualNumber.snd_eps, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  · refine (hg g).trans ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hg2
    rw [pow_add, hsq, zero_mul, map_zero]

/-- The ground ring `R`, with the identity as trace, is a commutative Frobenius algebra over
itself. -/
theorem bijective_mul_compr₂_id (R : Type u) [CommRing R] :
    Function.Bijective ((LinearMap.mul R R).compr₂ (LinearMap.id : R →ₗ[R] R)) := by
  refine ⟨fun a b hab => ?_, fun f => ⟨f 1, ?_⟩⟩
  · simpa using LinearMap.congr_fun hab 1
  · ext
    simp

/-- In the theory of the ground ring `R` with the identity as trace, every closed surface has
the value `1`. -/
theorem circleCounit_handle_pow_ofFrobenius_self (R : Type u) [CommRing R]
    (h : Function.Bijective ((LinearMap.mul R R).compr₂ (LinearMap.id : R →ₗ[R] R))) (g : ℕ) :
    (ofFrobenius R R LinearMap.id h).circleCounit
      ((((ofFrobenius R R LinearMap.id h).circleMul ∘ₗ
        (ofFrobenius R R LinearMap.id h).circleComul) ^ g)
          ((ofFrobenius R R LinearMap.id h).circleUnit 1)) = 1 := by
  have hg := circleCounit_handle_pow_ofFrobenius h ({()} : Finset Unit) (fun _ => (1 : R))
    (fun _ => (1 : R)) (fun a => by simp) g
  simpa using hg

/-! ### What fails -/

/-- Over the rationals, a non-zero multiple of the identity is a trace on `ℚ` whose pairing
identifies `ℚ` with its dual. -/
theorem bijective_mul_compr₂_smul_id (c : ℚ) (hc : c ≠ 0) :
    Function.Bijective ((LinearMap.mul ℚ ℚ).compr₂ (c • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))) := by
  refine ⟨fun a b hab => ?_, fun f => ⟨c⁻¹ * f 1, ?_⟩⟩
  · have h := LinearMap.congr_fun hab 1
    simpa [hc] using h
  · ext
    simp [hc]

/-- The trace matters: the theories of `ℚ` with the identity and with twice the identity as
trace are not isomorphic. -/
theorem not_nonempty_iso_ofFrobenius_two_smul_id
    (h₁ : Function.Bijective ((LinearMap.mul ℚ ℚ).compr₂ (LinearMap.id : ℚ →ₗ[ℚ] ℚ)))
    (h₂ : Function.Bijective
      ((LinearMap.mul ℚ ℚ).compr₂ ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)))) :
    ¬ Nonempty (ofFrobenius ℚ ℚ LinearMap.id h₁ ≅
      ofFrobenius ℚ ℚ ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) h₂) := by
  rw [nonempty_iso_ofFrobenius_iff]
  rintro ⟨e, he⟩
  have h := he 1
  rw [map_one] at h
  norm_num at h

/-- The theory of `ℚ` with twice the identity as trace does not have the algebra `ℚ` with the
identity as trace on the circle. -/
theorem not_hasCircleAlgebra_ofFrobenius_two_smul_id
    (h₂ : Function.Bijective
      ((LinearMap.mul ℚ ℚ).compr₂ ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)))) :
    ¬ (ofFrobenius ℚ ℚ ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) h₂).HasCircleAlgebra ℚ
      LinearMap.id := by
  intro h
  obtain ⟨i⟩ := nonempty_iso_ofFrobenius (bijective_mul_compr₂_id ℚ) _ h
  exact not_nonempty_iso_ofFrobenius_two_smul_id (bijective_mul_compr₂_id ℚ) h₂ ⟨i.symm⟩

/-- Over the integers twice the identity is not the trace of a Frobenius algebra structure on
`ℤ`: its pairing does not reach the identity form. -/
theorem not_bijective_mul_compr₂_two_smul_id :
    ¬ Function.Bijective ((LinearMap.mul ℤ ℤ).compr₂ ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) := by
  rintro ⟨-, hs⟩
  obtain ⟨a, ha⟩ := hs LinearMap.id
  have h := LinearMap.congr_fun ha 1
  simp at h
  omega

/-- On the dual numbers the coefficient of `1` is not the trace of a Frobenius algebra
structure: its pairing with `X` vanishes. -/
theorem not_injective_mul_compr₂_fstHom :
    ¬ Function.Injective ((LinearMap.mul ℤ (DualNumber ℤ)).compr₂
      (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap) := by
  intro hinj
  have h : (DualNumber.eps : DualNumber ℤ) = 0 := by
    apply hinj
    ext b
    simp
  have h' := congrArg TrivSqZeroExt.snd h
  simp at h'

/-! ### The examples, built with nothing assumed -/

/-- The theory of the dual numbers `A = k[X]/(X²)` over a commutative ring `k`, with the trace
`Tr 1 = 0`, `Tr X = 1`: the module `A` is finitely generated and projective and the pairing of
the trace identifies it with its dual, by the three facts above.  For `k = ℤ` this is the
functor `F` of Khovanov, for the ring `A = ℤ 1 ⊕ ℤ X` with `X² = 0`. -/
noncomputable def dualNumberTheory (k : Type u) [CommRing k] : TQFT 1 (ModuleCat.{u} k) :=
  @ofFrobenius k _ (DualNumber k) _ _ (finite_dualNumber k) (projective_dualNumber k)
    (Frobenius.dualNumberForm k) (bijective_dualNumberForm k)

/-- Example.  **Khovanov's functor.**  The value of the theory of `A = ℤ[X]/(X²)` on the circle
is `A`; the pair of pants is the multiplication, the disc the unit, the reversed disc sends `1`
to `0` and `X` to `1`, and the reversed pair of pants sends `1` to `1 ⊗ X + X ⊗ 1` and `X` to
`X ⊗ X`. -/
theorem exists_linearEquiv_dualNumberTheory_int :
    ∃ φ : (dualNumberTheory ℤ).obj circle ≃ₗ[ℤ] DualNumber ℤ,
      (∀ x y, φ ((dualNumberTheory ℤ).circleMul (x ⊗ₜ[ℤ] y)) = φ x * φ y) ∧
      φ ((dualNumberTheory ℤ).circleUnit 1) = 1 ∧
      (dualNumberTheory ℤ).circleCounit (φ.symm 1) = 0 ∧
      (dualNumberTheory ℤ).circleCounit (φ.symm DualNumber.eps) = 1 ∧
      TensorProduct.map φ.toLinearMap φ.toLinearMap
          ((dualNumberTheory ℤ).circleComul (φ.symm 1)) =
        (1 : DualNumber ℤ) ⊗ₜ[ℤ] DualNumber.eps + DualNumber.eps ⊗ₜ[ℤ] 1 ∧
      TensorProduct.map φ.toLinearMap φ.toLinearMap
          ((dualNumberTheory ℤ).circleComul (φ.symm DualNumber.eps)) =
        (DualNumber.eps : DualNumber ℤ) ⊗ₜ[ℤ] DualNumber.eps :=
  @exists_linearEquiv_ofFrobenius_dualNumber ℤ _ (finite_dualNumber ℤ) (projective_dualNumber ℤ)
    (bijective_dualNumberForm ℤ)

/-- Example.  In the theory of the dual numbers over any commutative ring `k` the sphere has
the value `0`, the torus the value `2`, the rank of `k[X]/(X²)`, and every closed surface of
genus `g ≥ 2` the value `0`. -/
theorem closedSurface_dualNumberTheory (k : Type u) [CommRing k] :
    (dualNumberTheory k).circleCounit ((dualNumberTheory k).circleUnit 1) = 0 ∧
      (dualNumberTheory k).circleCounit ((dualNumberTheory k).circleMul
        ((dualNumberTheory k).circleComul ((dualNumberTheory k).circleUnit 1))) = 2 ∧
      ∀ g : ℕ, 2 ≤ g →
        (dualNumberTheory k).circleCounit
          ((((dualNumberTheory k).circleMul ∘ₗ (dualNumberTheory k).circleComul) ^ g)
            ((dualNumberTheory k).circleUnit 1)) = 0 :=
  @closedSurface_ofFrobenius_dualNumber k _ (finite_dualNumber k) (projective_dualNumber k)
    (bijective_dualNumberForm k)

/-- Example.  The theory of the dual numbers sends the union of `n` circles to the `n`-th tensor
power of `k[X]/(X²)`. -/
theorem nonempty_linearEquiv_obj_dualNumberTheory (k : Type u) [CommRing k] (n : ℕ) :
    Nonempty ((dualNumberTheory k).obj (BraidRep.tensorPow circle n) ≃ₗ[k]
      ⨂[k]^n (DualNumber k)) :=
  @nonempty_linearEquiv_obj_ofFrobenius k _ (DualNumber k) _ _ (finite_dualNumber k)
    (projective_dualNumber k) (Frobenius.dualNumberForm k) (bijective_dualNumberForm k) n _
    (Iso.refl _)

/-- Example.  In the theory of the ground ring `R`, a Frobenius algebra over itself with the
identity as trace, every closed surface has the value `1`. -/
theorem closedSurface_ofFrobenius_self (R : Type u) [CommRing R] (g : ℕ) :
    (ofFrobenius R R LinearMap.id (bijective_mul_compr₂_id R)).circleCounit
      ((((ofFrobenius R R LinearMap.id (bijective_mul_compr₂_id R)).circleMul ∘ₗ
        (ofFrobenius R R LinearMap.id (bijective_mul_compr₂_id R)).circleComul) ^ g)
          ((ofFrobenius R R LinearMap.id (bijective_mul_compr₂_id R)).circleUnit 1)) = 1 :=
  circleCounit_handle_pow_ofFrobenius_self R (bijective_mul_compr₂_id R) g

/-- The theory of the rationals with the identity as trace and the theory of the rationals with
twice the identity as trace are two theories that are not isomorphic: the sphere has the value
`1` in the first and `2` in the second. -/
theorem not_nonempty_iso_ofFrobenius_rat :
    ¬ Nonempty (ofFrobenius ℚ ℚ LinearMap.id (bijective_mul_compr₂_id ℚ) ≅
      ofFrobenius ℚ ℚ ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
        (bijective_mul_compr₂_smul_id 2 two_ne_zero)) :=
  not_nonempty_iso_ofFrobenius_two_smul_id _ _

/-- The values of the sphere in these two theories of the rationals are `1` and `2`. -/
theorem circleCounit_circleUnit_ofFrobenius_rat :
    (ofFrobenius ℚ ℚ LinearMap.id (bijective_mul_compr₂_id ℚ)).circleCounit
        ((ofFrobenius ℚ ℚ LinearMap.id (bijective_mul_compr₂_id ℚ)).circleUnit 1) = 1 ∧
      (ofFrobenius ℚ ℚ ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
        (bijective_mul_compr₂_smul_id 2 two_ne_zero)).circleCounit
        ((ofFrobenius ℚ ℚ ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
          (bijective_mul_compr₂_smul_id 2 two_ne_zero)).circleUnit 1) = 2 := by
  refine ⟨(circleCounit_circleUnit_ofFrobenius _).trans rfl,
    (circleCounit_circleUnit_ofFrobenius _).trans ?_⟩
  simp

/-- The trace on the truncated polynomial algebra `k[X]/(X³)` that reads off the coefficient of
`X²`. -/
noncomputable def truncatedTrace (k : Type u) [CommRing k] :
    AdjoinRoot (Polynomial.X ^ 3 : Polynomial k) →ₗ[k] k :=
  -Frobenius.truncatedForm k

/-- The truncated polynomial algebra `k[X]/(X³)` is a finitely generated projective module, and
the pairing `(a, b) ↦ Tr (a b)` of the coefficient of `X²` identifies it with its dual. -/
theorem bijective_truncatedTrace (k : Type u) [CommRing k] :
    Module.Finite k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)) ∧
      Module.Projective k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)) ∧
      Function.Bijective ((LinearMap.mul k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))).compr₂
        (truncatedTrace k)) := by
  let _ := Frobenius.truncatedCoalgebra k
  have : FrobeniusAlgebra k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  obtain ⟨h₁, h₂, h₃⟩ :=
    bijective_of_frobeniusAlgebra k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))
  refine ⟨h₁, h₂, ?_⟩
  have e : (LinearMap.mul k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))).compr₂
      (truncatedTrace k) = -(LinearMap.mul k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))).compr₂
        (Frobenius.truncatedForm k) := by
    ext a b
    simp [truncatedTrace]
  rw [e]
  exact (Equiv.neg _).bijective.comp h₃

/-- The theory of the truncated polynomial algebra `A = k[X]/(X³)` over a commutative ring `k`
with the coefficient of `X²` as trace; its three hypotheses are the theorem above. -/
noncomputable def truncatedTheory (k : Type u) [CommRing k] : TQFT 1 (ModuleCat.{u} k) :=
  @ofFrobenius k _ (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)) _ _
    (bijective_truncatedTrace k).1 (bijective_truncatedTrace k).2.1 (truncatedTrace k)
    (bijective_truncatedTrace k).2.2

/-- Example.  The value of the theory of `A = k[X]/(X³)` on the circle is `A`; the pair of pants
is the multiplication and the disc the unit of `A`; the reversed disc sends `1` and `X` to `0`
and `X²` to `1`; the sphere has the value `0`, the torus the value `3`, the rank of `A`, and
every closed surface of genus `g ≥ 2` the value `0`. -/
theorem exists_linearEquiv_truncatedTheory (k : Type u) [CommRing k] :
    ∃ φ : (truncatedTheory k).obj circle ≃ₗ[k] AdjoinRoot (Polynomial.X ^ 3 : Polynomial k),
      (∀ x y, φ ((truncatedTheory k).circleMul (x ⊗ₜ[k] y)) = φ x * φ y) ∧
      φ ((truncatedTheory k).circleUnit 1) = 1 ∧
      (truncatedTheory k).circleCounit (φ.symm 1) = 0 ∧
      (truncatedTheory k).circleCounit (φ.symm (AdjoinRoot.root _)) = 0 ∧
      (truncatedTheory k).circleCounit (φ.symm (AdjoinRoot.root _ ^ 2)) = 1 ∧
      (truncatedTheory k).circleCounit ((truncatedTheory k).circleUnit 1) = 0 ∧
      (truncatedTheory k).circleCounit ((truncatedTheory k).circleMul
        ((truncatedTheory k).circleComul ((truncatedTheory k).circleUnit 1))) = 3 ∧
      ∀ g : ℕ, 2 ≤ g →
        (truncatedTheory k).circleCounit
          ((((truncatedTheory k).circleMul ∘ₗ (truncatedTheory k).circleComul) ^ g)
            ((truncatedTheory k).circleUnit 1)) = 0 := by
  have := (bijective_truncatedTrace k).1
  have := (bijective_truncatedTrace k).2.1
  have h := (bijective_truncatedTrace k).2.2
  unfold truncatedTheory
  obtain ⟨φ, h₁, h₂, h₃⟩ := hasCircleAlgebra_ofFrobenius h
  have hg := circleCounit_handle_pow_ofFrobenius h Finset.univ (Frobenius.truncatedLeft k)
    (fun i => -Frobenius.truncatedRight k i) (fun a => by
      simpa [truncatedTrace] using Frobenius.truncated_left k a)
  have hsum : ∑ i : Fin 3, Frobenius.truncatedLeft k i * -Frobenius.truncatedRight k i =
      3 * AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial k) ^ 2 := by
    simp [Fin.sum_univ_three, Frobenius.truncatedLeft, Frobenius.truncatedRight]
    ring
  rw [hsum] at hg
  have hsq : (3 * AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial k) ^ 2) ^ 2 = 0 := by
    rw [mul_pow, ← pow_mul, Frobenius.truncated_root_pow_eq_zero k (by norm_num), mul_zero]
  have t1 : truncatedTrace k 1 = 0 := by
    simp [truncatedTrace, Frobenius.truncatedForm_one]
  have t2 : truncatedTrace k (AdjoinRoot.root _) = 0 := by
    simp [truncatedTrace, Frobenius.truncatedForm_root]
  have t3 : truncatedTrace k (AdjoinRoot.root _ ^ 2) = 1 := by
    simp [truncatedTrace, Frobenius.truncatedForm_root_sq]
  refine ⟨φ, h₁, h₂, ?_, ?_, ?_, ?_, ?_, fun g hg2 => ?_⟩
  · rw [h₃, LinearEquiv.apply_symm_apply, t1]
  · rw [h₃, LinearEquiv.apply_symm_apply, t2]
  · rw [h₃, LinearEquiv.apply_symm_apply, t3]
  · exact (circleCounit_circleUnit_ofFrobenius h).trans t1
  · have h1 := hg 1
    rw [pow_one, pow_one] at h1
    refine h1.trans ?_
    have e3 : (3 : AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)) * AdjoinRoot.root _ ^ 2 =
        (3 : k) • AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial k) ^ 2 := by
      rw [Algebra.smul_def, map_ofNat]
    rw [e3, map_smul, t3, smul_eq_mul, mul_one]
  · refine (hg g).trans ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hg2
    rw [pow_add, hsq, zero_mul, map_zero]

end BordismB.FrobeniusTheorySanity
