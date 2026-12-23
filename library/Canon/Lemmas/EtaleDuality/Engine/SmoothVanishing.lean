import Canon.Lemmas.EtaleDuality.Engine.Vanishing
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.Smooth
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence
import Canon.Lemmas.StatementNotions.EtaleCohomology.RestrictScalars

/-!
# Higher direct images along the fibres of smooth morphisms

Let `A'` be a smooth algebra over `A`, and `Ω` a separably closed field over `A`. A strict
localisation of `A'` and the one of `A` below it have the same torsion cohomology after base change
to `Ω`. So the sheaf of the maps to the units has no higher direct images along
`Spec (A' ⊗ Ω) ⟶ Spec A'`.

## Main results

* `EtaleDuality.isTorsionEquiv_map_tensorProduct`: smooth base change for strict localisations.
* `EtaleDuality.isPushAcyclic_unitSheaf_of_smooth`: the vanishing of higher direct images.
-/

universe u v

open AlgebraicGeometry TensorProduct CategoryTheory StatementNotions StatementNotions.EtaleCohomology
open ComparisonTheorems.GeometricCanonicalBasis

namespace EtaleDuality

/-- A filtered colimit of étale algebras over a field is integral. -/
theorem isIntegral_of_ind_etaleAlgebras {K D : Type u} [Field K] [CommRing D] [Algebra K D]
    (hD : ObjectProperty.ind.{u} (etaleAlgebras K) (.of K D)) : Algebra.IsIntegral K D := by
  refine ⟨fun d ↦ ?_⟩
  obtain ⟨E, _, _, _, φ, y, hy, -⟩ := exists_etale_aeval_eq_zero hD (x := fun _ : Unit ↦ d)
    (p := 0) (map_zero _)
  have : Module.Finite K E := Algebra.FormallyUnramified.finite_of_free K E
  rw [← hy ()]
  exact (Algebra.IsIntegral.isIntegral (R := K) (y ())).map φ

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The base change of a strict localisation to a separably closed field has étale sections. -/
theorem hasEtaleSections_tensorProduct {A B : Type u} (Ω : Type u) [CommRing A] [CommRing B]
    [Field Ω] [IsSepClosed Ω] [Algebra A B] [Algebra A Ω] (hB : IsStrictLocalization A B) :
    HasEtaleSections (B ⊗[A] Ω) := by
  have := isIntegral_of_ind_etaleAlgebras (ind_etaleAlgebras_tensorProduct Ω hB.ind_etaleAlgebras)
  have : Algebra.IsIntegral Ω (B ⊗[A] Ω) :=
    .of_surjective (Algebra.TensorProduct.commRight A Ω B).toAlgHom
      (Algebra.TensorProduct.commRight A Ω B).surjective
  exact HasEtaleSections.of_isIntegral Ω (B ⊗[A] Ω)

/-- Restriction of scalars does not change the vanishing of torsion cohomology. -/
theorem isTorsionAcyclic_restrictScalars {k R E : Type u} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing E] [i : Algebra k E] [Algebra R E] [IsScalarTower k R E] {J : FlasqueComplex.{u, v} k}
    {N : ℕ} (h : J.IsTorsionAcyclic N E) : (J.restrictScalars R).IsTorsionAcyclic N E := by
  have hi : ((algebraMap R E).comp (algebraMap k R)).toAlgebra = i :=
    Algebra.algebra_ext _ _ fun r ↦ (IsScalarTower.algebraMap_apply k R E r).symm
  subst hi
  exact h

variable {k : Type u} [Field k] [IsAlgClosed k] {A A' B : Type u} [CommRing A] [CommRing A']
  [CommRing B] [Algebra k A] [Algebra A A'] [Algebra.Smooth A A'] [Algebra A B] [Algebra A' B]
  [IsScalarTower A A' B] [Algebra k B] [IsScalarTower k A B]

section Torsion

variable (J : UnitsResolution.{u, v} k) {N : ℕ} (hN : (N : k) ≠ 0)

include hN

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- **Smooth base change** for strict localisations. Let `S → B` be a local homomorphism from a
strict localisation of `A` to one of a smooth algebra `A'` over `A`. Then `S ⊗ C` and `B ⊗ C` have
the same torsion cohomology, for every algebra `C` over `A`. -/
theorem isTorsionEquiv_map_tensorProduct {S : Type u} (C : Type u) [CommRing S] [CommRing C]
    [Algebra A S] [Algebra S B] [IsScalarTower A S B] [Algebra A C] [Algebra k S]
    [IsScalarTower k A S] (hS : IsStrictLocalization A S) (hB : IsStrictLocalization A' B)
    [IsLocalHom (algebraMap S B)] :
    J.IsTorsionEquiv N ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom A S B)
      (.id A C)).restrictScalars k : S ⊗[A] C →ₐ[k] B ⊗[A] C) := by
  have := hS.isLocalRing
  have := hS.hasEtaleSections
  have := weaklyEtale_of_ind_etaleAlgebras hS.ind_etaleAlgebras
  have := hB.isLocalRing
  have := hB.hasEtaleSections
  have := weaklyEtale_of_ind_etaleAlgebras hB.ind_etaleAlgebras
  let R := S ⊗[A] A'
  let f : R →ₐ[S] B :=
    Algebra.TensorProduct.lift (Algebra.ofId S B) (IsScalarTower.toAlgHom A A' B) fun _ _ ↦ .all _ _
  let : Algebra R B := f.toRingHom.toAlgebra
  have : IsScalarTower S R B := .of_algebraMap_eq fun l ↦ (f.commutes l).symm
  have : IsScalarTower A' R B := .of_algebraMap_eq fun r ↦
    ((Algebra.TensorProduct.lift_tmul ..).trans (by simp)).symm
  have : Algebra.WeaklyEtale A' R :=
    weaklyEtale_of_algEquiv (Algebra.TensorProduct.commRight A A' S)
  have : Algebra.WeaklyEtale R B := weaklyEtale_of_isScalarTower A' R B
  have : IsScalarTower k S B := .to₁₃₄ k A S B
  let e : (S ⊗[A] C) ⊗[S] B ≃ₐ[S] B ⊗[A] C :=
    (Algebra.TensorProduct.comm S (S ⊗[A] C) B).trans
      (Algebra.TensorProduct.cancelBaseChange A S S B C)
  convert (FlasqueComplex.isTorsionEquiv_algEquiv (e.restrictScalars k)).comp
    (isTorsionEquiv_includeLeft_of_isLocalHom J hN (S ⊗[A] C) R B) using 1
  refine AlgHom.ext fun x ↦ ?_
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s c => simp [e, Algebra.algebraMap_eq_smul_one]

/-- The base change of a strict localisation of a smooth algebra to a separably closed field has no
torsion cohomology. -/
theorem isTorsionAcyclic_tensorProduct (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra A Ω]
    (hB : IsStrictLocalization A' B) : J.IsTorsionAcyclic N (B ⊗[A] Ω) := by
  have := hB.isLocalRing
  have := hB.hasEtaleSections
  obtain ⟨S, _, _, _, _, hS, _⟩ := exists_isStrictLocalization_isLocalHom A B
  let : Algebra k S := ((algebraMap A S).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A S := .of_algebraMap_eq' rfl
  have := hasEtaleSections_tensorProduct Ω hS
  have h := J.isTorsionAcyclic_of_hasEtaleSections (N := N) (R := S ⊗[A] Ω)
    (fun h ↦ hN (by rw [h, Nat.cast_zero])) (by simpa using hN.isUnit.map (algebraMap k (S ⊗[A] Ω)))
  exact fun n x hNx hx ↦
    (isTorsionEquiv_map_tensorProduct J hN Ω hS hB).isTorsionBoundary (h n) hNx hx

end Torsion

omit [Algebra k B] [IsScalarTower k A B] [CommRing B] [Algebra A B] [Algebra A' B]
  [IsScalarTower A A' B] in
/-- The sheaf of the maps to the units has no higher direct images along the base change of a
geometric point by a smooth morphism. -/
theorem isPushAcyclic_unitSheaf_of_smooth {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (κ : Type u)
    [CommRing κ] [Finite κ] [Algebra (ZMod ℓ) κ] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra A Ω] :
    IsPushAcyclic (EtaleSheaf.pull κ (specMap A' (A' ⊗[A] Ω))) (affineFreeSheaves κ _) 0
      (unitSheaf κ (Spec (.of (A' ⊗[A] Ω)))) := by
  obtain ⟨J⟩ := exists_unitsResolution k
  let : Algebra k A' := ((algebraMap A A').comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A A' := .of_algebraMap_eq' rfl
  refine isPushAcyclic_unitSheaf κ (by simpa using hℓ.isUnit.map (algebraMap k A'))
    (J.restrictScalars A') fun n B _ _ hB ↦ ?_
  let : Algebra A B := ((algebraMap A' B).comp (algebraMap A A')).toAlgebra
  have : IsScalarTower A A' B := .of_algebraMap_eq' rfl
  let : Algebra k B := ((algebraMap A' B).comp (algebraMap k A')).toAlgebra
  have : IsScalarTower k A' B := .of_algebraMap_eq' rfl
  have : IsScalarTower k A B := .of_algebraMap_eq' rfl
  have h := isTorsionAcyclic_tensorProduct (A := A) J hℓ Ω hB
  let e := (Algebra.TensorProduct.cancelBaseChange A A' B B Ω).symm.restrictScalars k
  exact isTorsionAcyclic_restrictScalars (fun n x hNx hx ↦
    (FlasqueComplex.isTorsionEquiv_algEquiv e).isTorsionBoundary (h n) hNx hx) n

end EtaleDuality
