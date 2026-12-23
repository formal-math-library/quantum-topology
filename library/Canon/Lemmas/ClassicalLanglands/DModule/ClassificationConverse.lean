/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionModel
import Canon.Lemmas.ClassicalLanglands.DModule.IntermediatePair
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleHolonomicExtension

/-!
# Every simple holonomic D-module is an intermediate extension

Suppose that to every simple connection `L` on an affinely embedded smooth connected subscheme
there is attached a pair `j_! L`, `j_* L` with the properties of an extension pair, and that for a
closed subscheme `Z` of an affine open cut out by coordinates the sections of `j_* L` on the open
are supported on `Z` with the global sections of `L` as kernel of the coordinates. Then every
simple holonomic module is the image of such a natural map.

## Main results

* `ClassicalLanglands.exists_isExtensionMap_iso_image_of_isSimpleDModule`
-/

universe w u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing

/-- Modules with semilinear bijections to the same module are isomorphic. -/
theorem nonempty_linearEquiv_of_semilinear {R M N E P : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] [SMul E P] (σ : R → E)
    (η : M ≃+ P) (hη : ∀ (a : R) x, η (a • x) = σ a • η x) (ε : N ≃+ P)
    (hε : ∀ (a : R) x, ε (a • x) = σ a • ε x) : Nonempty (M ≃ₗ[R] N) :=
  ⟨{ η.trans ε.symm with
     map_smul' := fun a x => ε.injective (by
       change ε (ε.symm (η (a • x))) = ε (a • ε.symm (η x))
       rw [ε.apply_symm_apply, hε, ε.apply_symm_apply, hη]) }⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [IsSeparated X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Every simple holonomic module arises.** -/
theorem exists_isExtensionMap_iso_image_of_isSimpleDModule
    (hdeg : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule M →
      ∀ n : ℤ, n ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))))
    (hfaith : ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ N),
      IsHolonomicDModule M → IsHolonomicDModule N →
        (duality X).map ((DerivedCategory.singleFunctor _ 0).map g).op = 0 → g = 0)
    (A B : ∀ {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom], (Z ⟶ X) →
      SheafOfModules.{u} (differentialOperatorSheaf Z) →
        SheafOfModules.{u} (differentialOperatorSheaf X))
    (hpair : ∀ {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [ConnectedSpace Z.left]
      (j : Z ⟶ X) [IsImmersion j.left] [IsAffineHom j.left]
      (L : SheafOfModules.{u} (differentialOperatorSheaf Z)),
      IsIntegrableConnection L → IsSimpleDModule L → IsExtensionPair j (A j L) (B j L))
    (hmodel : ∀ {U : X.left.Opens} (hU : IsAffineOpen U) {r d : ℕ}
      (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)) [c.subspaceIdeal.IsPrime]
      [Smooth (quotientScheme X c.subspaceIdeal).hom]
      (L : SheafOfModules.{u} (differentialOperatorSheaf (quotientScheme X c.subspaceIdeal))),
      IsIntegrableConnection L → IsSimpleDModule L →
        letI := sectionsOperatorsModule hU (c.reindex finSumFinEquiv)
          (B (quotientImmersion X hU c.subspaceIdeal) L)
        c.slice.IsTorsion (dSections (B (quotientImmersion X hU c.subspaceIdeal) L) U) ∧
          ∃ ε : c.slice.kernel (dSections (B (quotientImmersion X hU c.subspaceIdeal) L) U) ≃+
              dSections L ⊤,
            ∀ (P : differentialOperators k (Γ(X.left, U) ⧸ c.subspaceIdeal)) (x),
              ε (P • x) = quotientOperatorsEquiv X c.subspaceIdeal c.quotient P • ε x)
    {S : SheafOfModules.{u} (differentialOperatorSheaf X)} (hS : IsHolonomicDModule S)
    (hSs : IsSimpleDModule S) :
    ∃ (Z : Over (Spec (CommRingCat.of k))) (_ : Smooth Z.hom) (j : Z ⟶ X)
      (L : SheafOfModules.{u} (differentialOperatorSheaf Z)) (φ : A j L ⟶ B j L),
      ConnectedSpace Z.left ∧ IsImmersion j.left ∧ IsAffineHom j.left ∧
        IsIntegrableConnection L ∧ IsSimpleDModule L ∧ IsExtensionMap j φ ∧
          Nonempty (S ≅ image φ) := by
  obtain ⟨U, hU, r, d, c, hJ, hsm, hnt, htor, hfin, hfree, hsimple⟩ :=
    exists_chart_of_isSimpleDModule hSs hS
  let := sectionsOperatorsModule hU (c.reindex finSumFinEquiv) S
  have := smooth_quotientScheme X c.subspaceIdeal hsm
  obtain ⟨L, hL, hLs, η, hη⟩ := exists_isIntegrableConnection_quotientScheme X c.subspaceIdeal hsm
    c.quotient (c.slice.kernel (dSections S U)) hfin hfree
  replace hLs : IsSimpleDModule L := hLs hsimple
  let j := quotientImmersion X hU c.subspaceIdeal
  have hp : IsExtensionPair j (A j L) (B j L) := hpair j L hL hLs
  let := sectionsOperatorsModule hU (c.reindex finSumFinEquiv) (B j L)
  obtain ⟨htor', ε, hε⟩ := hmodel hU c L hL hLs
  obtain ⟨φ, hφ⟩ := hp.exists_isExtensionMap
  let φ' : (⟨A j L, hp.holonomic.1.1⟩ : DModule X) ⟶ ⟨B j L, hp.quasicoherent⟩ :=
    ObjectProperty.homMk φ
  have : Simple (image φ') := hp.simple_image hdeg hfaith hφ
  have hB : ∀ V : X.left.Opens, Function.Bijective
      ((B j L).val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := fun V =>
    hp.bijective_restriction inf_le_left fun x hx =>
      ⟨hx.1, ((range_quotientImmersion X hU c.subspaceIdeal).subset hx.2).2⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_of_semilinear
    (quotientOperatorsEquiv X c.subspaceIdeal c.quotient) η hη ε hε
  obtain ⟨i⟩ := IsExtensionMap.nonempty_iso_image_of_kernel
    (A := ⟨A j L, hp.holonomic.1.1⟩) (B := ⟨B j L, hp.quasicoherent⟩) (φ := φ') hφ hU
    (disjoint_boundary_quotientImmersion X hU c.subspaceIdeal) hB hSs c htor htor' e
  exact ⟨_, ‹_›, j, L, φ, inferInstance, inferInstance, inferInstance, hL, hLs, hφ, ⟨i⟩⟩

end ClassicalLanglands
