import Canon.ClassicalLanglands.DeRhamFourier.Statements
import Canon.Lemmas.ClassicalLanglands.Fourier.AbelianFourier
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.Existence

/-!
# Proof of the Fourier transform for D-modules on an abelian variety

## Main results

* `ClassicalLanglands.deRhamFourier_abelianVariety_proved`: the theorem.
-/

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
  DerivedGeometry

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

-- The lemmas bring further instances into scope; these keep the type that of the statement.
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver SemilatticeInf.toPartialOrder
  Lattice.toSemilatticeInf instLatticeInt TopologicalSpace.Opens.instPartialOrder
  instContainsZeroSheafOfModulesOpensCarrierCarrierCommRingCatLeftSchemeDifferentialOperatorSheafIsQuasicoherentDModule

/-- **The Fourier transform for D-modules on an abelian variety.**

Route: the dual with its Poincaré bundle is `exists_isDualAbelianVariety`; the moduli scheme of
line bundles with connection, its group law and the forgetful map are
`exists_connectionModuli_representableBy`, by representing the commuting derivatives along an
invariant frame over the dual. The equivalence is Laumon's proof of his theorem 3.2.1 at the
level of complexes (`exists_fourierEquivalence_connectionModuli`): the de Rham transform is
computed by a finite Čech cover (`exists_quasiIso_cechTransformQc`), on induced modules it is the
inverse image of Mukai's transform (`quasiIso_mate_transformSquare`,
`quasiIso_transformSquare_induced`), induced modules
(`triangulatedGenerates_induced_abelianVariety`) and inverse images
(`triangulatedGenerates_qcPullback_point`) generate, so Mukai's equivalence
(`exists_integralFunctors_poincare`) gives the result (`isEquivalence_descend_of_induced`).
Departure: instead of composing with a quasi-inverse transform, full faithfulness and essential
surjectivity are read from the square with Mukai's equivalence. -/
theorem deRhamFourier_abelianVariety_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (A : Over (Spec (CommRingCat.of k))) [GrpObj A] [IsAbelianVariety A] (g : ℕ)
    (hg : topologicalKrullDim A.left = g) :
    ∃ (B : Over (Spec (CommRingCat.of k))) (_ : GrpObj B) (Pd : RigidifiedLineBundle η[A] B)
      (S : Over (Spec (CommRingCat.of k))) (_ : GrpObj S) (P : ConnectionLineBundle A S)
      (π : S ⟶ B),
      IsDualAbelianVariety A B Pd ∧ Pd.IsTensorLaw ∧ IsAbelianVariety B ∧
      P.IsUniversal ∧ P.IsTensorLaw ∧
      IsCommMonObj S ∧ SmoothOfRelativeDimension (2 * g) S.hom ∧ ConnectedSpace S.left ∧
      IsMonHom π ∧ Flat π.left ∧ Surjective π.left ∧
      P.IsForgetfulMap Pd π ∧ P.HasOneFormKernel π ∧
      ∃ (D Dq D' : SSet.{u + 1}) (L : nerve (CochainComplex (DModule A) ℤ) ⟶ D)
        (Lq : nerve (CochainComplex
          (ObjectProperty.FullSubcategory fun F : S.left.Modules => F.IsQuasicoherent) ℤ) ⟶ Dq)
        (L' : nerve (CochainComplex S.left.Modules ℤ) ⟶ D') (incl : Dq ⟶ D') (Φ : D ⟶ Dq),
        IsDerivedCategoryOfDModules A L ∧ IsDerivedCategoryOfQuasicoherent S.left Lq L' incl ∧
        P.connection.IsDerivedTransform g L L' (Φ ≫ incl) ∧ InfinityCat.IsEquivalence Φ ∧
        ∀ Q : A.left.Modules, Q.IsQuasicoherent →
          ∃ (M : A.left.Modules) (N : DModule A),
            Nonempty (Scheme.Modules.tensorObj M ((relativeForms (𝟙 A) g).obj
              (SheafOfModules.unit A.left.ringCatSheaf)) ≅ Q) ∧
            IsInducedDModule M N ∧
            IsPullbackOfDerivedPushforward (snd A B).left π.left
              (Scheme.Modules.tensorObj ((Scheme.Modules.pullback (fst A B).left).obj Q)
                Pd.bundle.1) L'
              ((Φ ≫ incl).app _ (L.app _ (nerveEquiv.symm
                ((HomologicalComplex.single (DModule A) (ComplexShape.up ℤ) 0).obj N)))) := by
  obtain ⟨B, iB, Pd, hPd, hlaw, hB, -⟩ := exists_isDualAbelianVariety (A := A) hg
  have := hB
  have := IsAbelianVariety.smooth A
  have : IsCommMonObj A := IsAbelianVariety.isCommMonObj A
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  obtain ⟨V, iS, P, e, φ₀, hP, hPlaw, hcomm, hdim, hconn, hmon, hflat, hsurj, haff, hsm, hforget,
    hker, -, hpoint⟩ := exists_connectionModuli_representableBy F hg hPd hlaw
  have := hflat
  have := haff
  have : Smooth ((Over.map B.hom).obj V).hom := SmoothOfRelativeDimension.smooth (2 * g) _
  obtain rfl : F.rank = g := InvariantFrame.rank_eq F hg
  exact ⟨B, iB, Pd, _, iS, P, point V, hPd, hlaw, hB, hP, hPlaw, hcomm, hdim, hconn, hmon, hflat,
    hsurj, hforget, hker,
    exists_fourierEquivalence_connectionModuli F hg hPd hlaw P e φ₀ hpoint⟩

end ClassicalLanglands
