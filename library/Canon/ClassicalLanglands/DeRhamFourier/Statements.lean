import Canon.ClassicalLanglands.ConnectionModuli
import Canon.ClassicalLanglands.DeRhamFourier
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Topology.KrullDimension

/-!
# The Fourier transform for D-modules on an abelian variety

For an abelian variety `A` with dual `B`, the moduli space `S` of rigidified line bundles with
integrable connection is an extension of `B` by the one-forms of `A`, the transform with the
universal family as kernel is an equivalence of derived categories, and on induced modules it is
the inverse image of the transform with the Poincaré bundle as kernel.
-/

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
  DerivedGeometry

namespace ClassicalLanglands

/-- Laumon–Rothstein: for an abelian variety `A` of dimension `g` over an algebraically closed
field of characteristic zero, with dual `B` and Poincaré bundle `Pd`, there is a universal
rigidified line bundle with integrable connection `P` over a scheme `S`. With the tensor product
as addition `S` is a smooth connected commutative group scheme of dimension `2g`, and forgetting
the connection is a flat surjective homomorphism to `B` whose kernel is the vector group of the
one-forms on `A`, through the connections `d + θ` on the trivial bundle. The transform
`M ↦ R q_* DR(p^* M ⊗ P)` is an equivalence from the derived infinity-category of left
`D_A`-modules that are quasi-coherent over `O_A` to that of quasi-coherent sheaves on `S`, and it
takes `D_A ⊗ (Q ⊗ ω⁻¹)`, for `Q` quasi-coherent, to the inverse image along `S ⟶ B` of the
derived pushforward of `p₁^* Q ⊗ Pd`.

The derived infinity-categories are localisations of complexes at the quasi-isomorphisms and
`incl` is induced by the inclusion of quasi-coherent sheaves in all modules, in whose derived
category the two transforms are compared. Derived pushforwards are computed by K-injective
resolutions, the inverse image along the flat `π` needs no deriving, `ω` is the sheaf of forms
of degree `g`, and the induced module is given by its universal property.

First proved or stated (we believe): Laumon (1996), Transformation de Fourier généralisée; Rothstein (1996), Sheaves with connection on abelian varieties.
See more: Laumon, Transformation de Fourier généralisée, 3.2.1
Catalogue: qt-thm-w-gl-fourier-transform-for-d-modules-on-abelian-varieties -/
theorem deRhamFourier_abelianVariety {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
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
                ((HomologicalComplex.single (DModule A) (ComplexShape.up ℤ) 0).obj N)))) := sorry

end ClassicalLanglands
