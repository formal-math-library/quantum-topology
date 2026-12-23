import Canon.ClassicalLanglands.BunDeformation
import Canon.ClassicalLanglands.CoherentCohomology
import Canon.ClassicalLanglands.Curve
import Canon.RingTheory.HopfAlgebra.Radical
import Canon.StatementNotions.AdjointSectionBracket
import Canon.StatementNotions.InfinitesimalLie
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The stack of bundles on a curve

The stack of `G`-bundles on a smooth projective connected curve, for a connected reductive group
`G`, is a smooth algebraic stack with affine diagonal, whose infinitesimal automorphisms and
first-order deformations at a point are the cohomology of the adjoint bundle.
-/

universe w₁ w₂ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct

namespace ClassicalLanglands

/-- Let `G = Spec H` be a connected reductive group over an algebraically closed field `k` of
characteristic zero and `X` a smooth projective connected curve over `k` of genus
`g = dim H¹(X, O_X)`. The category of `G`-torsors on the schemes `X × S` over `k`-schemes `S`
(for this smooth group, the torsors that are locally trivial in the étale topology), with their
isomorphisms, is an algebraic stack, locally of finite type over `k`, with affine diagonal,
smooth of dimension `(g - 1) dim G` at every point. At the point of a torsor `E` on `X` the
global sections of `ad E` are the Lie algebra of the automorphism group, through
`s ↦ (p ↦ p (1 + ε s(p)))`: this is a bijection that carries sums, multiples by scalars and
brackets to those of the Lie algebra of the automorphism group. The classes of deformations over `k ⊕ M` are, naturally in the
finite-dimensional space `M`, `M ⊗ H¹(X, ad E)`, so that those over the dual numbers form the
vector space `H¹(X, ad E)`.

Catalogue: qt-thm-w-gl-bun-g-is-a-smooth-algebraic-stack
First proved or stated (we believe): Behrend (1991), The Lefschetz trace formula for the moduli stack of principal bundles.
See more: beilinson-drinfeld-hitchin p.15 -/
theorem bunG_isSmooth_algebraicStack {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k (A := H)) [ConnectedSpace (PrimeSpectrum H)]
    [HasDerivedCategory.{w₁} X.left.Modules]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} (CommRingCat.of k))] :
    let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
    let p := Bun.toBase (C := X) (G := G)
    let g := Module.finrank k
      (Scheme.Modules.cohomologyModule X.hom (SheafOfModules.unit X.left.ringCatSheaf) 1)
    p.IsAlgebraicStack ∧ p.IsLocallyOfFiniteType ∧ p.HasSchematicDiagonal @IsAffineHom ∧
      p.IsSmoothOfDimension (((g : ℤ) - 1) * Module.finrank k (HopfAlgebra.PointDerivation k H)) ∧
      ∀ E : SchemeTorsor G X,
        Nonempty (TrivialDeformation (M := k) p (Bun.ofTorsor E)) ∧
        (∀ t : TrivialDeformation (M := k) p (Bun.ofTorsor E),
          ∃ e : Γ(E.adjointBundle, ⊤) ≃ t.toDeformation.infinitesimalAut,
            (∀ s, (e s).1.hom.map.hom = Bun.translateBySection t s) ∧
              (∀ s s', e (s + s') = e s * e s') ∧
              (∀ (a : k) s, StatementNotions.IsInfinitesimalSMul t a (e s)
                (e (X.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a) • s))) ∧
              ∀ s s' s'', StatementNotions.IsInfinitesimalBracket t (e s) (e s') (e s'') ↔
                s'' = StatementNotions.adjointSectionBracket E s s') ∧
        ∃ e : (n : ℕ) → DeformationClass (Fin n → k) p (Bun.ofTorsor E) ≃
            (Fin n → k) ⊗[k] Scheme.Modules.cohomologyModule X.hom E.adjointBundle 1,
          ∀ (n m : ℕ) (f : (Fin n → k) →ₗ[k] (Fin m → k))
            (d : Deformation (M := Fin n → k) p (Bun.ofTorsor E))
            (d' : Deformation (M := Fin m → k) p (Bun.ofTorsor E)),
            d'.IsPullback f d → e m d'.class = f.rTensor _ (e n d.class) := sorry

end ClassicalLanglands
