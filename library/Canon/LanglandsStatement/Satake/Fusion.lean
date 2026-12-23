import Canon.LanglandsStatement.Satake.Fusion.Sheaf
import Canon.Lemmas.LanglandsSatake.Torus.FusionSheaf

/-!
# The commutativity constraint of fusion for a torus

Let `X` be a smooth connected curve.  Over the pairs of equal points of `X` the fusion product of
two objects `A` and `B` of the Satake category of a torus is their convolution, and there the
exchange of the factors of the fusion product is an isomorphism of `A ⋆ B` with `B ⋆ A`.  This is
the commutativity constraint given by fusion.

## Main definitions

* `LanglandsStatement.IsTorusFusion`: the isomorphisms given by fusion.
* `LanglandsStatement.fusionConstraint`: the commutativity constraint given by a curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace LanglandsStatement

open LanglandsSatake.Torus

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]

/-- Isomorphisms `c` of `A ⋆ B` with `B ⋆ A`, for the convolution on the Satake category of a torus,
are the commutativity constraint **given by fusion** over `X²`.  For every smooth connected curve
`X` the exchange `v ⊗ w ↦ w ⊗ v` of the factors of the fusion product over the pairs of different
points extends to the pairs of equal points, where the fusion product is the convolution, and there
it is `c`.  On cohomology `c` is the exchange of the factors of `H^*(A) ⊗ H^*(B) ≅ H^*(A ⋆ B)`.

See more: zhu-intro-affine-grassmannians p.74
Convention: on each section the fusion product is the trivial flat bundle on the tensor product of stalks and its maps are given on horizontal sections; the intermediate extension is not formed, instead the swap must extend horizontally over the diagonal. No sign: `H^*` has degree 0. It tests if `c` is `c′`. The fusion product and the exchange are read on the rational points of `Gr_{T,X²}` alone, as `k` is algebraically closed; flat bundles over `k` stand for the source's `ℓ`-adic sheaves, and `k` may have any characteristic, though D-modules are meant in characteristic 0. -/
def IsTorusFusion [Module.Free ℤ M] [Module.Finite ℤ M]
    (c : ∀ A B : TorusSatakeCat k M, convolve A B ≅ convolve B A) : Prop :=
  ∀ A B : TorusSatakeCat k M,
    (∀ (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
      [ConnectedSpace X.left] (f : PairPoint M X → pairCohomology A B) (V : Set (PairPoint M X)),
      IsFusionProductSection A B f V →
        ∃ g : PairPoint M X → pairCohomology B A,
          IsFusionProductSection B A g (PairPoint.exchange ⁻¹' V) ∧
          ∀ y ∈ PairPoint.exchange ⁻¹' V,
            (y.coordinate false ≠ y.coordinate true → g y = exchangeFactors A B (f y.exchange)) ∧
            (y.coordinate false = y.coordinate true → pairToConvolution B A (g y) =
              (TorusSatakeCat.deRhamCohomology.map (c A B).hom).hom
                (pairToConvolution A B (f y.exchange)))) ∧
    (TorusSatakeCat.deRhamCohomology.map (c A B).hom).hom ∘ₗ pairToConvolution A B =
      pairToConvolution B A ∘ₗ exchangeFactors A B

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The **commutativity constraint** `A ⋆ B ≅ B ⋆ A` given by fusion over `X²`, for the convolution
on the Satake category of a torus.  It is the exchange of the factors of the fusion product,
restricted to the pairs of equal points of the curve.  There the values of the sections of the
fusion product of `A` and `B` lie in the stalks of `A ⋆ B`, and exactly one isomorphism of `A ⋆ B`
with `B ⋆ A` takes them to the values of the exchanged sections.

See more: zhu-intro-affine-grassmannians p.74
Convention: the stalks of `A ⋆ B` are compared inside its cohomology, which is `H^*(A) ⊗ H^*(B)`. -/
def fusionConstraint (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] [ConnectedSpace X.left] (A B : TorusSatakeCat k M) :
    convolve A B ≅ convolve B A :=
  have h : ∃! c : convolve A B ≅ convolve B A, ∀ (V : Opens (PairPoint M X))
      (s : (fusionProduct X A B).obj.obj (op ((Opens.map (exchangePoints M X)).obj V)))
      (y : (Opens.map (exchangePoints M X)).obj V), y.1.coordinate false = y.1.coordinate true →
        (TorusSatakeCat.deRhamCohomology.map c.hom).hom (pairToConvolution A B (fusionValue s y)) =
          pairToConvolution B A (fusionValue
            ((fusionProductExchange X A B).hom.hom.app (op V) s) ⟨y.1.exchange, y.2⟩) :=
    existsUnique_of_exists_of_unique
      ((exists_map_comp_pairToConvolution A B).imp fun _ hc _ s y _ =>
        (LinearMap.congr_fun hc (fusionValue s y)).trans
          (congrArg (pairToConvolution B A) (fusionValue_exchange s y).symm))
      fun _ _ hc hc' => eq_of_map_eq_exchangeFactors X fun v y hy =>
        (hc ⊤ ⟨_, filter_mem_fusionSections v _⟩ ⟨y, trivial⟩ hy).trans
          (hc' ⊤ ⟨_, filter_mem_fusionSections v _⟩ ⟨y, trivial⟩ hy).symm
  h.exists.choose

end LanglandsStatement

end
