import Canon.LanglandsSatake.Convolution
import Canon.LanglandsSatake.ConvolutionPairing
import Canon.LanglandsSatake.DeltaSystem
import Canon.Lemmas.SatakeTheory.CohomologyNotions.StableColimit

/-!
# Convolution as a monoidal structure

The Satake category is monoidal for the convolution `A ⋆ B = m_! (A ⊠~ B)`, the direct image of
the twisted external product, with the constraints of the iterated twisted products.

## Main definitions

* `MatrixRealisation.ConvolutionStructure`: convolution as a monoidal structure.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory ClassicalLanglands DerivedGeometry
  LanglandsSatake

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient smooth_graphAmbient_prod SheafOfModules.hasExt
  HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- The convolution of a D-module at level `b` and one at level `a`, as a D-module on the affine
Grassmannian: its cohomology in degree zero, with the direct images at the levels above `b`. -/
def convolutionSystem (a b : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)) ⥤
        StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k) :=
  have (n : ℕ) : Nonempty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :=
    ⟨SheafOfModules.unit _⟩
  convolution ρ a b ⋙ (Functor.whiskeringRight _ _ _).obj (DerivedCategory.homologyFunctor _ 0 ⋙
    StableSystemCat.ofLevel k (fun n => pushforwardDModule (ρ.ambientInclusion n k)) b)

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **Convolution** as a monoidal structure on the Satake category: the tensor product of `A` and
`B` is their convolution product `A ⋆ B`, functorially, the unit is the delta module at the base
point, and the associativity constraint identifies `(A ⋆ B) ⋆ C` with `A ⋆ (B ⋆ C)`, both being the
direct image of the threefold twisted product.  For a connected reductive group, the source's case,
this is one monoidal structure: between any two convolution structures the identity is a monoidal
functor that respects convolution, in one way up to isomorphism
(`LanglandsStatement.MatrixRealisation.ConvolutionStructure.exists_unique_monoidal_identity`).  The
tensor product is `m_! (A ⊠~ B)`, naturally and so that this functor respects it
(`LanglandsStatement.MatrixRealisation.ConvolutionStructure.exists_isos_directImage_comp`), and the
associativity constraint is the composite of the isomorphisms of both bracketings with the direct
image `m_! (A ⊠~ B ⊠~ C)` of the threefold twisted product
(`LanglandsStatement.MatrixRealisation.ConvolutionStructure.exists_isos_threefoldConvolution`). A
monoidal structure is one of these exactly when the identity is a monoidal functor to it from a
given one
(`LanglandsStatement.MatrixRealisation.ConvolutionStructure.exists_eq_iff_nonempty_monoidal`).

Convention: perverse sheaves are read as holonomic D-modules on windows of a lattice model; `A ⋆ B` is formed at any two levels far apart, an isomorphism for each pair; the threefold twisted product is read on torsors of loops: `A ⋆ B` has a universal class to the lifts of `A`, `B` there, and composites agree. 

On the torsors of loops `A ⋆ B` has a universal class to the product of `A` and `B`, and the
associativity constraint is the one under which the composites of these classes for the two
bracketings agree on the threefold product.  What is left free in the isomorphisms of `A ⊗ B` with
`A ⋆ B` and in the classes, automorphisms of the functors at each two levels, does not change the
monoidal category, by the first of these theorems.  The source's group is connected and reductive;
for other affine groups the same conditions are a default.

See more: zhu-intro-affine-grassmannians p.58, zhu-intro-affine-grassmannians p.60 -/
structure ConvolutionStructure extends MonoidalCategory (ρ.SatakeCategory P) where
  /-- The unit is the delta module at the base point. -/
  unit : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P))
  /-- The map from `A ⊗ B` to the convolution product `A ⋆ B = m_! (A ⊠~ B)`, formed from the member
  of `A` at level `b` and that of `B` at level `a`. -/
  product : ∀ (A B : ρ.SatakeCategory P) (a b : ℕ), (A ⊗ B).obj ⟶
    ((ρ.convolutionSystem a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a)
  /-- The tensor product is the convolution product: at levels that are far apart the convolution
  lives in degree zero and the map is an isomorphism. -/
  isIso_product : ∀ A B : ρ.SatakeCategory P, ∃ n₀, ∀ a b, a ≥ n₀ → b ≥ a + n₀ →
    (DerivedCategory.singleFunctor _ 0).essImage
        (((convolution ρ a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a)) ∧
      IsIso (product A B a b)
  /-- The tensor product of maps is the convolution of maps. -/
  natural : ∀ {A A' B B' : ρ.SatakeCategory P} (f : A ⟶ A') (g : B ⟶ B')
    (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
    (gs : StableSystem.compatibleFamilies k B.obj B'.obj),
    StableSystem.Hom.mk fs = f.hom → StableSystem.Hom.mk gs = g.hom →
    ∃ n₀, ∀ a b, a ≥ n₀ → b ≥ a + n₀ →
      (f ⊗ₘ g).hom ≫ product A' B' a b =
        product A B a b ≫ ((ρ.convolutionSystem a b).map (fs.1 b)).app _ ≫
          ((ρ.convolutionSystem a b).obj _).map (gs.1 a)
  /-- The classes of the isomorphisms with the convolution, along the multiplication of loops. -/
  pairing : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n
  /-- A map that is the convolution `u ⋆ v` under the isomorphisms is `u ⊠ v` under the classes. -/
  pairing_natural : ∀ {A A' B B' : ρ.SatakeCategory P} (h : A ⊗ B ⟶ A' ⊗ B')
    (hs : StableSystem.compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj),
    StableSystem.Hom.mk hs = h.hom → ∃ n₀, ∀ a b, a ≥ n₀ → b ≥ a + n₀ → ∀ u v,
    h.hom ≫ product A' B' a b =
      product A B a b ≫ ((ρ.convolutionSystem a b).map u).app _ ≫
        ((ρ.convolutionSystem a b).obj _).map v →
    gradedPre ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map (hs.1 b)))
        (pairing A' B' 0 a b) =
      gradedPost (pairing A B 0 a b)
        (((externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).map
            ((graphLift ρ a b).map u)).app _ ≫
          ((externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj _).map
            ((graphLift ρ 0 a).map v))
  /-- The tensor product is convolution with its associativity. -/
  isConvolutionPairing : IsConvolutionPairing ρ P pairing
  /-- The associativity constraint is the one given by the threefold product: it is the only map
  along which the composites of the classes for `(A ⋆ B) ⋆ C` and for `A ⋆ (B ⋆ C)` agree. -/
  associator_iff : ∀ (A B C : ρ.SatakeCategory P)
    (αs : StableSystem.compatibleFamilies k ((A ⊗ B) ⊗ C).obj (A ⊗ (B ⊗ C)).obj),
    StableSystem.Hom.mk αs = (α_ A B C).hom.hom →
    ∃ n₀, ∀ a b c e, b ≥ a + n₀ → c ≥ b + n₀ → e ≥ c + n₀ → ∀ f, f = αs.1 e ↔
      IsAssociatedPairings externalProduct (fun U V => externalPairing U V)
        (graphComp ρ b c e) (graphComp ρ a b e) (graphComp ρ a b c) (graphComp ρ a c e)
        (graphComp_assoc ρ a b c e).symm (pairing A B b c e) (pairing (A ⊗ B) C a b e)
        (pairing B C a b c) (pairing A (B ⊗ C) a c e) ((graphLift ρ a e).map f)

end LanglandsStatement.MatrixRealisation

end
