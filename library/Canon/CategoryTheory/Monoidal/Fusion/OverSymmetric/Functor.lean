import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric

universe w v u v' u' v₁ u₁

namespace CategoryTheory

open MonoidalCategory

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
  [Abelian E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [RigidCategory E] [IsFusionCategory k E] [SymmetricCategory E]

/-- A *braided `/E`-functor* `f : C → D` between two braided fusion categories over `E`: a
braided functor `f` with an isomorphism `η_C ⋙ f ≅ η_D`. `etaIso` is monoidal; its
direction `f ∘ η_C ≅ η_D` is the reverse of the one printed in the source.
See more: Lan, Kong, Wen, Modular extensions, Definition 3.11, pdf p. 12.
Catalogue: qt-aux-braided-e-functor-between-braided-fusion-categories-over-e. -/
structure BraidedFunctorOver (C : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E)
    (D : BraidedFusionCatOver.{w, v', u', v₁, u₁} k E) where
  /-- The functor `f : C ⥤ D`. -/
  toFunctor : C.carrier ⥤ D.carrier
  /-- `f` is a braided tensor functor. -/
  [braided : toFunctor.Braided]
  [additive : toFunctor.Additive]
  [linear : toFunctor.Linear k]
  /-- `f` preserves the embeddings of `E`: `f ∘ η_C ≅ η_D`, as data (the source states a
  property), in the direction reverse to the one printed in the source. -/
  etaIso : C.η.toFunctor ⋙ toFunctor ≅ D.η.toFunctor
  [isMonoidal_etaIso : NatTrans.IsMonoidal etaIso.hom]

attribute [instance] BraidedFunctorOver.braided BraidedFunctorOver.additive
  BraidedFunctorOver.linear BraidedFunctorOver.isMonoidal_etaIso

/-- Remark 3.12 only names the braided
`/E`-autoequivalences of one `C`, which are the case `C = D`).
See more: lan-kong-wen-modular-extensions, Definition 3.11 and Remark 3.12, pdf p. 12.
Catalogue: qt-aux-braided-e-functor-between-braided-fusion-categories-over-e. -/
structure BraidedEquivalenceOver (C : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E)
    (D : BraidedFusionCatOver.{w, v', u', v₁, u₁} k E) extends BraidedFunctorOver C D where
  /-- `f` is an equivalence. -/
  [isEquivalence : toFunctor.IsEquivalence]

attribute [instance] BraidedEquivalenceOver.isEquivalence

variable (k E) in
/-- The symmetric fusion category `E` as a braided fusion category over itself, with the
identity functor as its embedding `η_E`; every object of `E` is transparent since `E` is
symmetric.
See more: lan-kong-wen-modular-extensions, Definition 3.10, first sentence, pdf p. 12;
  the SFC `E`, pdf p. 11.

Catalogue: qt-aux-braided-e-functor-between-braided-fusion-categories-over-e. -/
def BraidedFusionCatOver.self : BraidedFusionCatOver.{w, v₁, u₁, v₁, u₁} k E where
  carrier := E
  η :=
    { toFunctor := 𝟭 E
      obj_mem_mugerCenter := fun X Y => SymmetricCategory.symmetry X Y }

/-- The embedding `η_C : E → C` of a BFC_{/E} as a braided `/E`-functor from `E` (over itself,
`BraidedFusionCatOver.self`) to `C`, with `etaIso` the left unitor `𝟭 E ⋙ η_C ≅ η_C`.
See more: lan-kong-wen-modular-extensions, Definition 3.10, first sentence, and Definition 3.11,
  pdf p. 12.

Catalogue: qt-aux-braided-e-functor-between-braided-fusion-categories-over-e. -/
def BraidedFunctorOver.ofEta (C : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E) :
    BraidedFunctorOver (BraidedFusionCatOver.self k E) C where
  toFunctor := C.η.toFunctor
  braided := C.η.braided
  additive := C.η.additive
  linear := C.η.linear
  etaIso := Functor.leftUnitor C.η.toFunctor
  isMonoidal_etaIso :=
    (inferInstance : NatTrans.IsMonoidal (Functor.leftUnitor (C.η.toFunctor : E ⥤ C.carrier)).hom)

end CategoryTheory
