import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric.Functor

universe w v u v' u' v₁ u₁

namespace CategoryTheory.BraidedFunctorOverSanity

open MonoidalCategory

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
  [Abelian E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [RigidCategory E] [IsFusionCategory k E] [SymmetricCategory E]

/-- The identity of a BFC_{/E} is a braided `/E`-equivalence. -/
def refl (C : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E) : BraidedEquivalenceOver C C where
  toFunctor := 𝟭 C.carrier
  etaIso := Functor.rightUnitor C.η.toFunctor
  isMonoidal_etaIso := inferInstance

/-- Row 2: a braided `/E`-functor sends `η_C X` to an object isomorphic to `η_D X`. -/
def etaObjIso {C : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E}
    {D : BraidedFusionCatOver.{w, v', u', v₁, u₁} k E} (f : BraidedFunctorOver C D) (X : E) :
    f.toFunctor.obj (C.η.toFunctor.obj X) ≅ D.η.toFunctor.obj X :=
  f.etaIso.app X

/-- Row 3: braided `/E`-functors compose. -/
def comp {C : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E}
    {D : BraidedFusionCatOver.{w, v', u', v₁, u₁} k E}
    {B : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E}
    (f : BraidedFunctorOver C D) (g : BraidedFunctorOver D B) : BraidedFunctorOver C B where
  toFunctor := f.toFunctor ⋙ g.toFunctor
  etaIso := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight f.etaIso g.toFunctor ≪≫
    g.etaIso
  isMonoidal_etaIso := by
    have h₁ : NatTrans.IsMonoidal (Functor.associator C.η.toFunctor f.toFunctor g.toFunctor).inv :=
      inferInstance
    have h₂ : NatTrans.IsMonoidal (Functor.whiskerRight f.etaIso.hom g.toFunctor) :=
      inferInstance
    have h₃ : NatTrans.IsMonoidal ((Functor.associator C.η.toFunctor f.toFunctor g.toFunctor).inv ≫
        Functor.whiskerRight f.etaIso.hom g.toFunctor ≫ g.etaIso.hom) := inferInstance
    exact h₃

/-- Row 4: the underlying functor of a braided `/E`-equivalence is an equivalence. -/
example {C : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E}
    {D : BraidedFusionCatOver.{w, v', u', v₁, u₁} k E} (f : BraidedEquivalenceOver C D) :
    f.toFunctor.IsEquivalence := inferInstance

/-- Row 5: the `/E`-isomorphism is monoidal: its unit component is determined by the unit maps. -/
example {C : BraidedFusionCatOver.{w, v, u, v₁, u₁} k E}
    {D : BraidedFusionCatOver.{w, v', u', v₁, u₁} k E} (f : BraidedFunctorOver C D) :
    Functor.LaxMonoidal.ε (C.η.toFunctor ⋙ f.toFunctor) ≫ f.etaIso.hom.app (𝟙_ E) =
      Functor.LaxMonoidal.ε D.η.toFunctor :=
  NatTrans.IsMonoidal.unit

end CategoryTheory.BraidedFunctorOverSanity
