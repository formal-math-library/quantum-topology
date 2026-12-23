import Canon.CategoryTheory.Monoidal.Free.SymmetricPresentation
import Canon.CategoryTheory.Monoidal.Functor.Strong

open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace CategoryTheory

/-- Postcomposition `(Φ, F) ↦ F ⋙ Φ` of braided monoidal functors, functorial in both.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 29, prose.
Catalogue: qt-con-presentation-of-bord-1-or-j. -/
def BraidedFunctor.postcomp (C P D : Type*) [Category C] [MonoidalCategory C] [BraidedCategory C]
    [Category P] [MonoidalCategory P] [BraidedCategory P] [Category D] [MonoidalCategory D]
    [BraidedCategory D] : BraidedFunctor P D ⥤ BraidedFunctor C P ⥤ BraidedFunctor C D where
  obj Φ :=
    { obj F := { toFunctor := F.toFunctor ⋙ Φ.toFunctor }
      map θ := { hom := Functor.whiskerRight (BraidedFunctor.Hom.hom θ) Φ.toFunctor }
      map_id F := BraidedFunctor.Hom.ext
        (NatTrans.ext (funext fun X => Φ.toFunctor.map_id (F.obj X)))
      map_comp _ _ := BraidedFunctor.Hom.ext
        (NatTrans.ext (funext fun _ => Φ.toFunctor.map_comp _ _)) }
  map η :=
    { app F := { hom := Functor.whiskerLeft F.toFunctor (BraidedFunctor.Hom.hom η) }
      naturality _ _ θ := BraidedFunctor.Hom.ext (NatTrans.ext (funext fun X =>
        (BraidedFunctor.Hom.hom η).naturality ((BraidedFunctor.Hom.hom θ).app X))) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `P`, with `ψ : J ⥤ Fun^{⊗,sym}(C, P)`, is `C ⊠ J`: for every symmetric monoidal `D`,
`Φ ↦ ψ ⋙ (- ⋙ Φ)` is an equivalence `Fun^{⊗,sym}(P, D) ≌ Fun(J, Fun^{⊗,sym}(C, D))`, the
universal property of the presentation with objects `(b, k)`, commuting generators `(f, 1_k)`,
`(1_b, k → k')`, natural symmetric isomorphisms `(b, k) ⊗ (b', k) ≅ (b ⊗ b', k)`.
`Bord₁^or ⊠ J`: `C = Bord₁^or`, `J` the free walking isomorphism.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 29, prose.
Catalogue: qt-con-presentation-of-bord-1-or-j. -/
structure SymmetricCategory.IsBoxProduct.{v₁, u₁, v₂, u₂, v₃, u₃, v', u'} (C : Type u₁)
    [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C] (J : Type u₂) [Category.{v₂} J]
    (P : Type u₃) [Category.{v₃} P] [MonoidalCategory P] [SymmetricCategory P]
    (ψ : J ⥤ BraidedFunctor C P) : Prop where
  universal (D : Type u') [Category.{v'} D] [MonoidalCategory D] [SymmetricCategory D] :
    (BraidedFunctor.postcomp C P D ⋙ (Functor.whiskeringLeft J _ _).obj ψ).IsEquivalence

end CategoryTheory
