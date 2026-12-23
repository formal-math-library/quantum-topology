import Canon.CobordismGeneral.Values.Proofs.Exchange.Whiskering
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.Bendings
import Canon.Lemmas.CobordismGeneral.Values.Mates

/-!
# The equation of an exchange

When the 1-morphism before the handle of a member is a whiskered unit and the one after it is an
identity, the cell of the member is the cell of the handle, whiskered and precomposed with that
unit: its image under bending by the unit.  So two members in one component, the handle first in
one and second in the other, say that the two bendings carry the two handles to conjugate cells.
When one handle is conjugate to a counit and the other to a candidate unit, this is the equation
of the exchange principle.

## Main results

* `CobordismGeneral.Exchange.nonempty_arrowIso_bendUnit_fst`, `nonempty_arrowIso_bendUnit_snd`
* `CobordismGeneral.Exchange.nonempty_arrowIso_equation`: the equation of two members.
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

section Bicat

open Bicategory

section Bend

variable {B : Type*} [Bicategory B] {P d d' : B}

/-- Whiskering by a 1-morphism isomorphic to `η` before and by one isomorphic to an identity after
is composing with `η`. -/
def aroundIsoPrecomposing {η η' : P ⟶ d} {k : d' ⟶ d'} (i : η ≅ η') (r : k ≅ 𝟙 d') :
    (postcomposing d d' d').obj k ⋙ (precomposing P d d').obj η ≅
      (precomposing P d d').obj η' :=
  Functor.isoWhiskerRight ((postcomposing d d' d').mapIso r ≪≫ rightUnitorNatIso d d') _ ≪≫
    Functor.leftUnitor _ ≪≫ (precomposing P d d').mapIso i

end Bend

end Bicat

end CobordismGeneral.Exchange

namespace CobordismGeneral.Exchange

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})}
  {hY : IsSegalFamily Y} {A B D : K} {s : ShapePair Y A B D}

variable {a : ShapeBicat hY A} {b : ShapeBicat hY B} {d : ShapeBicat hY D}
  {w : CompObj hY s a b d} {d₀ : ShapeBicat hY D} (M : PinnedRows w d₀ d)

/-- **A member with the handle first.** Before a regular second factor, after a unit and before an
identity, the whole is the handle bent by that unit. -/
theorem nonempty_arrowIso_bendUnit_fst {η : d₀ ⟶ d} (i : M.before ≅ η) (r : M.after ≅ 𝟙 d)
    {g g' : a ⟶ a}
    (hg : edgeSource _ (imageAt (pinnedMap (Y.map s.fstMap)) M.handle) = g.edge)
    (hg' : edgeTarget _ (imageAt (pinnedMap (Y.map s.fstMap)) M.handle) = g'.edge)
    {u : levelPoint (Y.obj B) 1}
    (hu : SSet.π₀.mk (imageAt (pinnedι _) (imageAt (pinnedMap (Y.map s.sndMap)) M.handle)) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u))
    {j : Fin 2}
    (hz : Nonempty ((imageHom hY s.sndMap w.snd_eq w.snd_eq).obj (M.handleRow j) ≅ 𝟙 b)) :
    Nonempty (Arrow.mk M.cell ≅
      Arrow.mk ((bendUnit η (CompObj.whiskRight w w)).map (squareCell _ hg hg'))) := by
  obtain ⟨e⟩ := nonempty_arrowIso_bend_fst M hg hg' hu hz
  exact ⟨e ≪≫ ((Functor.mapArrowFunctor _ _).mapIso (aroundIsoPrecomposing i r)).app
    (Arrow.mk ((CompObj.comp w w).map
      ((squareCell _ hg hg', 𝟙 (𝟙 b)) : (g, 𝟙 b) ⟶ (g', 𝟙 b))))⟩

/-- **A member with the handle second.** After a regular first factor, after a unit and before an
identity, the whole is the handle bent by that unit. -/
theorem nonempty_arrowIso_bendUnit_snd {η : d₀ ⟶ d} (i : M.before ≅ η) (r : M.after ≅ 𝟙 d)
    {g g' : b ⟶ b}
    (hg : edgeSource _ (imageAt (pinnedMap (Y.map s.sndMap)) M.handle) = g.edge)
    (hg' : edgeTarget _ (imageAt (pinnedMap (Y.map s.sndMap)) M.handle) = g'.edge)
    {u : levelPoint (Y.obj A) 1}
    (hu : SSet.π₀.mk (imageAt (pinnedι _) (imageAt (pinnedMap (Y.map s.fstMap)) M.handle)) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) u))
    {j : Fin 2}
    (hz : Nonempty ((imageHom hY s.fstMap w.fst_eq w.fst_eq).obj (M.handleRow j) ≅ 𝟙 a)) :
    Nonempty (Arrow.mk M.cell ≅
      Arrow.mk ((bendUnit η (CompObj.whiskLeft w w)).map (squareCell _ hg hg'))) := by
  obtain ⟨e⟩ := nonempty_arrowIso_bend_snd M hg hg' hu hz
  exact ⟨e ≪≫ ((Functor.mapArrowFunctor _ _).mapIso (aroundIsoPrecomposing i r)).app
    (Arrow.mk ((CompObj.comp w w).map
      ((𝟙 (𝟙 a), squareCell _ hg hg') : (𝟙 a, g) ⟶ (𝟙 a, g'))))⟩

/-- **The equation of two members.** Members with wholes in one component whose cells are images
of two arrows under two functors make these images conjugate. -/
theorem nonempty_arrowIso_equation {A' B' : K} {s' : ShapePair Y A' B' D} {a' : ShapeBicat hY A'}
    {b' : ShapeBicat hY B'} {d' d₃ : ShapeBicat hY D} {w' : CompObj hY s' a' b' d'}
    (M : PinnedRows w d₀ d₃) (M' : PinnedRows w' d₀ d₃)
    (h : SSet.π₀.mk M.whole = SSet.π₀.mk M'.whole) {C C' : Type*} [Category C] [Category C']
    (R : C ⥤ (d₀ ⟶ d₃)) (L : C' ⥤ (d₀ ⟶ d₃)) {φ : Arrow C} {ψ : Arrow C'}
    (e : Nonempty (Arrow.mk M.cell ≅ R.mapArrow.obj φ))
    (e' : Nonempty (Arrow.mk M'.cell ≅ L.mapArrow.obj ψ)) :
    Nonempty (L.mapArrow.obj ψ ≅ R.mapArrow.obj φ) :=
  ⟨(nonempty_arrowIso_bendings M M' h e.some e'.some).some.symm⟩

end CobordismGeneral.Exchange
