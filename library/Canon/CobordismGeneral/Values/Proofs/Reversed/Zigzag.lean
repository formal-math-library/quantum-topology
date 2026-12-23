import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.CobordismGeneral.Values.Proofs.Exchange.Composite
import Canon.Lemmas.CobordismGeneral.Values.AdjunctionReflect

/-!
# Composition in the third direction keeps adjunctions

Composition in a third direction keeps adjunctions of 1-morphisms in the two last ones: a pair of
adjunctions is an adjunction in the product, pseudofunctors which are locally equivalences
reflect adjunctions and all pseudofunctors keep them.

## Main results

* `CobordismGeneral.Exchange.CompObj.nonempty_adjunction_comp`: composites of adjunctions.
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open scoped Bicategory CategoryTheory.Prod

noncomputable section

namespace CobordismGeneral.Exchange.CompObj

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})}
  {hY : IsSegalFamily Y} {A B A' B' D : K} {s : ShapePair Y A B D} {s' : ShapePair Y A' B' D}

/-- **Composition in the third direction keeps adjunctions.** -/
theorem nonempty_adjunction_comp {a a' : ShapeBicat hY A} {b b' : ShapeBicat hY B}
    {d d' : ShapeBicat hY D} (w : CompObj hY s a b d) (w' : CompObj hY s a' b' d')
    {p : a ⟶ a'} {q : a' ⟶ a} {p' : b ⟶ b'} {q' : b' ⟶ b} (adj : p ⊣ q) (adj' : p' ⊣ q') :
    Nonempty ((comp w w').obj (p, p') ⊣ (comp w' w).obj (q, q')) := by
  obtain ⟨x, rfl, rfl, rfl⟩ := w
  obtain ⟨x', rfl, rfl, rfl⟩ := w'
  let F := (shapeMap hY s.fstMap).pairing (shapeMap hY s.sndMap)
  have he : ∀ y y', (F.mapFunctor y y').IsEquivalence :=
    isEquivalence_mapFunctor_shapes hY _ _ s.isPair
  let w : CompObj hY s _ _ _ := ⟨x, rfl, rfl, rfl⟩
  let w' : CompObj hY s _ _ _ := ⟨x', rfl, rfl, rfl⟩
  have := isEquivalence_pairFun w w'
  have := isEquivalence_pairFun w' w
  let i : F.map ((pairFun w w').inv.obj (p, p')) ≅ (p ×ₘ p' : F.obj x ⟶ F.obj x') :=
    (pairFun w w').asEquivalence.counitIso.app (p, p')
  let j : F.map ((pairFun w' w).inv.obj (q, q')) ≅ (q ×ₘ q' : F.obj x' ⟶ F.obj x) :=
    (pairFun w' w).asEquivalence.counitIso.app (q, q')
  obtain ⟨adj'', -, -⟩ := Values.exists_adjunction_of_map F
    (((adj.prod adj').ofIsoLeft i.symm).ofIsoRight j.symm)
  exact ⟨(shapeMap hY s.compMap).mapAdjunction adj''⟩

end CobordismGeneral.Exchange.CompObj
