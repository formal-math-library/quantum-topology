import Canon.CobordismGeneral.Values.Proofs.Exchange.FibreComplete
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins

/-!
# Restriction of the spaces at a point is a trivial fibration

In an injectively fibrant symmetric monoidal complete diagram on three directions, the cells over
a point of the first direction are levelwise equivalent and restriction along injections is a
fibration.  So every such restriction is a trivial fibration, as the lifting into the fibres over
sequences of objects needs.

## Main results

* `CobordismGeneral.Exchange.rlp_map_of_mono`
* `CobordismGeneral.Exchange.rlp_tripleCells_inner`, `rlp_tripleCells_outer`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Exchange

/-- In an injectively fibrant diagram a weak equivalence between the levels of two indices along
componentwise injections is a trivial fibration. -/
theorem rlp_map_of_mono {N : ℕ} {Z : Local.Diagram N} (hF : Canon.IsInjectivelyFibrant Z) {m : ℕ}
    {k k' : Fin N → SimplexCategory} (g : k' ⟶ k) (hg : ∀ i, Mono (g i))
    (hw : HigherCat.IsWeakEquivalence (((Functor.curry.obj Z).obj m).map g.op)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (((Functor.curry.obj Z).obj m).map g.op) := by
  let f : Local.Index.mk m k ⟶ Local.Index.mk m k' := Local.vertexIndex m g
  have : Epi f := ⟨fun {d} u v e => Prod.ext ((Category.id_comp _).symm.trans
      ((congrArg Prod.fst e).trans (Category.id_comp _)))
    (Quiver.Hom.unop_inj (funext fun i => (hg i).right_cancellation _ _
      (congrFun (congrArg Quiver.Hom.unop (congrArg Prod.snd e)) i)))⟩
  have : Mono (Local.corepMap f) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (NatTrans.mono_iff_mono_app _).2 fun l => (mono_iff_injective _).2 fun u v e =>
      (cancel_epi f).1 e
  have hfib : Fibration (Z.map f) := (fibration_iff _).2
    (((fibrations SSet).arrow_mk_iso_iff (Arrow.isoMk (mapSpace.evalCorep _ Z)
      (mapSpace.evalCorep _ Z) (mapSpace.precomp_corepMap f Z).symm)).1
      ((fibration_iff _).1 (Canon.mapSpace.fibration_precomp (Local.corepMap f) hF)))
  have : Fibration (((Functor.curry.obj Z).obj m).map g.op) := hfib
  have : SSet.KanComplex (((Functor.curry.obj Z).obj m).obj (op k)) :=
    hF.kanComplex_obj (Local.Index.mk m k)
  have : SSet.KanComplex (((Functor.curry.obj Z).obj m).obj (op k')) :=
    hF.kanComplex_obj (Local.Index.mk m k')
  exact ((Bridge.isWeakEquivalence_iff _).2 hw).rlp_of_fibration

variable {Z : Local.Diagram 3}

/-- The change of indices over a point of the first direction. -/
abbrev pointIndexMap {a a' b b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :=
  (Prod.sectR (⦋0⦌ : SimplexCategory) _ ⋙ DualPart.replaceFunctor 0 3).map
    ((cellIndexFunctor 2 3).map ((f, g) : (a, b) ⟶ (a', b')))

/-- Changes of indices over a point give trivial fibrations along injections. -/
theorem rlp_pointIndexMap (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) {a a' b b' : SimplexCategory}
    (f : a ⟶ a') (g : b ⟶ b') [Mono f] [Mono g] :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (((Functor.curry.obj Z).obj (1 : ℕ)).map (pointIndexMap f g).op) := by
  refine rlp_map_of_mono hF _ (fun i => ?_) ?_
  · fin_cases i
    exacts [inferInstanceAs (Mono (𝟙 (⦋0⦌ : SimplexCategory))), ‹Mono f›, ‹Mono g›]
  · exact DualPart.isWeakEquivalence_map_of_globular ((hZ.2 (1 : ℕ)).1.2 (0 : Fin 3)) _
      (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl rfl

variable (hF : Canon.IsInjectivelyFibrant Z)
  (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

include hF hZ in
/-- Restriction of the spaces over a point along an injection in the last direction is a trivial
fibration. -/
theorem rlp_tripleCells_inner (p : SimplexCategoryᵒᵖ) {q q' : SimplexCategoryᵒᵖ} (ψ : q ⟶ q')
    (hψ : Function.Injective ψ.unop.toOrderHom) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((((tripleCells ((Functor.curry.obj Z).obj (1 : ℕ))) _⦋0⦌).obj p).map ψ) := by
  have := SimplexCategory.mono_iff_injective.2 hψ
  exact rlp_pointIndexMap hF hZ (𝟙 p.unop) ψ.unop

include hF hZ in
/-- Restriction of the spaces over a point along an injection in the middle direction is a
trivial fibration. -/
theorem rlp_tripleCells_outer {p p' : SimplexCategoryᵒᵖ} (φ : p ⟶ p')
    (hφ : Function.Injective φ.unop.toOrderHom) (q : SimplexCategoryᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((((tripleCells ((Functor.curry.obj Z).obj (1 : ℕ))) _⦋0⦌).map φ).app q) := by
  have := SimplexCategory.mono_iff_injective.2 hφ
  exact rlp_pointIndexMap hF hZ φ.unop (𝟙 q.unop)

end CobordismGeneral.Exchange
