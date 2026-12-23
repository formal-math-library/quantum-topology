import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Cocontinuous
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.MarkedArrowFibres
import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.CoCartesianFibreProduct
import Canon.Lemmas.InfinityCat.LinearPrecomposition
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows

/-!
# Maps of bar constructions induced by linear functors

A linear functor `L : N ⟶ N'` of left tensored infinity-categories induces a map from the bar
construction `M ×_A N` to `M ×_A N'`.  It carries coCartesian edges to coCartesian edges, as
these are detected on the two components, and over `[0]` it is the product of the identity and
the underlying functor of `L`; so restriction along it carries balanced functors to balanced
functors when that functor preserves small colimits (Lurie, *Higher algebra*, Section 4.4.1).

## Main definitions and results

* `InfinityCat.barMap`: the map of bar constructions.
* `InfinityCat.isCoCartesianEdge_barComponents`: coCartesian edges have coCartesian components.
* `InfinityCat.isCoCartesianEdge_barMap`: the map preserves coCartesian edges.
* `InfinityCat.IsBalancedCocontinuous.comp_barMap`: restriction along it preserves balancedness.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A M N N' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {l' : N' ⟶ A}

variable (r) in
/-- The map of bar constructions induced by a map `L : N ⟶ N'` over `A`. -/
noncomputable def barMap (L : N ⟶ N') (hL : L ≫ l' = l) : pullback r l ⟶ pullback r l' :=
  pullback.lift (pullback.fst r l) (pullback.snd r l ≫ L)
    (by rw [Category.assoc, hL, pullback.condition])

/-- The map of bar constructions is the identity on the first component. -/
@[reassoc (attr := simp)]
theorem barMap_fst (L : N ⟶ N') (hL : L ≫ l' = l) :
    barMap r L hL ≫ pullback.fst r l' = pullback.fst r l :=
  pullback.lift_fst _ _ _

/-- The map of bar constructions is `L` on the second component. -/
@[reassoc (attr := simp)]
theorem barMap_snd (L : N ⟶ N') (hL : L ≫ l' = l) :
    barMap r L hL ≫ pullback.snd r l' = pullback.snd r l ≫ L :=
  pullback.lift_snd _ _ _

/-- The map of bar constructions lies over `N(Δᵒᵖ)`. -/
@[reassoc (attr := simp)]
theorem barMap_barToBase (L : N ⟶ N') (hL : L ≫ l' = l) :
    barMap r L hL ≫ barToBase p r l' = barToBase p r l :=
  pullback.lift_fst_assoc _ _ _ _

/-- A coCartesian edge of a bar construction has coCartesian components. -/
theorem isCoCartesianEdge_barComponents (hR : IsCoCartesianFibration (r ≫ p))
    (hr : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hl : IsLeftTensored p l) {e : (pullback r l) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p r l) e) :
    IsCoCartesianEdge (r ≫ p) ((pullback.fst r l).app _ e) ∧
      IsCoCartesianEdge (l ≫ p) ((pullback.snd r l).app _ e) :=
  isCoCartesianEdge_components_of_isPullback hl.isDeltaMonoidal.isCoCartesianFibration hR
    hl.isCoCartesianFibration hr hl.isCoCartesianEdge_map hl.isIsofibration he

/-- **The map of bar constructions of a linear functor preserves coCartesian edges.** -/
theorem isCoCartesianEdge_barMap (hR : IsCoCartesianFibration (r ≫ p))
    (hr : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hl : IsLeftTensored p l) (hl' : IsLeftTensored p l') {L : N ⟶ N'}
    (hL : IsLinearFunctor p l l' L) {e : (pullback r l) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p r l) e) :
    IsCoCartesianEdge (barToBase p r l') ((barMap r L hL.1).app _ e) := by
  obtain ⟨hX, hY⟩ := isCoCartesianEdge_barComponents hR hr hl he
  have : InnerFibration l' := hl'.isIsofibration.2.2.1
  refine isCoCartesianEdge_fibreProduct (IsPullback.of_hasPullback r l').flip rfl
    hl'.isDeltaMonoidal.isCoCartesianFibration.1 hl'.isCoCartesianEdge_map ?_ ?_
  · exact (congrArg (fun φ => φ.app _ e) (barMap_snd L hL.1)).symm ▸ hL.2 _ hY
  · exact (congrArg (fun φ => φ.app _ e) (barMap_fst L hL.1)).symm ▸ hX

/-- Over `[0]` the map of bar constructions is the product of the identity and the underlying
functor. -/
theorem fibreMap_barMap_barEnds {L : N ⟶ N'} (hL : IsLinearFunctor p l l' L) :
    fibreMap (barMap r L hL.1) (barMap_barToBase L hL.1) _ ≫ barEnds p r l' =
      barEnds p r l ≫
        (𝟙 (tensoredUnderlying p r : SSet.{u}) ⊗ₘ hL.underlying) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [barEnds, Category.assoc, tensorHom_fst, Category.comp_id]
    exact (cancel_mono (tensoredUnderlying p r).ι).1
      (congrArg ((fibre (barToBase p r l) _).ι ≫ ·) (barMap_fst L hL.1))
  · simp only [barEnds, Category.assoc, tensorHom_snd]
    exact (cancel_mono (tensoredUnderlying p l').ι).1
      (congrArg ((fibre (barToBase p r l) _).ι ≫ ·) (barMap_snd L hL.1))

/-- **Restriction along the map of bar constructions of a linear functor whose underlying functor
preserves small colimits carries balanced functors to balanced functors.** -/
theorem IsBalancedCocontinuous.comp_barMap (hR : IsCoCartesianFibration (r ≫ p))
    (hr : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hl : IsLeftTensored p l) (hl' : IsLeftTensored p l') {L : N ⟶ N'}
    (hL : IsLinearFunctor p l l' L) (hLc : SSet.PreservesSmallColimits.{w} hL.underlying)
    {E : SSet.{u}} {G : pullback r l' ⟶ E} (hG : IsBalancedCocontinuous.{w} p r l' G) :
    IsBalancedCocontinuous.{w} p r l (barMap r L hL.1 ≫ G) := by
  obtain ⟨hinv, H, hH, heq⟩ := hG
  refine ⟨fun e he => isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (G.app _ ((barMap r L hL.1).app _ e))) rfl
      (hinv _ (isCoCartesianEdge_barMap hR hr hl hl' hL he)),
    (𝟙 _ ⊗ₘ hL.underlying) ≫ H,
    hH.tensorHom_comp (PresentableObj.preservesSmallColimits_id _) hLc, ?_⟩
  have h := heq.comp_left (fibreMap (barMap r L hL.1) (barMap_barToBase L hL.1) _)
  rw [← Category.assoc _ (barEnds p r l') H, fibreMap_barMap_barEnds hL, Category.assoc] at h
  exact h

end InfinityCat
