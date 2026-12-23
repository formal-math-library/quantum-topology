import Canon.Bridge.Proofs.InfinityCat.CatLimits.UniversalLimitLegs
import Canon.Lemmas.InfinityCat.CatColimits.TransportCocone
import Canon.Lemmas.InfinityCat.CatElements.ElementValues

/-!
# The cocone into elements at a vertex

At a vertex of the shape the cocone into the elements of a diagram is the inclusion of the value,
and there is one chain to the new greatest element.

## Main results

* `InfinityCat.coconeElement_vertex`: the cocone into elements at a vertex is the inclusion.
* `InfinityCat.subsingleton_chains_top`: the chains over a vertex to the greatest element.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

variable {K : SSet.{w}} (p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w})

/-- The cocone into elements at a vertex of the shape: every chain takes a simplex of the value to
the constant element at it. -/
theorem coconeElement_vertex (k : K _⦋0⦌) (j : Idx.{w} (op ⦋0⦌)) {d : SimplexCategoryᵒᵖ}
    (v : (Chains (↑j : WithTop (Idx.{w} (op ⦋0⦌))) ⊤).obj d)
    (x : (CatObj.forget.obj ((coconeValue p k).obj ⟨j⟩)).obj d)
    (x' : (elements.value CatObj.forget p k).obj d)
    (hx : (⟨(coconeValue p k).obj ⟨j⟩, x⟩ : Σ X : CatObj.{w}, X.carrier.obj d) =
      ⟨(simplexValue p k).obj ⟨⟨(0 : Fin 1)⟩⟩, x'⟩) :
    coconeElement CatObj.forget p k j v x = (catElements.inclusion p k).app d x' := by
  refine catElements_ext (p := p)
    (congrArg (fun φ => K.map φ k) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))) fun d' J t => ?_
  refine (sigma_diagram_congr (NatTrans.naturality_apply p (lastOperator v) ⟨k⟩)
    (elements.mkSimplex_heq CatObj.forget p k (lastOperator v) _) J t).trans ?_
  refine Eq.trans ?_ (sigma_diagram_congr (c' := ElementCone.ofValue _ x')
    (NatTrans.naturality_apply p (SimplexCategory.const d.unop ⦋0⦌ 0 ≫ 𝟙 _).op ⟨k⟩)
    (eqRec_heq _ _) J t).symm
  refine (sigma_act_of_degenerate (p := p) (x := k) (s := k)
    ((Functor.map_id_apply K _ k).symm.trans
      (congrArg (fun φ => K.map φ k) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))))
    (t ⋙ stagePath v _ (isLastIndex_lastOperator v) ⟨J⟩)
    (((coconeValue p k).obj ⟨j⟩).carrier.map (startHom t).op x)).trans ?_
  exact CatObj.map_congr (startHom t).op hx

/-- Over a vertex there is one chain to the new greatest element. -/
theorem subsingleton_chains_top {d : SimplexCategoryᵒᵖ} (o : Idx.{w} (op ⦋0⦌))
    (s s' : (Chains (↑o : WithTop (Idx.{w} (op ⦋0⦌))) ⊤).obj d) : s = s' := by
  refine Chains.ext fun i => Set.ext fun z => ?_
  induction z with
  | top => exact iff_of_true (s.obj i).right (s'.obj i).right
  | coe z =>
    obtain rfl : z = o := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    exact iff_of_true (s.obj i).left (s'.obj i).left

end InfinityCat
