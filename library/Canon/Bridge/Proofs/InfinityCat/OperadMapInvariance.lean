/-
Maps of infinity-operads under equivalence and restriction.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Maps of ∞-operads under equivalence and restriction

Into an inner fibration over pointed finite sets, a map naturally equivalent over the base to a
map of ∞-operads is one.  A map is a map of ∞-operads as soon as its restriction along a map over
the base is one, when every inert edge of its source is homotopic to the image of an inert edge.

## Main results

* `InfinityCat.IsOperadMap.of_areNaturallyEquivalentOver`
* `InfinityCat.IsOperadMap.of_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {O O' P : SSet.{u}} {p : O ⟶ NFin.{u}} {p' : O' ⟶ NFin.{u}} {q : P ⟶ NFin.{u}}

/-- A map naturally equivalent over the base to a map of ∞-operads is a map of ∞-operads. -/
theorem IsOperadMap.of_areNaturallyEquivalentOver [Quasicategory P]
    (hq : InnerFibration (show P ⟶ nerve FinPtd.{u} from q)) {F G : O ⟶ P}
    (hG : IsOperadMap p q G) (hF : F ≫ q = p)
    (h : AreNaturallyEquivalentOver (show P ⟶ nerve FinPtd.{u} from q) F G) :
    IsOperadMap p q F := by
  refine ⟨hF, fun e he => ⟨?_, ?_⟩⟩
  · rw [show q.app _ (F.app _ e) = p.app _ e from
      ConcreteCategory.congr_hom (NatTrans.congr_app hF _) e]
    exact he.1
  · obtain ⟨H, h₀, h₁, -, hH⟩ := h.symm_of_nerve.exists_invertibleTransformation
    rw [← h₁]
    refine isCoCartesianEdge_app_end (q := show P ⟶ nerve FinPtd.{u} from q) hq H e ?_ fun k => ?_
    · rw [h₀]
      exact (hG.2 e he).2
    · exact isCoCartesianEdge_of_isInvertibleEdge hq (Edge.mk' _)
        ((isInvertibleEdge_iff_edge _).1 (hH k))

/-- A map is a map of ∞-operads when its restriction along a map over the base is one and every
inert edge of its source is homotopic to the image of an inert edge. -/
theorem IsOperadMap.of_comp [Quasicategory P]
    (hq : InnerFibration (show P ⟶ nerve FinPtd.{u} from q)) (f : O' ⟶ O) {F : O ⟶ P}
    (hF : F ≫ q = p) (hfF : IsOperadMap p' q (f ≫ F))
    (hf : ∀ e, IsInertEdgeOver p e → ∃ (d : O' _⦋1⦌) (t : O _⦋2⦌), IsInertEdgeOver p' d ∧
      O.δ 2 t = f.app _ d ∧ O.δ 1 t = e ∧ ∃ x, O.δ 0 t = O.σ 0 x) :
    IsOperadMap p q F := by
  refine ⟨hF, fun e he => ⟨?_, ?_⟩⟩
  · rw [show q.app _ (F.app _ e) = p.app _ e from
      ConcreteCategory.congr_hom (NatTrans.congr_app hF _) e]
    exact he.1
  · obtain ⟨d, t, hd, h₂, h₁, x, h₀⟩ := hf e he
    have key := IsCoCartesianEdge.long_of_triangle (p := show P ⟶ nerve FinPtd.{u} from q) hq
      (F.app _ t) ?_ ?_
    · rwa [← δ_naturality_apply, h₁] at key
    · rw [← δ_naturality_apply, h₂]
      exact (hfF.2 d hd).2
    · rw [← δ_naturality_apply, h₀, σ_naturality_apply]
      exact InfinityCat.isCoCartesianEdge_σ hq (F.app _ x)

end InfinityCat
