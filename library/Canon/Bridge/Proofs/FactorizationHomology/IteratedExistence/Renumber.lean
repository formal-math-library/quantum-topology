import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting

/-!
# Sections along isomorphic functors

A natural transformation between functors into the index of a diagram moves sections over the
one to sections over the other; an isomorphism does so reversibly, and equivalences are kept.

## Main definitions and results

* `Canon.NerveSection.reindex`, `Canon.NerveSection.IsEquivalentTo.reindex`
-/

open CategoryTheory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon.NerveSection

variable {I J : Type} [SmallCategory I] [SmallCategory J] {X : SSet.{0}} {b : X ⟶ nerve J}
  {G H : J ⥤ I} {F : I ⥤ SSet.{u}}

/-- A section over a functor, moved along a natural transformation. -/
def reindex (η : G ⟶ H) (s : NerveSection (b ≫ nerveMap G) F) :
    NerveSection (b ≫ nerveMap H) F :=
  ofComp ((toComp s).push (Functor.whiskerRight η F))

theorem reindex_app (η : G ⟶ H) (s : NerveSection (b ≫ nerveMap G) F) {m : SimplexCategoryᵒᵖ}
    (x : X.obj m) : (s.reindex η).app x = (F.map (η.app (chain b x).right)).app m (s.app x) :=
  rfl

/-- Moving along an isomorphism and back gives the section. -/
theorem reindex_reindex (e : G ≅ H) (s : NerveSection (b ≫ nerveMap G) F) :
    (s.reindex e.hom).reindex e.inv = s := by
  refine NerveSection.ext (funext fun m => funext fun x => ?_)
  rw [reindex_app, reindex_app]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) m) _).symm.trans ?_
  rw [e.hom_inv_id_app, F.map_id]
  rfl

/-- Moving keeps equivalence of sections. -/
theorem IsEquivalentTo.reindex {s t : NerveSection (b ≫ nerveMap G) F}
    (h : s.IsEquivalentTo t.app) (η : G ⟶ H) :
    (s.reindex η).IsEquivalentTo (t.reindex η).app := by
  obtain ⟨K, h₀, h₁, hK⟩ := h
  refine ⟨(NerveSection.reindex (b := fst X (Δ[1] : SSet.{0}) ≫ b) η K),
    fun x => ?_, fun x => ?_, fun x => SSet.isEquivalenceEdge_mk'_app (hK x) _⟩
  · exact congrArg ((F.map _).app _) (h₀ x)
  · exact congrArg ((F.map _).app _) (h₁ x)

end Canon.NerveSection
