import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Functors with naturally equivalent nerves over a base

A natural equivalence over the nerve of a functor `P` between the nerves of two functors is the map
of a natural isomorphism whose components `P` sends to identities.

## Main results

* `ComparisonTheorems.areNaturallyEquivalentOver_nerveMap_iff`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace ComparisonTheorems

variable {A B E : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} E]

/-- The nerves of two functors are naturally equivalent over the nerve of a functor `P` if and only
if the functors are isomorphic by an isomorphism whose components lie over identities. -/
theorem areNaturallyEquivalentOver_nerveMap_iff {P : B ⥤ E} {F G : A ⥤ B} :
    AreNaturallyEquivalentOver (nerveMap P) (nerveMap F) (nerveMap G) ↔
      ∃ e : F ≅ G, ∀ a, ∃ h : P.obj (F.obj a) = P.obj (G.obj a),
        P.map (e.hom.app a) = eqToHom h := by
  constructor
  · intro H
    obtain ⟨h, h₀, h₁, hq, hh⟩ := H.exists_invertibleTransformation
    have hθ := eq_nerveHomotopy h h₀ h₁
    generalize homotopyTransformation h h₀ h₁ = θ at hθ
    subst hθ
    have (a : A) : IsIso (θ.app a) := isIso_of_isInvertibleEdge_edgeMk _
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (component_nerveHomotopy θ a)
        (hh (nerveEquiv.symm a)))
    refine ⟨NatIso.ofComponents (fun a => asIso (θ.app a)) fun g => θ.naturality g, fun a => ?_⟩
    have ha : (nerveMap F ≫ nerveMap P).app (op ⦋0⦌) (nerveEquiv.symm a) =
        ComposableArrows.mk₀ (P.obj (F.obj a)) := ComposableArrows.ext₀ rfl
    have hP := (component_comp (nerveHomotopy θ) (nerveMap P) _).trans
      ((congrArg ((nerveMap P).app _) (component_nerveHomotopy θ a)).trans (nerveMap_app_mk₁ P _))
    rw [hq] at hP
    obtain ⟨_, h, hi⟩ := (mk₁_eq_mk₁_iff _ _).1 (hP.symm.trans ((component_fst_comp _ _).trans
      ((congrArg ((nerve E).σ 0) ha).trans (nerve.σ₀_mk₀_eq _))))
    exact ⟨h.symm, hi.trans (by simp)⟩
  · rintro ⟨e, he⟩
    choose h hm using he
    have hFG : F ⋙ P = G ⋙ P := CategoryTheory.Functor.ext h fun a a' f => by
      have hn := congrArg P.map (e.hom.naturality f)
      rw [P.map_comp, P.map_comp, hm, hm] at hn
      simp [← reassoc_of% hn]
    have hw : Functor.whiskerRight e.hom P = eqToHom hFG := by
      ext a
      rw [eqToHom_app]
      exact hm a
    have key (F' : A ⥤ E) (h : F ⋙ P = F') :
        nerveHomotopy (eqToHom h) = fst _ _ ≫ nerveMap (F ⋙ P) := by
      subst h
      exact nerveHomotopy_id _
    have := innerFibration_nerveMap P
    refine areNaturallyEquivalentOver_of_transformation (nerveHomotopy e.hom) (ι₀_nerveHomotopy _)
      (ι₁_nerveHomotopy _) ?_ fun k => ?_
    · rw [nerveHomotopy_comp_nerveMap_eq_whiskerRight, hw, key]
      rfl
    · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
      exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk (e.hom.app a))
        (component_nerveHomotopy e.hom a).symm (isInvertibleEdge_edgeMk_of_isIso _)

end ComparisonTheorems
