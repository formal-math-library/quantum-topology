import Canon.Lemmas.BordismPresentation.StringNet.ReversedTwice

/-!
# Graphs that arise by reversing all edges

Every coloured graph whose edges have colours of the form `D X`, where `D X` is a dual of `X`,
arises from another one when all edges are reversed.

## Main results

* `BordismPresentation.StringNets.exists_reverse_back`: the other graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- Equal colours of the edges give the identity of the words at a vertex. -/
theorem endsIso_refl {n : ℕ} (col : Fin n → C) : ∀ H : List (Fin n × Bool),
    endsIso (fun e => Iso.refl (col e)) H = Iso.refl _
  | [] => rfl
  | (e, b) :: H => by
    refine Iso.ext ((congrArg₂ (· ⊗ₘ ·) ?_ (congrArg Iso.hom (endsIso_refl col H))).trans
      (id_tensorHom_id _ _))
    cases b
    exacts [rightAdjointMate_id, rfl]

variable [PivotalCategoryB C] {D : C → C} (θ : ∀ X : C, (Xᘁ : C) ≅ D X)

/-- **Every graph whose edges have dual colours arises by reversing all edges** of the graph with
its edges reversed: the duals `D' Y` may be chosen such that they do this and give back the colours
in `P`, which have different duals. -/
theorem exists_reverse_back {P : Set C} (hP : InjOn D P) :
    ∃ (D' : C → C) (θ' : ∀ Y : C, (Yᘁ : C) ≅ D' Y), (∀ X ∈ P, D' (D X) = X) ∧
      ∀ G : GraphData C S, (∀ e, G.colour e ∈ range D) → ∀ K,
        (reverseData θ (reverseData θ' G)).AgreeOutside G K := by
  have key : ∀ Y : C, ∃ (Z : C) (i : (Yᘁ : C) ≅ Z), (∀ X ∈ P, D X = Y → Z = X) ∧
      (Y ∈ range D → ∃ h : Y = D Z,
        (PivotalCategoryB.pivotalIso Y).hom ≫ (i.inv)ᘁ ≫ (θ Z).hom = eqToHom h) := by
    intro Y
    by_cases h : Y ∈ range D
    · obtain ⟨Z, rfl, hZ⟩ : ∃ Z, D Z = Y ∧ ∀ X ∈ P, D X = Y → Z = X := by
        by_cases h' : ∃ X ∈ P, D X = Y
        · obtain ⟨X, hX, rfl⟩ := h'
          exact ⟨X, rfl, fun X' hX' h => hP hX hX' h.symm⟩
        · obtain ⟨Z, rfl⟩ := h
          exact ⟨Z, rfl, fun X hX h => absurd ⟨X, hX, h⟩ h'⟩
      refine ⟨Z, (dualDualIso θ Z).symm, hZ, fun _ => ⟨rfl, ?_⟩⟩
      rw [Iso.symm_inv, dualDualIso_mate, Iso.hom_inv_id, eqToHom_refl]
    · exact ⟨_, Iso.refl _, fun X _ hX => absurd ⟨X, hX⟩ h, fun h' => absurd h' h⟩
  choose D' θ' h1 h2 using key
  refine ⟨D', θ', fun X hX => h1 (D X) X hX rfl, fun G hG' K => ?_⟩
  have hG : ∀ (col : Fin G.numEdges → C) (ε : ∀ e, G.colour e ≅ col e),
      (∀ e, ∃ h, ε e = eqToIso h) → ({ G with
        colour := col
        vertexColour := fun v => G.vertexColour v ≫ (endsIso ε (G.halfEdges v)).hom } :
          GraphData C S) = G := by
    intro col ε hε
    obtain rfl : G.colour = col := funext fun e => (hε e).1
    obtain rfl : ε = fun e => Iso.refl _ := funext fun e => (hε e).2
    simp [endsIso_refl]
  have h := agreeOutside_reverse_reverse θ' θ G K
  rw [hG _ _ fun e => (h2 _ (hG' e)).imp fun _ he => Iso.ext ((Category.assoc _ _ _).trans he)] at h
  exact ⟨h.2, h.1⟩

end BordismPresentation.StringNets
