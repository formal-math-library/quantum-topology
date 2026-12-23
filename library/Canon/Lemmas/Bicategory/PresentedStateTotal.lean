/-
The trace of a state model of a 2-category given by generators and relations.
-/
import Canon.Lemmas.Bicategory.PresentedStateTrace

/-!
# The trace of a state model on all the states of a word

For a state model with finitely many labels whose local operators satisfy the interchange law
and the relations, the trace of a 2-endomorphism on all the states of its word is cyclic, so it
is additive on the split Grothendieck category, and on the class of a 1-morphism it is the
number of the states (`PresentedBicategory.exists_stateTotal`). No grading is needed.
-/

universe u₁ u₂ u₃ u₄ u₅

open CategoryTheory Bicategory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {Λ : Type u₅} {k : Type u₄} [CommRing k]
  [Finite Λ] {act : L → X → X} {ok : X → Λ → Prop} {reg : G → X} {dom cod : G → List L}
  {loc : G → List Λ → (List Λ →₀ k)} {R : X → List L → List L → Set (PreCell k L G)}

variable (hloc : ∀ g t, IsState act ok (reg g) (dom g) t →
  loc g t ∈ Finsupp.supported k k {t' | IsState act ok (reg g) (cod g) t'})
  (hexch : ∀ g g' t, reg g = wordAct act (dom g') (reg g') →
    wordAct act (dom g') (reg g') = wordAct act (cod g') (reg g') →
    IsState act ok (reg g') (dom g ++ dom g') t →
    labelOp loc (cod g).length 0 g' (labelOp loc 0 (dom g').length g (Finsupp.single t 1)) =
      labelOp loc 0 (cod g').length g (labelOp loc (dom g).length 0 g' (Finsupp.single t 1)))
  (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y →
    ∀ s, IsState act ok b x s → stateOp loc ρ (Finsupp.single s 1) = 0)

include hloc hexch hR in
/-- For every two objects there is an additive map on the morphisms of the split Grothendieck
category that sends the class of a 1-morphism to the number of the states of its word. -/
theorem exists_stateTotal (a b : X) :
    ∃ χ : ((SplitGrothendieck.mk (mk a : PresentedBicategory k act reg dom cod R) :
          SplitGrothendieck (PresentedBicategory k act reg dom cod R)) ⟶
        SplitGrothendieck.mk (mk b)) →+ k,
      ∀ f : (mk a : PresentedBicategory k act reg dom cod R) ⟶ mk b,
        χ (SplitGrothendieck.classOf f) =
          ((statesOfDeg act ok (fun _ => 0) a f.1 0).card : k) := by
  obtain ⟨χ, hχ⟩ := SplitGrothendieck.exists_trace
    (B := PresentedBicategory k act reg dom cod R) (a := mk a) (b := mk b)
    (fun f => (stateTrace (fun _ => 0) hloc hexch hR f 0).toAddMonoidHom)
    (fun {f g} η θ => by
      have key : ∀ {f g : (mk a : PresentedBicategory k act reg dom cod R) ⟶ mk b} (η : f ⟶ g),
          ∀ s ∈ statesOfDeg act ok (fun _ => 0) a f.1 0,
            stateMap hloc hexch hR f g η (Finsupp.single s 1) ∈ Finsupp.supported k k
              ((statesOfDeg act ok (fun _ => 0) a g.1 0 : Finset _) : Set (List Λ)) := by
        intro f g η s hs
        obtain ⟨m, hm, rfl⟩ := exists_cell η
        have hs' := Finsupp.single_mem_supported k (1 : k)
          (s := {s | IsState act ok a f.1 s}) (mem_statesOfDeg.1 hs).1
        rw [stateMap_cell_of_mem hloc hexch hR hm hs']
        exact Finsupp.supported_mono (fun t ht => (mem_statesOfDeg (ldeg := fun _ => 0)).2
          ⟨ht, by simp [labelsDeg]⟩) (stateOp_mem_states hloc hm hs')
      show stateTrace (fun _ => 0) hloc hexch hR f 0 (η ≫ θ) =
        stateTrace (fun _ => 0) hloc hexch hR g 0 (θ ≫ η)
      rw [stateTrace_apply, stateTrace_apply]
      simp only [stateMap_comp]
      exact sum_apply_comp_comm _ _ (key η) (key θ))
  exact ⟨χ, fun f => (hχ f (𝟙 f) (Category.id_comp _)).trans
    (stateTrace_id hloc hexch hR f 0)⟩

end PresentedBicategory
