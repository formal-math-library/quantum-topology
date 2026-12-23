/-
Objects placed at vertices of a graph of moves and bends are related.
-/
import Mathlib.Logic.Relation

/-!
# Spreading a relation along moves and bends

Objects are placed at sides, and the sides are joined by moves and by bends, which raise the
genus.  If two objects at one side are related, objects follow moves, a bend of a side carrying an
object gives a related pair, and bends follow moves and have common bends, then objects at sides
in one class of moves and bends are related.  The sides that carry no object are passed through
their bends.

## Main results

* `FloerAnalysis.MOV.rel_of_eqvGen`.
-/

namespace FloerAnalysis.MOV

variable {ι X : Type*} {Move Bend : ι → ι → Prop} {P : ι → X → Prop} {J : X → X → Prop}

/-- Objects placed at two sides joined by moves and bends are related. -/
theorem rel_of_eqvGen (hJ : Equivalence J)
    (same : ∀ U x y, P U x → P U y → J x y)
    (move : ∀ U V x, Move U V → P U x → P V x)
    (stab : ∀ U V, Bend U V → (∃ x, P U x) → ∃ x y, P U x ∧ P V y ∧ J x y)
    (bendExists : ∀ U, ∃ V, Bend U V) (placed : ∀ U V, Bend U V → ∃ y, P V y)
    (follow : ∀ U V U', Bend U V → Move U U' → ∃ V', Bend U' V' ∧ Move V V')
    (common : ∀ U V₁ V₂, Bend U V₁ → Bend U V₂ →
      ∃ V W, Move V₂ V ∧ Bend V₁ W ∧ Bend V W)
    {U U' : ι} (h : Relation.EqvGen (fun A B => Move A B ∨ Bend A B) U U') :
    ∀ x y, P U x → P U' y → J x y := by
  -- the class of a side: what is related to an object at a bend of it
  let C : ι → X → Prop := fun A x => ∃ V y, Bend A V ∧ P V y ∧ J x y
  have up : ∀ A V x, Bend A V → P A x → ∃ y, P V y ∧ J x y := by
    intro A V x hb hx
    obtain ⟨x₀, y, hx₀, hy, hxy⟩ := stab A V hb ⟨x, hx⟩
    exact ⟨y, hy, hJ.trans (same A x x₀ hx hx₀) hxy⟩
  have class_rel : ∀ A x x', C A x → C A x' → J x x' := by
    rintro A x x' ⟨V₁, y₁, hb₁, hy₁, hxy₁⟩ ⟨V₂, y₂, hb₂, hy₂, hxy₂⟩
    obtain ⟨V, W, hm, hW₁, hW⟩ := common A V₁ V₂ hb₁ hb₂
    obtain ⟨u, hu, hyu⟩ := up V₁ W y₁ hW₁ hy₁
    obtain ⟨v, hv, hyv⟩ := up V W y₂ hW (move V₂ V y₂ hm hy₂)
    exact hJ.trans hxy₁ (hJ.trans hyu (hJ.trans (same W u v hu hv)
      (hJ.trans (hJ.symm hyv) (hJ.symm hxy₂))))
  have mem_class : ∀ A x, P A x → C A x := by
    intro A x hx
    obtain ⟨V, hV⟩ := bendExists A
    obtain ⟨y, hy, hxy⟩ := up A V x hV hx
    exact ⟨V, y, hV, hy, hxy⟩
  have nonempty : ∀ A, ∃ x, C A x := by
    intro A
    obtain ⟨V, hV⟩ := bendExists A
    obtain ⟨y, hy⟩ := placed A V hV
    exact ⟨y, V, y, hV, hy, hJ.refl y⟩
  have edge : ∀ A B, Move A B ∨ Bend A B → ∃ x, C A x ∧ C B x := by
    rintro A B (hm | hb)
    · obtain ⟨x, V, y, hV, hy, hxy⟩ := nonempty A
      obtain ⟨V', hV', hVV'⟩ := follow A V B hV hm
      exact ⟨x, ⟨V, y, hV, hy, hxy⟩, V', y, hV', move V V' y hVV' hy, hxy⟩
    · obtain ⟨y, hy⟩ := placed A B hb
      exact ⟨y, ⟨B, y, hb, hy, hJ.refl y⟩, mem_class B y hy⟩
  have key : ∀ A B, Relation.EqvGen (fun A B => Move A B ∨ Bend A B) A B →
      ∀ x y, C A x → C B y → J x y := by
    intro A B hAB
    induction hAB with
    | rel A B hr =>
      intro x y hx hy
      obtain ⟨u, huA, huB⟩ := edge A B hr
      exact hJ.trans (class_rel A x u hx huA) (class_rel B u y huB hy)
    | refl A => exact class_rel A
    | symm A B _ ih => exact fun x y hx hy => hJ.symm (ih y x hy hx)
    | trans A B D _ _ ih₁ ih₂ =>
      intro x y hx hy
      obtain ⟨u, hu⟩ := nonempty B
      exact hJ.trans (ih₁ x u hx hu) (ih₂ u y hu hy)
  exact fun x y hx hy => key U U' h x y (mem_class U x hx) (mem_class U' y hy)

end FloerAnalysis.MOV
