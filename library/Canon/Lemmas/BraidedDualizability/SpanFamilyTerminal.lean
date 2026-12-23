/-
Families of arrows with given witnesses over diagrams of points.
-/
import Canon.Lemmas.HigherCat.NaturalSpanTerminal

/-!
# Families of arrows with given witnesses over diagrams of points

* `BraidedDualizability.exists_squares_of_isTerminal`: through a span of n-uple simplicial
  spaces all of whose levels are points, any witnesses carry any objects and arrows.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace

open TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare)

namespace BraidedDualizability

/-- If every level of the three targets of a span is a point, any witnesses in the source are
carried to any objects and arrows, up to invertible arrows. -/
theorem exists_squares_of_isTerminal {m : ℕ} {P A B C : NUpleSimplicialSpace.{u} (m + 1)}
    (hA : ∀ K, Nonempty (IsTerminal (A.obj K))) (hB : ∀ K, Nonempty (IsTerminal (B.obj K)))
    (hC : ∀ K, Nonempty (IsTerminal (C.obj K))) (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ C)
    {T : Type*} {S : T → T → Type*} (F : T → A.Obj × B.Obj × C.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj)
    (t : T → P.Obj) (u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj) :
    ∃ (a : ∀ τ, (A.homSpace (objMap α (t τ)) (F τ).1).Obj)
      (b : ∀ τ, (B.homSpace (objMap β (t τ)) (F τ).2.1).Obj)
      (c : ∀ τ, (C.homSpace (objMap γ (t τ)) (F τ).2.2).Obj),
      (∀ τ, IsInvertibleArrow A (a τ) ∧ IsInvertibleArrow B (b τ) ∧
          IsInvertibleArrow C (c τ)) ∧
        ∀ {τ τ' : T} (s : S τ τ'),
          IsCommutingSquare A (objMap (homSpaceMap α (t τ) (t τ')) (u s)) (a τ') (a τ)
              (Fm s).1 ∧
            IsCommutingSquare B (objMap (homSpaceMap β (t τ) (t τ')) (u s)) (b τ') (b τ)
                (Fm s).2.1 ∧
              IsCommutingSquare C (objMap (homSpaceMap γ (t τ) (t τ')) (u s)) (c τ') (c τ)
                (Fm s).2.2 := by
  have hom : ∀ {X : NUpleSimplicialSpace.{u} (m + 1)}
      (_ : ∀ K, Nonempty (IsTerminal (X.obj K))) (x y : X.Obj), Nonempty (X.homSpace x y).Obj :=
    fun hX x y => nonempty_obj_of_isTerminal _ (nonempty_isTerminal_homSpace_obj _ hX x y)
  exact ⟨fun τ => (hom hA _ _).some, fun τ => (hom hB _ _).some, fun τ => (hom hC _ _).some,
    fun τ => ⟨isInvertibleArrow_of_isTerminal A hA _, isInvertibleArrow_of_isTerminal B hB _,
      isInvertibleArrow_of_isTerminal C hC _⟩,
    fun s => ⟨isCommutingSquare_of_isTerminal A hA _ _ _ _,
      isCommutingSquare_of_isTerminal B hB _ _ _ _,
      isCommutingSquare_of_isTerminal C hC _ _ _ _⟩⟩

end BraidedDualizability
