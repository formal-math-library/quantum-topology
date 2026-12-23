import Canon.AlgebraicTopology.CofibrationCategory.Basic.Infinity

universe u

namespace SSet

namespace CofibrationCategoryInfinitySanity

open CategoryTheory Simplicial

variable {X : SSet.{u}}

/-- Agreement (trivial homotopy theory): an ∞-category with an initial object and all pushouts,
every map being a weak equivalence and a cofibration, is a cofibration category. This is stated
dually on `X.op`, in terms of a terminal object and pullback squares. -/
theorem isCofibrationCategory_univ [Quasicategory X.op] {e : X.op _⦋0⦌}
    (he : IsHomTerminal X.op e)
    (hpb : ∀ ⦃x y y' : X.op _⦋0⦌⦄ (f : Edge x y) (v : Edge y' y), ∃ (x' : X.op _⦋0⦌)
      (f' : Edge x' y') (u : Edge x' x) (h : Edge x' y) (τ₁ : Edge.CompStruct f' v h)
      (τ₂ : Edge.CompStruct u f h), IsPullbackSquare τ₁ τ₂) :
    (FibrationData.mk e Set.univ Set.univ : FibrationData X.op).IsCofibrationCategory where
  toIsClassOfFibrations :=
    { quasicategory := inferInstance
      isHomTerminal := he
      id_mem _ := trivial
      comp_mem := by intros; trivial
      exists_isPullbackSquare := by intro x y y' f v _ _ _ _; exact hpb f v
      mem_of_isPullbackSquare := by intros; trivial }
  id_mem_weakEquivalences _ := trivial
  twoOutOfThree := by intros; exact ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  weakEquivalences_of_isPullbackSquare := by intros; trivial
  factorization := by
    intro x y f _
    exact ⟨x, Edge.id x, f, trivial, trivial, ⟨Edge.CompStruct.idComp f⟩⟩

/-- Non-instance: with no cofibrations there is no ∞-category with weak equivalences and
cofibrations (the identities are cofibrations). -/
theorem not_isCofibrationCategory_of_fibrations_eq_empty (e : X.op _⦋0⦌)
    (W : Set (X.op _⦋1⦌)) :
    ¬ (FibrationData.mk e W ∅ : FibrationData X.op).IsCofibrationCategory := by
  intro h
  exact h.id_mem e

/-- Characterisation of cofibrant objects: `x` is cofibrant iff some edge `∅ ⟶ x` of `X` is a
cofibration. -/
theorem isCofibrant_iff {S : FibrationData X.op} {x : X _⦋0⦌} :
    S.IsCofibrant x ↔
      ∃ t : Edge (opObjEquiv S.final) x, opObjEquiv.symm t.edge ∈ S.fibrations := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Edge.mk (opObjEquiv t.edge) ?_ ?_, ht⟩
    · have h := t.tgt_eq
      rw [op_δ] at h
      exact (Equiv.symm_apply_eq _).1 h
    · have h := t.src_eq
      rw [op_δ] at h
      exact (Equiv.symm_apply_eq _).1 h
  · rintro ⟨t, ht⟩
    refine ⟨Edge.mk (opObjEquiv.symm t.edge) ?_ ?_, ht⟩
    · rw [op_δ]
      exact (Equiv.symm_apply_eq _).2 t.tgt_eq
    · rw [op_δ]
      exact (Equiv.symm_apply_eq _).2 t.src_eq

/-- Degenerate case: the initial object `∅` is cofibrant. -/
theorem isCofibrant_final {S : FibrationData X.op} (hS : S.IsCofibrationCategory) :
    S.IsCofibrant (opObjEquiv S.final) :=
  ⟨Edge.id _, hS.id_mem _⟩

end CofibrationCategoryInfinitySanity

end SSet

