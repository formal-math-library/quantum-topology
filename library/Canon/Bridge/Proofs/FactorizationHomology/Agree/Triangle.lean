import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# Triangles under sections

The value of a section at a triangle is a triangle in the value at its last object. Its faces are
the values at the faces, pushed to that object.

## Main results

* `Canon.NerveSection.isEquivalenceEdge_δ_one_iff`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- Maps of simplicial sets keep equivalence edges. -/
theorem isEquivalenceEdge_app {A B : SSet.{u}} (φ : A ⟶ B) {e : A _⦋1⦌}
    (h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (φ.app _ e)) := by
  obtain ⟨J⟩ := h
  exact SSet.isEquivalenceEdge_of_edge_eq (e := (SSet.Edge.mk' e).map φ) rfl ⟨J.map φ⟩

/-- Pushing along an isomorphism reflects equivalence edges. -/
theorem isEquivalenceEdge_map_iff {a b : I} (f : a ⟶ b) [IsIso f] (e : (F.obj a) _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map f).app _ e)) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e) := by
  refine ⟨fun h ↦ ?_, isEquivalenceEdge_app _⟩
  have h' := isEquivalenceEdge_app (F.map (inv f)) h
  have e' : (F.map (inv f)).app _ ((F.map f).app _ e) = e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      ((F.map_comp f (inv f)).symm.trans ((congrArg F.map (IsIso.hom_inv_id f)).trans
        (F.map_id a))) _) e
  rwa [e'] at h'

/-- At a triangle whose last edge goes to an equivalence, the long edge goes to an equivalence
exactly when the first one does after pushing it to the last object. -/
theorem isEquivalenceEdge_δ_one_iff (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (s : NerveSection p F) (t : X _⦋2⦌)
    (h₀ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) (X.δ 0 t)))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) (X.δ 1 t))) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        ((F.map (lastHom p (SimplexCategory.δ (2 : Fin 3)).op t)).app _
          (s.app (m := op ⦋1⦌) (X.δ 2 t)))) := by
  have := hF (chain p t).right
  have iso : ∀ i : Fin 3, (SimplexCategory.δ i).toOrderHom (Fin.last 1) = Fin.last 2 →
      IsIso (lastHom p (SimplexCategory.δ i).op t) := by
    intro i hi
    have key : ∀ (k : Fin 3), k = Fin.last 2 →
        IsIso ((chain p t).map (homOfLE (Fin.le_last k))) := by
      rintro _ rfl
      exact (congrArg (fun φ ↦ IsIso ((chain p t).map φ)) (Subsingleton.elim _ (𝟙 _))).mpr
        (by rw [CategoryTheory.Functor.map_id]; infer_instance)
    have := key _ hi
    exact IsIso.comp_isIso
  have := iso 0 rfl
  have := iso 1 rfl
  have h := isEquivalenceEdge_triangle (Z := F.obj (chain p t).right) (s.app t)
  have conv : ∀ i : Fin 3, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' ((F.obj (chain p t).right).δ i (s.app t))) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map (lastHom p (SimplexCategory.δ i).op t)).app _
        (s.app (m := op ⦋1⦌) (X.δ i t)))) := fun i ↦ by
    rw [show (F.obj (chain p t).right).δ i (s.app t) = _ from
      (s.compat (SimplexCategory.δ i).op t).symm]
    rfl
  have h₀' := (conv 0).2 ((isEquivalenceEdge_map_iff _ _).2 h₀)
  exact ((isEquivalenceEdge_map_iff _ _).symm.trans (conv 1).symm).trans
    ((h h₀').symm.trans (conv 2))

end Canon.NerveSection
