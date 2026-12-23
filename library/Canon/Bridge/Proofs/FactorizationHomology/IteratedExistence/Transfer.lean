import Canon.Bridge.Proofs.FactorizationHomology.Agree.Triangle
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SectionEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceTrans
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtended

/-!
# Edges inverted by equivalent sections

Equivalent sections invert the same edges: in the square of an edge and the interval the sides
along the interval are inverted.

## Main results

* `Canon.NerveSection.IsEquivalentTo.isEquivalenceEdge_app`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- At a triangle whose first edge goes to an equivalence after pushing it to the last object, the
last edge goes to an equivalence exactly when the long one does. -/
theorem isEquivalenceEdge_δ_zero_iff (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (s : NerveSection p F) (t : X _⦋2⦌)
    (h₂ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) (X.δ 2 t)))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) (X.δ 0 t))) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) (X.δ 1 t))) := by
  have := hF (chain p t).right
  have iso : ∀ k : Fin 3, k = Fin.last 2 →
      IsIso ((chain p t).map (homOfLE (Fin.le_last k))) := by
    rintro _ rfl
    exact (congrArg (fun φ ↦ IsIso ((chain p t).map φ)) (Subsingleton.elim _ (𝟙 _))).mpr
      (by rw [CategoryTheory.Functor.map_id]; infer_instance)
  have hi : ∀ i : Fin 3, (SimplexCategory.δ i).toOrderHom (Fin.last 1) = Fin.last 2 →
      IsIso (lastHom p (SimplexCategory.δ i).op t) := fun i h ↦
    have := iso _ h
    IsIso.comp_isIso
  have := hi 0 rfl
  have := hi 1 rfl
  have conv : ∀ i : Fin 3, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' ((F.obj (chain p t).right).δ i (s.app t))) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map (lastHom p (SimplexCategory.δ i).op t)).app _
        (s.app (m := op ⦋1⦌) (X.δ i t)))) := fun i ↦ by
    rw [show (F.obj (chain p t).right).δ i (s.app t) = _ from
      (s.compat (SimplexCategory.δ i).op t).symm]
    rfl
  refine ((isEquivalenceEdge_map_iff _ _).symm.trans (conv 0).symm).trans ?_
  refine (isEquivalenceEdge_triangle_left (Z := F.obj (chain p t).right) (s.app t)
    ((conv 2).2 (isEquivalenceEdge_app _ h₂))).trans ?_
  exact (conv 1).trans (isEquivalenceEdge_map_iff _ _)

/-- An edge inverted by a section is inverted by an equivalent one. -/
theorem IsEquivalentTo.isEquivalenceEdge_app (hF : ∀ i, SSet.Quasicategory (F.obj i))
    {s t : NerveSection p F} (h : s.IsEquivalentTo t.app) (x : X _⦋1⦌)
    (ht : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) x))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) x)) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  let Z : SSet.{0} := X ⊗ (Δ[1] : SSet.{0})
  let i₀₁ : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let c : Fin 2 → (Δ[1] : SSet.{0}) _⦋1⦌ := fun k ↦ SSet.stdSimplex.const 1 k _
  have time : ∀ (y : X _⦋0⦌), SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (H.app (m := op ⦋1⦌) (X.σ 0 y, i₀₁))) := fun y ↦ by
    have e : X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = X.σ 0 y :=
      congrArg (fun k ↦ X.map k y)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    exact isEquivalenceEdge_app_congr (s := H) (congrArg (fun z ↦ ((z, i₀₁) : Z _⦋1⦌)) e) (hH y)
  let u : Z _⦋2⦌ := (X.σ 0 x, (Δ[1] : SSet.{0}).σ 1 i₀₁)
  let v : Z _⦋2⦌ := (X.σ 1 x, (Δ[1] : SSet.{0}).σ 0 i₀₁)
  have hd : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌) (x, i₀₁))) := by
    have e₀ : Z.δ 0 u = (x, c 1) := Prod.ext (SSet.δ_comp_σ_self_apply (i := (0 : Fin 2)) x)
      (SSet.stdSimplex.ext _ _ fun m ↦ by fin_cases m <;> rfl)
    have e₁ : Z.δ 1 u = (x, i₀₁) := Prod.ext (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) x)
      (SSet.stdSimplex.ext _ _ fun m ↦ by fin_cases m <;> rfl)
    have e₂ : Z.δ 2 u = (X.σ 0 (X.δ 1 x), i₀₁) :=
      Prod.ext (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) x)
        (SSet.stdSimplex.ext _ _ fun m ↦ by fin_cases m <;> rfl)
    have hl := isEquivalenceEdge_δ_zero_iff hF H u
      (isEquivalenceEdge_app_congr (s := H) e₂.symm (time _))
    refine isEquivalenceEdge_app_congr (s := H) e₁ (hl.1 ?_)
    refine isEquivalenceEdge_app_congr (s := H) e₀.symm ?_
    exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (h₁ x).symm ht
  have e₀ : Z.δ 0 v = (X.σ 0 (X.δ 0 x), i₀₁) :=
    Prod.ext (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl x)
      (SSet.stdSimplex.ext _ _ fun m ↦ by fin_cases m <;> rfl)
  have e₁ : Z.δ 1 v = (x, i₀₁) := Prod.ext (SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) x)
    (SSet.stdSimplex.ext _ _ fun m ↦ by fin_cases m <;> rfl)
  have e₂ : Z.δ 2 v = (x, c 0) := Prod.ext (SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) x)
    (SSet.stdSimplex.ext _ _ fun m ↦ by fin_cases m <;> rfl)
  have hr := (isEquivalenceEdge_δ_one_iff hF H v
    (isEquivalenceEdge_app_congr (s := H) e₀.symm (time _))).1
      (isEquivalenceEdge_app_congr (s := H) e₁.symm hd)
  have : IsIso (lastHom (fst X (Δ[1] : SSet.{0}) ≫ p) (SimplexCategory.δ (2 : Fin 3)).op v) := by
    have : IsIso ((chain (fst X (Δ[1] : SSet.{0}) ≫ p) v).map
        (homOfLE (Fin.le_last ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (Fin.last 1))))) := by
      show IsIso ((p.app _ (X.σ 1 x)).map (homOfLE (Fin.le_last (1 : Fin 3))))
      rw [SSet.σ_naturality_apply]
      exact (congrArg IsIso ((p.app _ x).map_id _)).mpr inferInstance
    exact IsIso.comp_isIso
  exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (h₀ x)
    (isEquivalenceEdge_app_congr (s := H) e₂ ((@isEquivalenceEdge_map_iff I _ F _ _ _ this _).1 hr))

end Canon.NerveSection
