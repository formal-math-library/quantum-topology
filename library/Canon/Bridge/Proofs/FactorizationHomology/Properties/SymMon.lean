import Canon.Bridge.Proofs.InfinityCat.Powers.Composition
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.Lemmas.FactorizationHomology.Properties.CoCartesianExact
import Canon.Lemmas.InfinityCat.CoherentTriangle

/-!
# Symmetric monoidal maps on framed manifolds

A map over pointed finite sets that sends exact morphisms of families of pieces to coCartesian
edges is symmetric monoidal.

## Main results

* `FactorizationHomology.FrOp.isSymMonFunctor_of_isExact`.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace FrOp

/-- The edge of an identity is degenerate. -/
theorem ofNerve_app_mk₁_id (X : FrFam.{w} n) :
    (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 X)) = (FrOp.{w} n).σ 0 (vertex X) := by
  have h := SSet.σ_naturality_apply (ofNerve.{w} n) (0 : Fin 1) (ComposableArrows.mk₀ X)
  rw [nerve.σ₀_mk₀_eq] at h
  exact h.trans (congrArg _ (congrArg ((ofNerve n).app _) (ComposableArrows.ext₀ rfl)))

variable {V : SSet.{w}} {q : V ⟶ NFin.{w}} {F : FrOp.{w} n ⟶ V}

/-- A map sends the edge of a morphism with a homotopy inverse to an equivalence. -/
theorem isEquivalenceEdge_app_of_homotopyInverse {X Y : FrFam.{w} n} (g : X ⟶ Y) (g' : Y ⟶ X)
    (γ₁ : (SimplicialCategory.sHom X X) _⦋1⦌) (γ₂ : (SimplicialCategory.sHom Y Y) _⦋1⦌)
    (h₁ : (SimplicialCategory.sHom X X).δ 1 γ₁ = SimplicialCategory.homEquiv' X X (𝟙 X))
    (h₁' : (SimplicialCategory.sHom X X).δ 0 γ₁ = SimplicialCategory.homEquiv' X X (g ≫ g'))
    (h₂ : (SimplicialCategory.sHom Y Y).δ 1 γ₂ = SimplicialCategory.homEquiv' Y Y (𝟙 Y))
    (h₂' : (SimplicialCategory.sHom Y Y).δ 0 γ₂ = SimplicialCategory.homEquiv' Y Y (g' ≫ g)) :
    SSet.IsEquivalenceEdge_o
      (Edge.mk' (F.app _ ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g)))) := by
  let E : ∀ {A B : FrFam.{w} n}, (A ⟶ B) →
      Edge (F.app _ (vertex A)) (F.app _ (vertex B)) := fun {A B} h =>
    Edge.mk (F.app _ ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ h)))
      (((SSet.δ_naturality_apply F 1 _).symm).trans (congrArg _ (δ_one_ofNerve_app_mk₁ h)))
      (((SSet.δ_naturality_apply F 0 _).symm).trans (congrArg _ (δ_zero_ofNerve_app_mk₁ h)))
  have hid : ∀ A : FrFam.{w} n, (E (𝟙 A)).edge = (Edge.id (F.app _ (vertex A))).edge := fun A => by
    change F.app _ _ = V.σ 0 (F.app _ (vertex A))
    rw [ofNerve_app_mk₁_id, SSet.σ_naturality_apply]
  refine SSet.isEquivalenceEdge_of_edge_eq (e := E g) rfl ⟨⟨E g', ?_, ?_⟩⟩
  · refine Edge.CompStruct.mk (F.app _ (CoherentNerve.triangle g g' γ₁ h₁')) ?_ ?_ ?_
    · exact (SSet.δ_naturality_apply F 2 _).symm.trans
        (congrArg _ (CoherentNerve.δ_two_triangle g g' γ₁ h₁'))
    · exact (SSet.δ_naturality_apply F 0 _).symm.trans
        (congrArg _ (CoherentNerve.δ_zero_triangle g g' γ₁ h₁'))
    · refine (SSet.δ_naturality_apply F 1 _).symm.trans ((congrArg _
        (CoherentNerve.δ_one_triangle g g' γ₁ h₁')).trans ?_)
      rw [h₁, Equiv.symm_apply_apply]
      exact hid X
  · refine Edge.CompStruct.mk (F.app _ (CoherentNerve.triangle g' g γ₂ h₂')) ?_ ?_ ?_
    · exact (SSet.δ_naturality_apply F 2 _).symm.trans
        (congrArg _ (CoherentNerve.δ_two_triangle g' g γ₂ h₂'))
    · exact (SSet.δ_naturality_apply F 0 _).symm.trans
        (congrArg _ (CoherentNerve.δ_zero_triangle g' g γ₂ h₂'))
    · refine (SSet.δ_naturality_apply F 1 _).symm.trans ((congrArg _
        (CoherentNerve.δ_one_triangle g' g γ₂ h₂')).trans ?_)
      rw [h₂, Equiv.symm_apply_apply]
      exact hid Y

/-- A map over pointed finite sets that sends exact morphisms to coCartesian edges is symmetric
monoidal. -/
theorem isSymMonFunctor_of_isExact (hq : InnerFibration q) (hF : F ≫ q = proj.{w} n)
    (h : ∀ (X Y : FrFam.{w} n) (f : X ⟶ Y), FrFam.Hom.IsExact f →
      IsCoCartesianEdge q (F.app _ ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))) :
    IsSymMonFunctor (proj.{w} n) q F := by
  refine ⟨hF, fun ε hε => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := exists_eq_ofNerve_app_mk₁ ε
  obtain ⟨X', e, g, g', γ₁, γ₂, he, hfac, h₁, h₁', h₂, h₂'⟩ :=
    exists_isExact_comp_of_isCoCartesianEdge f hε
  have hδ : ∀ k : Fin 3, V.δ k (F.app _ ((ofNerve n).app (op ⦋2⦌) (ComposableArrows.mk₂ e g))) =
      F.app _ ((ofNerve n).app (op ⦋1⦌) ((nerve _).δ k (ComposableArrows.mk₂ e g))) := fun k =>
    ((SSet.δ_naturality_apply F k _).symm).trans
      (congrArg _ (SSet.δ_naturality_apply (ofNerve.{w} n) k _).symm)
  have key := IsCoCartesianEdge.comp_triangle hq
    (F.app _ ((ofNerve n).app (op ⦋2⦌) (ComposableArrows.mk₂ e g))) ?_ ?_
  · rwa [hδ 1, nerve.δ₁_mk₂_eq, hfac] at key
  · rw [hδ 2, nerve.δ₂_mk₂_eq]
    exact h _ _ e he
  · rw [hδ 0, nerve.δ₀_mk₂_eq]
    exact isCoCartesianEdge_of_isEquivalenceEdge hq
      (isEquivalenceEdge_app_of_homotopyInverse g g' γ₁ γ₂ h₁ h₁' h₂ h₂')

end FrOp

end FactorizationHomology
