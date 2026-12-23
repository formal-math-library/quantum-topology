import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.PathArrow

/-!
# The arrow of a path is invertible

In every simplicial space the arrow along a path of objects has the arrow along the same path,
read backwards, as inverse on both sides: the two witnesses are the doubly degenerate triangle at
the start of the path with the path at some of its corners.

## Main results

* `CobordismProgram.pathHoArrow_isIso`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace CobordismProgram

/-- The arrow of a path is invertible. -/
theorem pathHoArrow_isIso (S : SimplicialObject SSet.{0}) (γ : Δ[1] ⟶ S _⦋0⦌) :
    (pathHoArrow S γ).IsIso := by
  let x := SSet.yonedaEquiv (intervalVertex 0 ≫ γ)
  let y := SSet.yonedaEquiv (intervalVertex 1 ≫ γ)
  have hc : ∀ f : (Δ[0] : SSet.{0}) ⟶ S _⦋0⦌, f = SSet.const (SSet.yonedaEquiv f) := fun f =>
    (SSet.yonedaEquiv.symm_apply_apply f).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have h₀ : intervalVertex 0 ≫ γ = SSet.const x := hc _
  have h₁ : intervalVertex 1 ≫ γ = SSet.const y := hc _
  let σx := (S.σ 0).app (op ⦋0⦌) x
  let τ := (S.σ 0).app (op ⦋0⦌) σx
  have hτ : ∀ j : Fin 3, triangleVertex S τ j = x := fun j => by
    have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.σ (0 : Fin 2) ≫
        SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    simp only [triangleVertex, τ, σx, SimplicialObject.σ, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, ← op_comp, h, op_id, S.map_id]
    rfl
  have k₀ : ∀ j, intervalVertex 0 ≫ (SSet.const x : Δ[1] ⟶ S _⦋0⦌) =
      SSet.const (triangleVertex S τ j) := fun j => by rw [SSet.comp_const, hτ]
  have k₁ : intervalVertex 1 ≫ (SSet.const x : Δ[1] ⟶ S _⦋0⦌) = SSet.const x :=
    SSet.comp_const _ _
  have g₀ : ∀ j, intervalVertex 0 ≫ γ = SSet.const (triangleVertex S τ j) := fun j => by
    rw [h₀, hτ]
  have s : edgeSource S σx = x := mapSpace.edgeSource_σ S x
  have t : edgeTarget S σx = x := mapSpace.edgeTarget_σ S x
  let g : SSet.π₀ (mapSpace S y x) := SSet.π₀.mk (SSet.yonedaEquiv
    (mapSpace.pathPoint S σx γ (SSet.const x) (h₀.trans (congrArg SSet.const s.symm)) h₁
      ((SSet.comp_const _ _).trans (congrArg SSet.const t.symm)) k₁))
  refine ⟨⟨⟨y, x, g⟩, x, y, x, _, g, _,
    ⟨SSet.yonedaEquiv (compSpace.pathPoint S τ (SSet.const x) γ (SSet.const x)
      (k₀ 0) k₁ (g₀ 1) h₁ (k₀ 2) k₁), ?_, ?_, ?_⟩, rfl, rfl, rfl⟩,
    ⟨y, x, g⟩, y, x, y, g, _, _,
    ⟨SSet.yonedaEquiv (compSpace.pathPoint S τ γ (SSet.const x) γ
      (g₀ 0) h₁ (k₀ 1) k₁ (g₀ 2) h₁), ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_first S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 2) _ _ _ _ _ _ _ _))))
  · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_second S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 0) _ _ _ _ _ _ _ _))))
  · refine congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_composite S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 1) _ _ _ _ _ _
          ((SSet.comp_const _ _).trans (congrArg SSet.const s.symm))
          ((SSet.comp_const _ _).trans (congrArg SSet.const t.symm))))).trans ?_))
    exact mapSpace.yonedaEquiv_pathPoint_const S _ s t
  · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_first S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 2) _ _ _ _ _ _ _ _))))
  · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_second S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 0) _ _ _ _ _ _ _ _))))
  · refine (congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_composite S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ x 1) _ _ _ _ _ _
          (h₀.trans (congrArg SSet.const s.symm)) (h₀.trans (congrArg SSet.const t.symm))))))).trans
      ?_
    exact SSet.π₀.sound (edgeOfEndpoints (mapSpace.pathEdge S γ h₁)
      (mapSpace.vertex_zero_comp_pathEdge S γ h₀ h₁) (mapSpace.vertex_one_comp_pathEdge S γ h₁))

end CobordismProgram
