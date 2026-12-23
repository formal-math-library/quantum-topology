import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.MorphismLeftZigzag
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.ZigzagChain

/-!
# The adjoint of a morphism between objects with duals

A morphism `M : A → B` with duals at both ends, a partner `σM` and squares over the evaluations
and coevaluations has as left adjoint the composite of `B ⊗ c₁`, `B ⊗ σM ⊗ A` and `e₁ ⊗ A`: on a
chain of `M`, the adjoint, `M` and the adjoint there are a unit and a counit, the first zigzag
invertible and the second split.

## Main results

* `HigherCat.PointedMorita.MorphismDuals.exists_isZigzagChain`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

variable {C : SquareCalculus.{u}} {P : PathClass C} {A B : C.Ob 0}

namespace MorphismDuals

open SquareData

variable {DA : ObjectDuals P A} {DB : ObjectDuals P B} {M σM : C.Ob 1} {S T : C.Mor 1}

/-- The adjoint of a morphism: a composite of `B ⊗ c₁`, `B ⊗ σM ⊗ A` and `e₁ ⊗ A` beside `M`,
with a unit and a counit. -/
theorem exists_isZigzagChain (h : MorphismDuals DA DB M σM S T) (hT : C.toSquareData.HasTwists) :
    ∃ (Z : C.Ob 3) (Ω : C.Ob 4) (η ε : C.Mor 1),
      C.res (vtx ![0, 1]) Z = C.ten (C.deg 1 B) DA.c₁ ∧
      C.res (vtx ![1, 2]) Z = C.ten (C.deg 1 B) (C.ten σM (C.deg 1 A)) ∧
      C.res (vtx ![2, 3]) Z = C.ten DB.e₁ (C.deg 1 A) ∧
      C.res (vtx ![0, 1]) Ω = M ∧ C.res (vtx ![1, 2]) Ω = C.res (vtx ![0, 3]) Z ∧
      C.res (vtx ![2, 3]) Ω = M ∧ C.res (vtx ![2, 3, 4]) Ω = C.res (vtx ![0, 1, 2]) Ω ∧
      C.IsZigzagChain Ω η ε := by
  obtain ⟨K⟩ := h.nonempty_chains
  obtain ⟨U⟩ := h.nonempty_unitData K
  obtain ⟨V⟩ := h.nonempty_counitData K
  obtain ⟨Ω, Ω₁, Ω₂₃₄, W', V', Ws', Wt', W'₀₁, W'₁₂, Vs', Vt', V'₀₁, V'₁₂, hleft⟩ :=
    h.exists_left_zigzag hT U V
  obtain ⟨W, V₀, Ws, Wt, W₀₁, W₁₂, Vs, Vt, V₀₁, V₁₂, hright⟩ := h.exists_right_zigzag U V
  obtain ⟨-, WB₀₁, WB₄₅, -⟩ := K.res_WB h
  have eΩ : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋3⦌), C.res (θ ≫ vtx ![0, 1, 2, 3]) Ω =
      C.res (θ ≫ vtx ![0, 1, 4, 5]) K.WB := fun θ => by rw [← C.res_res, Ω₁, C.res_res]
  have WB₁ : C.res (vtx ![1]) K.WB = B := by
    rw [← C.res_res_eq (vtx ![1]) (vtx ![0, 1]) (by decide), WB₀₁, h.M₁]
  have WB₄ : C.res (vtx ![4]) K.WB = A := by
    rw [← C.res_res_eq (vtx ![0]) (vtx ![4, 5]) (by decide), WB₄₅, h.M₀]
  have front : ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋4⦌), C.res (θ ≫ vtx ![0, 1, 2, 3, 5]) K.WB =
      C.res (θ ≫ vtx ![0, 1, 2, 3, 5]) K.WBz := fun θ => by
    rw [← C.res_res, K.WB_front, C.res_res]
  refine ⟨C.res (vtx ![1, 2, 3, 4]) K.WB, Ω, U.unit, V.counit, ?_, ?_, ?_, ?_, ?_, ?_, Ω₂₃₄,
    { src_unit := ?_, tgt_unit := ?_, unit_sides := U.unit_sides, src_counit := ?_,
      tgt_counit := ?_, counit_sides := V.counit_sides,
      right_zigzag := ⟨W, V₀, ?_, ?_, W₀₁, W₁₂, ?_, ?_, V₀₁, V₁₂, hright⟩,
      left_zigzag := ⟨W', V', Ws', Wt', W'₀₁, W'₁₂, Vs', Vt', V'₀₁, V'₁₂, hleft⟩ }⟩
  · rw [C.res_res_eq _ _ (show _ = vtx ![1, 2] ≫ vtx ![0, 1, 2, 3, 5] by decide), front,
      ← C.res_res_eq (vtx ![1, 2]) (vtx ![0, 1, 2, 3, 4]) (by decide) K.WBz, K.WBz_front,
      C.res_ten, C.res_res_eq _ _ (show _ = vtx ![1, 1] by decide),
      C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), h.M₁,
      C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide), K.N₀₁]
  · rw [C.res_res_eq _ _ (show _ = vtx ![2, 3] ≫ vtx ![0, 1, 2, 3, 5] by decide), front,
      ← C.res_res_eq (vtx ![2, 3]) (vtx ![0, 1, 2, 3, 4]) (by decide) K.WBz, K.WBz_front,
      C.res_ten, C.res_res_eq _ _ (show _ = vtx ![1, 1] by decide),
      C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), h.M₁,
      C.res_res_eq _ _ (show _ = vtx ![0, 1] ≫ vtx ![1, 2, 3] by decide), ← C.res_res, K.N₁₂₃,
      C.res_ten, C.res_res_eq _ _ (show _ = vtx ![0, 1] by decide),
      C.res_res_eq _ _ (show _ = vtx ![0, 0] by decide), C.res_vtx_id,
      C.res_eq_deg (vtx ![0, 0]) (vtx ![0]) (by decide), h.M₀]
  · rw [C.res_res_eq _ _ (show _ = vtx ![1, 2] ≫ vtx ![2, 3, 4, 5] by decide), ← C.res_res,
      K.WB_back, C.res_ten, C.res_res_eq _ _ (show _ = vtx ![1, 2] by decide), K.J₁₂,
      C.res_res_eq _ _ (show _ = vtx ![0, 0] by decide),
      C.res_eq_deg (vtx ![0, 0]) (vtx ![0]) (by decide), h.M₀]
  · rw [C.res_congr (show _ = vtx ![0, 1] ≫ vtx ![0, 1, 2, 3] by decide) Ω, eΩ,
      C.res_congr (show _ = vtx ![0, 1] by decide) K.WB, WB₀₁]
  · rw [C.res_congr (show _ = vtx ![1, 2] ≫ vtx ![0, 1, 2, 3] by decide) Ω, eΩ, C.res_res]
    exact C.res_congr (by decide) K.WB
  · rw [C.res_congr (show _ = vtx ![2, 3] ≫ vtx ![0, 1, 2, 3] by decide) Ω, eΩ,
      C.res_congr (show _ = vtx ![4, 5] by decide) K.WB, WB₄₅]
  · rw [U.src_unit, C.res_congr (show _ = vtx ![1, 1] ≫ vtx ![0, 1, 2, 3] by decide) Ω, eΩ,
      C.res_congr (show _ = vtx ![1, 1] by decide) K.WB,
      C.res_eq_deg (vtx ![1, 1]) (vtx ![1]) (by decide), WB₁]
  · rw [U.tgt_unit, C.res_congr (show _ = vtx ![1, 3] ≫ vtx ![0, 1, 2, 3] by decide) Ω, eΩ]
    exact C.res_congr (by decide) K.WB
  · rw [V.src_counit, C.res_congr (show _ = vtx ![0, 2] ≫ vtx ![0, 1, 2, 3] by decide) Ω, eΩ]
    exact C.res_congr (by decide) K.WB
  · rw [V.tgt_counit, C.res_congr (show _ = vtx ![2, 2] ≫ vtx ![0, 1, 2, 3] by decide) Ω, eΩ,
      C.res_congr (show _ = vtx ![4, 4] by decide) K.WB,
      C.res_eq_deg (vtx ![4, 4]) (vtx ![4]) (by decide), WB₄]
  · rw [Ws, C.res_congr (show _ = vtx ![0, 1, 1] ≫ vtx ![0, 1, 2, 3] by decide) Ω, eΩ]
    exact C.res_congr (by decide) K.WB
  · rw [Wt, C.res_congr (show _ = vtx ![0, 1, 3] ≫ vtx ![0, 1, 2, 3] by decide) Ω, eΩ]
    exact C.res_congr (by decide) K.WB
  · rw [Vs, C.res_congr (show _ = vtx ![0, 2, 3] ≫ vtx ![0, 1, 2, 3] by decide) Ω, eΩ]
    exact C.res_congr (by decide) K.WB
  · rw [Vt, C.res_congr (show _ = vtx ![2, 2, 3] ≫ vtx ![0, 1, 2, 3] by decide) Ω, eΩ]
    exact C.res_congr (by decide) K.WB

end MorphismDuals

end HigherCat.PointedMorita
