import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.ChainIso
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaTwist
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.MorphismAdjoint
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.AdjointPair
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.GammaGround

/-!
# Left adjoints of edges with squares over their evaluations

Over a ground whose cells have twists, an edge with duals at its ends and squares over its
evaluations has a left adjoint: the image of any composite below presenting it is isomorphic, by
an arrow with identity sides, to the adjoint of the chains of the morphism, so it is the second
side of an adjunction chain.

## Main results

* `HigherCat.PointedMorita.Ground.hasLeftAdjointChains`
* `HigherCat.GammaFibred.hasLeftAdjointChains_gammaGround`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

namespace PointedMorita

open SquareData

namespace SquareCalculus

/-- The composites of two chains with the same three edges are isomorphic by an arrow with
identity sides. -/
theorem exists_iso_of_three_edges (C : SquareCalculus.{u}) {x y : C.Ob 3}
    (h₁ : C.res (vtx ![0, 1]) x = C.res (vtx ![0, 1]) y)
    (h₂ : C.res (vtx ![1, 2]) x = C.res (vtx ![1, 2]) y)
    (h₃ : C.res (vtx ![2, 3]) x = C.res (vtx ![2, 3]) y) :
    ∃ r : C.Mor 1, C.src r = C.res (vtx ![0, 3]) x ∧ C.tgt r = C.res (vtx ![0, 3]) y ∧
      C.IsIso r ∧ C.IsOne (C.resM (vtx ![0]) r) ∧ C.IsOne (C.resM (vtx ![1]) r) := by
  obtain ⟨t, ts, tt, ti, t₁, t₂⟩ := C.exists_iso_of_edges
    (x := C.res (vtx ![1, 2, 3]) x) (y := C.res (vtx ![1, 2, 3]) y)
    (by rw [C.res_res_eq _ _ (show _ = vtx ![1, 2] by decide), h₂,
      C.res_res_eq _ _ (show _ = vtx ![1, 2] by decide)])
    (by rw [C.res_res_eq _ _ (show _ = vtx ![2, 3] by decide), h₃,
      C.res_res_eq _ _ (show _ = vtx ![2, 3] by decide)])
  obtain ⟨w, ws, wt, w₁, w₂⟩ := C.exists_lift MorphismDuals.isCover_three_back x y
    (C.one (C.res (vtx ![0, 1]) x)) t (C.src_one _) (by rw [C.tgt_one, h₁]) ts tt (by
      rw [C.resM_one, ← C.resM_resM_eq (vtx ![0]) (vtx ![0, 1]) (φ := vtx ![0]) (by decide) t,
        t₁, C.resM_one, C.res_res, C.res_res, C.res_res]
      exact congrArg C.one (C.res_congr (by decide) x))
  have hw : C.IsIso w :=
    C.isIso_of_cover MorphismDuals.isCover_three_back w (w₁ ▸ C.isIso_one _) (w₂ ▸ ti)
  refine ⟨C.resM (vtx ![0, 3]) w, by rw [C.src_resM, ws], by rw [C.tgt_resM, wt], hw.resM _,
    ?_, ?_⟩
  · rw [C.resM_resM_eq _ _ (show _ = vtx ![0] ≫ vtx ![0, 1] by decide), ← C.resM_resM, w₁]
    exact (isOne_one _).resM _
  · rw [C.resM_resM_eq _ _ (show _ = vtx ![1] ≫ vtx ![1, 2] ≫ vtx ![1, 2, 3] by decide),
      ← C.resM_resM, ← C.resM_resM, w₂, t₂]
    exact (isOne_one _).resM _

end SquareCalculus

namespace Ground

/-- An edge with squares over its evaluations gives the data of a morphism among the cells. -/
theorem exists_morphismDuals {G : Ground.{u}} {A B : G.base.Ob 0} {DA : G.Duals A}
    {DB : G.Duals B} {M σM : G.base.Ob 1} (h₀ : G.base.res (vtx ![0]) M = A)
    (h₁ : G.base.res (vtx ![1]) M = B) (h : HasSquares DA DB M σM) :
    ∃ S T, MorphismDuals DA.duals DB.duals (G.U.ob M) (G.U.ob σM) S T := by
  obtain ⟨σ₀, σ₁, S, T, hS, hS', S₀, S₁, hT, hT', T₀, T₁, hs, hs'⟩ := h
  exact ⟨S, T, ⟨by rw [← G.U.ob_res, h₀], by rw [← G.U.ob_res, h₁],
    by rw [← G.U.ob_res, σ₀, DA.ob_σB], by rw [← G.U.ob_res, σ₁, DB.ob_σB], hS, hS', S₀, S₁,
    hT, hT', T₀, T₁, hs, hs'⟩⟩

/-- When the cells have twists, edges with squares over their evaluations have left adjoints. -/
theorem hasLeftAdjointChains {G : Ground.{u}} (hT : G.cells.toSquareData.HasTwists) :
    G.HasLeftAdjointChains := by
  intro A B DA DB M σM h₀ h₁ hsq Z z₁ z₂ z₃
  obtain ⟨S, T, h⟩ := exists_morphismDuals h₀ h₁ hsq
  obtain ⟨Z', ω, η, ε, k₁, k₂, k₃, -, e₁₂, e₂₃, e, hω⟩ := h.exists_isZigzagChain hT
  obtain ⟨r, rs, rt, ri, r₀, r₁⟩ := G.cells.exists_iso_of_three_edges (x := Z') (y := G.U.ob Z)
    (by rw [k₁, ← G.U.ob_res, z₁, G.U.ob_ten, G.U.ob_deg, DA.ob_c₁])
    (by rw [k₂, ← G.U.ob_res, z₂, G.U.ob_ten, G.U.ob_deg, G.U.ob_ten, G.U.ob_deg])
    (by rw [k₃, ← G.U.ob_res, z₃, G.U.ob_ten, G.U.ob_deg, DB.ob_e₁])
  obtain ⟨ω', η', ε', f₁₂, f₂₃, f, hω'⟩ :=
    G.cells.exists_isZigzagChain_of_iso hω e ri (rs.trans e₁₂.symm) r₀ r₁
  exact ⟨ω', η', ε', by rw [f₁₂, rt, G.U.ob_res], f₂₃.trans e₂₃, f, hω'⟩

end Ground

end PointedMorita

namespace GammaFibred

open PointedMorita

/-- Edges with squares over their evaluations have left adjoints in the ground of a Segal
diagram. -/
theorem hasLeftAdjointChains_gammaGround
    {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} (hA : IsSegalDiagram A) :
    (gammaGround hA).HasLeftAdjointChains :=
  Ground.hasLeftAdjointChains (hasTwists_weakCalculus hA).squareCalculus

end GammaFibred

end HigherCat
