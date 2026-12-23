import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.StrictData
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarAdjunction

/-!
# The adjunction data of the planar steps, with the peak as counit

The walk through the vertices of four steps, rising and falling in turn, is a 4-simplex of the
types of planar grids which presents the adjunction of the falling and the rising step strictly.
A map to a bar construction carries it to adjunction data whose counit is the image of the peak.

## Main results

* `Canon.Bordism.exists_adjunctionData_planar`: the data.
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge CobordismLow CobordismLow.DualLink

namespace Canon.Bordism

variable {r : ℕ}

/-- Maps of planar types to a bar construction give adjunction data whose middle edges are the
images of the falling and of the rising step and whose counit is the image of the peak. -/
theorem exists_adjunctionData_planar {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hC : IsSymmetricMonoidal C) (φ : firstTwo (N := r) (planarTypes 0 r) ⟶ barSpace C) :
    ∃ (W : gammaLevel (hoDiagram C) 4) (c : AdjunctionData (hoDiagram C) W),
      ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (squareWalk r 1 0 (seq [1, 0]) (seq [0, 1]) (by decide)) =
        (C.obj (1 : ℕ)).objZero ((gammaPr (hoDiagram C) (edge 1 2)).obj W).as ∧
      ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (squareWalk r 1 0 (seq [0, 1]) (seq [0, 1]) (by decide)) =
        (C.obj (1 : ℕ)).objZero ((gammaPr (hoDiagram C) (edge 2 3)).obj W).as ∧
      levelArrow hC (face 2 c.D : (gammaPr (hoDiagram C) (edge 0 2)).obj W ⟶
          (gammaPr (hoDiagram C) (edge 2 2)).obj W) =
        HoArrow.ofEdge (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
          (squareWalk r 1 1 (seq [0, 1, 0]) (seq [0, 2]) (by decide))) := by
  let Y := firstTwo (N := r) (planarTypes 0 r)
  -- the operators of the two directions on walks
  have hor : ∀ {a a' b : ℕ} (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) {R μ R' μ' : ℕ → ℕ}
      {h : IsWalk a b R μ} (h' : IsWalk a' b R' μ') (d : ℕ),
      Sends (a := a) (b := b) (a' := a') (b' := b) θ.toOrderHom id R μ R' μ' d →
      ((Y.map θ.op).app (op ⦋b⦌)).app (op ⦋0⦌) (squareWalk r a b R μ h) =
        squareWalk r a' b R' μ' h' := fun {a a' b} θ {R μ R' μ' h} h' d hs ↦
    map_walk (v := squareIndex r a b) (v' := squareIndex r a' b)
      ((firstTwoIndex r).map (Prod.mkHom θ (𝟙 ⦋b⦌))) h h' d hs
  have vert : ∀ {a b b' : ℕ} (θ : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) {R μ R' μ' : ℕ → ℕ}
      {h : IsWalk a b R μ} (h' : IsWalk a b' R' μ') (d : ℕ),
      Sends (a := a) (b := b) (a' := a) (b' := b') id θ.toOrderHom R μ R' μ' d →
      ((Y _⦋a⦌).map θ.op).app (op ⦋0⦌) (squareWalk r a b R μ h) =
        squareWalk r a b' R' μ' h' := fun {a b b'} θ {R μ R' μ' h} h' d hs ↦
    map_walk (v := squareIndex r a b) (v' := squareIndex r a b')
      ((firstTwoIndex r).map (Prod.mkHom (𝟙 ⦋a⦌) θ)) h h' d hs
  let ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌ :=
    squareWalk r 4 0 (seq [0, 1, 0, 1, 0]) (seq [0, 1, 2, 3, 4]) (by decide)
  have e₁₂ : edgeOf Y ω 1 2 = squareWalk r 1 0 (seq [1, 0]) (seq [0, 1]) (by decide) :=
    hor _ _ 1 (by decide)
  have e₂₃ : edgeOf Y ω 2 3 = squareWalk r 1 0 (seq [0, 1]) (seq [0, 1]) (by decide) :=
    hor _ _ 2 (by decide)
  have e₃₄ : edgeOf Y ω 3 4 = squareWalk r 1 0 (seq [1, 0]) (seq [0, 1]) (by decide) :=
    hor _ _ 3 (by decide)
  have e₀₁ : edgeOf Y ω 0 1 = squareWalk r 1 0 (seq [0, 1]) (seq [0, 1]) (by decide) :=
    hor _ _ 0 (by decide)
  -- identities on steps
  have idFalling : ((Y _⦋1⦌).σ 0).app (op ⦋0⦌)
      (squareWalk r 1 0 (seq [1, 0]) (seq [0, 1]) (by decide)) =
      squareWalk r 1 1 (seq [2, 0]) (seq [0, 1]) (by decide) := vert _ _ 0 (by decide)
  have idRising : ((Y _⦋1⦌).σ 0).app (op ⦋0⦌)
      (squareWalk r 1 0 (seq [0, 1]) (seq [0, 1]) (by decide)) =
      squareWalk r 1 1 (seq [0, 2]) (seq [0, 1]) (by decide) := vert _ _ 0 (by decide)
  obtain ⟨W, c, hedge, hcu⟩ := exists_adjunctionData_of_strict hC φ ω
    (squareWalk r 2 1 (seq [2, 1, 2, 0]) (seq [0, 2, 3]) (by decide))
    (squareWalk r 2 1 (seq [2, 0, 1, 0]) (seq [0, 1, 3]) (by decide))
    (squareWalk r 2 1 (seq [0, 0, 2, 1, 2]) (seq [1, 2, 4]) (by decide))
    (squareWalk r 2 1 (seq [0, 0, 1, 0, 2]) (seq [1, 3, 4]) (by decide))
    ((vert (R' := seq [1, 1, 1, 0]) (μ' := seq [0, 2, 3]) _ (by decide) 0 (by decide)).trans
      ((squareWalk_eq_of_monotone (by decide : IsWalk 2 0 (seq [1, 0]) (seq [0, 0, 1]))
        (Or.inr (by decide)) (by decide)).trans (hor _ _ 3 (by decide)).symm))
    ((vert (R' := zigzag) (μ' := seq [0, 2, 3]) _ (by decide) 0 (by decide)).trans
      (hor _ _ 1 (by decide)).symm)
    ((vert (R' := zigzag) (μ' := seq [0, 1, 3]) _ (by decide) 0 (by decide)).trans
      (hor _ _ 1 (by decide)).symm)
    ((vert (R' := seq [1, 0, 0, 0]) (μ' := seq [0, 1, 3]) _ (by decide) 0 (by decide)).trans
      ((squareWalk_eq_of_monotone (by decide : IsWalk 2 0 (seq [1, 0]) (seq [0, 1, 1]))
        (Or.inr (by decide)) (by decide)).trans (hor _ _ 1 (by decide)).symm))
    ((vert (R' := seq [0, 1, 1, 1]) (μ' := seq [0, 1, 3]) _ (by decide) 1 (by decide)).trans
      ((squareWalk_eq_of_monotone (by decide : IsWalk 2 0 (seq [0, 1]) (seq [0, 1, 1]))
        (Or.inl (by decide)) (by decide)).trans (hor _ _ 0 (by decide)).symm))
    ((vert (R' := seq [0, 1, 0, 1]) (μ' := seq [0, 1, 3]) _ (by decide) 1 (by decide)).trans
      (hor _ _ 0 (by decide)).symm)
    ((vert (R' := seq [0, 1, 0, 1]) (μ' := seq [0, 2, 3]) _ (by decide) 1 (by decide)).trans
      (hor _ _ 0 (by decide)).symm)
    ((vert (R' := seq [0, 0, 0, 1]) (μ' := seq [0, 2, 3]) _ (by decide) 1 (by decide)).trans
      ((squareWalk_eq_of_monotone (by decide : IsWalk 2 0 (seq [0, 1]) (seq [0, 0, 1]))
        (Or.inl (by decide)) (by decide)).trans (hor _ _ 2 (by decide)).symm))
    ((hor (R' := seq [0, 1, 0]) (μ' := seq [0, 1, 2]) _ (by decide) 0 (by decide)).trans
      (hor _ _ 2 (by decide)).symm)
    ((hor _ _ 2 (by decide)).trans ((congrArg _ e₃₄).trans idFalling).symm)
    ((hor _ _ 0 (by decide)).trans ((congrArg _ e₁₂).trans idFalling).symm)
    ((hor _ _ 1 (by decide)).trans ((congrArg _ e₀₁).trans idRising).symm)
    ((hor _ _ 3 (by decide)).trans ((congrArg _ e₂₃).trans idRising).symm)
    ((hor (R' := seq [2, 1, 2]) (μ' := seq [0, 2]) _ (by decide) 0 (by decide)).trans
      (hor _ _ 2 (by decide)).symm)
    ((hor (R' := seq [0, 1, 0]) (μ' := seq [0, 2]) _ (by decide) 1 (by decide)).trans
      (hor _ _ 1 (by decide)).symm)
    ⟨squareWalk r 1 2 (seq [3, 1, 2, 0]) (seq [0, 3]) (by decide),
      (vert _ (by decide : IsWalk 1 1 (seq [2, 1, 2, 0]) (seq [0, 3])) 0 (by decide)).trans
        (hor _ _ 0 (by decide)).symm,
      (vert _ (by decide : IsWalk 1 1 (seq [2, 0, 1, 0]) (seq [0, 3])) 0 (by decide)).trans
        (hor _ _ 0 (by decide)).symm,
      (vert (R' := seq [2, 1, 1, 0]) (μ' := seq [0, 3]) _ (by decide) 0 (by decide)).trans
        ((squareWalk_eq_of_monotone (by decide : IsWalk 1 1 (seq [2, 0]) (seq [0, 1]))
          (Or.inr (by decide)) (by decide)).trans ((congrArg _ e₁₂).trans idFalling).symm)⟩
    ⟨squareWalk r 1 2 (seq [0, 0, 2, 1, 3]) (seq [1, 4]) (by decide),
      (vert _ (by decide : IsWalk 1 1 (seq [0, 0, 2, 1, 2]) (seq [1, 4])) 0 (by decide)).trans
        (hor _ _ 0 (by decide)).symm,
      (vert _ (by decide : IsWalk 1 1 (seq [0, 0, 1, 0, 2]) (seq [1, 4])) 0 (by decide)).trans
        (hor _ _ 0 (by decide)).symm,
      (vert (R' := seq [0, 0, 1, 1, 2]) (μ' := seq [1, 4]) _ (by decide) 0 (by decide)).trans
        ((squareWalk_eq_of_monotone (by decide : IsWalk 1 1 (seq [0, 2]) (seq [0, 1]))
          (Or.inl (by decide)) (by decide)).trans ((congrArg _ e₀₁).trans idRising).symm)⟩
  refine ⟨W, c, (congrArg _ e₁₂).symm.trans (hedge 1 2 _), (congrArg _ e₂₃).symm.trans
      (hedge 2 3 _),
    hcu.trans (congrArg (fun z ↦ HoArrow.ofEdge (((φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) z))
      ?_)⟩
  exact hor (R' := seq [0, 1, 0]) (μ' := seq [0, 2]) _ (by decide) 1 (by decide)

end Canon.Bordism
