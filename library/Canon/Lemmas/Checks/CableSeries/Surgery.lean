import Canon.Lemmas.Checks.CableSeries.Tree
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Framing
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.StarSurgery
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.TreeExists

/-!
# The cable as a plumbed knot

The surgery on the tree of the cable is the 3-sphere: the star of the first node, of weights `-1`,
`-2` and `-3`, gives the sphere, and the other vertices appear from it by slam-dunks.  So the
fibre over the second node is a knot of the 3-sphere.  Its graph framing is `180`.

## Main results

* `Checks.CableSeries.exists_isPlumbedKnotComplement_cable`: the knot.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot Plumbing Manifold3
open Disproofs.GukovManolescu (isMeridianTree_sublink exists_diffeomorph_of_isMeridianTree
  exists_isSurgeryMap_of_diffeomorph exists_isMeridianTree)

noncomputable section

namespace Checks.CableSeries

/-- A surgery on a tree of meridians of the shape of `cableTree` that gives the 3-sphere. -/
theorem exists_modelCable :
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 9) (T : Tube L)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsMeridianTree L cableParent ∧ (∀ t, L 0 t = SphereTube.greatCircle 0 t) ∧
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = cableWeight i) ∧
      IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 (Manifold.sphereOrientation 3) g := by
  have h0 := TorusModel.isStage_base (a := 2) (b := 3) (α := 1) (β := 1) (by norm_num)
  have h1 := (h0.neg_coefficient 2 (by simp)).neg_coefficient 3 (by simp)
  obtain ⟨T₁, h2⟩ := h1.exists_twist 2 (by simp) (by simp [TorusModel.baseQ])
  obtain ⟨T₂, h3⟩ := h2.exists_twist 3 (by simp) (by simp [TorusModel.baseQ])
  obtain ⟨L₄, T₄, g₄, h4, e4, -⟩ := h3.exists_split 0 (by simp) (-1)
  obtain ⟨L₅, T₅, g₅, h5, e5, -⟩ := h4.exists_split 4 (by simp) (-6)
  obtain ⟨L₆, T₆, g₆, h6, e6, -⟩ := h5.exists_split 5 (by simp) (-1)
  obtain ⟨L₇, T₇, g₇, h7, e7, -⟩ := h6.exists_split 6 (by simp) (-2)
  obtain ⟨L₈, T₈, g₈, h8, e8, -⟩ := h7.exists_split 7 (by simp) (-2)
  obtain ⟨L₉, T₉, g₉, h9, e9, -⟩ := h8.exists_split 8 (by simp) (-2)
  obtain ⟨T, h⟩ := h9.exists_twist 9 (by simp) (by
    simp [TorusModel.baseQ, TorusModel.baseP])
  refine ⟨_, T.sublink (skipOne 8), g₉, ?_, fun t => ?_, fun i => ?_, ?_⟩
  · refine isMeridianTree_sublink h.tree _ (by decide) fun i hi => ?_
    fin_cases i
    · exact absurd rfl hi
    all_goals exact ⟨by decide, rfl⟩
  · refine (e9 0 (by simp) t).trans ((e8 0 (by simp) t).trans ((e7 0 (by simp) t).trans
      ((e6 0 (by simp) t).trans ((e5 0 (by simp) t).trans ((e4 0 (by simp) t).trans ?_)))))
    exact TorusModel.baseLink_zero t
  · have := h.framing (skipOne 8 i) (skipOne_ne_one 8 i)
    refine (congrArg (fun K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 =>
      K.sphereLinkingNumber 0 1) (Link.ext fun _ _ => rfl)).trans (this.trans ?_)
    fin_cases i <;> rfl
  · refine cast ?_ h.surgery
    congr 1
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl

/-- The tree with a leaf at the second node. -/
theorem adj_attachChain_cableTree (x y : Fin 10) :
    (cableTree.attachChain 4 ![0]).graph.Adj x y ↔
      (y.val ≠ 0 ∧ cableParent y = x.val) ∨ (x.val ≠ 0 ∧ cableParent x = y.val) := by
  refine Fin.addCases (m := 9) (n := 1) (fun x => ?_) (fun x => ?_) x <;>
    refine Fin.addCases (m := 9) (n := 1) (fun y => ?_) (fun y => ?_) y
  · exact cableTree.adj_attachChain_castAdd_castAdd 4 ![0] x y
  · refine (cableTree.adj_attachChain_castAdd_natAdd 4 ![0] x y).trans ?_
    revert x y
    decide
  · refine (SimpleGraph.adj_comm _ _ _).trans
      ((cableTree.adj_attachChain_castAdd_natAdd 4 ![0] y x).trans ?_)
    revert x y
    decide
  · refine (cableTree.adj_attachChain_natAdd_natAdd 4 ![0] x y).trans ?_
    revert x y
    decide

/-- **The cable is a plumbed knot**, the fibre over the second node, with graph framing `180`. -/
theorem exists_isPlumbedKnotComplement_cable :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Tube K),
      (U.corePair 0).sphereLinkingNumber 0 1 = 180 ∧
        FurtherTheory.IsPlumbedKnotComplement (cableTree.attachChain 4 ![0]) (Fin.last 9)
          (Manifold.sphereOrientation 3) U := by
  obtain ⟨L, T, h, h0, hT, hw⟩ := exists_isMeridianTree cableParent 9
    (fun i h1 h2 => by interval_cases i <;> decide) (Fin.snoc cableWeight 0 : Fin 10 → ℤ)
  obtain ⟨L', T', g', h', h0', hw', hg'⟩ := exists_modelCable
  have hs : IsMeridianTree (L.sublink (Fin.succAboveEmb (Fin.last 9))) cableParent := by
    refine isMeridianTree_sublink h _ (by decide) fun i hi => ?_
    fin_cases i
    · exact absurd rfl hi
    all_goals exact ⟨by decide, rfl⟩
  obtain ⟨Φ, hΦ, hL⟩ := exists_diffeomorph_of_isMeridianTree hs h'
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _,
      fun t => (h0 t).trans (h0' t).symm⟩
  obtain ⟨g, hg⟩ := exists_isSurgeryMap_of_diffeomorph hΦ hL
    (T := T.sublink (Fin.succAboveEmb (Fin.last 9))) (fun i => hT _) (fun i => by
      refine Eq.trans (hw _) (Eq.trans ?_ (hw' i).symm)
      fin_cases i <;> rfl) hg'
  obtain ⟨K, U, hU, hUg⟩ := hg.exists_pushedTube hT (b := Fin.last 9) fun i => Fin.succAbove_ne _ i
  have hK : FurtherTheory.IsPlumbedKnotComplement (cableTree.attachChain 4 ![0]) (Fin.last 9)
      (Manifold.sphereOrientation 3) U := by
    refine ⟨L, T, g, ⟨?_, fun i => ?_⟩, hT, hg, fun t w _ => hUg 0 (t, w)⟩
    · refine h.isChainedLink (Function.Embedding.refl _) strictMono_id (fun i hi => ?_)
        (fun i hi t => ?_) (Equiv.refl _) (fun _ _ => rfl)
        (isTree_of_parent _ cableParent (by decide) adj_attachChain_cableTree)
        fun i j hi hj => (adj_attachChain_cableTree _ _).2 (Or.inl ⟨hi, hj.symm⟩)
      · exact ⟨⟨cableParent i, (h i hi).1.trans i.isLt⟩, rfl⟩
      · obtain rfl : i = 0 := Fin.ext hi
        exact h0 t
    · refine (hw i).trans ?_
      fin_cases i <;> rfl
  refine ⟨K, U, ?_, hK⟩
  have hf := hK.framing_eq isUnit_det_cableTree.ne_zero
  rw [Graph.map_inv_linkingMatrix isUnit_det_cableTree, inv_linkingMatrix_cableTree] at hf
  have h180 : (-cableInverse) 4 4 = -180 := rfl
  rw [Matrix.map_apply, h180] at hf
  push_cast at hf
  exact_mod_cast (hf.trans (by norm_num) : _ = ((180 : ℤ) : ℚ))

end Checks.CableSeries

end
