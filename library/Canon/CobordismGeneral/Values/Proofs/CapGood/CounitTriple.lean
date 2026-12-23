import Canon.CobordismGeneral.Algebras.Proofs.ArrowClasses
import Canon.CobordismGeneral.Values.Proofs.CapGood.CounitPath
import Canon.CobordismGeneral.Values.Proofs.CapGood.FibreEdges
import Canon.CobordismGeneral.Values.Proofs.CapGood.RightSide
import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Lifting
import Canon.CobordismGeneral.Values.Proofs.Reversed.CounitSquares
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.LabelHom

/-!
# The second short edge over a unit is a counit, in three directions

In a trisimplicial Segal space with complete rows an edge over an edge of the first direction is a
square of the plane of the first two.  Let such a square carry a unit in the plane and be the first
short edge of a triangle over an edge whose square carries a unit.  Then the second short edge
carries a counit in the plane: the square is a left adjoint in the fibre over its object, the
square of its right adjoint carries the counit of the reversed adjunction, and right adjoints are
unique up to paths, as the middle direction is complete over an edge.  Nothing is asked of the
first direction but the Segal condition.

## Main results

* `CobordismGeneral.Values.isCounitSquare_edgeOf_one_two`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen MonoidalCategory CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismGeneral.Exchange
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  (hW : IsTripleSegal W) (hcomp : ∀ k a, IsCompleteSegalSpace ((W.obj k).obj a))

/-- Forgetting the pins of an edge of a fibre leaves the edge without its paths. -/
theorem imageAt_pinnedι_sectionCells {x y : Objects W}
    (u : levelPoint ((chainFibre W).obj (edgeShape x y)) 1) :
    imageAt (pinnedι (plane W)) (((sectionCells (edgeShape x y)).app (op ⦋1⦌)).app (op ⦋0⦌) u) =
      mapPoint (chainForget (edgeShape x y)) u := by
  change (((sectionCells (edgeShape x y)).app (op ⦋1⦌) ≫
    ((pinnedι (plane W)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)) u =
      (((chainForget (edgeShape x y)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) u
  refine congrArg (fun f : (((chainFibre W).obj (edgeShape x y)) _⦋1⦌) _⦋0⦌ ⟶
    ((plane W) _⦋1⦌) _⦋1⦌ => f.app (op ⦋0⦌) u) ?_
  exact (hoPullback.map_fst _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (congrArg (fun t => t.app (op ⦋1⦌))
      (chainMarks_markLeg (edgeShape x y))))).trans (Category.comp_id _)

/-- A path of edges over an edge with one start moves counits of their squares. -/
theorem IsCounitSquare.edge_path {hr : ∀ a, IsSegalSpace ((plane W).obj a)}
    {hc : ∀ b, IsSegalSpace (plane W ⋙ (evaluation _ _).obj b)}
    {e e' : levelPoint (W _⦋1⦌) 1} {z : levelPoint (plane W) 2}
    (h : IsCounitSquare hr hc e z) (R : (Δ[1] : SSet.{0}) ⟶ ((W _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ R = SSet.const e) (h₁ : intervalVertex 1 ≫ R = SSet.const e')
    (hR : R ≫ vertexApp (W _⦋1⦌) (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2) = SSet.const (startOf e)) :
    IsCounitSquare hr hc e' z := by
  obtain ⟨L, _, k, _, _, _, _, _, _, _, _, _, hz, hk, hw, -⟩ := id h
  refine h.of_path R (SSet.const z) ?_ h₀ h₁ (SSet.comp_const _ _) (SSet.comp_const _ _)
  refine hR.trans (Eq.trans (congrArg SSet.const ?_) (SSet.const_comp _ _).symm)
  have hsrc : rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) k = edgeOf _ L 0 2 :=
    (congrArg HoArrow.src hw).symm
  refine (edgeSource_zeroColumn e).1.symm.trans ?_
  change rowAt (W := plane W) (a := 1) (b := 1) (n := 0)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) e = _
  rw [← hk, rowAt_imageAt, hsrc]
  refine (IsPinned.mapPoint_edgeOf (pinnedι _) L 0 2).trans ?_
  rw [hz]
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ z) mkOfLe_long

variable [Fibration (squareColumns (W _⦋1⦌) (op ⦋0⦌))]
  [Fibration (squareColumns (W _⦋0⦌) (op ⦋0⦌))]

include hcomp in
/-- **The right adjoint of a unit as an edge.** A square of the plane carrying a unit is the
square of an edge of the fibre over a loop, with a right adjoint edge whose square carries a
counit. -/
theorem exists_counit_edge
    (hadj : ∀ (x y : Objects W) {a b : FibreBicat hW (edgeShape x y)} (A : a ⟶ b),
      ∃ B : b ⟶ a, Nonempty (A ⊣ B))
    {U : ((plane W _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint (plane W) 2}
    (hU : IsUnitSquare (isSegalSpace_plane_row hW) (isSegalSpace_plane_column hW) U z) :
    ∃ (x : Objects W) (u e : levelPoint ((chainFibre W).obj (edgeShape x x)) 1)
      (hes : startOf e = endOf u) (het : endOf e = startOf u),
      mapPoint (chainForget (edgeShape x x)) u = U ∧
        IsCounitSquare (isSegalSpace_plane_row hW) (isSegalSpace_plane_column hW)
          (mapPoint (chainForget (edgeShape x x)) e) z ∧
        Nonempty (valueArr ((isSegalFamily_chainFibre hW).row _)
            ((isSegalFamily_chainFibre hW).column _) u rfl rfl ⊣
          valueArr ((isSegalFamily_chainFibre hW).row _)
            ((isSegalFamily_chainFibre hW).column _) e hes het) := by
  have hcf := isCompleteSegalSpace_chainFibre_row hcomp
  obtain ⟨L, P, k, x, w, w', hz, hk, hw, hrel, hcounit⟩ := exists_counit_cell hW hcf hadj hU
  obtain ⟨u, B, hu, ⟨adj⟩, hB⟩ := hrel.exists_valueArr_adjunction hW hcf hw
  let c := edgeShape x x
  let hr := (isSegalFamily_chainFibre hW).row c
  let hc := (isSegalFamily_chainFibre hW).column c
  have := fibration_vertexPair_chainFibre x x
  obtain ⟨e, he⟩ := Algebras.exists_eq_ofEdge (HoPoint.arrow (edgeClass hr hc B))
  have hes : startOf e = endOf u :=
    (edgeSource_zeroColumn (H := (chainFibre W).obj c) e).1.symm.trans
      (congrArg HoArrow.src he).symm
  have het : endOf e = startOf u :=
    (edgeSource_zeroColumn (H := (chainFibre W).obj c) e).2.symm.trans
      (congrArg HoArrow.tgt he).symm
  obtain ⟨iB⟩ : Nonempty (B ≅ valueArr hr hc e hes het) :=
    (edgeClass_eq_iff hr hc (hcf c)).1 (HoPoint.arrow_injective
      (he.trans (arrow_edgeClass_valueArr hr hc e hes het).symm))
  have hw' : HoPoint.arrow (w' ≫ 𝟙 _) =
      HoArrow.ofEdge (((sectionCells c).app (op ⦋1⦌)).app (op ⦋0⦌) e) := by
    rw [Category.comp_id, ← hB, arrow_fibreClass, he, HoArrow.map_ofEdge]
  refine ⟨x, u, e, hes, het, ?_, ?_, ⟨adj.ofIsoRight iB⟩⟩
  · exact (imageAt_pinnedι_sectionCells u).symm.trans ((congrArg (imageAt _) hu).trans hk)
  · have h := hcounit P (((sectionCells c).app (op ⦋1⦌)).app (op ⦋0⦌) e) (𝟙 _) inferInstance hw'
    rw [imageAt_pinnedι_sectionCells (x := x) (y := x) e] at h
    exact h

omit [Fibration (squareColumns (W _⦋1⦌) (op ⦋0⦌))]
  [Fibration (squareColumns (W _⦋0⦌) (op ⦋0⦌))] in
/-- Forgetting the paths keeps adjunctions between edges of a fibre. -/
theorem nonempty_adjunction_chainForget {x y : Objects W}
    (u e : levelPoint ((chainFibre W).obj (edgeShape x y)) 1) (hes : startOf e = endOf u)
    (het : endOf e = startOf u)
    (adj : valueArr ((isSegalFamily_chainFibre hW).row _)
        ((isSegalFamily_chainFibre hW).column _) u rfl rfl ⊣
      valueArr ((isSegalFamily_chainFibre hW).row _)
        ((isSegalFamily_chainFibre hW).column _) e hes het)
    {d d' : levelPoint (W _⦋1⦌) 1} (hd : mapPoint (chainForget (edgeShape x y)) u = d)
    (hd' : mapPoint (chainForget (edgeShape x y)) e = d') :
    ∃ (hs : startOf d = mapPoint (chainForget (edgeShape x y)) (startOf u))
      (ht : endOf d = mapPoint (chainForget (edgeShape x y)) (endOf u))
      (hs' : startOf d' = mapPoint (chainForget (edgeShape x y)) (endOf u))
      (ht' : endOf d' = mapPoint (chainForget (edgeShape x y)) (startOf u)),
      Nonempty (valueArr (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌)) d hs ht ⊣
        valueArr (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌)) d' hs' ht') := by
  subst hd hd'
  let F := pinnedMarkMap (chainForget (edgeShape x y)) ((isSegalFamily_chainFibre hW).row _)
    ((isSegalFamily_chainFibre hW).column _) (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌))
  have hd : ∀ (n : ℕ) (θ : ⦋0⦌ ⟶ ⦋n⦌) (d : levelPoint ((chainFibre W).obj
      (edgeShape x y)) n), levelMap θ (mapPoint (chainForget (edgeShape x y)) d) =
        mapPoint (chainForget (edgeShape x y)) (levelMap θ d) :=
    fun _ θ d => levelMap_mapPoint _ θ d
  refine ⟨hd _ _ u, hd _ _ u, (hd _ _ e).trans (congrArg _ hes),
    (hd _ _ e).trans (congrArg _ het), ⟨?_⟩⟩
  refine ((F.pseudofunctor.mapAdjunction adj).ofIsoLeft (eqToIso ?_)).ofIsoRight (eqToIso ?_)
  · exact MarkedArr.ext' (mapPoint_pinnedMap_pinAt (chainForget (edgeShape x y)) u)
  · exact MarkedArr.ext' (mapPoint_pinnedMap_pinAt (chainForget (edgeShape x y)) e)

include hcomp in
/-- **The second short edge over a unit is a counit.**  In a trisimplicial Segal space, complete
in the last direction and in the middle one over an edge, with fibred ends of edges, let a square
of the plane carry a unit and be the first short edge of a triangle whose square over an edge
carries a unit.  Then the second short edge carries a counit in the plane. -/
theorem isCounitSquare_edgeOf_one_two (hcol : IsCompleteSegalSpace (zeroColumn (W _⦋1⦌)))
    (hadj : ∀ (x y : Objects W) {a b : FibreBicat hW (edgeShape x y)} (A : a ⟶ b),
      ∃ B : b ⟶ a, Nonempty (A ⊣ B))
    {U : ((plane W _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint (plane W) 2}
    {Ub : (((W _⦋1⦌) _⦋1⦌) _⦋1⦌) _⦋0⦌} {zb : levelPoint (W _⦋1⦌) 2}
    (hU : IsUnitSquare (isSegalSpace_plane_row hW) (isSegalSpace_plane_column hW) U z)
    (hb : IsUnitSquare (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌)) Ub zb)
    (h01 : edgeOf (W _⦋1⦌) zb 0 1 = U) :
    IsCounitSquare (isSegalSpace_plane_row hW) (isSegalSpace_plane_column hW)
      (edgeOf (W _⦋1⦌) zb 1 2) z := by
  obtain ⟨x, u, e, hes, het, hu, hV, ⟨adj⟩⟩ := exists_counit_edge hW hcomp hadj hU
  let Y := W _⦋1⦌
  let hr := hW.row (op ⦋1⦌)
  let hc := hW.column (op ⦋1⦌)
  obtain ⟨hs, ht, hs', ht', ⟨adj₁⟩⟩ :=
    nonempty_adjunction_chainForget hW u e hes het adj (hu.trans h01.symm) rfl
  have hm : startOf (edgeOf Y zb 1 2) = mapPoint (chainForget (edgeShape x x)) (endOf u) :=
    ((IsPinned.levelMap_edge_vertex zb (by decide : (1 : Fin 3) ≤ 2)).1.trans
      (IsPinned.levelMap_edge_vertex zb (by decide : (0 : Fin 3) ≤ 1)).2.symm).trans ht
  -- right adjoints are unique up to paths
  obtain ⟨v, hvs, hvt, R, hR₀, hR₁, hR, ⟨i⟩⟩ :=
    IsUnitSquare.exists_edgePath_of_adjunction hr hc (hcomp _) hcol hb hs ht hm _ adj₁
  have : Fibration (vertexPair (zeroColumn Y)) :=
    ‹Fibration (squareColumns (W _⦋1⦌) (op ⦋0⦌))›
  have hev : HoArrow.ofEdge (X := zeroColumn Y) (mapPoint (chainForget (edgeShape x x)) e) =
      HoArrow.ofEdge (X := zeroColumn Y) v :=
    ((arrow_edgeClass_valueArr hr hc _ hs' ht').symm.trans
      (congrArg (fun t => HoPoint.arrow t) ((edgeClass_eq_iff hr hc (hcomp _)).2 ⟨i⟩))).trans
      (arrow_edgeClass_valueArr hr hc v hvs hvt)
  obtain ⟨γ, hγ, -⟩ := Algebras.ofEdge_eq_ofEdge_iff.1 hev
  have hv := hV.edge_path (e' := v) (SSet.yonedaEquiv.symm γ.edge)
    (intervalVertex_zero_comp_edge γ) (intervalVertex_one_comp_edge γ)
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← (edgeSource_zeroColumn _).1]
      exact hγ))
  have : SSet.KanComplex ((Y _⦋0⦌) _⦋0⦌) := (hr (op ⦋0⦌)).kanComplex_obj _
  have : Fibration (vertexApp Y (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2)) := by
    have := fibration_fst ((Y _⦋0⦌) _⦋0⦌) ((Y _⦋0⦌) _⦋0⦌)
    rw [← lift_fst (vertexApp Y (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2))
      (vertexApp Y (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2))]
    infer_instance
  obtain ⟨R', hR'₀, hR'₁, hR'⟩ := exists_path_symm _ R hR₀ hR₁ hR
  exact hv.edge_path R' hR'₀ hR'₁ (hR'.trans (congrArg SSet.const hvs.symm))

end CobordismGeneral.Values

end
