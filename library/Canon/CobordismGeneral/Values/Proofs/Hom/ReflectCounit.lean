import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Corners
import Canon.CobordismGeneral.Values.Proofs.Hom.CounitPins
import Canon.CobordismGeneral.Values.Proofs.Hom.FibreAdjointable

/-!
# Counits in the fibres over edges are detected without the paths

Without its paths a cell of a fibre over a chain is one of the level, and it is invertible when
that one is: the fibre sits in the paths by reflection of isomorphisms, and the paths are the
level up to levelwise weak equivalence.  So a square of the fibre over an edge out of the long edge
of a triangle is a counit there as soon as it is one in the level over an edge and the short edge
ending at the base has a right adjoint.  This holds for every trisimplicial space that is Segal and
complete in the last direction, with trivial fibrations at the ends of the rows over an edge.

## Main results

* `CobordismGeneral.Values.isIso_of_isIso_pairFibre`, `isIso_of_isIso_chainForget`
* `CobordismGeneral.Values.exists_adjunction_of_isCounitSquare`: **the reflection of counits.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Exchange
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

section PairFibre

variable {X Y : SimplicialObject (SimplicialObject SSet.{0})} {s : Y ⟶ X} (y : levelPoint X 0)
  (hX : ∀ a, IsCompleteSegalSpace (X.obj a))
  (hX' : ∀ b, IsSegalSpace (X ⋙ (evaluation _ _).obj b))
  (hY : ∀ a, IsCompleteSegalSpace (Y.obj a))
  (hY' : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hr : ∀ a, IsSegalSpace ((pairFibre s y).obj a))
  (hc : ∀ b, IsSegalSpace (pairFibre s y ⋙ (evaluation _ _).obj b))

include hX hX' hY hY' in
/-- A cell of a homotopy fibre is invertible when its image without the paths is. -/
theorem isIso_of_isIso_pairFibre {e e' : levelPoint (pinned (pairFibre s y)) 1}
    (hm : marksOf e = marksOf e') (θ : (isPinned_pinned hr hc).Cell e e')
    (hθ : ((pinnedImage θ).map ((pairIncl s y ≫ pairFst s).app (op ⦋1⦌))).IsIso) : IsIso θ := by
  have hB := isPointFibre_pinned (s := s) y hX hX' hY hY'
  have hXs := fun a => (hX a).1
  have hYs := fun a => (hY a).1
  have hQ := isSegalSpace_pairTotal_row (s := s) hXs hYs
  let j := pinnedMap (pairIncl s y)
  let θ₁ := hB.markedP.isPinned.mapCell hB.markedQ.isPinned j rfl rfl θ
  refine hB.isIso_of_isIso_map θ ?_
  let θ₂ := hB.markedQ.isPinned.mapCell (isPinned_pinned hYs hY') (pinnedMap (pairFst s))
    (rfl : mapPoint (pinnedMap (pairFst s)) (mapPoint j e) = _)
    (rfl : mapPoint (pinnedMap (pairFst s)) (mapPoint j e') = _) θ₁
  have h₂ : IsIso θ₂ := by
    refine isIso_of_isIso_image hYs hY' θ₂ ?_
    convert hθ using 1
    simp only [pinnedImage, θ₂, θ₁, IsPinned.arrow_mapCell, HoArrow.map_map]
    refine congrArg (HoArrow.map · (HoPoint.arrow θ)) ?_
    exact congrArg (fun t => t.app (op ⦋1⦌))
      (((congrArg (j ≫ ·) (pinnedMap_comp_pinnedι (pairFst s))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pairFst s)
          (pinnedMap_comp_pinnedι (pairIncl s y))))).trans (Category.assoc _ _ _))
  have hm₁ : marksOf (mapPoint j e) = marksOf (mapPoint j e') := funext fun v =>
    (marksOf_mapPoint e v).trans ((congrArg (mapPoint (pairIncl s y)) (congrFun hm v)).trans
      (marksOf_mapPoint e' v).symm)
  obtain ⟨g, hg, eg⟩ := exists_pinnedIso_lift (ψ := pairFst s) hYs hQ
    (isWeakEquivalence_pairFst (s := s) hXs hYs) hB.markedQ.isPinned (isPinned_pinned hYs hY')
    (x := mapPoint j e) (y := mapPoint j e') rfl rfl hm₁ θ₂
  obtain rfl : g = θ₁ := pinnedCell_ext hYs hQ (isWeakEquivalence_pairFst (s := s) hXs hYs)
    hB.markedQ.isPinned (isPinned_pinned hYs hY') rfl rfl eg
  exact hg

end PairFibre

/-- A cell of a fibre over a sequence is invertible when its image without the paths is. -/
theorem isIso_of_isIso_chainForget
    {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))} (hW : IsTripleSegal W)
    (hWc : ∀ k a, IsCompleteSegalSpace ((W.obj k).obj a)) (c : ChainShape (Objects W))
    {e e' : levelPoint (pinned ((chainFibre W).obj c)) 1} (hm : marksOf e = marksOf e')
    (θ : (isPinned_pinned ((isSegalFamily_chainFibre hW).row c)
      ((isSegalFamily_chainFibre hW).column c)).Cell e e')
    (hθ : ((pinnedImage θ).map ((chainForget c).app (op ⦋1⦌))).IsIso) : IsIso θ := by
  refine isIso_of_isIso_pairFibre (s := objectLeg W (op ⦋c.len⦌)) (chainPoint c)
    (fun p => isCompleteSegalSpace_comp_vertexPower_obj (hWc _ p) _)
    (fun q => isSegalSpace_comp_vertexPower_obj (hW.column (op ⦋0⦌) q) _)
    (hWc _) (fun q => hW.column _ q) ((isSegalFamily_chainFibre hW).row c)
    ((isSegalFamily_chainFibre hW).column c) hm θ ?_
  have e : pairIncl (objectLeg W (op ⦋c.len⦌)) (chainPoint c) ≫ pairFst _ = chainForget c :=
    NatTrans.ext (funext fun p => NatTrans.ext (funext fun q =>
      (hoPullback.map_fst _ _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
        (Category.comp_id _)).trans (Category.comp_id _)))
  rw [e]
  exact hθ

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  (hW : IsTripleSegal W) (hcc : ∀ k a, IsCompleteSegalSpace ((W.obj k).obj a))
  (hrlp : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((W.obj (op ⦋1⦌) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
  {x y : Objects W}

include hcc in
/-- Forgetting the paths of the fibre over an edge detects invertible 2-morphisms. -/
theorem reflectsIsomorphisms_chainForget
    (a b : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape x y)) :
    ((pinnedMarkMap (chainForget (edgeShape x y))
      ((isSegalFamily_chainFibre hW).row (edgeShape x y))
      ((isSegalFamily_chainFibre hW).column (edgeShape x y))
      (hW.row (op ⦋1⦌))
      (hW.column (op ⦋1⦌))).pseudofunctor.mapFunctor b a).ReflectsIsomorphisms :=
  ⟨fun {g₁ g₂} θ hθ => by
    have h := ((HoPoint.isIso_iff _).1
      ⟨hθ.out.choose, hθ.out.choose_spec.1, hθ.out.choose_spec.2⟩).map
        ((pinnedι (W.obj (op ⦋1⦌))).app (op ⦋1⦌))
    replace h : ((HoArrow.map ((pinnedMap (chainForget (edgeShape x y))).app (op ⦋1⦌))
        (HoPoint.arrow θ)).map ((pinnedι (W.obj (op ⦋1⦌))).app
          (op ⦋1⦌))).IsIso := by
      rw [← IsPinned.arrow_mapCell _ (isMarked_pinned (hW.row (op ⦋1⦌))
        (hW.column (op ⦋1⦌))).isPinned (pinnedMap (chainForget (edgeShape x y)))
        (hx := rfl) (hy := rfl) θ]
      exact h
    rw [HoArrow.map_map] at h
    obtain ⟨N, h₁, h₂⟩ := isIso_of_isIso_chainForget hW hcc _
      (e := g₁.edge) (e' := g₂.edge)
      ((marksOf_edge ((isSegalFamily_chainFibre hW).row _)
          ((isSegalFamily_chainFibre hW).column _) g₁).trans
        (marksOf_edge ((isSegalFamily_chainFibre hW).row _)
          ((isSegalFamily_chainFibre hW).column _) g₂).symm)
      θ (by
        change ((HoArrow.map ((pinnedι _).app (op ⦋1⦌)) (HoPoint.arrow θ)).map
          ((chainForget (edgeShape x y)).app (op ⦋1⦌))).IsIso
        rw [HoArrow.map_map]
        exact (congrArg (fun t => (HoArrow.map (NatTrans.app t (op ⦋1⦌)) (HoPoint.arrow θ)).IsIso)
          (pinnedMap_comp_pinnedι (chainForget (edgeShape x y)))).mp h)
    exact ⟨⟨N, h₁, h₂⟩⟩⟩

include hcc hrlp in
/-- **Counits are reflected.**  A pinned square of the fibre over an edge out of the long edge of
a triangle, with names of its sides, is a counit as soon as its image carries one and the short
edge to the base has a right adjoint. -/
theorem exists_adjunction_of_isCounitSquare
    {L : levelPoint (pinned ((chainFibre W).obj (edgeShape x y))) 2}
    {Q : levelPoint (pinned ((chainFibre W).obj (edgeShape x y))) 1}
    {k : ((pinned ((chainFibre W).obj (edgeShape x y)) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hU : IsCounitSquare (hW.row (op ⦋1⦌))
      (hW.column (op ⦋1⦌))
      (imageAt (chainForget (edgeShape x y)) (imageAt (pinnedι _) k))
      (mapPoint (chainForget (edgeShape x y)) (mapPoint (pinnedι _) L)))
    {w : (isMarked_pinned ((isSegalFamily_chainFibre hW).row _)
      ((isSegalFamily_chainFibre hW).column _)).isPinned.Cell
        (edgeOf _ L 0 2) (edgeOf _ Q 0 1)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {a b : ShapeBicat (isSegalFamily_chainFibre hW) (edgeShape x y)}
    {f : a ⟶ b} {g r : b ⟶ a} (adj : Bicategory.Adjunction f r)
    (α : (isMarked_pinned ((isSegalFamily_chainFibre hW).row _)
      ((isSegalFamily_chainFibre hW).column _)).isPinned.Cell
        (edgeOf _ L 0 1) g.edge) [IsIso α]
    (β : (isMarked_pinned ((isSegalFamily_chainFibre hW).row _)
      ((isSegalFamily_chainFibre hW).column _)).isPinned.Cell
        (edgeOf _ L 1 2) f.edge) [IsIso β]
    (ψ : (isMarked_pinned ((isSegalFamily_chainFibre hW).row _)
      ((isSegalFamily_chainFibre hW).column _)).isPinned.Cell
        (edgeOf _ Q 0 1) (idArr b).edge) [IsIso ψ]
    {ε : g ≫ f ⟶ 𝟙 b}
    (hε : bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) α β ≫ ε =
      w ≫ ψ) :
    ∃ adj' : Bicategory.Adjunction f g, adj'.counit = ε := by
  let hY' := isSegalFamily_chainFibre hW
  let F := pinnedMarkMap (chainForget (edgeShape x y)) (hY'.row (edgeShape x y))
    (hY'.column (edgeShape x y)) (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌))
  have := reflectsIsomorphisms_chainForget hW hcc a b
  let w' := (isMarked_pinned (hY'.row (edgeShape x y))
    (hY'.column (edgeShape x y))).isPinned.mapCell
    (isMarked_pinned (hW.row (op ⦋1⦌))
      (hW.column (op ⦋1⦌))).isPinned F.space
    (IsPinned.mapPoint_edgeOf F.space L 0 2) (IsPinned.mapPoint_edgeOf F.space Q 0 1) w
  have hw' : HoPoint.arrow w' =
      HoArrow.ofEdge (imageAt (pinnedMap (chainForget (edgeShape x y))) k) := by
    rw [IsPinned.arrow_mapCell, hw, HoArrow.map_ofEdge]
    rfl
  refine exists_adjunction_of_map_bijective F.pseudofunctor adj fun g' => ?_
  have hψ' : IsIso (F.toArr ψ ≫ F.idCell b) := IsIso.comp_isIso' (F.isIso_toArr ψ) inferInstance
  let ε' : F.mapHom g ≫ F.mapHom f ⟶ 𝟙 (F.obj b) :=
    (F.pseudofunctor.mapComp g f).inv ≫ F.pseudofunctor.map₂ ε ≫ (F.pseudofunctor.mapId b).hom
  have hε' : bracket (i := 0) (j := 1) (k := 2) (f := F.mapHom g) (g := F.mapHom f) (by decide)
      (by decide) (F.toArr α) (F.toArr β) ≫ ε' = w' ≫ F.toArr ψ ≫ F.idCell b := by
    let c₁ : (compArr (F.arr g) (F.arr f)).point ⟶ (F.arr (idArr b)).point :=
      (F.pseudofunctor.mapComp g f).inv ≫ F.pseudofunctor.map₂ ε
    have e : bracket (i := 0) (j := 1) (k := 2) (f := F.arr g) (g := F.arr f) (by decide)
        (by decide) (F.toArr α) (F.toArr β) ≫ c₁ = w' ≫ F.toArr ψ := bracket_comp_map F hε
    change bracket (i := 0) (j := 1) (k := 2) (f := F.arr g) (g := F.arr f) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (F.toArr α) (F.toArr β) ≫
        (inv (F.compCell g f) ≫ F.cell ε ≫ F.idCell b) = _
    rw [← Category.assoc (inv (F.compCell g f))]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.idCell b) e).trans ?_)
    exact Category.assoc _ _ _
  exact IsCounitSquare.bijective_whiskerRight_comp
    hrlp hU
    (L := mapPoint (pinnedMap (chainForget (edgeShape x y))) L)
    (Q := mapPoint (pinnedMap (chainForget (edgeShape x y))) Q)
    (imageAt_pinnedι_pinnedMap (chainForget (edgeShape x y)) (b := 0) L)
    (imageAt_pinnedι_pinnedMap (chainForget (edgeShape x y)) k) hw'
    (g := F.mapHom g) (f := F.mapHom f) (F.isIso_toArr α) (F.isIso_toArr β)
    (ψ := F.toArr ψ ≫ F.idCell b) hψ' (ε := ε') hε' g'

end CobordismGeneral.Values
