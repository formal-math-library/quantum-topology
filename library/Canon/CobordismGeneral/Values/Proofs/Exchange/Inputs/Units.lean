import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Lifting
import Canon.CobordismGeneral.Values.Proofs.Exchange.Inputs.PinPaths
import Canon.CobordismGeneral.Values.Proofs.Exchange.Inputs.Zigzags
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPins

/-!
# The units of the exchange from unit squares of the plane

A 1-morphism from the empty word to the word of two letters is, without its pins, a box in the
plane of the two first directions, and a cut of the end pin in two gives a triangle on its long
side.  When the box carries a unit over the triangle and the first edge of that is adjointable,
the cell of the 1-morphism is the unit of an adjunction between the two sides of the letters.  So
it has zigzags with some 1-morphism back.

## Main definitions and results

* `CobordismGeneral.Exchange.planeBox`, `planeTriangle`
* `WordPoints.exists_unitOn_fibreClass`: **unit squares give units between the letters.**
* `WordPoints.exists_zigzags_of_isUnitSquare`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}

/-- The box in the plane of an edge of the fibre over an edge, without paths and pins. -/
abbrev planeBox {x y : Objects W} (e : levelPoint (pinned ((chainFibre W).obj (edgeShape x y))) 1) :
    ((plane W _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  mapPoint (chainForget (edgeShape x y)) (mapPoint (pinnedι _) e)

/-- The triangle in the plane of a point of the fibre over a pair, without paths and pins. -/
abbrev planeTriangle (hW : IsTripleSegal W) {x y z : Objects W}
    (q : levelPoint (pinned ((chainFibre W).obj (pairShape hW x y z).shape)) 0) :
    levelPoint (plane W) 2 :=
  mapPoint (chainForget (pairShape hW x y z).shape) (mapPoint (pinnedι _) q)

/-- Forgetting the pins of the points of a fibre forgets their paths. -/
theorem sectionCells_comp_pinnedι (c : ChainShape (Objects W)) :
    sectionCells c ≫ (pinnedι (plane W)).app (op ⦋c.len⦌) =
      Functor.whiskerRight (chainForget c) ((evaluation _ _).obj (op ⦋0⦌)) :=
  NatTrans.ext (funext fun p => (hoPullback.map_fst _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (congrArg (fun t => t.app p) (chainMarks_markLeg c)))).trans
      (Category.comp_id _))

/-- A map of simplicial spaces carries the arrow of a path to that of its image. -/
theorem map_pathArrow_constMap {Z Z' : SimplicialObject SSet.{0}} (φ : Z ⟶ Z')
    (P : (Δ[1] : SSet.{0}) ⟶ Z _⦋0⦌) :
    ((pathArrow P).map (constMap Z)).map φ =
      (pathArrow (P ≫ φ.app (op ⦋0⦌))).map (constMap Z') := by
  rw [HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, pathArrow_map]

/-- Identifications of objects on both sides of an equation of composites move to one side. -/
theorem comp_eq_of_eqToHom_conj {C : Type*} [Category C] {P X Y L Z Z' O M : C} (p : P = X)
    (r : Y = L) (r' : L = Y) (s : Z = Z') (t : O = M) (s' : Z' = Z) {w : X ⟶ Y} {et : Y ⟶ Z}
    {es : X ⟶ O} {η : M ⟶ Z'}
    (k : (eqToHom p ≫ w ≫ eqToHom r) ≫ (eqToHom r' ≫ et ≫ eqToHom s) =
      (eqToHom p ≫ es ≫ eqToHom t) ≫ η) :
    w ≫ et = es ≫ eqToHom t ≫ η ≫ eqToHom s' := by
  subst p r s t
  simpa using k

/-- A cell onto the long side of a triangle which is a unit after cells to two sides of a simplex
is, moved to that simplex, the unit read on it. -/
theorem comp_paste_eq_unitOn {Y : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : Y _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}
    {f : MarkedArr h a b} {g : MarkedArr h b a} {ω : levelPoint Y 4}
    (A₁ : (⟨edgeOf Y ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (B₂ : (⟨edgeOf Y ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point) {L : levelPoint Y 2}
    {P : levelPoint Y 1} (w : h.isPinned.Cell (edgeOf Y P 0 1) (edgeOf Y L 0 2))
    (A : h.isPinned.Cell (edgeOf Y L 0 1) (edgeOf Y ω 1 2))
    (B : h.isPinned.Cell (edgeOf Y L 1 2) (edgeOf Y ω 2 3))
    {η : (idArr a).point ⟶ (compArr f g).point}
    (φ : h.isPinned.Cell (edgeOf Y P 0 1) (edgeOf Y ω 1 1))
    (hη : capMap w (A ≫ A₁.hom) g (B ≫ B₂.hom) =
      (φ ≫ unitCell ω 1 (markAt_eq_of_cell (by decide) A₁.hom).1) ≫ η) :
    w ≫ paste h.isPinned (hij := (by decide : (0 : Fin 3) ≤ 1))
      (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (1 : Fin 5) ≤ 2))
      (hjk' := (by decide : (2 : Fin 5) ≤ 3)) A B = φ ≫ unitOn A₁ B₂ η := by
  rw [← cancel_mono (middleBracket A₁ B₂)]
  simp only [unitOn, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [middleBracket, paste_bracket]
  exact hη.trans (Category.assoc _ _ _)

/-- A path of cuts to a triangle of a simplex gives invertible cells onto its two sides, which
paste to the image of the path on the long side. -/
theorem exists_cells_paste_eq_map (hW : IsTripleSegal W) {x y z : Objects W}
    {ω : levelPoint (pinned (plane W)) 4}
    {s m : levelPoint ((chainFibre W).obj (pairShape hW x y z).shape) 0}
    (P : (Δ[1] : SSet.{0}) ⟶ (((chainFibre W).obj (pairShape hW x y z).shape) _⦋0⦌) _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ P = SSet.const s) (h₁ : intervalVertex 1 ≫ P = SSet.const m)
    (hm : sectionPoint (pairShape hW x y z).shape m = triangleOf _ ω 1 2 3)
    {y' z' : HoPoint ((isSegalFamily_chainFibre hW).column (edgeShape x z) (op ⦋0⦌))}
    (et : y' ⟶ z')
    (het : HoPoint.arrow et = (pathArrow (P ≫
      (((chainFibre W).map (pairShape hW x y z).compMap).app (op ⦋0⦌)).app (op ⦋0⦌))).map
        (constMap ((chainFibre W).obj (edgeShape x z) ⋙ (evaluation _ _).obj (op ⦋0⦌))))
    {L : levelPoint (pinned (plane W)) 2} (hL : sectionPoint (pairShape hW x y z).shape s = L)
    (e₀₂ : edgeOf (pinned (plane W)) L 0 2 =
      ((HoPoint.map (hZ' := (isMarked_plane hW).isPinned.segal 1)
        (sectionCells (edgeShape x z))).obj y').point)
    (e₁₃ : edgeOf (pinned (plane W)) ω 1 3 =
      ((HoPoint.map (hZ' := (isMarked_plane hW).isPinned.segal 1)
        (sectionCells (edgeShape x z))).obj z').point) :
    ∃ (A : (isMarked_plane hW).isPinned.Cell (edgeOf _ L 0 1) (edgeOf _ ω 1 2))
      (B : (isMarked_plane hW).isPinned.Cell (edgeOf _ L 1 2) (edgeOf _ ω 2 3)),
      IsIso A ∧ IsIso B ∧ paste (isMarked_plane hW).isPinned (hij := (by decide : (0 : Fin 3) ≤ 1))
        (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (1 : Fin 5) ≤ 2))
        (hjk' := (by decide : (2 : Fin 5) ≤ 3)) A B =
        eqToHom (congrArg HoPoint.mk e₀₂) ≫ (HoPoint.map (sectionCells (edgeShape x z))).map et ≫
          eqToHom (congrArg HoPoint.mk e₁₃.symm) := by
  let h := isMarked_plane hW
  let P₂ := pairShape hW x y z
  let R : (Δ[1] : SSet.{0}) ⟶ ((pinned (plane W)) _⦋2⦌) _⦋0⦌ :=
    P ≫ (sectionCells P₂.shape).app (op ⦋0⦌)
  obtain ⟨V, hV⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 2)
    ((pathArrow R).map (constMap _)) (p := ⟨triangleOf _ L 0 1 2⟩) (q := ⟨triangleOf _ ω 1 2 3⟩)
    ((constMap_app_zero_apply _ _).trans
      (((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₀).trans (SSet.const_comp _ _)))).trans
          (SSet.yonedaEquiv_const _)).trans (hL.trans (triangleOf_self L).symm)))
    ((constMap_app_zero_apply _ _).trans
      (((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₁).trans
          (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)).trans hm))
  have : IsIso V := isIso_of_arrow_pathArrow V _ hV
  let A : h.isPinned.Cell (edgeOf _ L 0 1) (edgeOf _ ω 1 2) := h.isPinned.face _
    (IsPinned.levelMap_δ_two L 0 1 2) (IsPinned.levelMap_δ_two ω 1 2 3) V
  let B : h.isPinned.Cell (edgeOf _ L 1 2) (edgeOf _ ω 2 3) := h.isPinned.face _
    (IsPinned.levelMap_δ_zero L (by decide) (by decide))
    (IsPinned.levelMap_δ_zero ω (by decide) (by decide)) V
  have : IsIso A := IsPinned.isIso_face _ _ _ _ _
  have : IsIso B := IsPinned.isIso_face _ _ _ _ _
  refine ⟨A, B, inferInstance, inferInstance, ?_⟩
  rw [paste_eq_face h.isPinned V rfl rfl]
  refine HoPoint.arrow_injective ?_
  refine Eq.trans ?_ (HoPoint.arrow_congr _ _ _).symm
  rw [IsPinned.arrow_face, hV, HoPoint.arrow_map, het,
    map_pathArrow_constMap, map_pathArrow_constMap]
  refine congrArg (fun p => (pathArrow p).map (constMap _)) ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg (P ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  refine (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => (sectionCells P₂.shape).app (op ⦋0⦌) ≫
    ((pinned (plane W)).map θ.op).app (op ⦋0⦌)) mkOfLe_long.symm).trans ?_
  exact (congrArg (fun t => NatTrans.app t (op ⦋0⦌)) (sectionCells_comp P₂.compMap)).symm

/-- The long side of the triangle of a point of the fibre over a pair is the image of the start
of a path from that point composed to the edge. -/
theorem edgeOf_sectionPoint_src (hW : IsTripleSegal W) {x y z : Objects W}
    {s : levelPoint ((chainFibre W).obj (pairShape hW x y z).shape) 0}
    {P : (Δ[1] : SSet.{0}) ⟶ (((chainFibre W).obj (pairShape hW x y z).shape) _⦋0⦌) _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ P = SSet.const s)
    {y' z' : HoPoint ((isSegalFamily_chainFibre hW).column (edgeShape x z) (op ⦋0⦌))}
    (et : y' ⟶ z')
    (het : HoPoint.arrow et = (pathArrow (P ≫
      (((chainFibre W).map (pairShape hW x y z).compMap).app (op ⦋0⦌)).app (op ⦋0⦌))).map
        (constMap ((chainFibre W).obj (edgeShape x z) ⋙ (evaluation _ _).obj (op ⦋0⦌))))
    {L : levelPoint (pinned (plane W)) 2} (hL : sectionPoint (pairShape hW x y z).shape s = L) :
    edgeOf (pinned (plane W)) L 0 2 = ((HoPoint.map (hZ' := (isMarked_plane hW).isPinned.segal 1)
      (sectionCells (edgeShape x z))).obj y').point := by
  subst hL
  have hy' : y'.point = mapPoint ((chainFibre W).map (pairShape hW x y z).compMap) s := by
    refine (congrArg HoArrow.src het).trans ((constMap_app_zero_apply _ _).trans ?_)
    refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₀).trans (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)
  exact (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ
    (sectionPoint (pairShape hW x y z).shape s)) mkOfLe_sides.2.2).trans
      ((levelMap_sectionPoint (pairShape hW x y z).compMap s).trans
        (congrArg (sectionPoint (edgeShape x z)) hy'.symm))

namespace WordPoints

variable {mark : Bool → Objects W} (T : WordPoints W mark) (hW : IsTripleSegal W)
  {x y : Bool} (hf : IsAlternating x y 1) (hh : IsAlternating y x 1)
  (hY : ∀ i : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((plane W _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op))
  (hc₁ : IsCompleteSegalSpace (plane W _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (plane W _⦋2⦌))
  {u : (T.wordSystem hW).empty x ⟶ (T.wordSystem hW).loop hf hh}
  (q : levelPoint (pinned ((chainFibre W).obj (pairShape hW (mark x) (mark y) (mark x)).shape)) 0)
  (hm : markOf (pinnedMark _) q = ((T.wordSystem hW).pair hf hh (rfl : 1 + 1 = 2)).pair.mark)
  (hq : mapPoint (pinnedMap ((chainFibre W).map (pairShape hW (mark x) (mark y) (mark x)).compMap))
    q = levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) u.edge)
  (hadj : IsAdjointable (plane W) (edgeOf (plane W) (planeTriangle hW q) 0 1))
  (hU : IsUnitSquare (isSegalSpace_plane_row hW) (isSegalSpace_plane_column hW)
    (planeBox u.edge) (planeTriangle hW q))

/-- The sides of the zigzag of two letters are those of the words. -/
theorem zigzagSimplex_sides :
    edgeOf _ (T.zigzagSimplex hf hh) 1 1 =
        sectionPoint (edgeShape (mark x) (mark x)) ((T.wordSystem hW).empty x).mark ∧
      edgeOf _ (T.zigzagSimplex hf hh) 3 3 =
        sectionPoint (edgeShape (mark x) (mark x)) ((T.wordSystem hW).empty x).mark ∧
      edgeOf _ (T.zigzagSimplex hf hh) 1 3 =
        sectionPoint (edgeShape (mark x) (mark x)) ((T.wordSystem hW).loop hf hh).mark ∧
      sectionPoint (pairShape hW (mark x) (mark y) (mark x)).shape
          ((T.wordSystem hW).pair hf hh (rfl : 1 + 1 = 2)).pair.mark =
        triangleOf _ (T.zigzagSimplex hf hh) 1 2 3 :=
  ⟨T.edgeOf_sectionPoint_point hW (n := 0) (hn := IsAlternating.zero x) (eq_oneWord rfl rfl rfl),
    T.edgeOf_sectionPoint_point hW (n := 0) (hn := IsAlternating.zero x) (eq_oneWord rfl rfl rfl),
    T.edgeOf_sectionPoint_point hW (n := 2) (hn := hf.add hh rfl) (eq_oneWord rfl rfl rfl),
    (T.triangleOf_sectionPoint_point hW (hm := hf) (hn := hh) (r := 2) rfl
      (eq_twoWords rfl rfl rfl rfl rfl)).symm⟩

include hY hc₁ hc₂ hm hq hadj hU in
/-- **Unit squares give units between the letters.** When the box of a 1-morphism onto the word of
two letters carries a unit over a cut of its end pin in two, its cell is the unit of an adjunction
between the sides of the letters. -/
theorem exists_unitOn_fibreClass :
    ∃ (a b : PlaneBicat hW) (f : a ⟶ b) (g : b ⟶ a) (adj : Bicategory.Adjunction f g)
      (A₁ : (⟨edgeOf _ (T.zigzagSimplex hf hh) 1 2⟩ :
        HoPoint ((isMarked_plane hW).isPinned.segal 1)) ≅ MarkedArr.point f)
      (B₂ : (⟨edgeOf _ (T.zigzagSimplex hf hh) 2 3⟩ :
        HoPoint ((isMarked_plane hW).isPinned.segal 1)) ≅ MarkedArr.point g),
      HoPoint.arrow (fibreClass hW u) = HoPoint.arrow (unitOn A₁ B₂ adj.unit) := by
  let ω := T.zigzagSimplex hf hh
  let h := isMarked_plane hW
  let e := edgeShape (mark x) (mark x)
  let P₂ := pairShape hW (mark x) (mark y) (mark x)
  let F : HoPoint ((isSegalFamily_chainFibre hW).column e (op ⦋0⦌)) ⥤
      HoPoint (h.isPinned.segal 1) :=
    HoPoint.map (sectionCells e)
  obtain ⟨Ps, Pt, x', y', es, w, et, -, hPt, hes, het, hw, hdec⟩ :=
    exists_edgeClass_decomposition ((isSegalFamily_chainFibre hW).row e)
      ((isSegalFamily_chainFibre hW).column e) u
  have := isIso_of_arrow_pathArrow es _ hes
  have hdec' : F.map es ≫ fibreClass hW u = F.map w ≫ F.map et :=
    (F.map_comp es _).symm.trans ((congrArg F.map hdec).trans (F.map_comp w et))
  -- the cut of the end pin
  obtain ⟨Pq, hPq, hPq₀, hPq₁⟩ := exists_vertexPins q
  rw [← hq] at hPt
  obtain rfl := exists_vertexPins_map _ q hPq hPt
  let L : levelPoint (pinned (plane W)) 2 := sectionPoint P₂.shape (mapPoint (pinnedι _) q)
  have e₀₂ : edgeOf (pinned (plane W)) L 0 2 = (F.obj y').point :=
    edgeOf_sectionPoint_src hW hPq₀ et het rfl
  obtain ⟨e₁₁, e₃₃, e₁₃, hp₂⟩ := T.zigzagSimplex_sides hW hf hh
  -- the cells of the path to the mark
  obtain ⟨A, B, _, _, hE⟩ := exists_cells_paste_eq_map hW Pq hPq₀
    (hPq₁.trans (congrArg SSet.const hm)) hp₂ et het (rfl : _ = L) e₀₂ e₁₃
  let E : h.isPinned.Cell (edgeOf _ L 0 2) (edgeOf _ ω 1 3) :=
    eqToHom (congrArg HoPoint.mk e₀₂) ≫ F.map et ≫ eqToHom (congrArg HoPoint.mk e₁₃.symm)
  -- the cell of the box and the cell to the identity
  let k : ((pinned (plane W) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
    ((sectionCells e).app (op ⦋1⦌)).app (op ⦋0⦌) (mapPoint (pinnedι _) u.edge)
  let P : levelPoint (pinned (plane W)) 1 := (F.obj x').point
  let w₀ : h.isPinned.Cell (edgeOf _ P 0 1) (edgeOf _ L 0 2) :=
    eqToHom (congrArg HoPoint.mk (CobordismLow.DimensionTwo.DualPart.edgeOf_self P)) ≫ F.map w ≫
      eqToHom (congrArg HoPoint.mk e₀₂.symm)
  have hw₀ : HoPoint.arrow w₀ = HoArrow.ofEdge k := by
    refine (HoPoint.arrow_congr _ _ _).trans ?_
    rw [HoPoint.arrow_map, hw, HoArrow.map_ofEdge]
  let a : PlaneBicat hW := ⟨markAt (pinnedMark (plane W)) ω 1⟩
  let φi : (⟨edgeOf _ P 0 1⟩ : HoPoint (h.isPinned.segal 1)) ≅ ⟨edgeOf _ ω 1 1⟩ :=
    eqToIso (congrArg HoPoint.mk (CobordismLow.DimensionTwo.DualPart.edgeOf_self P)) ≪≫
      asIso (F.map es) ≪≫ eqToIso (congrArg HoPoint.mk e₁₁.symm)
  let b : PlaneBicat hW := ⟨markAt (pinnedMark (plane W)) ω 2⟩
  let f : a ⟶ b := simplexArr ω (by decide : (1 : Fin 5) ≤ 2)
  let g : b ⟶ a := ⟨edgeOf _ ω 2 3,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex ω (by decide)).1,
    (congrArg (markOf _) (IsPinned.levelMap_edge_vertex ω (by decide)).2).trans
      (((congrArg (markOf _) (IsPinned.levelMap_edge_vertex ω le_rfl).2).symm.trans
        (congrArg (fun t => markOf _ (endOf t)) (e₃₃.trans e₁₁.symm))).trans
          (congrArg (markOf _) (IsPinned.levelMap_edge_vertex ω le_rfl).2))⟩
  let A₁ : (⟨edgeOf _ ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ MarkedArr.point f :=
    Iso.refl (MarkedArr.point f)
  let B₂ : (⟨edgeOf _ ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ MarkedArr.point g :=
    Iso.refl (MarkedArr.point g)
  -- the unit at these pins
  obtain ⟨adj, hη⟩ := IsUnitSquare.exists_adjunction
    (hrows := isSegalSpace_plane_row hW) (hcols := isSegalSpace_plane_column hW)
    (hY := hY) (hU := hU) hc₁ hc₂ hadj (L := L) (P := P) (k := k)
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) (mapPoint (pinnedι _) q))
      (sectionCells_comp_pinnedι P₂.shape))
    (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) (mapPoint (pinnedι _) u.edge))
      (sectionCells_comp_pinnedι e))
    hw₀ (f := f) (g := g) (A ≫ A₁.hom) (B ≫ B₂.hom)
      (φi.hom ≫ unitCell ω 1 (markAt_eq_of_cell (by decide) A₁.hom).1)
  refine ⟨a, b, f, g, adj, A₁, B₂, ?_⟩
  have key : w₀ ≫ E = φi.hom ≫ unitOn A₁ B₂ adj.unit :=
    (congrArg (w₀ ≫ ·) hE.symm).trans
      (comp_paste_eq_unitOn A₁ B₂ w₀ A B φi.hom hη)
  let U₁ : sectionHo (c := e) hW ((T.wordSystem hW).empty x) ⟶
      sectionHo (c := e) hW ((T.wordSystem hW).loop hf hh) :=
    eqToHom (congrArg HoPoint.mk e₁₁.symm) ≫ unitOn A₁ B₂ adj.unit ≫
      eqToHom (congrArg HoPoint.mk e₁₃)
  have hU₁ : HoPoint.arrow U₁ = HoPoint.arrow (unitOn A₁ B₂ adj.unit) := HoPoint.arrow_congr _ _ _
  rw [← hU₁]
  refine congrArg HoPoint.arrow ((cancel_epi (F.map es)).1 (hdec'.trans ?_))
  have hφ : φi.hom = eqToHom (congrArg HoPoint.mk
      (CobordismLow.DimensionTwo.DualPart.edgeOf_self P)) ≫ F.map es ≫
        eqToHom (congrArg HoPoint.mk e₁₁.symm) := by
    simp only [φi, Iso.trans_hom, eqToIso.hom, asIso_hom]
    exact congrArg (fun k => eqToHom (congrArg HoPoint.mk
      (CobordismLow.DimensionTwo.DualPart.edgeOf_self P)) ≫ F.map es ≫ k) (eqToIso.hom _)
  rw [hφ] at key
  simp only [w₀, E] at key
  exact comp_eq_of_eqToHom_conj _ (congrArg HoPoint.mk e₀₂.symm) (congrArg HoPoint.mk e₀₂)
    (congrArg HoPoint.mk e₁₃.symm) (congrArg HoPoint.mk e₁₁.symm) (congrArg HoPoint.mk e₁₃) key

variable (hcomp : ∀ c p, IsCompleteSegalSpace (((chainFibre W).obj c).obj p))

include hY hc₁ hc₂ hm hq hadj hU hcomp in
/-- **A unit square has zigzags with some 1-morphism back.** -/
theorem exists_zigzags_of_isUnitSquare :
    ∃ v, Nonempty ((T.wordSystem hW).Zigzags hf hh u v) := by
  obtain ⟨a, b, f, g, adj, A₁, B₂, hu⟩ :=
    T.exists_unitOn_fibreClass hW hf hh hY hc₁ hc₂ q hm hq hadj hU
  obtain ⟨ε, hd⟩ := T.exists_isTriangleData hf hh adj A₁ B₂
  have e₀ : edgeOf _ (T.zigzagSimplex hf hh) 0 2 =
      sectionPoint (edgeShape (mark y) (mark y)) ((T.wordSystem hW).loop hh hf).mark :=
    T.edgeOf_sectionPoint_point hW (n := 2) (hn := hh.add hf rfl) (eq_oneWord rfl rfl rfl)
  have e₁ : edgeOf _ (T.zigzagSimplex hf hh) 2 2 =
      sectionPoint (edgeShape (mark y) (mark y)) ((T.wordSystem hW).empty y).mark :=
    T.edgeOf_sectionPoint_point hW (n := 0) (hn := IsAlternating.zero y) (eq_oneWord rfl rfl rfl)
  obtain ⟨v, hv⟩ := exists_fibreClass_eq (c := edgeShape (mark y) (mark y)) hW
    (a := (T.wordSystem hW).loop hh hf) (b := (T.wordSystem hW).empty y)
    (eqToHom (congrArg HoPoint.mk e₀.symm) ≫ ε ≫ eqToHom (congrArg HoPoint.mk e₁))
  exact ⟨v, T.nonempty_zigzags hcomp hf hh hu
    ((congrArg HoPoint.arrow hv).trans (HoPoint.arrow_congr _ ε _)) hd⟩

end WordPoints

end CobordismGeneral.Exchange
