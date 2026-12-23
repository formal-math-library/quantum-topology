/-
The cells of surfaces along paths of families with constant vertices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PathCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowPaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceData
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceRestriction

/-!
# Surfaces along paths

The families at the ends of a path of families which is constant at every vertex have the same
objects at the vertices.  The paths of points give invertible cells between their edges, and the
cells of two vertices of the two families commute with them.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.circlePathCell`, `sidePathCell`: the cells of paths.
* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceCell_path`: **cells move along paths.**
* `FusionFieldTheory.CosliceTwo.surfacePath`: the path of families of a path of surfaces.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- A fixed path of families is constant at the rectangles at one vertex. -/
theorem RectanglePath.IsFixed.exists_path_eq_const {n a b : SimplexCategory}
    {P : RectanglePath F n} (hP : P.IsFixed) (i : ⦋0⦌ ⟶ n) (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) (hf : f = SimplexCategory.const a ⦋0⦌ 0 ≫ i)
    (hg : g = SimplexCategory.const b ⦋0⦌ 0 ≫ i) :
    ∃ x, P.path f g h = SSet.const x := by
  subst hf hg
  exact ⟨_, (P.map_path i i (isBelow_self i) _ _).symm.trans
    ((congrArg (· ≫ _) (hP i)).trans (SSet.const_comp _ _))⟩

namespace SquareValues

variable (V : SquareValues F Y)

section Constant

variable {n a b : SimplexCategory} (P : RectanglePath F n) {hP : P.IsFixed}

/-- A constant path of values is constant at the value of an end. -/
theorem valuePath_eq_const {c : b ⟶ ⦋1⦌} {f : a ⟶ n} {g : b ⟶ n} {h : IsBelow f g}
    {w : (Y.obj (op (pairIndex a b))) _⦋0⦌} (hw : V.valuePath P c f g h = SSet.const w) :
    V.valuePath P c f g h = SSet.const (V.rectValue (P.at_ 0) c f g h) :=
  hw.trans (congrArg SSet.const (eq_of_const_eq ((SSet.comp_const _ _).symm.trans
    ((congrArg (intervalVertex 0 ≫ ·) hw.symm).trans (V.intervalVertex_comp_valuePath P 0 c f g h)))))

/-- A path of values along the last chain is constant. -/
theorem valuePath_last (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    ∃ w, V.valuePath P (SimplexCategory.const b ⦋1⦌ 1) f g h = SSet.const w := by
  refine ⟨(Y.map (toZero (pairIndex a b)).op).app (op ⦋0⦌) V.base, ?_⟩
  refine (congrArg (P.path f g h ≫ ·)
    (NatTrans.congr_app V.value_last (op (pairIndex a b)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (SSet.comp_const _ _)).trans
    (SSet.const_comp _ _))

/-- A path of points is constant when the paths of values of its rectangles are. -/
theorem rowPath_eq_const {c : b ⟶ ⦋1⦌} {f : a ⟶ n} {g : b ⟶ n} {h : IsBelow f g}
    (hy : ∃ w, V.valuePath P c f g h = SSet.const w)
    (hv : ∀ (v : Fin (b.len + 1)), ∃ w, V.valuePath P (SimplexCategory.const ⦋0⦌ b v ≫ c)
      (consVertex (SimplexCategory.const ⦋0⦌ b v ≫ g) f (isBelow_vertex h v))
      (SimplexCategory.const ⦋0⦌ b v ≫ g) (isBelow_consVertex _ _ _) = SSet.const w) :
    V.rowPath hP c f g h = SSet.const (V.rowPoint (P.at_ 0) c f g h) := by
  refine pinFamily_eq_const _ (V.vertexPaths (P.at_ 0) c f g h)
    (V.valuePath_eq_const P hy.choose_spec) rfl fun v ↦ ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ V.head.app (op a)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · refine (CartesianMonoidalCategory.lift_fst _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (fst Δ[1] Δ[1] ≫ ·) (CartesianMonoidalCategory.lift_fst _ _))).symm)
    exact (congrArg (_ ≫ ·) (V.valuePath_eq_const P (hv v).choose_spec)).trans
      ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)
  · exact (CartesianMonoidalCategory.lift_snd _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (fst Δ[1] Δ[1] ≫ ·) (CartesianMonoidalCategory.lift_snd _ _)).trans
        (Category.comp_id _))).symm

/-- At the last vertex of the interval the paths of points are constant. -/
theorem rowPath_last {c : b ⟶ ⦋1⦌} (hc : c = SimplexCategory.const b ⦋1⦌ 1) (f : a ⟶ n)
    (g : b ⟶ n) (h : IsBelow f g) :
    V.rowPath hP c f g h = SSet.const (V.rowPoint (P.at_ 0) c f g h) := by
  subst hc
  exact V.rowPath_eq_const P (V.valuePath_last P f g h) fun v ↦
    (const_vertex_last v).symm ▸ V.valuePath_last P _ _ (isBelow_consVertex _ _ _)

/-- At the rectangles at one vertex the paths of points are constant. -/
theorem rowPath_vertex (i : ⦋0⦌ ⟶ n) (c : b ⟶ ⦋1⦌) {f : a ⟶ n} {g : b ⟶ n} (h : IsBelow f g)
    (hf : f = SimplexCategory.const a ⦋0⦌ 0 ≫ i) (hg : g = SimplexCategory.const b ⦋0⦌ 0 ≫ i) :
    V.rowPath hP c f g h = SSet.const (V.rowPoint (P.at_ 0) c f g h) := by
  have key : ∀ {a' b' : SimplexCategory} (c' : b' ⟶ ⦋1⦌) (f' : a' ⟶ n) (g' : b' ⟶ n)
      (h' : IsBelow f' g'), f' = SimplexCategory.const a' ⦋0⦌ 0 ≫ i →
      g' = SimplexCategory.const b' ⦋0⦌ 0 ≫ i →
      ∃ w, V.valuePath P c' f' g' h' = SSet.const w := fun c' f' g' h' hf' hg' ↦ by
    obtain ⟨x, hx⟩ := hP.exists_path_eq_const i f' g' h' hf' hg'
    exact ⟨_, (congrArg (· ≫ _) hx).trans (SSet.const_comp _ _)⟩
  refine V.rowPath_eq_const P (key c f g h hf hg) fun v ↦ key _ _ _ _ ?_ ?_
  · subst hf hg
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
    induction x using Fin.cases <;> rfl
  · subst hg
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ i)
      (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- An end of a path of points. -/
theorem pathEnd_rowPath (j : Fin 2) (c : b ⟶ ⦋1⦌) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    pathEnd (V.rowPath hP c f g h) j = V.rowPoint (P.at_ j) c f g h :=
  (congrArg SSet.yonedaEquiv (V.intervalVertex_comp_rowPath hP j c f g h)).trans
    (SSet.yonedaEquiv_const _)

end Constant

variable {N : ℕ} (P : RectanglePath F ⦋N⦌) (hP : P.IsFixed)
  {hW : IsMarked (pinnedMark (stepSpace Y))}

include hP in
/-- The families at the ends have the same objects. -/
theorem circleObj_end (i : Fin (N + 1)) :
    (V.circleObj (P.at_ 1) i : MarkedBicat hW) = V.circleObj (P.at_ 0) i :=
  congrArg MarkedBicat.mk (V.vertexMark_eq P hP _ _)

/-- The families at the ends have the same last point. -/
theorem lastPoint_end : V.lastPoint (P.at_ 1) = V.lastPoint (P.at_ 0) :=
  V.rowPoint_last (P.at_ 1) (P.at_ 0) _ _ _ _ _ _

/-- The families at the ends have the same last object. -/
theorem lastObj_end : (V.lastObj (P.at_ 1) : MarkedBicat hW) = V.lastObj (P.at_ 0) :=
  congrArg (fun t ↦ (⟨markAt (pinnedMark (stepSpace Y)) t 0⟩ : MarkedBicat hW))
    (V.lastPoint_end P)

/-- The edge of a vertex of the second family between the objects of the first. -/
def circleArrEnd (f i : Fin (N + 1)) (hi : i ≤ f) :
    MarkedArr hW (V.circleObj (P.at_ 0) i) (V.lastObj (P.at_ 0)) where
  edge := (V.circleArr (hW := hW) (P.at_ 1) f i hi).edge
  start_eq := (V.circleArr (hW := hW) (P.at_ 1) f i hi).start_eq.trans
    (congrArg MarkedBicat.mark (V.circleObj_end P hP i))
  end_eq := (V.circleArr (hW := hW) (P.at_ 1) f i hi).end_eq.trans
    (congrArg MarkedBicat.mark (V.lastObj_end P))

/-- The edge between two vertices of the second family between the objects of the first. -/
def sideArrEnd (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    MarkedArr hW (V.circleObj (P.at_ 0) i) (V.circleObj (P.at_ 0) j) where
  edge := (V.sideArr (hW := hW) (P.at_ 1) f i j hij hj).edge
  start_eq := (V.sideArr (hW := hW) (P.at_ 1) f i j hij hj).start_eq.trans
    (congrArg MarkedBicat.mark (V.circleObj_end P hP i))
  end_eq := (V.sideArr (hW := hW) (P.at_ 1) f i j hij hj).end_eq.trans
    (congrArg MarkedBicat.mark (V.circleObj_end P hP j))

/-- The cell of the path of the edge of a vertex. -/
def circlePathCell (f i : Fin (N + 1)) (hi : i ≤ f) :
    (V.circleArr (hW := hW) (P.at_ 0) f i hi).point ⟶ (V.circleArrEnd (hW := hW) P hP f i hi).point :=
  HoPoint.pathCell (V.rowPath hP (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋N⦌ f)
      (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ hi))
    (V.pathEnd_rowPath P 0 _ _ _ _) (V.pathEnd_rowPath P 1 _ _ _ _)

/-- The cell of the path of the edge between two vertices. -/
def sidePathCell (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    (V.sideArr (hW := hW) (P.at_ 0) f i j hij hj).point ⟶
      (V.sideArrEnd (hW := hW) P hP f i j hij hj).point :=
  HoPoint.pathCell (V.rowPath hP (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
      (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) (SimplexCategory.mkOfLe i j hij)
      (isBelow_vertexLe (mkOfLe_le hij hj)))
    (V.pathEnd_rowPath P 0 _ _ _ _) (V.pathEnd_rowPath P 1 _ _ _ _)

/-- The cell of the path of an edge between two vertices is invertible. -/
theorem isIso_sidePathCell (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    IsIso (V.sidePathCell (hW := hW) P hP f i j hij hj) :=
  (HoPoint.isPath_pathCell _ _ _).isIso

include hP in
/-- The edge of a vertex read at itself does not move. -/
theorem edge_circleArr_self_end (i : Fin (N + 1)) :
    (V.circleArr (hW := hW) (P.at_ 1) i i le_rfl).edge =
      (V.circleArr (hW := hW) (P.at_ 0) i i le_rfl).edge :=
  eq_of_const_eq (((V.intervalVertex_comp_rowPath hP 1 _ _ _ _).symm.trans
    (congrArg (intervalVertex 1 ≫ ·) (V.rowPath_vertex P (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) _
      (isBelow_vertexLe fun _ ↦ le_rfl) (SimplexCategory.const_comp _ _ _).symm
      (SimplexCategory.const_comp _ _ _).symm))).trans (SSet.comp_const _ _))

/-- The path of the edge of a vertex read at itself gives an identification. -/
theorem circlePathCell_self (i : Fin (N + 1)) :
    V.circlePathCell (hW := hW) P hP i i le_rfl =
      eqToHom (congrArg HoPoint.mk (V.edge_circleArr_self_end P hP i).symm) :=
  HoPoint.pathCell_eq_eqToHom (V.rowPath_vertex P (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) _ _
    (SimplexCategory.const_comp _ _ _).symm (SimplexCategory.const_comp _ _ _).symm) _ _ _

/-- **The move of the edge of a vertex commutes with the paths.** -/
theorem moveCircle_path (f f' i : Fin (N + 1)) (hf : f ≤ f') (hi : i ≤ f) :
    V.moveCircle (hW := hW) (P.at_ 0) f f' i hf hi ≫ V.circlePathCell P hP f' i (hi.trans hf) =
      V.circlePathCell P hP f i hi ≫ V.moveCircle (hW := hW) (P.at_ 1) f f' i hf hi := by
  have h : IsBelow (SimplexCategory.mkOfLe f f' hf) (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) :=
    fun _ y ↦ by fin_cases y; exacts [hi, hi.trans hf]
  refine HoPoint.edgeHom_comp_pathCell
    (V.rowPath hP (𝟙 ⦋1⦌) (SimplexCategory.mkOfLe f f' hf) (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) h)
    (V.intervalVertex_comp_rowPath hP 0 _ _ _ h) (V.intervalVertex_comp_rowPath hP 1 _ _ _ h)
    ?_ ?_ _ _ _ _ _ _ _ _ <;>
  exact (V.rowPath_rowMap hP _ _ _ _ h).trans
    (V.rowPath_congr hP rfl (SimplexCategory.const_comp _ _ _) rfl _ _)

/-- The cells of the paths over a column. -/
def pathCells (f : Fin (N + 1)) {s : ℕ} {g₀ : ⦋s⦌ ⟶ ⦋N⦌} (hg : ∀ x, g₀.toOrderHom x ≤ f) :
    SimplexFamily.CellFamily hW (V.vertexFamily (P.at_ 0) f hg)
      (V.vertexFamily (P.at_ 1) f hg) where
  cell _ e := HoPoint.pathCell (p := ⟨_⟩) (q := ⟨_⟩) (V.rowPath hP (chainEnd e)
      (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) (chainRow e ≫ g₀)
      (isBelow_precompSnd (isBelow_vertexLe hg) (chainRow e)))
    (V.pathEnd_rowPath P 0 _ _ _ _) (V.pathEnd_rowPath P 1 _ _ _ _)
  face_cell θ e := Bridge.face_pathCell hW.isPinned θ _ _
    ((V.rowPath_levelMap hP θ _ _ _ _).trans
      (V.rowPath_congr hP rfl rfl (Category.assoc θ (chainRow e) g₀).symm _ _)) _ _ _ _

/-- A cell of the paths over a column on an edge is the cell of its rectangle. -/
theorem pathCells_at_comp_eqToIso (f : Fin (N + 1)) {s : ℕ} {g₀ : ⦋s⦌ ⟶ ⦋N⦌}
    (hg : ∀ x, g₀.toOrderHom x ≤ f) {p q : Fin 2 × Fin (s + 1)} (hpq : p ≤ q) {c : ⦋1⦌ ⟶ ⦋1⦌}
    {g : ⦋1⦌ ⟶ ⦋N⦌} (hc : chainEnd (SimplexFamily.twoChain hpq) = c)
    (hg' : chainRow (SimplexFamily.twoChain hpq) ≫ g₀ = g)
    (h' : IsBelow (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) g)
    {x y : HoPoint (hW.isPinned.segal 1)}
    (hx : pathEnd (V.rowPath hP c (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) g h') 0 = x.point)
    (hy : pathEnd (V.rowPath hP c (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) g h') 1 = y.point)
    (d₀ : HoPoint.mk ((V.vertexFamily (P.at_ 0) f hg).edge hpq) = x)
    (d₁ : HoPoint.mk ((V.vertexFamily (P.at_ 1) f hg).edge hpq) = y) :
    (eqToIso d₀).hom ≫ HoPoint.pathCell _ hx hy =
      (V.pathCells (hW := hW) P hP f hg).at_ hpq ≫ (eqToIso d₁).hom :=
  HoPoint.eqToHom_comp_pathCell (V.rowPath_congr hP hc rfl hg' _ _) d₀ d₁
    (V.pathEnd_rowPath P 0 _ _ _ _) (V.pathEnd_rowPath P 1 _ _ _ _) hx hy

/-- The square of two vertices moves along the paths. -/
theorem columnSquare_path (f i j : Fin (N + 1)) (hij : i ≤ j) (hjf : j ≤ f) :
    V.columnSquare (hW := hW) (P.at_ 0) f (g₀ := SimplexCategory.mkOfLe i j hij)
        (mkOfLe_le hij hjf) (k := 0) (k' := 1) (by decide) rfl rfl hij hjf ≫
      horCell (V.sidePathCell P hP f i j hij hjf) (V.circlePathCell P hP f j hjf) =
    V.circlePathCell P hP f i (hij.trans hjf) ≫
      V.columnSquare (P.at_ 1) f (g₀ := SimplexCategory.mkOfLe i j hij) (mkOfLe_le hij hjf)
          (k := 0) (k' := 1) (by decide) rfl rfl hij hjf ≫
        eqToHom (point_compArr_congr (f' := V.sideArrEnd P hP f i j hij hjf)
          (g' := V.circleArrEnd P hP f j hjf) (V.circleObj_end P hP i) (V.circleObj_end P hP j)
          (V.lastObj_end P) rfl rfl) := by
  let hg := mkOfLe_le hij hjf
  let τ : (⟨(V.vertexFamily (P.at_ 1) f hg).edge (p := ((1 : Fin 2), (0 : Fin 2))) (q := (1, 1))
      (by decide)⟩ : HoPoint (hW.isPinned.segal 1)) ≅ (idArr (V.lastObj (P.at_ 0))).point :=
    V.sideCell (P.at_ 1) hW _ (SimplexCategory.mkOfLe i j hij) (isBelow_vertexLe hg) _ ≪≫
      eqToIso (congrArg (fun o : MarkedBicat hW ↦ (idArr o).point) (V.lastObj_end P))
  let G := V.vertexFamily (P.at_ 1) f hg
  have hsq := squareCell_transport (h := hW) (rfl : G = G)
    (f := V.circleArr (P.at_ 1) f i (hij.trans hjf))
    (t := V.sideArr (P.at_ 1) f i j hij hjf) (g := V.circleArr (P.at_ 1) f j hjf)
    (f' := V.circleArrEnd P hP f i (hij.trans hjf)) (t' := V.sideArrEnd P hP f i j hij hjf)
    (g' := V.circleArrEnd P hP f j hjf)
    (V.circleObj_end P hP i) (V.circleObj_end P hP j) (V.lastObj_end P) rfl rfl rfl
    (p := ((0 : Fin 2), (0 : Fin 2))) (q := (1, 0)) (p' := (0, 1)) (q' := (1, 1))
    (by decide) (by decide) (by decide) (by decide)
    (α := V.crossIso (P.at_ 1) f hg _ rfl _) (α' := V.crossIso (P.at_ 1) f hg _ rfl _)
    (τ := V.sideCell (P.at_ 1) hW _ _ _ _) (τ' := τ)
    (θ := V.startIso (P.at_ 1) f hg _ rfl rfl hij hjf)
    (θ' := V.startIso (P.at_ 1) f hg _ rfl rfl hij hjf)
    (β := V.crossIso (P.at_ 1) f hg _ rfl hjf) (β' := V.crossIso (P.at_ 1) f hg _ rfl hjf)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (hsq.trans (Category.id_comp _)).symm)
  unfold columnSquare
  refine (V.pathCells P hP f hg).squareCell_natural _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · unfold crossIso circlePathCell
    exact V.pathCells_at_comp_eqToIso P hP f hg _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      _ _ _ _ _
  · have hc : chainEnd (SimplexFamily.twoChain (p := ((1 : Fin 2), (0 : Fin 2))) (q := (1, 1))
        (by decide)) = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
    have hm := HoPoint.pathCell_eq_eqToHom (hZ := hW.isPinned.segal 1)
      (p := ⟨_⟩) (q := ⟨_⟩)
      (V.rowPath_last P hc (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) _ _)
      (congrArg HoPoint.mk ((V.edge_right (P.at_ 0) _ _ (isBelow_vertexLe hg) _).trans
        ((congrArg (fun t ↦ edgeOf _ t 0 0) (V.lastPoint_end P).symm).trans
          (V.edge_right (P.at_ 1) _ _ (isBelow_vertexLe hg) _).symm)))
      (V.pathEnd_rowPath P (hP := hP) 0 _ _ _ _) (V.pathEnd_rowPath P (hP := hP) 1 _ _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ τ.hom) hm).symm
    simp only [τ, sideCell, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc]
    rw [eqToHom_comp_unitCell (V.lastPoint_end P) 0
      (V.lastObj_end P) rfl rfl, eqToHom_trans_assoc, eqToHom_trans_assoc]
  · unfold startIso sidePathCell
    exact V.pathCells_at_comp_eqToIso P hP f hg _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      _ _ _ _ _
  · unfold crossIso circlePathCell
    exact V.pathCells_at_comp_eqToIso P hP f hg _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      _ _ _ _ _

/-- **The cell of two vertices moves along the paths**: the two cells differ by the cell of the
path of the edge between the vertices. -/
theorem surfaceCell_path (i j : Fin (N + 1)) (hij : i ≤ j) :
    V.surfaceCell (hW := hW) (P.at_ 0) i j hij ≫
        horCell (V.sidePathCell P hP j i j hij le_rfl)
          (𝟙 (V.circleArr (hW := hW) (P.at_ 0) j j le_rfl).point) =
      eqToHom (congrArg HoPoint.mk (V.edge_circleArr_self_end P hP i).symm) ≫
        V.surfaceCell (P.at_ 1) i j hij ≫
          eqToHom (point_compArr_congr (f' := V.sideArrEnd P hP j i j hij le_rfl)
            (g' := V.circleArr (P.at_ 0) j j le_rfl) (V.circleObj_end P hP i)
            (V.circleObj_end P hP j) (V.lastObj_end P) rfl (V.edge_circleArr_self_end P hP j)) := by
  have hg : V.circleArrEnd (hW := hW) P hP j j le_rfl = V.circleArr (P.at_ 0) j j le_rfl :=
    MarkedArr.ext' (V.edge_circleArr_self_end P hP j)
  have key : ∀ {g : MarkedArr hW (V.circleObj (P.at_ 0) j) (V.lastObj (P.at_ 0))}
      (e : V.circleArrEnd (hW := hW) P hP j j le_rfl = g)
      (κ : (V.circleArr (hW := hW) (P.at_ 0) j j le_rfl).point ⟶
        (V.circleArrEnd (hW := hW) P hP j j le_rfl).point),
      horCell (V.sidePathCell P hP j i j hij le_rfl) (κ ≫ eqToHom (congrArg MarkedArr.point e)) =
        horCell (V.sidePathCell P hP j i j hij le_rfl) κ ≫ eqToHom (congrArg
          (fun t ↦ (compArr (V.sideArrEnd (hW := hW) P hP j i j hij le_rfl) t).point) e) := by
    intro g e κ
    subst e
    simp
  have h1 : (𝟙 (V.circleArr (hW := hW) (P.at_ 0) j j le_rfl).point) =
      V.circlePathCell P hP j j le_rfl ≫ eqToHom (congrArg MarkedArr.point hg) := by
    rw [circlePathCell_self]
    exact ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl)).symm
  have move : ∀ {a b c d x y z : HoPoint (hW.isPinned.segal 1)} {m : a ⟶ b} {κ : b ⟶ c}
      {κ' : a ⟶ d} {m' : d ⟶ c} (_ : m ≫ κ = κ' ≫ m') (S : c ⟶ x) (e₁ : x = y) (e₂ : y = z)
      (e : x = z), m ≫ (κ ≫ S ≫ eqToHom e₁) ≫ eqToHom e₂ = κ' ≫ (m' ≫ S) ≫ eqToHom e := by
    intro a b c d x y z m κ κ' m' hm S e₁ e₂ e
    subst e₁ e₂
    simp [reassoc_of% hm]
  rw [h1, key hg, ← V.circlePathCell_self (hW := hW) P hP i]
  unfold surfaceCell
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (V.columnSquare_path (hW := hW) P hP j i j hij le_rfl)))).trans ?_)
  exact move (V.moveCircle_path (hW := hW) P hP i j i hij le_rfl) _ _ _ _

end SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {n : SimplexCategory}

/-- **The path of families of a path of surfaces.** -/
def surfacePath (γ : Δ[1] ⟶ (surfaces Z m z).obj (op n)) :
    RectanglePath (endsDomain Z m (totalPoint Z m z)) n where
  path f g h := γ ≫ surfaceRestrict Z m z f g h
  map_path f g h s t :=
    (Category.assoc _ _ _).trans (congrArg (γ ≫ ·) (surfaceRestrict_map Z m z f g h s t))

/-- The families at the ends of the path of families are those of the ends of the path. -/
theorem at_surfacePath (γ : Δ[1] ⟶ (surfaces Z m z).obj (op n)) (j : Fin 2) :
    (surfacePath γ).at_ j = surfaceData (pathEnd γ j) := rfl

/-- A path of surfaces which is still at a vertex gives a path of families which is still there. -/
theorem surfacePath_vertex_of_still (γ : Δ[1] ⟶ (surfaces Z m z).obj (op n)) {i : ⦋0⦌ ⟶ n}
    {x : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}
    (hx : γ ≫ (surfaces Z m z).map i.op = SSet.const x) :
    (surfacePath γ).path i i (isBelow_self i) =
      SSet.const (((surfacePath γ).at_ 0).point i i (isBelow_self i)) := by
  have e := map_surfaceRestrict Z m z i (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)
  have hp : (surfacePath γ).path i i (isBelow_self i) =
      SSet.const ((surfaceRestrict Z m z (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)).app (op ⦋0⦌) x) := by
    refine ((surfacePath γ).path_congr (Category.id_comp i).symm (Category.id_comp i).symm _
      ((isBelow_self (𝟙 ⦋0⦌)).postcomp i)).trans ?_
    exact (congrArg (γ ≫ ·) e.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hx).trans (SSet.const_comp _ _)))
  exact hp.trans (congrArg SSet.const (eq_of_const_eq
    ((SSet.comp_const _ _).symm.trans ((congrArg (intervalVertex 0 ≫ ·) hp.symm).trans
      ((surfacePath γ).intervalVertex_comp_path 0 i i (isBelow_self i))))))

/-- A path of surfaces with constant vertices gives a fixed path of families. -/
theorem isFixed_surfacePath (γ : Δ[1] ⟶ (surfaces Z m z).obj (op n))
    (hγ : ∀ i : ⦋0⦌ ⟶ n, ∃ x, γ ≫ (surfaces Z m z).map i.op = SSet.const x) :
    (surfacePath γ).IsFixed := fun i ↦
  surfacePath_vertex_of_still γ (hγ i).choose_spec

end FusionFieldTheory.CosliceTwo
