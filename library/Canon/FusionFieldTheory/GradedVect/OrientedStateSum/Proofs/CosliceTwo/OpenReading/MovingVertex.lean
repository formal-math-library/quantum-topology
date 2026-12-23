/-
The cells of surfaces along loops which move one vertex.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceHoms
import Canon.Lemmas.HigherCat.SquareComposite

/-!
# Loops which move a vertex

A loop of families of length one with still first vertex moves the mark of the second vertex along
a loop.  A null homotopy of this loop pins the paths of the points of the second vertex, so the
loop gives a cell of the circle of that vertex and one of the side.  The cell of the two vertices
commutes with the two, so the cell of the circle moves it only by a cell of the side.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.VertexPins`: the null homotopies.
* `FusionFieldTheory.CosliceTwo.SquareValues.nonempty_vertexPins`: null homotopies give pins.
* `FusionFieldTheory.CosliceTwo.SquareValues.VertexPins.circleCell`: the cell of the circle.
* `FusionFieldTheory.CosliceTwo.SquareValues.VertexPins.exists_moved`: **the cell of the circle
  moves the cell of the two vertices only on the side.**
-/

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

namespace SquareValues

variable (V : SquareValues F Y)

/-- The first of two vertices. -/
abbrev firstVertex : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0

/-- The second of two vertices. -/
abbrev secondVertex : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1

/-- All maps into two vertices are below the second. -/
theorem isBelow_secondVertex {b : SimplexCategory} (g : b ⟶ ⦋1⦌) : IsBelow secondVertex g :=
  isBelow_vertexLe fun _ ↦ Fin.le_last _

/-- **Pins of the moving vertex**: a null homotopy of the loop of its marks, relative to the
paths to them at the ends of the loop of families. -/
structure VertexPins (P : RectanglePath F ⦋1⦌) (D : RectangleData F ⦋1⦌) where
  /-- The family of paths. -/
  square : Δ[1] ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)
  square_start : pathSpace.incl Δ[1] 0 ≫ square =
    V.valuePath P firstVertex secondVertex secondVertex (isBelow_self _)
  square_end : pathSpace.incl Δ[1] 1 ≫ square =
    SSet.const (degeneratePoint (op ⦋0⦌) (V.vertexMark D firstVertex secondVertex))
  square_side : ∀ j : Fin 2, Δ[1] ◁ intervalVertex j ≫ square =
    fst _ _ ≫ V.headPath D firstVertex secondVertex secondVertex (isBelow_self _)

/-- A path of values constant at one vertex gives families of paths which are its paths. -/
theorem headPaths_eq_of_const {n a : SimplexCategory} (P : RectanglePath F n) (k : ⦋0⦌ ⟶ ⦋1⦌)
    (f : a ⟶ n) (i : ⦋0⦌ ⟶ n) (h : IsBelow f i)
    (hv : ∃ w, V.valuePath P k (consVertex i f h) i (isBelow_consVertex i f h) = SSet.const w) :
    V.headPaths P k f i h = fst Δ[1] Δ[1] ≫ V.headPath (P.at_ 0) k f i h := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ V.head.app (op a)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · refine (CartesianMonoidalCategory.lift_fst _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (fst Δ[1] Δ[1] ≫ ·) (CartesianMonoidalCategory.lift_fst _ _))).symm)
    exact (congrArg (_ ≫ ·) (V.valuePath_eq_const P hv.choose_spec)).trans
      ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)
  · exact (CartesianMonoidalCategory.lift_snd _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (fst Δ[1] Δ[1] ≫ ·) (CartesianMonoidalCategory.lift_snd _ _)).trans
        (Category.comp_id _))).symm

/-- **A null homotopy of the loop of marks gives pins.** -/
theorem nonempty_vertexPins [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    {P : RectanglePath F ⦋1⦌} {D : RectangleData F ⦋1⦌} (hD : ∀ j, P.at_ j = D)
    (H : Δ[1] ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))
    (hH₀ : pathSpace.incl Δ[1] 0 ≫ H =
      V.valuePath P firstVertex secondVertex secondVertex (isBelow_self _))
    (hH₁ : pathSpace.incl Δ[1] 1 ≫ H =
      SSet.const (degeneratePoint (op ⦋0⦌) (V.vertexMark D firstVertex secondVertex)))
    (hH : ∀ j : Fin 2, ∃ w, Δ[1] ◁ intervalVertex j ≫ H = SSet.const w) :
    Nonempty (V.VertexPins P D) := by
  let G := V.headPaths P firstVertex secondVertex secondVertex (isBelow_self secondVertex)
  have hjoin : pathSpace.incl Δ[1] 1 ≫ G = pathSpace.incl Δ[1] 0 ≫ H := by
    refine (V.incl_one_headPaths_eq firstVertex _ _ _).trans (Eq.trans ?_ hH₀.symm)
    rw [SimplexCategory.const_eq_id]
    exact (congrArg (_ ≫ ·) (((stepSpace Y) _⦋0⦌).map_id (op ⦋0⦌))).trans (Category.comp_id _)
  obtain ⟨T, hT₀, hT₁, hT⟩ := exists_square_composite G H hjoin hH
  exact ⟨⟨T, hT₀.trans (V.incl_zero_headPaths P _ _ _ _), hT₁.trans hH₁, fun j ↦
    (hT j).trans ((V.whiskerLeft_comp_headPaths P j _ _ _ _).trans
      (congrArg (fun E ↦ fst _ _ ≫ V.headPath E _ _ _ (isBelow_self secondVertex)) (hD j)))⟩⟩

namespace VertexPins

variable {V} {P : RectanglePath F ⦋1⦌} {D : RectangleData F ⦋1⦌} (S : V.VertexPins P D)
  (hD : ∀ j, P.at_ j = D)
  (hfix : P.path firstVertex firstVertex (isBelow_self _) =
    SSet.const ((P.at_ 0).point firstVertex firstVertex (isBelow_self _)))

/-- The families of paths at the vertices. -/
def pins (k i : ⦋0⦌ ⟶ ⦋1⦌) : Δ[1] ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌) :=
  if k = firstVertex ∧ i = secondVertex then S.square
  else V.headPaths P k secondVertex i (isBelow_secondVertex i)

include hfix in
/-- At the first vertex the paths of values are constant. -/
theorem valuePath_first {a b : SimplexCategory} (c : b ⟶ ⦋1⦌) (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌)
    (h : IsBelow f g) (hf : f = SimplexCategory.const a ⦋0⦌ 0 ≫ firstVertex)
    (hg : g = SimplexCategory.const b ⦋0⦌ 0 ≫ firstVertex) :
    ∃ w, V.valuePath P c f g h = SSet.const w := by
  subst hf hg
  exact ⟨_, (congrArg (· ≫ _) ((P.map_path firstVertex firstVertex (isBelow_self _) _ _).symm.trans
    ((congrArg (· ≫ _) hfix).trans (SSet.const_comp _ _)))).trans (SSet.const_comp _ _)⟩

/-- A vertex other than the moving one at the start is still. -/
theorem still_or_eq (k i : ⦋0⦌ ⟶ ⦋1⦌) :
    (k = firstVertex ∧ i = secondVertex) ∨ k = secondVertex ∨ i = firstVertex := by
  obtain ⟨p, rfl⟩ : ∃ p, k = SimplexCategory.const ⦋0⦌ ⦋1⦌ p :=
    ⟨k.toOrderHom 0, SimplexCategory.eq_const_of_zero k⟩
  obtain ⟨q, rfl⟩ : ∃ q, i = SimplexCategory.const ⦋0⦌ ⦋1⦌ q :=
    ⟨i.toOrderHom 0, SimplexCategory.eq_const_of_zero i⟩
  fin_cases p <;> fin_cases q
  exacts [Or.inr (Or.inr rfl), Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)]

include hD hfix in
/-- At a still vertex the path of values is the mark. -/
theorem valuePath_still (k i : ⦋0⦌ ⟶ ⦋1⦌) (h : k = secondVertex ∨ i = firstVertex) :
    V.valuePath P k i i (isBelow_self i) = SSet.const (V.vertexMark D k i) := by
  obtain ⟨w, hw⟩ : ∃ w, V.valuePath P k i i (isBelow_self i) = SSet.const w := by
    rcases h with rfl | rfl
    · exact V.valuePath_last P i i (isBelow_self i)
    · exact valuePath_first hfix k _ _ _ (by decide) (by decide)
  rw [← hD 0]
  exact V.valuePath_eq_const P hw

/-- The families of paths start at the paths of values. -/
theorem pins_start (k i : ⦋0⦌ ⟶ ⦋1⦌) :
    pathSpace.incl Δ[1] 0 ≫ S.pins k i =
      V.valuePath P k secondVertex i (isBelow_secondVertex i) := by
  unfold pins
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    exact S.square_start
  · exact V.incl_zero_headPaths P _ _ _ _

include hD hfix in
/-- The families of paths end at the marks. -/
theorem pins_end (k i : ⦋0⦌ ⟶ ⦋1⦌) :
    pathSpace.incl Δ[1] 1 ≫ S.pins k i =
      SSet.const (degeneratePoint (op ⦋0⦌) (V.vertexMark D k i)) := by
  unfold pins
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    exact S.square_end
  · rename_i h
    exact V.incl_one_headPaths_of_eq _ _
      (valuePath_still hD hfix k i ((still_or_eq k i).resolve_left h))

include hD in
/-- The sides of the families of paths are the paths at the ends. -/
theorem pins_side (j : Fin 2) (k i : ⦋0⦌ ⟶ ⦋1⦌) :
    Δ[1] ◁ intervalVertex j ≫ S.pins k i =
      fst _ _ ≫ V.headPath D k secondVertex i (isBelow_secondVertex i) := by
  unfold pins
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    exact S.square_side j
  · exact (V.whiskerLeft_comp_headPaths P j k secondVertex i _).trans
      (congrArg (fun E ↦ fst _ _ ≫ V.headPath E k secondVertex i (isBelow_secondVertex i)) (hD j))

/-- **The path of points over the second vertex.** -/
def rowLoop {b : SimplexCategory} (c g : b ⟶ ⦋1⦌) :
    Δ[1] ⟶ ((pinned (stepSpace Y)).obj (op b)).obj (op ⦋0⦌) :=
  pinFamily (y := V.valuePath P c secondVertex g (isBelow_secondVertex g))
    { mark := fun v ↦ V.vertexMark D (SimplexCategory.const ⦋0⦌ b v ≫ c)
        (SimplexCategory.const ⦋0⦌ b v ≫ g)
      path := fun v ↦ S.pins (SimplexCategory.const ⦋0⦌ b v ≫ c) (SimplexCategory.const ⦋0⦌ b v ≫ g)
      path_start := fun v ↦ (S.pins_start _ _).trans
        ((V.valuePath_congr P rfl (Category.id_comp secondVertex).symm rfl _ _).trans
          (V.valuePath_map P c secondVertex g _ (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ b v)).symm)
      path_end := fun _ ↦ S.pins_end hD hfix _ _ }

/-- The paths of points do not depend on how the rectangle is written. -/
theorem rowLoop_congr {b : SimplexCategory} {c c' g g' : b ⟶ ⦋1⦌} (hc : c = c') (hg : g = g') :
    S.rowLoop hD hfix c g = S.rowLoop hD hfix c' g' := by
  subst hc hg
  rfl

/-- The path is a loop at the point. -/
theorem intervalVertex_comp_rowLoop (j : Fin 2) {b : SimplexCategory} (c g : b ⟶ ⦋1⦌) :
    intervalVertex j ≫ S.rowLoop hD hfix c g =
      SSet.const (V.rowPoint D c secondVertex g (isBelow_secondVertex g)) :=
  const_comp_pinFamily _ _ (V.vertexPaths D c secondVertex g (isBelow_secondVertex g))
    ((V.intervalVertex_comp_valuePath P j c secondVertex g _).trans
      (congrArg (fun E ↦ SSet.const (V.rectValue E c secondVertex g (isBelow_secondVertex g)))
        (hD j)))
    rfl fun _ ↦ S.pins_side hD j _ _

/-- An end of the path. -/
theorem pathEnd_rowLoop (j : Fin 2) {b : SimplexCategory} (c g : b ⟶ ⦋1⦌) :
    pathEnd (S.rowLoop hD hfix c g) j = V.rowPoint D c secondVertex g (isBelow_secondVertex g) :=
  (congrArg SSet.yonedaEquiv (S.intervalVertex_comp_rowLoop hD hfix j c g)).trans
    (SSet.yonedaEquiv_const _)

/-- The operators of the first direction act on the chain and the map. -/
theorem rowLoop_levelMap {b' b : SimplexCategory} (θ : b' ⟶ b) (c g : b ⟶ ⦋1⦌) :
    S.rowLoop hD hfix c g ≫ ((pinned (stepSpace Y)).map θ.op).app (op ⦋0⦌) =
      S.rowLoop hD hfix (θ ≫ c) (θ ≫ g) := by
  have hv : ∀ v, SimplexCategory.const ⦋0⦌ b (θ.toOrderHom v) =
      SimplexCategory.const ⦋0⦌ b' v ≫ θ := fun v ↦
    (SimplexCategory.const_comp _ _ _).symm
  refine pinFamily_levelMap θ.op _ _ ((V.valuePath_map P c secondVertex g _ (𝟙 ⦋0⦌) θ).trans
    (V.valuePath_congr P rfl (Category.id_comp _) rfl _ _)) (fun v ↦ ?_) fun v ↦ ?_
  · exact V.rectValue_congr _ ((congrArg (· ≫ c) (hv v)).trans (Category.assoc _ _ _))
      ((congrArg (· ≫ g) (hv v)).trans (Category.assoc _ _ _))
      ((congrArg (· ≫ g) (hv v)).trans (Category.assoc _ _ _)) _ _
  · exact congrArg₂ S.pins ((congrArg (· ≫ c) (hv v)).trans (Category.assoc _ _ _))
      ((congrArg (· ≫ g) (hv v)).trans (Category.assoc _ _ _))

/-- Along the chain at the last vertex the path is constant. -/
theorem rowLoop_last {b : SimplexCategory} {c : b ⟶ ⦋1⦌} (hc : c = SimplexCategory.const b ⦋1⦌ 1)
    (g : b ⟶ ⦋1⦌) :
    S.rowLoop hD hfix c g =
      SSet.const (V.rowPoint D c secondVertex g (isBelow_secondVertex g)) := by
  subst hc
  obtain ⟨w, hw⟩ := V.valuePath_last P secondVertex g (isBelow_secondVertex g)
  refine pinFamily_eq_const _ (V.vertexPaths D _ secondVertex g (isBelow_secondVertex g))
    ((V.valuePath_eq_const P hw).trans (congrArg SSet.const (congrArg
      (fun E ↦ V.rectValue E _ secondVertex g (isBelow_secondVertex g)) (hD 0)))) rfl fun v ↦ ?_
  dsimp only [vertexPaths]
  unfold pins
  rw [if_neg (fun h ↦ absurd ((const_vertex_last v).symm.trans h.1) (by decide))]
  exact (V.headPaths_eq_of_const P _ _ _ _
    ((const_vertex_last v).symm ▸ V.valuePath_last P _ _ (isBelow_consVertex _ _ _))).trans
      (congrArg (fun E ↦ fst _ _ ≫ V.headPath E _ _ _ _) (hD 0))

variable {hW : IsMarked (pinnedMark (stepSpace Y))}

/-- The cells of the paths over the column of the second vertex. -/
def columnLoops {s : ℕ} {g₀ : ⦋s⦌ ⟶ ⦋1⦌} (hg : ∀ x, g₀.toOrderHom x ≤ (1 : Fin 2)) :
    SimplexFamily.CellFamily hW (V.vertexFamily D 1 hg) (V.vertexFamily D 1 hg) where
  cell _ e := HoPoint.pathCell (p := ⟨_⟩) (q := ⟨_⟩)
    (S.rowLoop hD hfix (chainEnd e) (chainRow e ≫ g₀))
    (S.pathEnd_rowLoop hD hfix 0 _ _) (S.pathEnd_rowLoop hD hfix 1 _ _)
  face_cell θ e := Bridge.face_pathCell hW.isPinned θ _ _
    ((S.rowLoop_levelMap hD hfix θ _ _).trans
      (S.rowLoop_congr hD hfix rfl (Category.assoc θ (chainRow e) g₀).symm)) _ _ _ _

/-- A cell over the column on an edge is the cell of its rectangle. -/
theorem columnLoops_at {s : ℕ} {g₀ : ⦋s⦌ ⟶ ⦋1⦌} (hg : ∀ x, g₀.toOrderHom x ≤ (1 : Fin 2))
    {p q : Fin 2 × Fin (s + 1)} (hpq : p ≤ q) {c g : ⦋1⦌ ⟶ ⦋1⦌}
    (hc : chainEnd (SimplexFamily.twoChain hpq) = c)
    (hg' : chainRow (SimplexFamily.twoChain hpq) ≫ g₀ = g)
    {x : HoPoint (hW.isPinned.segal 1)}
    (hx : pathEnd (S.rowLoop hD hfix c g) 0 = x.point)
    (hy : pathEnd (S.rowLoop hD hfix c g) 1 = x.point)
    (d : HoPoint.mk ((V.vertexFamily D 1 hg).edge hpq) = x) :
    (eqToIso d).hom ≫ HoPoint.pathCell _ hx hy =
      (S.columnLoops (hW := hW) hD hfix hg).at_ hpq ≫ (eqToIso d).hom :=
  HoPoint.eqToHom_comp_pathCell (S.rowLoop_congr hD hfix hc hg') d d
    (S.pathEnd_rowLoop hD hfix 0 _ _) (S.pathEnd_rowLoop hD hfix 1 _ _) hx hy

/-- The cell of the side. -/
def sideCell : (V.sideArr (hW := hW) D 1 0 1 (by decide) le_rfl).point ⟶
    (V.sideArr (hW := hW) D 1 0 1 (by decide) le_rfl).point :=
  HoPoint.pathCell
    (S.rowLoop hD hfix (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) (SimplexCategory.mkOfLe 0 1 (by decide)))
    (S.pathEnd_rowLoop hD hfix 0 _ _) (S.pathEnd_rowLoop hD hfix 1 _ _)

/-- The cell of the circle of a vertex, read at the second. -/
def vertexCell (i : Fin 2) : (V.circleArr (hW := hW) D 1 i (Fin.le_last i)).point ⟶
    (V.circleArr (hW := hW) D 1 i (Fin.le_last i)).point :=
  HoPoint.pathCell (S.rowLoop hD hfix (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋1⦌ i))
    (S.pathEnd_rowLoop hD hfix 0 _ _) (S.pathEnd_rowLoop hD hfix 1 _ _)

/-- The square of the two vertices commutes with the cells. -/
theorem columnSquare_comp :
    V.columnSquare (hW := hW) D 1 (g₀ := SimplexCategory.mkOfLe 0 1 (by decide))
        (mkOfLe_le (by decide) le_rfl) (k := 0) (k' := 1) (by decide) rfl rfl (by decide) le_rfl ≫
      horCell (S.sideCell hD hfix) (S.vertexCell hD hfix 1) =
    S.vertexCell hD hfix 0 ≫
      V.columnSquare (hW := hW) D 1 (g₀ := SimplexCategory.mkOfLe 0 1 (by decide))
        (mkOfLe_le (by decide) le_rfl) (k := 0) (k' := 1) (by decide) rfl rfl (by decide) le_rfl :=
    by
  unfold columnSquare
  refine (S.columnLoops hD hfix _).squareCell_natural _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · unfold crossIso vertexCell
    exact S.columnLoops_at hD hfix _ _ (by decide) (by decide) _ _ _
  · have hm := HoPoint.pathCell_eq_eqToHom (hZ := hW.isPinned.segal 1) (p := ⟨_⟩) (q := ⟨_⟩)
      (S.rowLoop_last hD hfix (c := chainEnd (SimplexFamily.twoChain
        (p := ((1 : Fin 2), (0 : Fin 2))) (q := (1, 1)) (by decide))) (by decide)
        (chainRow (SimplexFamily.twoChain (p := ((1 : Fin 2), (0 : Fin 2))) (q := (1, 1))
          (by decide)) ≫ SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))) rfl
      (S.pathEnd_rowLoop hD hfix 0 _ _) (S.pathEnd_rowLoop hD hfix 1 _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) hm).symm
    exact (Category.id_comp _).symm
  · unfold startIso sideCell
    exact S.columnLoops_at hD hfix _ _ (by decide) (by decide) _ _ _
  · unfold crossIso vertexCell
    exact S.columnLoops_at hD hfix _ _ (by decide) (by decide) _ _ _

/-- The move of the first circle absorbs its cell. -/
theorem moveCircle_comp_vertexCell :
    V.moveCircle (hW := hW) D 0 1 0 (by decide) le_rfl ≫ S.vertexCell hD hfix 0 =
      V.moveCircle D 0 1 0 (by decide) le_rfl := by
  let g := SimplexCategory.const ⦋1⦌ ⦋1⦌ (0 : Fin 2)
  let f := SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide)
  have h : IsBelow f g := fun _ _ ↦ Nat.zero_le _
  have hv : ∀ v : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ g = firstVertex :=
    fun v ↦ SimplexCategory.const_comp _ _ _
  let y : ∀ {a : SimplexCategory} (f : a ⟶ ⦋1⦌) (h : IsBelow f g),
      VertexPathFamily (Y := stepSpace Y) (N := op ⦋1⦌) (a := op a)
        (V.valuePath P (𝟙 ⦋1⦌) f g h) := fun {a} f h ↦
    { mark := fun v ↦ V.vertexMark D (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ 𝟙 _)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ g)
      path := fun v ↦ V.headPaths P (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ 𝟙 _) f
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ g) (isBelow_vertex h v)
      path_start := fun v ↦ (V.incl_zero_headPaths P _ f _ _).trans
        ((V.valuePath_congr P rfl (Category.id_comp f).symm rfl _ _).trans
          (V.valuePath_map P _ f g h (𝟙 a) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).symm)
      path_end := fun v ↦ V.incl_one_headPaths_of_eq _ _
        (valuePath_still hD hfix _ _ (Or.inr (hv v))) }
  have hside : ∀ j, intervalVertex j ≫ pinFamily (y f h) =
      SSet.const (V.rowPoint D (𝟙 ⦋1⦌) f g h) := fun j ↦
    const_comp_pinFamily _ _ (V.vertexPaths D _ f g h)
      ((V.intervalVertex_comp_valuePath P j _ f g h).trans
        (congrArg (fun E ↦ SSet.const (V.rectValue E _ f g h)) (hD j)))
      rfl fun v ↦ (V.whiskerLeft_comp_headPaths P j _ f _ _).trans
        (congrArg (fun E ↦ fst _ _ ≫ V.headPath E _ f _ (isBelow_vertex h v)) (hD j))
  -- at the first vertex the path of the points is constant
  have h' : IsBelow firstVertex g := isBelow_vertexLe fun _ ↦ le_rfl
  have h0 : pinFamily (y f h) ≫
      ((pinned (stepSpace Y)).obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
        SSet.const (V.rowPoint D (𝟙 ⦋1⦌) firstVertex g h') := by
    refine (pinFamily_rowMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (y f h) (y firstVertex h')
      ((V.valuePath_map P _ f g h _ (𝟙 ⦋1⦌)).trans (V.valuePath_congr P (Category.id_comp _)
        (by decide) (Category.id_comp _) _ _)) rfl fun v ↦
      (V.headPaths_map _ _ _ _ _).trans (V.headPaths_congr rfl (by decide) rfl _ _)).trans ?_
    obtain ⟨w, hw⟩ := valuePath_first (V := V) hfix (𝟙 ⦋1⦌) firstVertex g h' (by decide) (by decide)
    refine pinFamily_eq_const _ (V.vertexPaths D _ firstVertex g h')
      ((V.valuePath_eq_const P hw).trans
        (congrArg (fun E ↦ SSet.const (V.rectValue E _ firstVertex g h')) (hD 0))) rfl fun v ↦
      (V.headPaths_eq_of_const P _ _ _ _ (valuePath_first hfix _ _ _ _ ?_ ?_)).trans
        (congrArg (fun E ↦ fst _ _ ≫ V.headPath E _ firstVertex _ (isBelow_vertex h' v)) (hD 0))
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
      induction x using Fin.cases <;> rfl
    · exact (hv v).trans (Category.id_comp _).symm
  -- at the second vertex it is the path of the first circle
  have h1 : pinFamily (y f h) ≫
      ((pinned (stepSpace Y)).obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
        S.rowLoop hD hfix (𝟙 ⦋1⦌) g := by
    refine pinFamily_rowMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (y f h) _
      ((V.valuePath_map P _ f g h _ (𝟙 ⦋1⦌)).trans (V.valuePath_congr P (Category.id_comp _)
        (by decide) (Category.id_comp _) _ _)) rfl fun v ↦
      (V.headPaths_map _ _ _ _ _).trans
        ((V.headPaths_congr rfl (by decide) rfl _ (isBelow_secondVertex _)).trans ?_)
    dsimp only [pins]
    rw [if_neg (fun t ↦ absurd ((hv v).symm.trans t.2) (by decide))]
  refine (HoPoint.edgeHom_comp_pathCell (pinFamily (y f h)) (hside 0) (hside 1) h0 h1 _ _
    (V.rowEdge_end D (𝟙 ⦋1⦌) f g h 0 (by decide) h')
    (V.rowEdge_end D (𝟙 ⦋1⦌) f g h 1 (by decide) (isBelow_secondVertex g))
    ((congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans (SSet.yonedaEquiv_const _))
    ((congrArg SSet.yonedaEquiv (SSet.comp_const _ _)).trans (SSet.yonedaEquiv_const _))
    (S.pathEnd_rowLoop hD hfix 0 _ _) (S.pathEnd_rowLoop hD hfix 1 _ _)).trans ?_
  rw [HoPoint.pathCell_eq_eqToHom rfl rfl]
  exact Category.id_comp _

variable {a b o : MarkedBicat hW} {fi : a ⟶ o} {fj : b ⟶ o}

/-- **The cell of the circle** of the moving vertex. -/
def circleCell (hj : fj.edge = (V.circleArr (hW := hW) D 1 1 le_rfl).edge) : fj ⟶ fj :=
  HoPoint.pathCell (p := fj.point) (q := fj.point)
    (S.rowLoop hD hfix (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1))
    ((S.pathEnd_rowLoop hD hfix 0 _ _).trans hj.symm)
    ((S.pathEnd_rowLoop hD hfix 1 _ _).trans hj.symm)

/-- **The cell of the circle moves the cell of the two vertices only on the side.** -/
theorem exists_moved (ha : V.circleObj D 0 = a) (hb : V.circleObj D 1 = b) (ho : V.lastObj D = o)
    (hi : fi.edge = (V.circleArr (hW := hW) D 0 0 le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D 1 1 le_rfl).edge) :
    ∃ σ : V.sideHomAt D 0 1 (by decide) ha hb ⟶ V.sideHomAt D 0 1 (by decide) ha hb,
      V.surfaceHomAt D 0 1 (by decide) ha hb ho hi hj ≫
          Bicategory.whiskerLeft (V.sideHomAt D 0 1 (by decide) ha hb)
            (S.circleCell hD hfix hj) =
        V.surfaceHomAt D 0 1 (by decide) ha hb ho hi hj ≫ Bicategory.whiskerRight σ fj := by
  subst ha hb ho
  obtain rfl := MarkedArr.ext' hi
  obtain rfl := MarkedArr.ext' hj
  have key : V.surfaceCell (hW := hW) D 0 1 (by decide) ≫
      horCell (S.sideCell hD hfix) (S.vertexCell hD hfix 1) =
        V.surfaceCell D 0 1 (by decide) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (S.columnSquare_comp hD hfix)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (S.moveCircle_comp_vertexCell hD hfix))
  let u := @asIso (HoPoint (hW.isPinned.segal 1)) _ _ _ (S.sideCell (hW := hW) hD hfix)
    (HoPoint.isPath_pathCell _ _ _).isIso
  refine ⟨u.inv, ?_⟩
  change (eqToHom _ ≫ V.surfaceCell (hW := hW) D 0 1 _ ≫ eqToHom _) ≫
      horCell (𝟙 _) (S.vertexCell hD hfix 1) =
    (eqToHom _ ≫ V.surfaceCell (hW := hW) D 0 1 _ ≫ eqToHom _) ≫ horCell u.inv (𝟙 _)
  refine (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans
    (Eq.trans ?_ (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).symm)
  refine Eq.symm ((congrArg (· ≫ horCell u.inv (𝟙 _)) key.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact (horCell_comp _ _ _ _).trans (congrArg₂ horCell u.hom_inv_id (Category.comp_id _))

end VertexPins

end SquareValues

end FusionFieldTheory.CosliceTwo
