/-
Rows at the first end of the chains moved along natural values with constant vertices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideTransport
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceHoms
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlabComparison

/-!
# Rows moved along values at the first end of the chains

Values at the rectangles of a simplex over a space of parameters, natural in the rectangle and
constant at the vertices, give points of the pinned space of steps at every rectangle.  Over a
path they move the row of the vertices of a surface to that of another, and on the edge of two
vertices the cell of this move, read at the later vertex, only sees the values on that edge.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.fixedRow`: the points.
* `FusionFieldTheory.CosliceTwo.SquareValues.fixedCells`: **the cells between the rows.**
* `FusionFieldTheory.CosliceTwo.SquareValues.fixedCells_at_comp`: **read at the later vertex.**
* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceHomAt_fixedHomAt`: **a cut surface moved.**
* `FusionFieldTheory.CosliceTwo.SquareValues.eqToHom_comp_fixedSideCell`: **they see only the
  edge.**
* `FusionFieldTheory.CosliceTwo.SquareValues.fixedRow_eq_pinnedSide`: its point as a pinned side.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {n a b : SimplexCategory} {W : SSet.{0}}

/-- The paths at a vertex do not depend on how their rectangle is written. -/
theorem vertexPaths_congr
    {H : HigherCat.decalage (firstLine.op ⋙ Y) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      firstLine.op ⋙ Y}
    (R : RectangleMaps Y W n) {f f' : a ⟶ n} {i i' : ⦋0⦌ ⟶ n} (hf : f = f') (hi : i = i')
    (h : IsBelow f i) (h' : IsBelow f' i') : vertexPaths H R f i h = vertexPaths H R f' i' h' := by
  subst hf hi
  rfl

/-- Putting a vertex in front of a map commutes with maps of simplices. -/
theorem consVertex_postcomp {m : SimplexCategory} (d : m ⟶ n) (i : ⦋0⦌ ⟶ m) (f : a ⟶ m)
    (h : IsBelow f i) : consVertex (i ≫ d) (f ≫ d) (h.postcomp d) = consVertex i f h ≫ d :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
    induction x using Fin.cases <;> rfl))

/-- The values after a map of simplices. -/
def RectangleMaps.comap {m : SimplexCategory} (d : m ⟶ n) (R : RectangleMaps Y W n) :
    RectangleMaps Y W m where
  map f g h := R.map (f ≫ d) (g ≫ d) (h.postcomp d)
  map_map _ _ _ s t := (R.map_map _ _ _ s t).trans
    (R.map_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm _ _)

/-- The vertices of the values after a map of simplices. -/
theorem RectangleMaps.HasVertices.comap {m : SimplexCategory} (d : m ⟶ n)
    {R : RectangleMaps Y W n} {μ : (⦋0⦌ ⟶ n) → levelPoint (stepSpace Y) 0}
    (hR : R.HasVertices μ) : (R.comap d).HasVertices fun i ↦ μ (i ≫ d) :=
  fun _ ↦ hR _

namespace SquareValues

variable (V : SquareValues F Y)

section Values

variable {R : RectangleMaps Y W n}
  {μ : (⦋0⦌ ⟶ n) → levelPoint (stepSpace Y) 0} (hR : R.HasVertices μ)

/-- The marks and the paths of the values at a rectangle. -/
def fixedVertices (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    VertexPathFamily (Y := stepSpace Y) (N := op b) (a := op a) (R.map f g h) where
  mark v := μ (SimplexCategory.const ⦋0⦌ b v ≫ g)
  path v := CosliceTwo.vertexPaths V.head R f (SimplexCategory.const ⦋0⦌ b v ≫ g)
    (isBelow_vertex h v)
  path_start v := (incl_zero_vertexPaths ⟨V.head_start, V.head_end⟩ R _ _ _).trans
    ((R.map_congr (Category.id_comp _).symm rfl _ _).trans
      (R.map_map f g h (𝟙 a) (SimplexCategory.const ⦋0⦌ b v)).symm)
  path_end _ := incl_one_vertexPaths ⟨V.head_start, V.head_end⟩ hR _ _ _

/-- **The points of the pinned space of steps at a rectangle.** -/
def fixedRow (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    W ⟶ ((pinned (stepSpace Y)).obj (op b)).obj (op a) :=
  pinFamily (V.fixedVertices hR f g h)

/-- The points do not depend on how the rectangle is written. -/
theorem fixedRow_congr {f f' : a ⟶ n} {g g' : b ⟶ n} (hf : f = f') (hg : g = g')
    (h : IsBelow f g) (h' : IsBelow f' g') : V.fixedRow hR f g h = V.fixedRow hR f' g' h' := by
  subst hf hg
  rfl

/-- The operators of the first direction act on the second map. -/
theorem fixedRow_levelMap {b' : SimplexCategory} (θ : b' ⟶ b) (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    V.fixedRow hR f g h ≫ ((pinned (stepSpace Y)).map θ.op).app (op a) =
      V.fixedRow hR f (θ ≫ g) ((Category.id_comp f) ▸ h.precomp (𝟙 a) θ) := by
  have hv : ∀ v, SimplexCategory.const ⦋0⦌ b (θ.toOrderHom v) ≫ g =
      SimplexCategory.const ⦋0⦌ b' v ≫ θ ≫ g := fun v ↦
    (congrArg (· ≫ g) (SimplexCategory.const_comp _ _ _).symm).trans (Category.assoc _ _ _)
  exact pinFamily_levelMap θ.op _ _ ((R.map_map f g h (𝟙 a) θ).trans
    (R.map_congr (Category.id_comp f) rfl _ _)) (fun v ↦ congrArg μ (hv v))
    fun v ↦ vertexPaths_congr R rfl (hv v) _ _

/-- The operators of the second direction act on the first map. -/
theorem fixedRow_rowMap {a' : SimplexCategory} (s : a' ⟶ a) (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    V.fixedRow hR f g h ≫ ((pinned (stepSpace Y)).obj (op b)).map s.op =
      V.fixedRow hR (s ≫ f) g ((Category.id_comp g) ▸ h.precomp s (𝟙 b)) := by
  refine pinFamily_rowMap s.op _ _ ((R.map_map f g h s (𝟙 b)).trans
    (R.map_congr rfl (Category.id_comp g) _ _)) rfl fun v ↦ ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (V.head.naturality s.op).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerRight_fst _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (CartesianMonoidalCategory.lift_fst _ _)).trans ?_)))
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_)
      (CartesianMonoidalCategory.lift_fst _ _).symm)
    refine (R.map_map _ _ _ (shiftUp.map s) (𝟙 ⦋0⦌)).trans
      (R.map_congr ?_ (Category.id_comp _) _ _)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
    induction x using Fin.cases <;> rfl
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (CartesianMonoidalCategory.whiskerRight_snd _ _)).trans
        ((CartesianMonoidalCategory.lift_snd _ _).trans
          (CartesianMonoidalCategory.lift_snd _ _).symm))

/-- **The points see the values after a map of simplices only.** -/
theorem fixedRow_comap {m : SimplexCategory} (d : m ⟶ n) {R' : RectangleMaps Y W m}
    {μ' : (⦋0⦌ ⟶ m) → levelPoint (stepSpace Y) 0} (hR' : R'.HasVertices μ')
    (e : ∀ {a' b' : SimplexCategory} (f : a' ⟶ m) (g : b' ⟶ m) (h : IsBelow f g),
      R.map (f ≫ d) (g ≫ d) (h.postcomp d) = R'.map f g h)
    (hμ : ∀ i : ⦋0⦌ ⟶ m, μ (i ≫ d) = μ' i) (f : a ⟶ m) (g : b ⟶ m) (h : IsBelow f g) :
    V.fixedRow hR (f ≫ d) (g ≫ d) (h.postcomp d) = V.fixedRow hR' f g h := by
  refine pinFamily_congr (e f g h) (funext fun v ↦
    (congrArg μ (Category.assoc _ _ _).symm).trans (hμ _)) (funext fun v ↦ ?_)
  refine (vertexPaths_congr R rfl (Category.assoc _ _ _).symm _
    ((isBelow_vertex h v).postcomp d)).trans ?_
  refine congrArg (fun r ↦ lift (snd Δ[1] W ≫ r) (fst Δ[1] W) ≫ V.head.app (op a)) ?_
  exact (R.map_congr (consVertex_postcomp d _ f (isBelow_vertex h v)) rfl _
    ((isBelow_consVertex _ _ _).postcomp d)).trans (e _ _ (isBelow_consVertex _ _ _))

/-- **The points at a parameter are those of a family with the values of the parameter.** -/
theorem comp_fixedRow (k : Δ[0] ⟶ W) (D : RectangleData F n)
    (hk : ∀ {a' b' : SimplexCategory} (f : a' ⟶ n) (g : b' ⟶ n) (h : IsBelow f g),
      k ≫ R.map f g h = SSet.const (V.rectValue D (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    k ≫ V.fixedRow hR f g h =
      SSet.const (V.rowPoint D (SimplexCategory.const b ⦋1⦌ 0) f g h) := by
  have hc : ∀ v, SimplexCategory.const ⦋0⦌ b v ≫ SimplexCategory.const b ⦋1⦌ 0 =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := fun v ↦ SimplexCategory.const_comp _ _ _
  refine const_comp_pinFamily _ _ (V.vertexPaths D _ f g h) (hk f g h) (funext fun v ↦ ?_)
    fun v ↦ ?_
  · refine (eq_of_const_eq ?_).trans (V.rectValue_congr D (hc v).symm rfl rfl (isBelow_self _) _)
    exact ((SSet.comp_const k _).symm.trans (congrArg (k ≫ ·) (hR _).symm)).trans
      (hk _ _ (isBelow_self _))
  · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc]
      refine (congrArg (_ ≫ ·) ((hk _ _ _).trans (congrArg SSet.const
        (V.rectValue_congr D (hc v).symm rfl rfl (isBelow_consVertex _ _ _)
          (isBelow_consVertex _ _ _))))).trans ((SSet.comp_const _ _).trans ?_)
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_fst _ _)).trans (SSet.comp_const _ _))).symm
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_fst]
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (CartesianMonoidalCategory.lift_snd _ _)).trans (Category.comp_id _))).symm

end Values

section Cells

variable {N : ℕ} {R : RectangleMaps Y Δ[1] ⦋N⦌}
  {μ : (⦋0⦌ ⟶ ⦋N⦌) → levelPoint (stepSpace Y) 0} (hR : R.HasVertices μ)
  {hW : IsMarked (pinnedMark (stepSpace Y))} {D D' : RectangleData F ⦋N⦌}
  (h₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
    intervalVertex 0 ≫ R.map f g h =
      SSet.const (V.rectValue D (SimplexCategory.const b' ⦋1⦌ 0) f g h))
  (h₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
    intervalVertex 1 ≫ R.map f g h =
      SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))

/-- **The cells between the rows of two families** at the ends of a path of values. -/
def fixedCells :
    SimplexFamily.CellFamily hW (SimplexFamily.ofPoint (V.lastRow D))
      (SimplexFamily.ofPoint (V.lastRow D')) :=
  SimplexFamily.CellFamily.ofPath
    (V.fixedRow hR (SimplexCategory.const ⦋0⦌ ⦋N⦌ (Fin.last N)) (𝟙 ⦋N⦌)
      (isBelow_vertexLe fun _ ↦ Fin.le_last _))
    (V.comp_fixedRow hR _ D h₀ _ _ _) (V.comp_fixedRow hR _ D' h₁ _ _ _)

/-- The cells between the rows are invertible. -/
theorem isIso_fixedCells {i j : Fin (N + 1)} (hij : i ≤ j) :
    IsIso ((V.fixedCells (hW := hW) hR h₀ h₁).at_ hij) :=
  SimplexFamily.CellFamily.isIso_at_ofPath _ _ _ hij

/-- The cell of the edge of two vertices, read at a later one. -/
def fixedSideCell (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    (V.sideArr (hW := hW) D f i j hij hj).point ⟶ (V.sideArr (hW := hW) D' f i j hij hj).point :=
  HoPoint.pathCell (V.fixedRow hR (SimplexCategory.const ⦋0⦌ ⦋N⦌ f)
      (SimplexCategory.mkOfLe i j hij) (isBelow_vertexLe (mkOfLe_le hij hj)))
    ((congrArg SSet.yonedaEquiv (V.comp_fixedRow hR _ D h₀ _ _ _)).trans
      (SSet.yonedaEquiv_const _))
    ((congrArg SSet.yonedaEquiv (V.comp_fixedRow hR _ D' h₁ _ _ _)).trans
      (SSet.yonedaEquiv_const _))

/-- The cell of the edge of two vertices is invertible. -/
theorem isIso_fixedSideCell (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    IsIso (V.fixedSideCell (hW := hW) hR h₀ h₁ f i j hij hj) :=
  (HoPoint.isPath_pathCell _ _ _).isIso

/-- The cells commute with the moves of the vertices at which edges are read. -/
theorem moveSide_comp_fixedSideCell (f f' i j : Fin (N + 1)) (hf : f ≤ f') (hij : i ≤ j)
    (hj : j ≤ f) :
    V.moveSide (hW := hW) D f f' i j hf hij hj ≫
        V.fixedSideCell hR h₀ h₁ f' i j hij (hj.trans hf) =
      V.fixedSideCell hR h₀ h₁ f i j hij hj ≫ V.moveSide (hW := hW) D' f f' i j hf hij hj := by
  have h : IsBelow (SimplexCategory.mkOfLe f f' hf) (SimplexCategory.mkOfLe i j hij) :=
    fun x y ↦ by
      fin_cases y
      exacts [mkOfLe_le hij hj x, mkOfLe_le hij (hj.trans hf) x]
  refine HoPoint.edgeHom_comp_pathCell
    (V.fixedRow hR (SimplexCategory.mkOfLe f f' hf) (SimplexCategory.mkOfLe i j hij) h)
    (V.comp_fixedRow hR _ D h₀ _ _ h) (V.comp_fixedRow hR _ D' h₁ _ _ h) ?_ ?_ _ _ _ _ _ _ _ _ <;>
  exact (V.fixedRow_rowMap hR _ _ _ h).trans
    (V.fixedRow_congr hR (SimplexCategory.const_comp _ _ _) rfl _ _)

/-- The cell between the rows on an edge is that of the edge, read at the last vertex. -/
theorem eqToHom_comp_fixedSideCell_last (i j : Fin (N + 1)) (hij : i ≤ j)
    (ex : HoPoint.mk (hZ := hW.isPinned.segal 1) ((SimplexFamily.ofPoint (V.lastRow D)).edge hij) =
      (V.sideArr (hW := hW) D (Fin.last N) i j hij (Fin.le_last j)).point)
    (ey : HoPoint.mk (hZ := hW.isPinned.segal 1) ((SimplexFamily.ofPoint (V.lastRow D')).edge hij) =
      (V.sideArr (hW := hW) D' (Fin.last N) i j hij (Fin.le_last j)).point) :
    eqToHom ex ≫ V.fixedSideCell hR h₀ h₁ (Fin.last N) i j hij (Fin.le_last j) =
      (V.fixedCells (hW := hW) hR h₀ h₁).at_ hij ≫ eqToHom ey :=
  HoPoint.eqToHom_comp_pathCell ((V.fixedRow_levelMap hR _ _ _ _).trans
      (V.fixedRow_congr hR rfl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun x ↦ by fin_cases x <;> rfl))) _ _)) ex ey
    (pathEnd_comp_of_eq _ (V.comp_fixedRow hR _ D h₀ _ _ _))
    (pathEnd_comp_of_eq _ (V.comp_fixedRow hR _ D' h₁ _ _ _)) _ _

/-- The cell between the rows on an edge, in the family of the last vertex. -/
theorem fixedCells_at_last (i j : Fin (N + 1)) (hij : i ≤ j) :
    (SimplexFamily.reindexIso (h := hW) _ (V.simplex_lastRow D) hij
        (V.lastStartIso (hW := hW) D i j hij)).hom ≫
        V.fixedSideCell hR h₀ h₁ (Fin.last N) i j hij (Fin.le_last j) =
      (V.fixedCells (hW := hW) hR h₀ h₁).at_ hij ≫
        (SimplexFamily.reindexIso (h := hW) _ (V.simplex_lastRow D') hij
          (V.lastStartIso (hW := hW) D' i j hij)).hom := by
  have glue : ∀ {A A' B B' T T' : HoPoint (hW.isPinned.segal 1)} (e₁ : A = B) (e₂ : B = T)
      (e₁' : A' = B') (e₂' : B' = T') (c : A ⟶ A') (ψ : T ⟶ T'),
      eqToHom (e₁.trans e₂) ≫ ψ = c ≫ eqToHom (e₁'.trans e₂') →
      (eqToIso e₁ ≪≫ eqToIso e₂).hom ≫ ψ = c ≫ (eqToIso e₁' ≪≫ eqToIso e₂').hom := by
    intro A A' B B' T T' e₁ e₂ e₁' e₂' c ψ hc
    subst e₁ e₂ e₁' e₂'
    simpa using hc
  exact glue _ _ _ _ _ _ (V.eqToHom_comp_fixedSideCell_last hR h₀ h₁ i j hij _ _)

/-- **The cell between the rows on an edge, read at the later vertex**, is that of the edge of
its two vertices. -/
theorem fixedCells_at_comp (i j : Fin (N + 1)) (hij : i ≤ j)
    [IsIso (V.moveSide (hW := hW) D j (Fin.last N) i j (Fin.le_last j) hij le_rfl)]
    [IsIso (V.moveSide (hW := hW) D' j (Fin.last N) i j (Fin.le_last j) hij le_rfl)] :
    (SimplexFamily.reindexIso (h := hW) _ (V.simplex_lastRow D) hij
        (V.lastStartIso (hW := hW) D i j hij ≪≫
        (asIso (V.moveSide (hW := hW) D j (Fin.last N) i j (Fin.le_last j) hij le_rfl)).symm)).hom ≫
        V.fixedSideCell hR h₀ h₁ j i j hij le_rfl =
      (V.fixedCells (hW := hW) hR h₀ h₁).at_ hij ≫
        (SimplexFamily.reindexIso (h := hW) _ (V.simplex_lastRow D') hij
          (V.lastStartIso (hW := hW) D' i j hij ≪≫ (asIso (V.moveSide (hW := hW) D'
            j (Fin.last N) i j
            (Fin.le_last j) hij le_rfl)).symm)).hom := by
  have hm : (asIso (V.moveSide (hW := hW) D j (Fin.last N) i j (Fin.le_last j) hij le_rfl)).inv ≫
      V.fixedSideCell hR h₀ h₁ j i j hij le_rfl =
        V.fixedSideCell hR h₀ h₁ (Fin.last N) i j hij (Fin.le_last j) ≫
          (asIso (V.moveSide (hW := hW) D' j (Fin.last N) i j (Fin.le_last j) hij le_rfl)).inv :=
    (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2
      (V.moveSide_comp_fixedSideCell hR h₀ h₁ j (Fin.last N) i j (Fin.le_last j) hij
        le_rfl).symm).trans (Category.assoc _ _ _))
  have glue : ∀ {A A' B B' T T' X X' : HoPoint (hW.isPinned.segal 1)} (e₁ : A = B) (e₂ : B = T)
      (e₁' : A' = B') (e₂' : B' = T') (w : X ≅ T) (w' : X' ≅ T') (c : A ⟶ A') (φ : X ⟶ X')
      (ψ : T ⟶ T'), eqToHom (e₁.trans e₂) ≫ ψ = c ≫ eqToHom (e₁'.trans e₂') →
      w.inv ≫ φ = ψ ≫ w'.inv →
      (eqToIso e₁ ≪≫ eqToIso e₂ ≪≫ w.symm).hom ≫ φ =
        c ≫ (eqToIso e₁' ≪≫ eqToIso e₂' ≪≫ w'.symm).hom := by
    intro A A' B B' T T' X X' e₁ e₂ e₁' e₂' w w' c φ ψ hc hw
    subst e₁ e₂ e₁' e₂'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hc
    simp [hw, ← hc]
  exact glue _ _ _ _ _ _ _ _ _ (V.eqToHom_comp_fixedSideCell_last hR h₀ h₁ i j hij _ _) hm

/-- The cell of an edge between given objects. -/
def fixedHomAt (i j : Fin (N + 1)) (hij : i ≤ j) {x y : MarkedBicat hW}
    (hx : V.circleObj D i = x) (hy : V.circleObj D j = y) (hx' : V.circleObj D' i = x)
    (hy' : V.circleObj D' j = y) :
    V.sideHomAt D i j hij hx hy ⟶ V.sideHomAt D' i j hij hx' hy' :=
  V.fixedSideCell (hW := hW) hR h₀ h₁ j i j hij le_rfl

/-- The cell of an edge between given objects is invertible. -/
theorem isIso_fixedHomAt (i j : Fin (N + 1)) (hij : i ≤ j) {x y : MarkedBicat hW}
    (hx : V.circleObj D i = x) (hy : V.circleObj D j = y) (hx' : V.circleObj D' i = x)
    (hy' : V.circleObj D' j = y) :
    IsIso (V.fixedHomAt hR h₀ h₁ i j hij hx hy hx' hy') :=
  (isoOfCell (f := V.sideHomAt D i j hij hx hy) (g := V.sideHomAt D' i j hij hx' hy')
    (@asIso (HoPoint (hW.isPinned.segal 1)) _ _ _ _
      (V.isIso_fixedSideCell (hW := hW) hR h₀ h₁ j i j hij le_rfl))).isIso_hom

/-- **A surface cut twice, moved to the row of the other family**: its cell, moved along the cell
of its long side, is the pasting of those of its parts moved along the cells of their edges. -/
theorem surfaceHomAt_fixedHomAt (i j l : Fin (N + 1)) (hij : i ≤ j) (hjl : j ≤ l)
    [IsIso (V.moveSide (hW := hW) D l (Fin.last N) j l (Fin.le_last l) hjl le_rfl)]
    [IsIso (V.moveSide (hW := hW) D j (Fin.last N) i j (hjl.trans (Fin.le_last l)) hij le_rfl)]
    [IsIso (V.moveSide (hW := hW) D' l (Fin.last N) j l (Fin.le_last l) hjl le_rfl)]
    [IsIso (V.moveSide (hW := hW) D' j (Fin.last N) i j (hjl.trans (Fin.le_last l)) hij le_rfl)]
    {x₀ x₁ x₂ x₃ o : MarkedBicat hW} {f₀ : x₀ ⟶ o} {f₁ : x₁ ⟶ o} {f₂ : x₂ ⟶ o} {f₃ : x₃ ⟶ o}
    (e₀ : V.circleObj D i = x₀) (e₁ : V.circleObj D j = x₁) (e₂ : V.circleObj D l = x₂)
    (e₃ : V.circleObj D (Fin.last N) = x₃) (e₀' : V.circleObj D' i = x₀)
    (e₁' : V.circleObj D' j = x₁) (e₂' : V.circleObj D' l = x₂)
    (e₃' : V.circleObj D' (Fin.last N) = x₃) (ho : V.lastObj D = o)
    (hf₀ : f₀.edge = (V.circleArr (hW := hW) D i i le_rfl).edge)
    (hf₁ : f₁.edge = (V.circleArr (hW := hW) D j j le_rfl).edge)
    (hf₂ : f₂.edge = (V.circleArr (hW := hW) D l l le_rfl).edge)
    (hf₃ : f₃.edge = (V.circleArr (hW := hW) D (Fin.last N) (Fin.last N) le_rfl).edge) :
    (V.surfaceHomAt D i (Fin.last N) (Fin.le_last i) e₀ e₃ ho hf₀ hf₃ ≫
      CategoryTheory.Bicategory.whiskerRight
        (V.fixedHomAt hR h₀ h₁ i (Fin.last N) (Fin.le_last i) e₀ e₃ e₀' e₃') f₃) ≫
        ((SimplexFamily.ofPoint (V.lastRow D')).cutEndIso f₃ hij hjl (Fin.le_last l)
          (t := V.sideHomAt D' i (Fin.last N) (Fin.le_last i) e₀' e₃')
          (f := V.sideHomAt D' i j hij e₀' e₁') (g := V.sideHomAt D' j l hjl e₁' e₂')
          (k := V.sideHomAt D' l (Fin.last N) (Fin.le_last l) e₂' e₃')
          (SimplexFamily.reindexIso (h := hW) _ (V.simplex_lastRow D')
            (hij.trans (hjl.trans (Fin.le_last l)))
            (V.lastStartIso (hW := hW) D' i (Fin.last N) (Fin.le_last i)))
          (SimplexFamily.reindexIso (h := hW) _ (V.simplex_lastRow D') hij
            (V.lastStartIso (hW := hW) D' i j hij ≪≫ (asIso (V.moveSide (hW := hW) D'
              j (Fin.last N) i j (hjl.trans (Fin.le_last l)) hij le_rfl)).symm))
          (SimplexFamily.reindexIso (h := hW) _ (V.simplex_lastRow D') hjl
            (V.lastStartIso (hW := hW) D' j l hjl ≪≫ (asIso (V.moveSide (hW := hW) D'
              l (Fin.last N) j l (Fin.le_last l) hjl le_rfl)).symm))
          (SimplexFamily.reindexIso (h := hW) _ (V.simplex_lastRow D') (Fin.le_last l)
            (V.lastStartIso (hW := hW) D' l (Fin.last N) (Fin.le_last l)))).hom =
      (V.surfaceHomAt D i j hij e₀ e₁ ho hf₀ hf₁ ≫ CategoryTheory.Bicategory.whiskerRight
          (V.fixedHomAt hR h₀ h₁ i j hij e₀ e₁ e₀' e₁') f₁) ≫
        CategoryTheory.Bicategory.whiskerLeft (V.sideHomAt D' i j hij e₀' e₁')
          ((V.surfaceHomAt D j l hjl e₁ e₂ ho hf₁ hf₂ ≫ CategoryTheory.Bicategory.whiskerRight
              (V.fixedHomAt hR h₀ h₁ j l hjl e₁ e₂ e₁' e₂') f₂) ≫
            CategoryTheory.Bicategory.whiskerLeft (V.sideHomAt D' j l hjl e₁' e₂')
              (V.surfaceHomAt D l (Fin.last N) (Fin.le_last l) e₂ e₃ ho hf₂ hf₃ ≫
                CategoryTheory.Bicategory.whiskerRight
                  (V.fixedHomAt hR h₀ h₁ l (Fin.last N) (Fin.le_last l) e₂ e₃ e₂' e₃') f₃)) := by
  subst e₀ e₁ e₂ e₃ ho
  obtain rfl : f₀ = V.circleHom D hW i := MarkedArr.ext' hf₀
  obtain rfl : f₁ = V.circleHom D hW j := MarkedArr.ext' hf₁
  obtain rfl : f₂ = V.circleHom D hW l := MarkedArr.ext' hf₂
  obtain rfl : f₃ = V.circleHom D hW (Fin.last N) := MarkedArr.ext' hf₃
  have hhom : ∀ (p q : Fin (N + 1)) (hpq : p ≤ q),
      V.surfaceHomAt (hW := hW) (fi := V.circleHom D hW p) (fj := V.circleHom D hW q) D p q hpq
          rfl rfl rfl rfl rfl = V.surfaceHom D hW p q hpq :=
    fun p q hpq ↦ (Category.id_comp _).trans (Category.comp_id _)
  rw [hhom i (Fin.last N) (Fin.le_last i), hhom i j hij, hhom j l hjl,
    hhom l (Fin.last N) (Fin.le_last l)]
  have hv := ((congrArg (V.surfaceHom D hW i (Fin.last N) (Fin.le_last i) ≫ ·)
    (V.cutMove_eq_cutEndIso (hW := hW) D i j l hij hjl).symm).trans
      (V.surfaceHom_cutMove D i j l (Fin.last N) hij hjl (Fin.le_last l)))
  refine SimplexFamily.paste_cutEndIso _ (V.circleHom D hW (Fin.last N))
    (V.fixedCells (hW := hW) hR h₀ h₁) hij hjl (Fin.le_last l) _ _ _ _ _ _ _ _
    (V.fixedHomAt hR h₀ h₁ i (Fin.last N) (Fin.le_last i) rfl rfl e₀' e₃')
    (V.fixedHomAt hR h₀ h₁ i j hij rfl rfl e₀' e₁')
    (V.fixedHomAt hR h₀ h₁ j l hjl rfl rfl e₁' e₂')
    (V.fixedHomAt hR h₀ h₁ l (Fin.last N) (Fin.le_last l) rfl rfl e₂' e₃') ?a ?b ?c ?d _ _ _ _ hv
  case a => exact V.fixedCells_at_last hR h₀ h₁ i (Fin.last N) (Fin.le_last i)
  case b => exact V.fixedCells_at_comp hR h₀ h₁ i j hij
  case c => exact V.fixedCells_at_comp hR h₀ h₁ j l hjl
  case d => exact V.fixedCells_at_last hR h₀ h₁ l (Fin.last N) (Fin.le_last l)

/-- **The cell of an edge sees only the values on that edge.** -/
theorem eqToHom_comp_fixedSideCell {i j : Fin (N + 1)} (hij : i ≤ j)
    {R' : RectangleMaps Y Δ[1] ⦋N⦌} {μ' : (⦋0⦌ ⟶ ⦋N⦌) → levelPoint (stepSpace Y) 0}
    (hR' : R'.HasVertices μ') {C C' : RectangleData F ⦋N⦌}
    (k₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ R'.map f g h =
        SSet.const (V.rectValue C (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (k₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ R'.map f g h =
        SSet.const (V.rectValue C' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (e : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      R.map (f ≫ SimplexCategory.mkOfLe i j hij) (g ≫ SimplexCategory.mkOfLe i j hij)
          (h.postcomp _) =
        R'.map (f ≫ SimplexCategory.mkOfLe i j hij) (g ≫ SimplexCategory.mkOfLe i j hij)
          (h.postcomp _))
    (hμ : ∀ l : ⦋0⦌ ⟶ ⦋1⦌, μ (l ≫ SimplexCategory.mkOfLe i j hij) =
      μ' (l ≫ SimplexCategory.mkOfLe i j hij))
    (ex : (V.sideArr (hW := hW) D j i j hij le_rfl).point =
      (V.sideArr (hW := hW) C j i j hij le_rfl).point)
    (ey : (V.sideArr (hW := hW) D' j i j hij le_rfl).point =
      (V.sideArr (hW := hW) C' j i j hij le_rfl).point) :
    eqToHom ex ≫ V.fixedSideCell hR' k₀ k₁ j i j hij le_rfl =
      V.fixedSideCell hR h₀ h₁ j i j hij le_rfl ≫ eqToHom ey := by
  refine HoPoint.eqToHom_comp_pathCell ?_ ex ey _ _ _ _
  have hf : SimplexCategory.const ⦋0⦌ ⦋N⦌ j =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.mkOfLe i j hij :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
  have hb : IsBelow (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) :=
    isBelow_vertexLe fun x ↦ Fin.le_last x
  refine (V.fixedRow_congr hR hf (Category.id_comp _).symm _ (hb.postcomp _)).trans (Eq.trans ?_
    (V.fixedRow_congr hR' hf.symm (Category.id_comp _) (hb.postcomp _) _))
  exact (V.fixedRow_comap hR _ (hR.comap _) (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) _ _ hb).trans
    (V.fixedRow_comap hR' _ (hR.comap _) (fun f g h ↦ (e f g h).symm) (fun l ↦ (hμ l).symm) _ _
      hb).symm

/-- **The point of an edge is the pinned side of the values on it.** -/
theorem fixedRow_eq_pinnedSide {i j : Fin (N + 1)} (hij : i ≤ j) {R' : RectangleMaps Y Δ[1] ⦋1⦌}
    {μ' : (⦋0⦌ ⟶ ⦋1⦌) → levelPoint (stepSpace Y) 0} (hR' : R'.HasVertices μ')
    (e : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      R.map (f ≫ SimplexCategory.mkOfLe i j hij) (g ≫ SimplexCategory.mkOfLe i j hij)
          (h.postcomp _) = R'.map f g h)
    (hμ : ∀ l : ⦋0⦌ ⟶ ⦋1⦌, μ (l ≫ SimplexCategory.mkOfLe i j hij) = μ' l) :
    V.fixedRow hR (SimplexCategory.const ⦋0⦌ ⦋N⦌ j) (SimplexCategory.mkOfLe i j hij)
        (isBelow_vertexLe (mkOfLe_le hij le_rfl)) =
      pinnedSide ⟨V.head_start, V.head_end⟩ hR' := by
  have hf : SimplexCategory.const ⦋0⦌ ⦋N⦌ j =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.mkOfLe i j hij :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
  have hg : SimplexCategory.mkOfLe i j hij =
      SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide) ≫ SimplexCategory.mkOfLe i j hij :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
  exact (V.fixedRow_congr hR hf hg _
      ((isBelow_vertexLe (mkOfLe_le (by decide) le_rfl)).postcomp _)).trans
    (V.fixedRow_comap hR _ hR' e hμ _ _ (isBelow_vertexLe (mkOfLe_le (by decide) le_rfl)))

end Cells

end SquareValues

end FusionFieldTheory.CosliceTwo
