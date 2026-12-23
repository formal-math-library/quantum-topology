/-
The cells of open surfaces and their composition along a triangle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SquareFamilies

/-!
# Open surfaces of a family

A vertex of the triangle of a family is a circle: its mark and the edge from it to the object at
the last vertex.  Two vertices in order give the edge between their marks at the later one and the
cell from the first edge to the composite with the second: the move of the first edge to the
later vertex followed by the cell of the square there.  For three vertices in order the long cell
is the pasting of the two short ones, up to the move of the first short edge to the last vertex.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.circleObj`, `circleArr`, `sideArr`.
* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceCell`: **the cell of two vertices.**
* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceCell_comp`: **cells paste along triangles.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A map with values up to a vertex is below it. -/
theorem isBelow_vertexLe {N : ℕ} {b : SimplexCategory} {g : b ⟶ ⦋N⦌} {f : Fin (N + 1)}
    (h : ∀ x, g.toOrderHom x ≤ f) : IsBelow (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) g :=
  fun x _ ↦ h x

/-- An edge with values up to a vertex. -/
theorem mkOfLe_le {N : ℕ} {i j f : Fin (N + 1)} (hij : i ≤ j) (hj : j ≤ f) (x : Fin 2) :
    (SimplexCategory.mkOfLe i j hij).toOrderHom x ≤ f := by
  fin_cases x
  · exact hij.trans hj
  · exact hj

/-- A string of three with values up to a vertex. -/
theorem mkOfLeComp_le {N : ℕ} {i j l f : Fin (N + 1)} (hij : i ≤ j) (hjl : j ≤ l) (hl : l ≤ f)
    (x : Fin 3) : (SimplexCategory.mkOfLeComp i j l hij hjl).toOrderHom x ≤ f := by
  fin_cases x
  · exact hij.trans (hjl.trans hl)
  · exact hjl.trans hl
  · exact hl

/-- A moved square followed by a moved square, pasted, is the outer square. -/
theorem paste_moves {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c o : MarkedBicat h}
    {f f₁ f₂ : MarkedArr h a o} {g g' : MarkedArr h b o} {k : MarkedArr h c o}
    {t t' : MarkedArr h a b} {u : MarkedArr h b c} {z : HoPoint (h.isPinned.segal 1)}
    {m : f.point ⟶ f₁.point} {s : f₁.point ⟶ (compArr t g).point} {v : t.point ⟶ t'.point}
    {n : g.point ⟶ g'.point} {m' : f₁.point ⟶ f₂.point} {s' : f₂.point ⟶ (compArr t' g').point}
    {r : g'.point ⟶ (compArr u k).point} {m'' : f.point ⟶ f₂.point} {x : f₂.point ⟶ z}
    {y : z ⟶ (compArr t' (compArr u k)).point} (h₁ : s ≫ horCell v n = m' ≫ s')
    (h₃ : m ≫ m' = m'') (h₂ : s' ≫ horCell (𝟙 t'.point) r = x ≫ y) :
    (m ≫ s) ≫ horCell v (n ≫ r) = m'' ≫ x ≫ y := by
  have e : horCell v (n ≫ r) = horCell v n ≫ horCell (𝟙 t'.point) r := by
    rw [horCell_comp, Category.comp_id]
  rw [e, Category.assoc, reassoc_of% h₁, h₂, reassoc_of% h₃]

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

namespace SquareValues

variable (V : SquareValues F Y) {N : ℕ} (D : RectangleData F ⦋N⦌)
  {hW : IsMarked (pinnedMark (stepSpace Y))}

/-- The mark of a vertex of a point. -/
theorem markAt_rowPoint {M : ℕ} (c : ⦋M⦌ ⟶ ⦋1⦌) (f : ⦋0⦌ ⟶ ⦋N⦌) (g : ⦋M⦌ ⟶ ⦋N⦌) (h : IsBelow f g)
    (v : Fin (M + 1)) :
    markAt (pinnedMark (stepSpace Y)) (V.rowPoint D c f g h) v =
      V.vertexMark D (SimplexCategory.const ⦋0⦌ ⦋M⦌ v ≫ c)
        (SimplexCategory.const ⦋0⦌ ⦋M⦌ v ≫ g) := by
  refine (congrArg (markOf (pinnedMark (stepSpace Y))) (V.levelMap_rowPoint D
    (SimplexCategory.const ⦋0⦌ ⦋M⦌ v) c f g h)).trans ((markOf_pinPoint _).trans ?_)
  have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := SimplexCategory.isTerminalZero.hom_ext _ _
  exact V.rectValue_congr D ((congrArg (· ≫ _) e).trans (Category.id_comp _))
    ((congrArg (· ≫ _) e).trans (Category.id_comp _))
    ((congrArg (· ≫ _) e).trans (Category.id_comp _)) _ _

/-- The mark at the last vertex of the interval does not depend on the vertex. -/
theorem vertexMark_last {k : ⦋0⦌ ⟶ ⦋1⦌} (hk : k = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (i i' : ⦋0⦌ ⟶ ⦋N⦌) :
    V.vertexMark D k i = V.vertexMark D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) i' := by
  subst hk
  exact (V.valueAt_last _).trans (V.valueAt_last _).symm

/-- The object of a vertex. -/
abbrev circleObj (i : Fin (N + 1)) : MarkedBicat hW :=
  ⟨V.vertexMark D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)⟩

/-- The start of an edge of points. -/
theorem markOf_startOf_rowPoint (c : ⦋1⦌ ⟶ ⦋1⦌) (f : ⦋0⦌ ⟶ ⦋N⦌) (g : ⦋1⦌ ⟶ ⦋N⦌) (h : IsBelow f g) :
    markOf (pinnedMark (stepSpace Y)) (startOf (V.rowPoint D c f g h)) =
      V.vertexMark D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ c)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ g) :=
  (congrArg (fun θ ↦ markOf (pinnedMark (stepSpace Y)) (levelMap θ (V.rowPoint D c f g h)))
    (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
      (V.markAt_rowPoint D c f g h 0)

/-- The end of an edge of points. -/
theorem markOf_endOf_rowPoint (c : ⦋1⦌ ⟶ ⦋1⦌) (f : ⦋0⦌ ⟶ ⦋N⦌) (g : ⦋1⦌ ⟶ ⦋N⦌) (h : IsBelow f g) :
    markOf (pinnedMark (stepSpace Y)) (endOf (V.rowPoint D c f g h)) =
      V.vertexMark D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ c)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ g) :=
  (congrArg (fun θ ↦ markOf (pinnedMark (stepSpace Y)) (levelMap θ (V.rowPoint D c f g h)))
    (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
      (V.markAt_rowPoint D c f g h 1)

/-- The edge of a vertex, read at a later one. -/
def circleArr (f i : Fin (N + 1)) (hi : i ≤ f) :
    MarkedArr hW (V.circleObj D i) (V.lastObj D) where
  edge := V.rowPoint D (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋N⦌ f)
    (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ hi)
  start_eq := (V.markOf_startOf_rowPoint D _ _ _ _).trans
    (V.rectValue_congr D (Category.comp_id _) rfl rfl _ _)
  end_eq := (V.markOf_endOf_rowPoint D _ _ _ _).trans
    ((V.vertexMark_last D (Category.comp_id _) _ (SimplexCategory.const ⦋0⦌ ⦋N⦌ 0)).trans
      ((V.markAt_rowPoint D _ _ _ _ 0).trans
        (V.vertexMark_last D (SimplexCategory.const_comp _ _ _) _
          (SimplexCategory.const ⦋0⦌ ⦋N⦌ 0))).symm)

/-- The edge between two vertices at the start of the interval, read at a later one. -/
def sideArr (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    MarkedArr hW (V.circleObj D i) (V.circleObj D j) where
  edge := V.rowPoint D (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋N⦌ f)
    (SimplexCategory.mkOfLe i j hij) (isBelow_vertexLe (mkOfLe_le hij hj))
  start_eq := (V.markOf_startOf_rowPoint D _ _ _ _).trans
    (V.rectValue_congr D (SimplexCategory.const_comp _ _ _) rfl rfl _ _)
  end_eq := (V.markOf_endOf_rowPoint D _ _ _ _).trans
    (V.rectValue_congr D (SimplexCategory.const_comp _ _ _) rfl rfl _ _)

section Column

variable {s : ℕ} (f : Fin (N + 1)) {g₀ : ⦋s⦌ ⟶ ⦋N⦌} (hg : ∀ x, g₀.toOrderHom x ≤ f)
  {k k' : Fin (s + 1)}

/-- The family over the column of a vertex. -/
abbrev vertexFamily : SimplexFamily (pinned (stepSpace Y)) (Fin 2 × Fin (s + 1)) :=
  V.columnFamily D (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) g₀ (isBelow_vertexLe hg)

/-- An edge across the interval is the edge of its vertex. -/
def crossIso (hk : ((0 : Fin 2), k) ≤ (1, k)) {i : Fin (N + 1)} (hi : g₀.toOrderHom k = i)
    (hif : i ≤ f) :
    (⟨(V.vertexFamily D f hg).edge hk⟩ : HoPoint (hW.isPinned.segal 1)) ≅
      (V.circleArr (hW := hW) D f i hif).point :=
  eqToIso (congrArg HoPoint.mk
    (V.edge_columnFamily D _ g₀ _ hk (c := 𝟙 ⦋1⦌) (g := SimplexCategory.const ⦋1⦌ ⦋N⦌ i) rfl rfl
      hi.symm hi.symm (isBelow_vertexLe fun _ ↦ hif)))

/-- An edge at the start of the interval is the edge of its vertices. -/
def startIso (hk : ((0 : Fin 2), k) ≤ (0, k')) {i j : Fin (N + 1)} (hi : g₀.toOrderHom k = i)
    (hj : g₀.toOrderHom k' = j) (hij : i ≤ j) (hjf : j ≤ f) :
    (⟨(V.vertexFamily D f hg).edge hk⟩ : HoPoint (hW.isPinned.segal 1)) ≅
      (V.sideArr (hW := hW) D f i j hij hjf).point :=
  eqToIso (congrArg HoPoint.mk
    (V.edge_columnFamily D _ g₀ _ hk (c := SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
      (g := SimplexCategory.mkOfLe i j hij) rfl rfl hi.symm hj.symm
      (isBelow_vertexLe (mkOfLe_le hij hjf))))

/-- The cell of a square over a column. -/
def columnSquare (hkk' : k ≤ k') {i j : Fin (N + 1)} (hi : g₀.toOrderHom k = i)
    (hj : g₀.toOrderHom k' = j) (hij : i ≤ j) (hjf : j ≤ f) :
    (V.circleArr (hW := hW) D f i (hij.trans hjf)).point ⟶
      (compArr (V.sideArr (hW := hW) D f i j hij hjf)
        (V.circleArr (hW := hW) D f j hjf)).point :=
  (V.vertexFamily D f hg).squareCell (p := ((0 : Fin 2), k)) (q := (1, k)) (p' := (0, k'))
    (q' := (1, k')) ⟨Fin.zero_le _, le_rfl⟩ ⟨le_rfl, hkk'⟩ ⟨le_rfl, hkk'⟩ ⟨Fin.zero_le _, le_rfl⟩
    (V.crossIso D f hg _ hi _) (V.sideCell D hW _ g₀ _ _) (V.startIso D f hg _ hi hj hij hjf)
    (V.crossIso D f hg _ hj hjf)

end Column

/-- The move of the edge of a vertex to a later vertex. -/
def moveCircle (f f' i : Fin (N + 1)) (hf : f ≤ f') (hi : i ≤ f) :
    (V.circleArr (hW := hW) D f i hi).point ⟶ (V.circleArr (hW := hW) D f' i (hi.trans hf)).point :=
  V.rowCell D hW (𝟙 ⦋1⦌) (SimplexCategory.mkOfLe f f' hf) (SimplexCategory.const ⦋1⦌ ⦋N⦌ i)
    (fun _ y ↦ by fin_cases y; exacts [hi, hi.trans hf])
    (SimplexCategory.const_comp _ _ _) (SimplexCategory.const_comp _ _ _) _ _

/-- The move of the edge between two vertices to a later vertex. -/
def moveSide (f f' i j : Fin (N + 1)) (hf : f ≤ f') (hij : i ≤ j) (hj : j ≤ f) :
    (V.sideArr (hW := hW) D f i j hij hj).point ⟶
      (V.sideArr (hW := hW) D f' i j hij (hj.trans hf)).point :=
  V.rowCell D hW (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) (SimplexCategory.mkOfLe f f' hf)
    (SimplexCategory.mkOfLe i j hij)
    (fun x y ↦ by
      fin_cases y
      exacts [mkOfLe_le hij hj x, mkOfLe_le hij (hj.trans hf) x])
    (SimplexCategory.const_comp _ _ _) (SimplexCategory.const_comp _ _ _) _ _

/-- **The cell of two vertices**: the move of the first edge followed by the square. -/
def surfaceCell (i j : Fin (N + 1)) (hij : i ≤ j) :
    (V.circleArr (hW := hW) D i i le_rfl).point ⟶
      (compArr (V.sideArr (hW := hW) D j i j hij le_rfl)
        (V.circleArr (hW := hW) D j j le_rfl)).point :=
  V.moveCircle D i j i hij le_rfl ≫
    V.columnSquare D j (g₀ := SimplexCategory.mkOfLe i j hij) (mkOfLe_le hij le_rfl) (k := 0)
      (k' := 1) (by decide) rfl rfl hij le_rfl

/-- Cells of rectangles with the same data agree. -/
theorem eqToHom_comp_rowCell {M : ℕ} {f₀ f₁ : ⦋0⦌ ⟶ ⦋N⦌} {c c' : ⦋M⦌ ⟶ ⦋1⦌} (hc : c = c')
    (f : ⦋1⦌ ⟶ ⦋N⦌) {g g' : ⦋M⦌ ⟶ ⦋N⦌} (hg : g = g') (h : IsBelow f g) (h' : IsBelow f g')
    (e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f = f₀) (e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ f = f₁)
    (h₀ : IsBelow f₀ g) (h₁ : IsBelow f₁ g) (h₀' : IsBelow f₀ g') (h₁' : IsBelow f₁ g') :
    eqToHom (congrArg HoPoint.mk (V.rowPoint_congr D hc rfl hg h₀ h₀')) ≫
        V.rowCell D hW c' f g' h' e₀ e₁ h₀' h₁' =
      V.rowCell D hW c f g h e₀ e₁ h₀ h₁ ≫
        eqToHom (congrArg HoPoint.mk (V.rowPoint_congr D hc rfl hg h₁ h₁')) := by
  subst hc hg
  simp

/-- A cell between two families on an edge is the cell of its rectangle. -/
theorem at_comp_eqToIso {s : ℕ} {f₀ f₁ : ⦋0⦌ ⟶ ⦋N⦌} (f : ⦋1⦌ ⟶ ⦋N⦌) (g₀ : ⦋s⦌ ⟶ ⦋N⦌)
    (h : IsBelow f g₀) (e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f = f₀)
    (e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ f = f₁) {p q : Fin 2 × Fin (s + 1)} (hpq : p ≤ q)
    {c : ⦋1⦌ ⟶ ⦋1⦌} {g : ⦋1⦌ ⟶ ⦋N⦌} (hc : chainEnd (SimplexFamily.twoChain hpq) = c)
    (hg : chainRow (SimplexFamily.twoChain hpq) ≫ g₀ = g) (h' : IsBelow f g)
    (h₀' : IsBelow f₀ g) (h₁' : IsBelow f₁ g)
    (d₀ : HoPoint.mk (hZ := hW.isPinned.segal 1)
      ((V.columnFamily D f₀ g₀ (isBelow_end h e₀)).edge hpq) =
        HoPoint.mk (V.rowPoint D c f₀ g h₀'))
    (d₁ : HoPoint.mk (hZ := hW.isPinned.segal 1)
      ((V.columnFamily D f₁ g₀ (isBelow_end h e₁)).edge hpq) =
        HoPoint.mk (V.rowPoint D c f₁ g h₁')) :
    (eqToIso d₀).hom ≫ V.rowCell D hW c f g h' e₀ e₁ h₀' h₁' =
      (V.columnCells D hW f g₀ h e₀ e₁).at_ hpq ≫ (eqToIso d₁).hom :=
  V.eqToHom_comp_rowCell D hc f hg _ h' e₀ e₁ _ _ h₀' h₁'

/-- Moves compose. -/
theorem moveCircle_comp (f f' f'' i : Fin (N + 1)) (hf : f ≤ f') (hf' : f' ≤ f'') (hi : i ≤ f) :
    V.moveCircle (hW := hW) D f f' i hf hi ≫ V.moveCircle D f' f'' i hf' (hi.trans hf) =
      V.moveCircle D f f'' i (hf.trans hf') hi := by
  have h : IsBelow (SimplexCategory.mkOfLeComp f f' f'' hf hf')
      (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) := fun _ y ↦ by
    fin_cases y
    exacts [hi, hi.trans hf, hi.trans (hf.trans hf')]
  refine HoPoint.edgeHom_comp (V.rowPoint D (𝟙 ⦋1⦌) (SimplexCategory.mkOfLeComp f f' f'' hf hf')
    (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) h) ?_ ?_ ?_ _ _ _ _ _ _ <;>
  · refine (V.rowMap_rowPoint D _ _ _ _ h).trans (V.rowPoint_congr D rfl ?_ rfl _ _)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))

section Triangle

variable (i j l : Fin (N + 1)) (hij : i ≤ j) (hjl : j ≤ l)

/-- **The long edge of three vertices is the composite of the short ones at the last.** -/
def sideIsoComp :
    (V.sideArr (hW := hW) D l i l (hij.trans hjl) le_rfl).point ≅
      (compArr (V.sideArr (hW := hW) D l i j hij hjl)
        (V.sideArr (hW := hW) D l j l hjl le_rfl)).point :=
  (V.startIso D l (g₀ := SimplexCategory.mkOfLeComp i j l hij hjl)
      (mkOfLeComp_le hij hjl le_rfl) (k := 0) (k' := 2) ⟨le_rfl, by decide⟩ rfl rfl
      (hij.trans hjl) le_rfl).symm ≪≫
    (V.vertexFamily D l (mkOfLeComp_le hij hjl le_rfl)).chainIso
      (p := ((0 : Fin 2), 0)) (q := (0, 1)) (r := (0, 2)) ⟨le_rfl, by decide⟩ ⟨le_rfl, by decide⟩
      (V.startIso D l _ _ rfl rfl hij hjl) (V.startIso D l _ _ rfl rfl hjl le_rfl)

/-- A square over a pair of a string is the square of the pair. -/
theorem columnSquare_pair {s : ℕ} (f : Fin (N + 1)) {g₀ : ⦋s⦌ ⟶ ⦋N⦌}
    (hg : ∀ x, g₀.toOrderHom x ≤ f) {k k' : Fin (s + 1)} (hkk' : k ≤ k') {i j : Fin (N + 1)}
    (hi : g₀.toOrderHom k = i) (hj : g₀.toOrderHom k' = j) (hij : i ≤ j) (hjf : j ≤ f) :
    V.columnSquare (hW := hW) D f hg hkk' hi hj hij hjf =
      V.columnSquare D f (g₀ := SimplexCategory.mkOfLe i j hij) (mkOfLe_le hij hjf) (k := 0)
        (k' := 1) (by decide) rfl rfl hij hjf := by
  subst hi hj
  let r : Fin 2 × Fin 2 →o Fin 2 × Fin (s + 1) :=
    OrderHom.id.prodMap (SimplexCategory.mkOfLe k k' hkk').toOrderHom
  have hG : ∀ M (e : Fin (M + 1) →o Fin 2 × Fin 2),
      (V.vertexFamily D f (g₀ := SimplexCategory.mkOfLe _ _ hij) (mkOfLe_le hij hjf)).simplex M e =
        (V.vertexFamily D f hg).simplex M (r.comp e) := fun M e ↦ by
    refine V.rowPoint_congr D rfl rfl ?_ _ _
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
    change (SimplexCategory.mkOfLe _ _ hij).toOrderHom (e x).2 =
      g₀.toOrderHom ((SimplexCategory.mkOfLe k k' hkk').toOrderHom (e x).2)
    generalize (e x).2 = y
    fin_cases y <;> rfl
  refine ((SimplexFamily.squareCell_reindex (h := hW) (V.vertexFamily D f hg) hG
    (p := ((0 : Fin 2), (0 : Fin 2))) (q := (1, 0)) (p' := (0, 1)) (q' := (1, 1))
    (by decide) (by decide) (by decide) (by decide) _ _ _ _).symm.trans ?_)
  unfold columnSquare
  refine SimplexFamily.squareCell_congr _ ?_ ?_ ?_ ?_
  · unfold crossIso
    exact SimplexFamily.reindexIso_eqToIso _ hG _ _ _
  · unfold sideCell
    exact SimplexFamily.reindexIso_eqToIso_trans _ hG _ _ _ _
  · unfold startIso
    exact SimplexFamily.reindexIso_eqToIso _ hG _ _ _
  · unfold crossIso
    exact SimplexFamily.reindexIso_eqToIso _ hG _ _ _

/-- The square of a pair moves with its vertex. -/
theorem columnSquare_move (f : Fin (N + 1)) (hjf : j ≤ f) (hfl : f ≤ l) :
    V.columnSquare (hW := hW) D f (g₀ := SimplexCategory.mkOfLe i j hij) (mkOfLe_le hij hjf)
        (k := 0) (k' := 1) (by decide) rfl rfl hij hjf ≫
      horCell (V.moveSide D f l i j hfl hij hjf) (V.moveCircle D f l j hfl hjf) =
    V.moveCircle D f l i hfl (hij.trans hjf) ≫
      V.columnSquare D l (g₀ := SimplexCategory.mkOfLe i j hij) (mkOfLe_le hij (hjf.trans hfl))
        (k := 0) (k' := 1) (by decide) rfl rfl hij (hjf.trans hfl) := by
  have h : IsBelow (SimplexCategory.mkOfLe f l hfl) (SimplexCategory.mkOfLe i j hij) :=
    fun x y ↦ by
      fin_cases y
      exacts [mkOfLe_le hij hjf x, mkOfLe_le hij (hjf.trans hfl) x]
  let m := V.columnCells D hW (f₀ := SimplexCategory.const ⦋0⦌ ⦋N⦌ f)
    (f₁ := SimplexCategory.const ⦋0⦌ ⦋N⦌ l) (SimplexCategory.mkOfLe f l hfl)
    (SimplexCategory.mkOfLe i j hij) h (SimplexCategory.const_comp _ _ _)
    (SimplexCategory.const_comp _ _ _)
  unfold columnSquare
  refine m.squareCell_natural _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · unfold crossIso moveCircle
    exact V.at_comp_eqToIso D _ _ h _ _ _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      _ _ _ _ _
  · exact V.cell_right D hW _ _ h _ _ _
  · unfold startIso moveSide
    exact V.at_comp_eqToIso D _ _ h _ _ _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      _ _ _ _ _
  · unfold crossIso moveCircle
    exact V.at_comp_eqToIso D _ _ h _ _ _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      _ _ _ _ _

/-- Two squares at one vertex paste to the square of their outer vertices. -/
theorem columnSquare_comp :
    V.columnSquare (hW := hW) D l (g₀ := SimplexCategory.mkOfLe i j hij) (mkOfLe_le hij hjl)
        (k := 0) (k' := 1) (by decide) rfl rfl hij hjl ≫
      horCell (𝟙 (V.sideArr (hW := hW) D l i j hij hjl).point)
        (V.columnSquare D l (g₀ := SimplexCategory.mkOfLe j l hjl) (mkOfLe_le hjl le_rfl)
          (k := 0) (k' := 1) (by decide) rfl rfl hjl le_rfl) =
    V.columnSquare D l (g₀ := SimplexCategory.mkOfLe i l (hij.trans hjl))
        (mkOfLe_le (hij.trans hjl) le_rfl) (k := 0) (k' := 1) (by decide) rfl rfl
        (hij.trans hjl) le_rfl ≫
      horCell (V.sideIsoComp D i j l hij hjl).hom
          (𝟙 (V.circleArr (hW := hW) D l l le_rfl).point) ≫
        (assocIso _ _ _).hom := by
  let g₀ := SimplexCategory.mkOfLeComp i j l hij hjl
  have hg : ∀ x, g₀.toOrderHom x ≤ l := mkOfLeComp_le hij hjl le_rfl
  refine ((congrArg₂ (fun u w ↦ u ≫ horCell (𝟙 (V.sideArr (hW := hW) D l i j hij hjl).point) w)
    (V.columnSquare_pair D l (g₀ := g₀) hg (k := 0) (k' := 1) (by decide) rfl rfl hij hjl).symm
    (V.columnSquare_pair D l (g₀ := g₀) hg (k := 1) (k' := 2) (by decide) rfl rfl hjl
      le_rfl).symm).trans ?_).trans ((congrArg (· ≫ _)
    (V.columnSquare_pair D l (g₀ := g₀) hg (k := 0) (k' := 2) (by decide) rfl rfl
      (hij.trans hjl) le_rfl)))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  unfold columnSquare
  refine Eq.trans ?_ (congrArg (· ≫ _)
    (SimplexFamily.squareCell_horCell _ _ _ _ _ _ _ _ _ _).symm)
  refine ((V.vertexFamily D l hg).squareCell_comp (p₀ := ((0 : Fin 2), 0)) (p₁ := (0, 1))
    (p₂ := (0, 2)) (q₀ := (1, 0)) (q₁ := (1, 1)) (q₂ := (1, 2))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans ?_
  refine congrArg (· ≫ _) (SimplexFamily.squareCell_congr _ rfl (Iso.ext ?_) ?_ rfl)
  · exact V.sideCell_comp D hW _ g₀ _ _ _
  · exact (Iso.self_symm_id_assoc _ _).symm

/-- **Cells paste along triangles**: the long cell is the first short one followed by the second
whiskered, after the first short edge is moved to the last vertex. -/
theorem surfaceCell_comp :
    V.surfaceCell (hW := hW) D i j hij ≫
        horCell (V.moveSide D j l i j hjl hij le_rfl) (V.surfaceCell D j l hjl) =
      V.surfaceCell D i l (hij.trans hjl) ≫
        horCell (V.sideIsoComp D i j l hij hjl).hom
            (𝟙 (V.circleArr (hW := hW) D l l le_rfl).point) ≫
          (assocIso _ _ _).hom := by
  unfold surfaceCell
  exact (paste_moves (V.columnSquare_move (hW := hW) D i j l hij j le_rfl hjl)
    (V.moveCircle_comp (hW := hW) D i j l i hij hjl le_rfl)
    (V.columnSquare_comp (hW := hW) D i j l hij hjl)).trans (Category.assoc _ _ _).symm

/-- **The triangle of three vertices**, when the move of the first short edge is invertible. -/
theorem surfaceCell_triangle [IsIso (V.moveSide (hW := hW) D j l i j hjl hij le_rfl)] :
    V.surfaceCell (hW := hW) D i l (hij.trans hjl) ≫
        horCell ((V.sideIsoComp D i j l hij hjl).hom ≫
            horCell (inv (V.moveSide (hW := hW) D j l i j hjl hij le_rfl))
              (𝟙 (V.sideArr (hW := hW) D l j l hjl le_rfl).point))
          (𝟙 (V.circleArr (hW := hW) D l l le_rfl).point) ≫
        (assocIso _ _ _).hom =
      V.surfaceCell D i j hij ≫
        horCell (𝟙 (V.sideArr (hW := hW) D j i j hij le_rfl).point)
          (V.surfaceCell D j l hjl) := by
  rw [horCell_comp_id, Category.assoc, assocIso_naturality, horCell_id,
    ← reassoc_of% V.surfaceCell_comp (hW := hW) D i j l hij hjl, horCell_comp, Category.comp_id,
    IsIso.hom_inv_id]

end Triangle

end SquareValues

end FusionFieldTheory.CosliceTwo
