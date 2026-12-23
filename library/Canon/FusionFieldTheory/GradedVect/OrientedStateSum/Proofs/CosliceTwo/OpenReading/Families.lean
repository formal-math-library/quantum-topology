/-
Families of simplices and of cells given by a family of points at the rectangles of a triangle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowPoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SquarePasting
import Canon.FusionFieldTheory.Proofs.Extension.RowPasting

/-!
# Families of simplices over a column

At a vertex of a triangle and a string of vertices below it the pinned points of a family of
points at the rectangles form a family of simplices over the interval times the string, an edge
of the first entry gives cells between two such families, and on the right side of the interval
everything is degenerate.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.columnFamily`: the family of simplices.
* `FusionFieldTheory.CosliceTwo.SquareValues.columnCells`: **the cells between two families.**
* `FusionFieldTheory.CosliceTwo.SquareValues.sideCell`: the right side is the identity.
* `FusionFieldTheory.CosliceTwo.SquareValues.sideCell_comp`: right sides compose.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Brackets in equal simplices agree. -/
theorem bracket_congr {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h} {N : ℕ}
    {ω ω' : levelPoint W N} (e : ω = ω') {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    {f : MarkedArr h a b} {g : MarkedArr h b c} (α : h.isPinned.Cell (edgeOf W ω' i j) f.edge)
    (β : h.isPinned.Cell (edgeOf W ω' j k) g.edge) :
    bracket hij hjk (eqToHom (congrArg HoPoint.mk (congrArg (edgeOf W · i j) e)) ≫ α)
        (eqToHom (congrArg HoPoint.mk (congrArg (edgeOf W · j k) e)) ≫ β) =
      eqToHom (congrArg HoPoint.mk (congrArg (edgeOf W · i k) e)) ≫ bracket hij hjk α β := by
  subst e
  simp

/-- A degenerate triangle brackets the unit cells to the unit cell. -/
theorem chainBracket_degenerate {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {hW : IsMarked σ} {P : Type} [Preorder P]
    (G : SimplexFamily W P) {p q r : P} (hpq : p ≤ q) (hqr : q ≤ r) (R : levelPoint W 0)
    {a : MarkedBicat hW} (hR : markAt σ R 0 = a.mark)
    (e : G.simplex 2 (SimplexFamily.threeChain hpq hqr) = triangleOf W R 0 0 0)
    (d₀ : G.edge hpq = edgeOf W R 0 0) (d₁ : G.edge hqr = edgeOf W R 0 0)
    (d₂ : G.edge (hpq.trans hqr) = edgeOf W R 0 0) :
    G.chainBracket hpq hqr (eqToHom (congrArg HoPoint.mk d₀) ≫ unitCell R 0 hR)
        (eqToHom (congrArg HoPoint.mk d₁) ≫ unitCell R 0 hR) ≫ (leftUnitorIso (idArr a)).hom =
      eqToHom (congrArg HoPoint.mk d₂) ≫ unitCell R 0 hR := by
  let u := unitCell (h := hW) R 0 hR
  obtain ⟨e₀, e₁, e₂⟩ := Extension.edgeOf_triangleOf_sides R (le_refl (0 : Fin 1)) le_rfl
  have key : paste hW.isPinned (le_refl (0 : Fin 1)) (le_refl (0 : Fin 1))
      (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
      (eqToHom (congrArg HoPoint.mk e₀.symm)) (eqToHom (congrArg HoPoint.mk e₁.symm)) =
      eqToHom (congrArg HoPoint.mk e₂.symm) := by
    have e' := (triangleOf_self (triangleOf W R 0 0 0)).symm
    refine (paste_eq_face hW.isPinned (eqToHom (congrArg HoPoint.mk e')) ?_ ?_).trans ?_ <;>
      exact Extension.face_eqToHom hW.isPinned _ e' _ _
  have htri : bracket (ω := triangleOf W R 0 0 0)
      (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
      (eqToHom (congrArg HoPoint.mk e₀) ≫ u) (eqToHom (congrArg HoPoint.mk e₁) ≫ u) ≫
        (leftUnitorIso (idArr a)).hom = eqToHom (congrArg HoPoint.mk e₂) ≫ u := by
    refine (cancel_epi (eqToHom (congrArg HoPoint.mk e₂.symm))).1 ?_
    rw [← Category.assoc]
    refine Eq.trans (congrArg (· ≫ _) (congrArg (· ≫ _) key.symm)) ?_
    rw [paste_bracket]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact bracket_leftUnitor _ _ _
  have hA := congrArg (· ≫ (leftUnitorIso (idArr a)).hom)
    (bracket_congr e (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
      (eqToHom (congrArg HoPoint.mk e₀) ≫ u) (eqToHom (congrArg HoPoint.mk e₁) ≫ u))
  simp only [eqToHom_trans_assoc, Category.assoc] at hA
  refine Eq.trans ?_ ((congrArg (eqToHom (congrArg HoPoint.mk
    (G.edgeOf_simplex (SimplexFamily.threeChain hpq hqr) (by decide : (0 : Fin 3) ≤ 2)).symm) ≫ ·)
      (hA.trans ((congrArg (_ ≫ ·) htri).trans (eqToHom_trans_assoc _ _ _)))).trans
        (eqToHom_trans_assoc _ _ _))
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_))
  exact congrArg₂ (bracket _ _) (eqToHom_trans_assoc _ _ _) (eqToHom_trans_assoc _ _ _)

/-- A smaller second map is below. -/
theorem isBelow_precompSnd {n a b b' : SimplexCategory} {f : a ⟶ n} {g : b ⟶ n} (h : IsBelow f g)
    (t : b' ⟶ b) : IsBelow f (t ≫ g) :=
  fun x y ↦ h (t.toOrderHom x) y

/-- A smaller first map stays above. -/
theorem isBelow_precompFst {n a a' b : SimplexCategory} {f : a ⟶ n} {g : b ⟶ n} (h : IsBelow f g)
    (s : a' ⟶ a) : IsBelow (s ≫ f) g :=
  fun x y ↦ h x (s.toOrderHom y)

/-- A chain into the product read at the interval. -/
abbrev chainEnd {N s : ℕ} (e : Fin (N + 1) →o Fin 2 × Fin (s + 1)) : ⦋N⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk (OrderHom.fst.comp e)

/-- A chain into the product read at the string. -/
abbrev chainRow {N s : ℕ} (e : Fin (N + 1) →o Fin 2 × Fin (s + 1)) : ⦋N⦌ ⟶ ⦋s⦌ :=
  SimplexCategory.Hom.mk (OrderHom.snd.comp e)

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

namespace SquareValues

variable (V : SquareValues F Y) {n : SimplexCategory} (D : RectangleData F n) {s : ℕ}

/-- A string below the ends of an edge is below each end. -/
theorem isBelow_end {f : ⦋1⦌ ⟶ n} {g : ⦋s⦌ ⟶ n} (h : IsBelow f g) {f₀ : ⦋0⦌ ⟶ n} {k : Fin 2}
    (h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ k ≫ f = f₀) : IsBelow f₀ g := by
  subst h₀
  exact isBelow_precompFst h _

/-- **The family of simplices over a column.** -/
def columnFamily (f₀ : ⦋0⦌ ⟶ n) (g₀ : ⦋s⦌ ⟶ n) (h : IsBelow f₀ g₀) :
    SimplexFamily (pinned (stepSpace Y)) (Fin 2 × Fin (s + 1)) where
  simplex _ e := V.rowPoint D (chainEnd e) f₀ (chainRow e ≫ g₀)
    (isBelow_precompSnd h (chainRow e))
  levelMap_simplex θ e :=
    (V.levelMap_rowPoint D θ _ f₀ _ _).trans
      (V.rowPoint_congr D rfl rfl (Category.assoc θ (chainRow e) g₀).symm _ _)

/-- An edge of a column is the point of its rectangle. -/
theorem edge_columnFamily (f₀ : ⦋0⦌ ⟶ n) (g₀ : ⦋s⦌ ⟶ n) (h : IsBelow f₀ g₀)
    {p q : Fin 2 × Fin (s + 1)} (hpq : p ≤ q) {c : ⦋1⦌ ⟶ ⦋1⦌} {g : ⦋1⦌ ⟶ n}
    (hc₀ : c.toOrderHom 0 = p.1) (hc₁ : c.toOrderHom 1 = q.1)
    (hg₀ : g.toOrderHom 0 = g₀.toOrderHom p.2) (hg₁ : g.toOrderHom 1 = g₀.toOrderHom q.2)
    (hg : IsBelow f₀ g) :
    (V.columnFamily D f₀ g₀ h).edge hpq = V.rowPoint D c f₀ g hg :=
  V.rowPoint_congr D
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
      fin_cases x
      · exact hc₀.symm
      · exact hc₁.symm)))
    rfl
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
      fin_cases x
      · exact hg₀.symm
      · exact hg₁.symm))) _ _

/-- The edge of the points along an edge of the first entry. -/
abbrev rowEdge {b : SimplexCategory} (c : b ⟶ ⦋1⦌) (f : ⦋1⦌ ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    (((pinned (stepSpace Y)).obj (op b)).obj (op ⦋1⦌)) _⦋0⦌ :=
  V.rowPoint D c f g h

/-- An end of the edge of the points. -/
theorem rowEdge_end {b : SimplexCategory} (c : b ⟶ ⦋1⦌) (f : ⦋1⦌ ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) (k : Fin 2) {f₀ : ⦋0⦌ ⟶ n} (h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ k ≫ f = f₀)
    (h' : IsBelow f₀ g) :
    (((pinned (stepSpace Y)).obj (op b)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op).app (op ⦋0⦌)
        (V.rowEdge D c f g h) = V.rowPoint D c f₀ g h' :=
  (V.rowMap_rowPoint D _ c f g h).trans (V.rowPoint_congr D rfl h₀ rfl _ _)

variable (hW : IsMarked (pinnedMark (stepSpace Y))) {f₀ f₁ : ⦋0⦌ ⟶ n}

/-- The cell of a rectangle along an edge of the first entry. -/
def rowCell {N : ℕ} (c : ⦋N⦌ ⟶ ⦋1⦌) (f : ⦋1⦌ ⟶ n) (g : ⦋N⦌ ⟶ n) (h : IsBelow f g)
    (e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f = f₀)
    (e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ f = f₁) (h₀ : IsBelow f₀ g) (h₁ : IsBelow f₁ g) :
    hW.isPinned.Cell (V.rowPoint D c f₀ g h₀) (V.rowPoint D c f₁ g h₁) :=
  HoPoint.edgeHom (V.rowEdge D c f g h) (V.rowEdge_end D c f g h 0 e₀ h₀)
    (V.rowEdge_end D c f g h 1 e₁ h₁)

/-- The faces of a cell of a rectangle are the cells of its faces. -/
theorem face_rowCell {N M : ℕ} (θ : ⦋M⦌ ⟶ ⦋N⦌) (c : ⦋N⦌ ⟶ ⦋1⦌) (f : ⦋1⦌ ⟶ n) (g : ⦋N⦌ ⟶ n)
    (h : IsBelow f g) (e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f = f₀)
    (e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ f = f₁) (h₀ : IsBelow f₀ g) (h₁ : IsBelow f₁ g)
    {c' : ⦋M⦌ ⟶ ⦋1⦌} {g' : ⦋M⦌ ⟶ n} (hc : θ ≫ c = c') (hg : θ ≫ g = g') (h' : IsBelow f g')
    (h₀' : IsBelow f₀ g') (h₁' : IsBelow f₁ g')
    (hx : levelMap θ (V.rowPoint D c f₀ g h₀) = V.rowPoint D c' f₀ g' h₀')
    (hy : levelMap θ (V.rowPoint D c f₁ g h₁) = V.rowPoint D c' f₁ g' h₁') :
    hW.isPinned.face θ hx hy (V.rowCell D hW c f g h e₀ e₁ h₀ h₁) =
      V.rowCell D hW c' f g' h' e₀ e₁ h₀' h₁' := by
  refine HoPoint.arrow_injective ((IsPinned.arrow_face hW.isPinned θ hx hy _).trans ?_)
  refine (congrArg (fun t ↦ HoArrow.map ((pinned (stepSpace Y)).map θ.op) t)
    (HoPoint.arrow_edgeHom _ _ _)).trans ((HoArrow.map_ofEdge _ _).trans
      ((congrArg HoArrow.ofEdge ?_).trans (HoPoint.arrow_edgeHom _ _ _).symm))
  exact (V.levelMap_rowPoint D θ c f g h).trans (V.rowPoint_congr D hc rfl hg _ _)

/-- **The cells between the families at the two ends of an edge.** -/
def columnCells (f : ⦋1⦌ ⟶ n) (g₀ : ⦋s⦌ ⟶ n) (h : IsBelow f g₀)
    (e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f = f₀)
    (e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ f = f₁) :
    SimplexFamily.CellFamily hW (V.columnFamily D f₀ g₀ (isBelow_end h e₀))
      (V.columnFamily D f₁ g₀ (isBelow_end h e₁)) where
  cell _ e := V.rowCell D hW (chainEnd e) f (chainRow e ≫ g₀)
    (isBelow_precompSnd h (chainRow e)) e₀ e₁ _ _
  face_cell θ e := V.face_rowCell D hW θ _ f _ _ e₀ e₁ _ _ rfl
    (Category.assoc θ (chainRow e) g₀).symm _ _ _ _ _

/-- The point at the last vertex of the interval. -/
def lastPoint : levelPoint (pinned (stepSpace Y)) 0 :=
  V.rowPoint D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.const ⦋0⦌ n 0)
    (SimplexCategory.const ⦋0⦌ n 0) (isBelow_self _)

/-- A point on the right side is degenerate on the point at the last vertex. -/
theorem rowPoint_eq_degenerate {N : ℕ} {c : ⦋N⦌ ⟶ ⦋1⦌}
    (hc : c = SimplexCategory.const ⦋N⦌ ⦋1⦌ 1) (f : ⦋0⦌ ⟶ n) (g : ⦋N⦌ ⟶ n) (h : IsBelow f g) :
    V.rowPoint D c f g h = levelMap (SimplexCategory.const ⦋N⦌ ⦋0⦌ 0) (V.lastPoint D) := by
  subst hc
  let θ := SimplexCategory.const ⦋N⦌ ⦋0⦌ 0
  let i := SimplexCategory.const ⦋0⦌ n 0
  have h' : IsBelow i (θ ≫ i) := isBelow_precompSnd (isBelow_self i) θ
  refine (V.rowPoint_last D D f g h i (θ ≫ i) h').trans ?_
  have e := V.levelMap_rowPoint D θ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) i i (isBelow_self i)
  have q := V.rowPoint_congr D
    (SimplexCategory.const_comp ⦋N⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) 0) (rfl : i = _)
    (rfl : θ ≫ i = _) h' h'
  unfold lastPoint
  refine q.symm.trans ?_
  exact e.symm

variable {hW}

/-- The object at the last vertex. -/
abbrev lastObj : MarkedBicat hW :=
  ⟨markAt (pinnedMark (stepSpace Y)) (V.lastPoint D) 0⟩

variable (hW)

/-- A right side is the degenerate edge. -/
theorem edge_right (f : ⦋0⦌ ⟶ n) (g₀ : ⦋s⦌ ⟶ n) (h : IsBelow f g₀) {k k' : Fin (s + 1)}
    (hk : ((1 : Fin 2), k) ≤ (1, k')) :
    (V.columnFamily D f g₀ h).edge hk = edgeOf (pinned (stepSpace Y)) (V.lastPoint D) 0 0 := by
  refine (V.rowPoint_eq_degenerate D ?_ f _ _).trans (congrArg (levelMap · (V.lastPoint D))
    (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))

/-- **A right side as the identity of the object at the last vertex.** -/
def sideCell (f : ⦋0⦌ ⟶ n) (g₀ : ⦋s⦌ ⟶ n) (h : IsBelow f g₀) {k k' : Fin (s + 1)}
    (hk : ((1 : Fin 2), k) ≤ (1, k')) :
    (⟨(V.columnFamily D f g₀ h).edge hk⟩ : HoPoint (hW.isPinned.segal 1)) ≅
      (idArr (h := hW) (V.lastObj D)).point :=
  eqToIso (congrArg HoPoint.mk (V.edge_right D f g₀ h hk)) ≪≫
    asIso (unitCell (V.lastPoint D) 0 rfl)

/-- A triangle on the right side is degenerate. -/
theorem triangle_right (f : ⦋0⦌ ⟶ n) (g₀ : ⦋s⦌ ⟶ n) (h : IsBelow f g₀) {k k' k'' : Fin (s + 1)}
    (hk : ((1 : Fin 2), k) ≤ (1, k')) (hk' : ((1 : Fin 2), k') ≤ (1, k'')) :
    (V.columnFamily D f g₀ h).simplex 2 (SimplexFamily.threeChain hk hk') =
      triangleOf (pinned (stepSpace Y)) (V.lastPoint D) 0 0 0 := by
  refine (V.rowPoint_eq_degenerate D ?_ f _ _).trans (congrArg (levelMap · (V.lastPoint D))
    (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))

/-- **Right sides compose.** -/
theorem sideCell_comp (f : ⦋0⦌ ⟶ n) (g₀ : ⦋s⦌ ⟶ n) (h : IsBelow f g₀) {k k' k'' : Fin (s + 1)}
    (hk : ((1 : Fin 2), k) ≤ (1, k')) (hk' : ((1 : Fin 2), k') ≤ (1, k'')) :
    (V.columnFamily D f g₀ h).chainBracket hk hk' (V.sideCell D hW f g₀ h hk).hom
        (V.sideCell D hW f g₀ h hk').hom ≫ (leftUnitorIso (idArr (V.lastObj D))).hom =
      (V.sideCell D hW f g₀ h (hk.trans hk')).hom := by
  have key := chainBracket_degenerate (hW := hW) (a := V.lastObj D) (V.columnFamily D f g₀ h) hk
    hk' (V.lastPoint D) rfl (V.triangle_right D f g₀ h hk hk') (V.edge_right D f g₀ h hk)
    (V.edge_right D f g₀ h hk') (V.edge_right D f g₀ h (hk.trans hk'))
  simp only [sideCell, Iso.trans_hom, eqToIso.hom, asIso_hom]
  exact key

/-- A cell of an edge on the right side is an identification. -/
theorem cell_right (f : ⦋1⦌ ⟶ n) (g₀ : ⦋s⦌ ⟶ n) (h : IsBelow f g₀)
    (e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f = f₀)
    (e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ f = f₁) {k k' : Fin (s + 1)}
    (hk : ((1 : Fin 2), k) ≤ (1, k')) :
    (V.sideCell D hW f₀ g₀ (isBelow_end h e₀) hk).hom =
      (V.columnCells D hW f g₀ h e₀ e₁).at_ hk ≫
        (V.sideCell D hW f₁ g₀ (isBelow_end h e₁) hk).hom := by
  have hc : chainEnd (SimplexFamily.twoChain hk) = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
  let g := chainRow (SimplexFamily.twoChain hk) ≫ g₀
  have h' : IsBelow f g := isBelow_precompSnd h _
  have hd : V.rowEdge D (chainEnd (SimplexFamily.twoChain hk)) f g h' =
      (((pinned (stepSpace Y)).obj (op ⦋1⦌)).σ (0 : Fin 1)).app (op ⦋0⦌)
        (V.rowPoint D (chainEnd (SimplexFamily.twoChain hk)) f₀ g
          (isBelow_precompSnd (isBelow_end h e₀) _)) := by
    refine Eq.trans ?_ (V.rowMap_rowPoint D (SimplexCategory.σ (0 : Fin 1)) _ f₀ g _).symm
    exact ((V.rowPoint_congr D hc rfl rfl h' h').trans (V.rowPoint_last D D f g h' _ g
      (isBelow_precompFst (isBelow_precompSnd (isBelow_end h e₀) _)
        (SimplexCategory.σ (0 : Fin 1))))).trans
      (V.rowPoint_congr D hc.symm rfl rfl _ _)
  obtain ⟨_, hid⟩ := Extension.edgeHom_idle (hZ := hW.isPinned.segal 1) hd
    (p := ⟨_⟩) (q := ⟨_⟩) (V.rowEdge_end D _ f g h' 0 e₀ _) (V.rowEdge_end D _ f g h' 1 e₁ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) hid.symm)
  exact (eqToHom_trans_assoc
    (congrArg HoPoint.mk ((V.edge_right D f₀ g₀ (isBelow_end h e₀) hk).trans
      (V.edge_right D f₁ g₀ (isBelow_end h e₁) hk).symm))
    (congrArg HoPoint.mk (V.edge_right D f₁ g₀ (isBelow_end h e₁) hk)) _).symm

end SquareValues

end FusionFieldTheory.CosliceTwo
