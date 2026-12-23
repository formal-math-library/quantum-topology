/-
The faces of one simplex as a family, and the cells between such families of paths and edges.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PathCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SquarePasting
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Cells between the families of faces of simplices

A simplex of a marked space gives a family over its vertices.  A path between two simplices and
an edge between them in the second direction give cells between the two families, and cells
compose.  On an edge the cell of a path only depends on the path of that edge, so two paths with
one restriction give one cell there.  A path of simplices with a pinned start is a path of pinned
simplices once a filler of its vertices is chosen, and these fillers exist.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.ofPoint`: the faces of a simplex.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.CellFamily.ofPath`, `ofEdge`, `comp`: **the cells.**
* `HigherCat.Bridge.exists_vertexFiller`: **moving marks along a path.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
open CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (lift fst snd)
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

namespace HigherCat.Bridge

/-- An end of a path after a map. -/
theorem pathEnd_comp_of_eq {K K' : SSet.{u}} {γ : Δ[1] ⟶ K} (f : K ⟶ K') {i : Fin 2}
    {x : K _⦋0⦌}
    (h : intervalVertex i ≫ γ = SSet.const x) : pathEnd (γ ≫ f) i = f.app (op ⦋0⦌) x :=
  (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f) h).trans (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)

/-- A path, and a path from its start to a point, are two sides of a square whose third side is
constant at that point: the fourth moves the point to the end of the first path. -/
theorem exists_vertexFiller {Z : SSet.{u}} [SSet.KanComplex Z] (π κ : Δ[1] ⟶ Z) {m : Z _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ κ = intervalVertex 0 ≫ π)
    (h₁ : intervalVertex 1 ≫ κ = SSet.const m) :
    ∃ F : Δ[1] ⊗ Δ[1] ⟶ Z, pathSpace.incl Δ[1] 0 ≫ F = π ∧
      pathSpace.incl Δ[1] 1 ≫ F = SSet.const m ∧ Δ[1] ◁ intervalVertex 0 ≫ F = fst _ _ ≫ κ := by
  have := fibration_lift_pathSpace_ev Z
  obtain ⟨G, hG, hG₀⟩ := exists_lift_homotopy (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)) 0
    (pathSpace.ofHom κ) (lift (snd Δ[0] Δ[1] ≫ π) (SSet.const m)) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
        rw [pathSpace.ofHom_ev, CartesianMonoidalCategory.lift_snd_assoc, h₀]
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
        rw [pathSpace.ofHom_ev, h₁, SSet.comp_const])
  let G' : Δ[1] ⟶ pathSpace Z := lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ G
  have k : ∀ e : Fin 2, pathSpace.incl Δ[1] e ≫ MonoidalClosed.uncurry G' =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ G ≫ pathSpace.ev Z e :=
    fun e => (pathSpace.comp_ev G' e).symm.trans (Category.assoc _ _ _)
  refine ⟨MonoidalClosed.uncurry G', ?_, ?_, ?_⟩
  · refine (k 0).trans ?_
    have := congrArg (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ · ≫
      fst _ _) hG
    simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp] at this
    exact this
  · refine (k 1).trans ?_
    have := congrArg (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ · ≫
      snd _ _) hG
    simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const] at this
    exact this
  · refine (MonoidalClosed.uncurry_natural_left _ _).symm.trans ?_
    have hv : intervalVertex 0 ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) =
        lift (𝟙 Δ[0]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [intervalVertex]
    exact (congrArg MonoidalClosed.uncurry ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G) hv).trans hG₀))).trans (MonoidalClosed.uncurry_curry _)

end HigherCat.Bridge

namespace FusionFieldTheory.CosliceTwo.SimplexFamily

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {N : ℕ}

/-- The operators of the faces of a simplex compose. -/
theorem map_mkHom_comp (W : SimplicialObject (SimplicialObject SSet.{0})) {K M : ℕ}
    (θ : ⦋M⦌ ⟶ ⦋K⦌) (e : Fin (K + 1) →o Fin (N + 1)) :
    W.map (SimplexCategory.mkHom e).op ≫ W.map θ.op =
      W.map (SimplexCategory.mkHom (e.comp θ.toOrderHom)).op :=
  (W.map_comp (SimplexCategory.mkHom e).op θ.op).symm

/-- The faces of a simplex as a family over its vertices. -/
def ofPoint (x : levelPoint W N) : SimplexFamily W (Fin (N + 1)) where
  simplex _ e := levelMap (SimplexCategory.mkHom e) x
  levelMap_simplex θ e := IsPinned.levelMap_levelMap (φ := θ) (θ := SimplexCategory.mkHom e) rfl x

namespace CellFamily

variable {P : Type} [Preorder P] {F F' F'' : SimplexFamily W P}

/-- Cells between families compose. -/
def comp (m : CellFamily h F F') (m' : CellFamily h F' F'') : CellFamily h F F'' where
  cell M e := m.cell M e ≫ m'.cell M e
  face_cell θ e := by
    rw [h.isPinned.face_comp θ _ (F'.levelMap_simplex θ e), m.face_cell, m'.face_cell]

variable {x y : levelPoint W N}

/-- **The cells of a path of simplices** between the families of their faces. -/
def ofPath (γ : Δ[1] ⟶ (W _⦋N⦌) _⦋0⦌) (h₀ : intervalVertex 0 ≫ γ = SSet.const x)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const y) : CellFamily h (ofPoint x) (ofPoint y) where
  cell _ e := HoPoint.pathCell (hZ := h.isPinned.segal _) (p := ⟨_⟩) (q := ⟨_⟩)
    (γ ≫ (W.map (SimplexCategory.mkHom e).op).app (op ⦋0⦌)) (pathEnd_comp_of_eq _ h₀)
    (pathEnd_comp_of_eq _ h₁)
  face_cell θ e := face_pathCell h.isPinned θ _ _ ((Category.assoc _ _ _).trans
    (congrArg (γ ≫ ·) (NatTrans.congr_app (map_mkHom_comp W θ e) (op ⦋0⦌)))) _ _ _ _

/-- The cells of a path are invertible. -/
theorem isIso_at_ofPath (γ : Δ[1] ⟶ (W _⦋N⦌) _⦋0⦌) (h₀ : intervalVertex 0 ≫ γ = SSet.const x)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const y) {p q : Fin (N + 1)} (hpq : p ≤ q) :
    IsIso ((ofPath (h := h) γ h₀ h₁).at_ hpq) := by
  dsimp only [ofPath]
  exact
  (HoPoint.isPath_pathCell (hZ := h.isPinned.segal 1) (p := ⟨_⟩) (q := ⟨_⟩)
    (γ ≫ (W.map (SimplexCategory.mkHom (twoChain hpq)).op).app (op ⦋0⦌))
    (pathEnd_comp_of_eq _ h₀) (pathEnd_comp_of_eq _ h₁)).isIso

/-- **The cell of a path on an edge depends on the path of that edge alone.** -/
theorem eqToHom_comp_at_ofPath {γ γ' : Δ[1] ⟶ (W _⦋N⦌) _⦋0⦌} {x' y' : levelPoint W N}
    (h₀ : intervalVertex 0 ≫ γ = SSet.const x) (h₁ : intervalVertex 1 ≫ γ = SSet.const y)
    (h₀' : intervalVertex 0 ≫ γ' = SSet.const x') (h₁' : intervalVertex 1 ≫ γ' = SSet.const y')
    {p q : Fin (N + 1)} (hpq : p ≤ q)
    (e : γ ≫ (W.map (SimplexCategory.mkHom (twoChain hpq)).op).app (op ⦋0⦌) =
      γ' ≫ (W.map (SimplexCategory.mkHom (twoChain hpq)).op).app (op ⦋0⦌))
    (ex : HoPoint.mk (hZ := h.isPinned.segal 1) ((ofPoint x).edge hpq) =
      HoPoint.mk ((ofPoint x').edge hpq))
    (ey : HoPoint.mk (hZ := h.isPinned.segal 1) ((ofPoint y).edge hpq) =
      HoPoint.mk ((ofPoint y').edge hpq)) :
    eqToHom ex ≫ (ofPath (h := h) γ' h₀' h₁').at_ hpq =
      (ofPath (h := h) γ h₀ h₁).at_ hpq ≫ eqToHom ey := by
  dsimp only [ofPath]
  exact HoPoint.eqToHom_comp_pathCell e ex ey (pathEnd_comp_of_eq _ h₀)
    (pathEnd_comp_of_eq _ h₁) (pathEnd_comp_of_eq _ h₀') (pathEnd_comp_of_eq _ h₁')

/-- **The cells of an edge of simplices** between the families of the faces of its ends. -/
def ofEdge (s : ((W _⦋N⦌) _⦋1⦌) _⦋0⦌) (h₀ : edgeSource (W _⦋N⦌) s = x)
    (h₁ : edgeTarget (W _⦋N⦌) s = y) : CellFamily h (ofPoint x) (ofPoint y) where
  cell _ e := HoPoint.edgeHom (hZ := h.isPinned.segal _) (p := ⟨_⟩) (q := ⟨_⟩)
    (((W.map (SimplexCategory.mkHom e).op).app (op ⦋1⦌)).app (op ⦋0⦌) s)
    ((edgeSource_map _ s).trans (congrArg _ h₀)) ((edgeTarget_map _ s).trans (congrArg _ h₁))
  face_cell θ e := by
    refine HoPoint.arrow_injective ((IsPinned.arrow_face h.isPinned θ _ _ _).trans ?_)
    refine (congrArg (HoArrow.map (W.map θ.op)) (HoPoint.arrow_edgeHom _ _ _)).trans
      ((HoArrow.map_ofEdge _ _).trans ((congrArg HoArrow.ofEdge ?_).trans
        (HoPoint.arrow_edgeHom _ _ _).symm))
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (map_mkHom_comp W θ e) (op ⦋1⦌)) (op ⦋0⦌)) s

end CellFamily

end FusionFieldTheory.CosliceTwo.SimplexFamily
