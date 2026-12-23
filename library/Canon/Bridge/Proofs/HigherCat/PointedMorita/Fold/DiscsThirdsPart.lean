import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsCalculus
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsThirds

/-!
# Some of the cells in thirds

A functor to finite pointed sets embedded into the cells of a functor to cells in thirds, such that
the maps restrict, is a functor to cells in thirds again. When only cells among the embedded ones
go to embedded ones, forgetting the others is natural and inert.

## Main definitions

* `Canon.LittleDiscs.CellsPart`, `Canon.LittleDiscs.CellsPart.functor`
* `Canon.LittleDiscs.CellsPart.forget`

## Main results

* `Canon.LittleDiscs.CellsPart.isInert_forget`
-/

open CategoryTheory

noncomputable section

namespace Canon.LittleDiscs

/-- Finite pointed sets embedded into the cells of a functor to cells in thirds, compatibly with
the maps. -/
structure CellsPart {J : Type} [SmallCategory J] (Ψ : J ⥤ ThirdsGrid) (G : J ⥤ SegalGamma) where
  /-- The cell of a point. -/
  cell : ∀ c, Fin (G.obj c).card → Fin (Ψ.obj c).card
  injective : ∀ c, Function.Injective (cell c)
  map_cell : ∀ {c c' : J} (f : c ⟶ c') {i j}, (G.map f).toFun i = some j →
    (Ψ.map f).toFun (cell c i) = some (cell c' j)
  exists_of_map : ∀ {c c' : J} (f : c ⟶ c') {β j}, (Ψ.map f).toFun β = some (cell c' j) →
    ∃ i, cell c i = β ∧ (G.map f).toFun i = some j

namespace CellsPart

variable {J : Type} [SmallCategory J] {Ψ : J ⥤ ThirdsGrid} {G : J ⥤ SegalGamma}
  (P : CellsPart Ψ G)

/-- The embedded cells in thirds. -/
def functor : J ⥤ ThirdsGrid where
  obj c :=
    { card := (G.obj c).card
      x := fun i ↦ (Ψ.obj c).x (P.cell c i)
      y := fun i ↦ (Ψ.obj c).y (P.cell c i)
      third := fun i ↦ (Ψ.obj c).third (P.cell c i)
      ext_cell := fun _ _ h h' ↦ P.injective c ((Ψ.obj c).ext_cell _ _ h h')
      third_le_two := fun _ ↦ (Ψ.obj c).third_le_two _
      third_mono := fun _ _ h ↦ (Ψ.obj c).third_mono _ _ h
      middle_eq := fun _ _ h h' ↦ (Ψ.obj c).middle_eq _ _ h h' }
  map f :=
    { toFun := (G.map f).toFun
      x_mono := fun h h' ↦ (Ψ.map f).x_mono (P.map_cell f h) (P.map_cell f h')
      y_mono := fun h h' ↦ (Ψ.map f).y_mono (P.map_cell f h) (P.map_cell f h')
      lower := fun h ↦ (Ψ.map f).lower (P.map_cell f h)
      upper := fun h ↦ (Ψ.map f).upper (P.map_cell f h) }
  map_id c := ThirdsGrid.Hom.ext (congrArg SegalGamma.Hom.toFun (G.map_id c))
  map_comp f g := ThirdsGrid.Hom.ext (congrArg SegalGamma.Hom.toFun (G.map_comp f g))

/-- The rule of thirds on the embedded cells, in coordinates moved by an isometry. -/
def rule (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) : DiscRule 2 G :=
  (ThirdsGrid.thirds.move L).comap P.functor (Iso.refl _)

theorem rule_allowed_iff {L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} {c c' : J}
    {f : c ⟶ c'} {φ : RectilinearFamily 2 (G.obj c) (G.obj c') 0} :
    (P.rule L).Allowed f φ ↔ ThirdsGrid.IsThirds (P.functor.map f) (φ.moveCentre L) :=
  iff_of_eq (congrArg (fun ψ : RectilinearFamily 2 (G.obj c) (G.obj c') 0 ↦
    ThirdsGrid.IsThirds (P.functor.map f) (ψ.moveCentre L)) φ.relabel_refl)

open Classical in
/-- The point of a cell, if it is embedded. -/
def point (c : J) (β : Fin (Ψ.obj c).card) : Option (Fin (P.functor.obj c).card) :=
  if h : ∃ i, P.cell c i = β then some h.choose else none

theorem point_eq_some_iff {c : J} {β : Fin (Ψ.obj c).card} {i : Fin (P.functor.obj c).card} :
    P.point c β = some i ↔ P.cell c i = β := by
  unfold point
  split_ifs with h
  · exact ⟨fun e ↦ Option.some.inj e ▸ h.choose_spec,
      fun e ↦ congrArg some (P.injective c (h.choose_spec.trans e.symm))⟩
  · exact iff_of_false nofun fun e ↦ h ⟨i, e⟩

/-- Forgetting the cells which are not embedded. -/
def forget : Ψ ⟶ P.functor where
  app c :=
    { toFun := P.point c
      x_mono := fun h h' e ↦ by
        rw [← P.point_eq_some_iff.1 h, ← P.point_eq_some_iff.1 h'] at e
        exact e
      y_mono := fun h h' e ↦ by
        rw [← P.point_eq_some_iff.1 h, ← P.point_eq_some_iff.1 h'] at e
        exact e
      lower := fun h e ↦ by
        rw [← P.point_eq_some_iff.1 h] at e
        exact e
      upper := fun h e ↦ by
        rw [← P.point_eq_some_iff.1 h] at e
        exact e }
  naturality c c' f := ThirdsGrid.Hom.ext (funext fun β ↦ Option.ext fun j ↦ by
    show ((Ψ.map f).toFun β).bind (P.point c') = some j ↔
      (P.point c β).bind (G.map f).toFun = some j
    constructor
    · intro h
      obtain ⟨β', hβ, hj⟩ := Option.bind_eq_some_iff.1 h
      rw [point_eq_some_iff] at hj
      subst hj
      obtain ⟨i, hi, hij⟩ := P.exists_of_map f hβ
      exact Option.bind_eq_some_iff.2 ⟨i, P.point_eq_some_iff.2 hi, hij⟩
    · intro h
      obtain ⟨i, hi, hij⟩ := Option.bind_eq_some_iff.1 h
      rw [point_eq_some_iff] at hi
      subst hi
      exact Option.bind_eq_some_iff.2
        ⟨P.cell c' j, P.map_cell f hij, P.point_eq_some_iff.2 rfl⟩)

/-- **Forgetting the cells which are not embedded is inert.** -/
theorem isInert_forget (c : J) : SegalGamma.IsInert (ThirdsGrid.cells.map (P.forget.app c)) :=
  fun i ↦ ⟨P.cell c i, P.point_eq_some_iff.2 rfl, fun _ h ↦ (P.point_eq_some_iff.1 h).symm⟩

end CellsPart

end Canon.LittleDiscs
