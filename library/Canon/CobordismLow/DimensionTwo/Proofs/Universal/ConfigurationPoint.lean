import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairConfiguration
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Edges
import Canon.CobordismLow.Structured.Proofs.Local.Evaluation

/-!
# The values of a map out of the configuration of a cancelling pair

A map out of a part of the configuration has a value at each of its faces, a point of the cells
of the target, natural in the face.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.cellValue`: the value at a face, with its naturality.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2}

/-- The cells of the values of a diagram over some labels. -/
abbrev labelCells (Z : Local.Diagram 2) (m : ℕ) : SimplicialObject (SimplicialObject SSet.{0}) :=
  NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj (m : ℕ))

variable (Z) in
/-- The cells of the values of a diagram over `⟨1⟩`. -/
abbrev diagramCells : SimplicialObject (SimplicialObject SSet.{0}) :=
  labelCells Z 1

/-- The face of the configuration with given vertices in the two directions. -/
def pairFace {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) :
    Local.Index.mk 1 Local.pairIndex ⟶ Local.Index.mk 1 (cellIndex a b) :=
  Local.vertexIndex 1 fun i => match i with
    | 0 => α
    | 1 => β

/-- Faces of faces are faces. -/
theorem pairFace_comp {a b a' b' : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    pairFace α β ≫ Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((θ, θ') : ((⦋a'⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌))) =
      pairFace (θ ≫ α) (θ' ≫ β) :=
  (Local.vertexIndex_comp 1 _ _).trans
    (congrArg (Local.vertexIndex 1) (funext fun i => by fin_cases i <;> rfl))

/-- A face with given vertices lies in the configuration when in each of the four excluded boxes
it misses a vertex. -/
theorem pairFace_mem {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h₂ : (∀ x, α.toOrderHom x ≠ 2) ∨ ((∀ x, β.toOrderHom x ≠ 0) ∨
      (∀ x, β.toOrderHom x ≠ 1) ∧ ∀ x, β.toOrderHom x ≠ 2))
    (h₁ : (∀ x, α.toOrderHom x ≠ 1) ∨ ((∀ x, β.toOrderHom x ≠ 2) ∨
      (∀ x, β.toOrderHom x ≠ 1) ∧ ∀ x, β.toOrderHom x ≠ 0)) :
    Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ Local.pairRegion := by
  have not0 : ∀ {x : Fin 4}, (∀ q, α.toOrderHom q ≠ x) →
      ¬ ({x} : Finset (Fin 4)) ⊆ (Local.face (d := Local.Index.mk 1 (cellIndex a b))
        (pairFace α β)).1 0 := fun hx h => by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (h (Finset.mem_singleton_self _))
    exact hx q hq
  have not1 : ∀ {x : Fin 3} {s : Finset (Fin 3)}, x ∈ s → (∀ q, β.toOrderHom q ≠ x) →
      ¬ s ⊆ (Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β)).1 1 :=
    fun hs hx h => by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (h hs)
    exact hx q hq
  refine ⟨⟨⟨fun ⟨_, ha, hb⟩ => ?_, fun ⟨_, ha, hb⟩ => ?_⟩, fun ⟨_, ha, hb⟩ => ?_⟩,
    fun ⟨_, ha, hb⟩ => ?_⟩
  · rcases h₂ with h | h | ⟨h, -⟩
    exacts [not0 h ha, not1 (by decide) h hb, not1 (by decide) h hb]
  · rcases h₂ with h | h | ⟨-, h⟩
    exacts [not0 h ha, not1 (by decide) h hb, not1 (by decide) h hb]
  · rcases h₁ with h | h | ⟨h, -⟩
    exacts [not0 h ha, not1 (by decide) h hb, not1 (by decide) h hb]
  · rcases h₁ with h | h | ⟨-, h⟩
    exacts [not0 h ha, not1 (by decide) h hb, not1 (by decide) h hb]

variable {s : LowerSet (Local.Face 1 Local.pairIndex)}
  (y : (mapSpace (Local.part s).toDiagram Z) _⦋0⦌)

/-- The value of a map out of part of the configuration at one of its faces. -/
def cellValue {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ s) :
    ((((diagramCells Z) _⦋a⦌) _⦋b⦌)) _⦋0⦌ :=
  (y.app (Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌)
    (⟨pairFace α β, h⟩, mapSpace.idSimplex (op ⦋0⦌))

/-- The values are natural in the face. -/
theorem map_cellValue {a b a' b' : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌} (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (θ' : ⦋b'⦌ ⟶ ⦋b⦌) {h} {h'} :
    (Z.map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((θ, θ') : ((⦋a'⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌))))).app
        (op ⦋0⦌) (cellValue y α β h) = cellValue y (θ ≫ α) (θ' ≫ β) h' := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (y.naturality
    (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((θ, θ') : ((⦋a'⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌)))))
    (op ⦋0⦌)) _).symm.trans ?_
  exact congrArg (fun t => (y.app _).app (op ⦋0⦌) (t, mapSpace.idSimplex (op ⦋0⦌)))
    (Subtype.ext (pairFace_comp α β θ θ'))

/-- The values depend on the vertices alone. -/
theorem cellValue_congr {a b : ℕ} {α α' : ⦋a⦌ ⟶ ⦋3⦌} {β β' : ⦋b⦌ ⟶ ⦋2⦌} (eα : α = α')
    (eβ : β = β') {h} {h'} : cellValue y α β h = cellValue y α' β' h' := by
  subst eα eβ
  rfl

/-- Values of faces in the first direction. -/
theorem map_fst_cellValue {a a' b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌} (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    {h} {h'} :
    (((diagramCells Z).map θ.op).app (op ⦋b⦌)).app (op ⦋0⦌) (cellValue y α β h) =
      cellValue y (θ ≫ α) β h' :=
  (map_cellValue (h := h) (h' := by rwa [Category.id_comp]) y θ (𝟙 ⦋b⦌)).trans
    (cellValue_congr y rfl (Category.id_comp β))

/-- Values of faces in the second direction. -/
theorem map_snd_cellValue {a b b' : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌} (θ' : ⦋b'⦌ ⟶ ⦋b⦌)
    {h} {h'} :
    (((diagramCells Z).obj (op ⦋a⦌)).map θ'.op).app (op ⦋0⦌) (cellValue y α β h) =
      cellValue y α (θ' ≫ β) h' :=
  (map_cellValue (h := h) (h' := by rwa [Category.id_comp]) y (𝟙 ⦋a⦌) θ').trans
    (cellValue_congr y (Category.id_comp α) rfl)

end CobordismLow.DimensionTwo.DualPart
