/-
A CW complex over a space in which every disc with a filling in the space can be filled.
-/
import Canon.Bordism.Higher.StructureGroup.Proofs.Cells.Colimit
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Attaching all cells over a space

For a space `B` there is a Hausdorff CW complex `X` with a map `f : X → B` that is onto on
vertices and in which every sphere in the `k`-skeleton whose image in `B` bounds a disc bounds a
disc over that one: every such pair is the attaching map and the image of a cell.

* `exists_cwComplex_extensions`: this complex.
-/

open Set Metric Function Topology CategoryTheory

namespace CobordismGeneral.StructureGroup

namespace SpaceOver

variable {B : Type} [TopologicalSpace B]

/-- A sphere in a space over `B` with a disc in `B` that its image bounds. -/
def Filling (T : Over (TopCat.of B)) (m : ℕ) : Type :=
  {p : C(sphere (0 : Fin m → ℝ) 1, T.left) × C(closedBall (0 : Fin m → ℝ) 1, B) //
    ∀ s, T.hom (p.1 s) = p.2 ⟨s, sphere_subset_closedBall s.2⟩}

/-- One step: all fillings of dimension `m` are attached as cells. -/
structure Step (T : Over (TopCat.of B)) (m : ℕ) where
  /-- The larger space. -/
  next : Over (TopCat.of B)
  /-- The inclusion. -/
  incl : C(T.left, next.left)
  /-- The attached cells. -/
  cell : Filling T m → C(closedBall (0 : Fin m → ℝ) 1, next.left)
  /-- The cells are attached freely. -/
  attach : IsCellAttachment incl cell
  /-- The boundary of a cell is the sphere of its filling. -/
  boundary : ∀ (p : Filling T m) (s : sphere (0 : Fin m → ℝ) 1),
    cell p ⟨s, sphere_subset_closedBall s.2⟩ = incl (p.1.1 s)
  /-- The map extends the given one. -/
  map_incl : ∀ x, next.hom (incl x) = T.hom x
  /-- The image of a cell is the disc of its filling. -/
  map_cell : ∀ p y, next.hom (cell p y) = p.1.2 y

/-- All fillings of one dimension can be attached. -/
theorem nonempty_step (T : Over (TopCat.of B)) (m : ℕ) : Nonempty (Step T m) := by
  obtain ⟨S', hS', j, Φ, hΦ, hb⟩ := exists_cellAttachment fun p : Filling T m => p.1.1
  obtain ⟨H, hj, hc⟩ := hΦ.exists_desc T.hom.hom (fun p => p.1.2) fun p y c hs => by
    have hy : ‖(y : Fin m → ℝ)‖ = 1 := (mem_closedBall_zero_iff.1 y.2).eq_of_not_lt fun h =>
      hΦ.notMem_range p y h ⟨c, hs⟩
    have e := hΦ.injective (hs.trans (hb p ⟨y, mem_sphere_zero_iff_norm.2 hy⟩))
    exact (congrArg T.hom e).trans (p.2 _)
  exact ⟨⟨Over.mk (TopCat.ofHom (X := S') H), j, Φ, hΦ, hb, hj, hc⟩⟩

variable (B)

/-- The stages: the points of `B` with the discrete topology, then all fillings of dimension
`k + 1` attached to stage `k`. -/
noncomputable def stage : ℕ → Over (TopCat.of B)
  | 0 => Over.mk (Y := TopCat.discrete.obj B) (ConcreteCategory.ofHom
      (X := TopCat.discrete.obj B) (Y := TopCat.of B) ⟨id, continuous_bot⟩)
  | k + 1 => (nonempty_step (stage k) (k + 1)).some.next

/-- The tower of the stages. -/
noncomputable def tower : CellularTower where
  stage k := (stage B k).left
  step k := (nonempty_step (stage B k) (k + 1)).some.incl
  newCell k := Filling (stage B k) (k + 1)
  charMap k := (nonempty_step (stage B k) (k + 1)).some.cell
  attach k := (nonempty_step (stage B k) (k + 1)).some.attach
  discrete := discreteTopology_bot B

end SpaceOver

/-- **A CW complex with all fillings**: over every space `B` there is a Hausdorff CW complex with
a map to `B` that is onto on the vertices and such that a sphere in the `k`-skeleton over the
boundary of a disc in `B` bounds a disc over that disc. -/
theorem exists_cwComplex_extensions (B : Type) [TopologicalSpace B] :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X))
      (f : C(X, B)),
      (∀ b, ∃ x ∈ (RelCWComplex.skeleton (univ : Set X) (0 : ℕ) : Set X), f x = b) ∧
      ∀ (k : ℕ) (a : C(sphere (0 : Fin (k + 1) → ℝ) 1, X))
        (b : C(closedBall (0 : Fin (k + 1) → ℝ) 1, B)),
        range a ⊆ (RelCWComplex.skeleton (univ : Set X) (k : ℕ∞) : Set X) →
        (∀ s, f (a s) = b ⟨s, sphere_subset_closedBall s.2⟩) →
        ∃ A : C(closedBall (0 : Fin (k + 1) → ℝ) 1, X),
          (∀ s : sphere (0 : Fin (k + 1) → ℝ) 1,
              A ⟨s, sphere_subset_closedBall s.2⟩ = a s) ∧
            ∀ y, f (A y) = b y := by
  let T := SpaceOver.tower B
  obtain ⟨f, hf⟩ := T.toTower.exists_desc (fun k => (SpaceOver.stage B k).hom.hom)
    fun k x => (SpaceOver.nonempty_step (SpaceOver.stage B k) (k + 1)).some.map_incl x
  refine ⟨T.Space, inferInstance, inferInstance, T.cwComplex, f, fun b => ⟨T.incl 0 b, ?_,
    (hf 0 b).trans rfl⟩, fun k a b ha hab => ?_⟩
  · rw [T.skeleton_eq_range]
    exact mem_range_self _
  · rw [T.skeleton_eq_range] at ha
    have he := (Tower.isClosedEmbedding_incl T.isClosedEmbedding_step k).isEmbedding
    choose a₀ ha₀ using fun s => ha (mem_range_self s)
    have hc : Continuous a₀ :=
      he.isInducing.continuous_iff.2 (a.continuous.congr fun s => (ha₀ s).symm)
    let p : SpaceOver.Filling (SpaceOver.stage B k) (k + 1) :=
      ⟨(⟨a₀, hc⟩, b), fun s => (hf k _).symm.trans ((congrArg f (ha₀ s)).trans (hab s))⟩
    let d := (SpaceOver.nonempty_step (SpaceOver.stage B k) (k + 1)).some
    refine ⟨(T.incl (k + 1)).comp (d.cell p), fun s => ?_,
      fun y => (hf (k + 1) _).trans (d.map_cell p y)⟩
    exact (congrArg (T.incl (k + 1)) (d.boundary p s)).trans
      ((T.incl_step k _).trans (ha₀ s))

end CobordismGeneral.StructureGroup
