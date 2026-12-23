/-
Model balls read in the coordinates of five vertices.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.ModelBall

/-!
# Model balls on five vertices

The tetrahedra of a system of a model ball may be faces of the simplex on five vertices, named by
the vertex that each misses, so that two points of the system are one exactly when they have the
same five coordinates.  Two such systems, like the two sides of a bistellar move, then have the
same coordinates on their common frontier.

## Main definitions

* `DefectTQFT.ModelBall.point`: the five coordinates of a point of a tetrahedron.
* `DefectTQFT.ModelBall.FiveCoordinates`: model balls on five vertices.

## Main results

* `DefectTQFT.ModelBall.FiveCoordinates.exists_embedding`: maps of the tetrahedra with the same
  identifications give an embedding of the ball.
* `DefectTQFT.ModelBall.FiveCoordinates.exists_coord`: the coordinates on the ball.
-/

open Set Function CategoryTheory MonoidalCategory Topology

noncomputable section

universe v u

namespace DefectTQFT.ModelBall

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {n : ℕ}

/-- The five coordinates of a point of the tetrahedron that misses the vertex `l`. -/
def point (l : Fin 5) (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 5) :=
  stdSimplex.map l.succAbove y

theorem continuous_point (l : Fin 5) : Continuous (point l) :=
  stdSimplex.continuous_map _

/-- The systems of a model ball are sets of faces of the simplex on five vertices, the tetrahedron
`t` missing the vertex `missing i t`: in a system equal points have equal coordinates and
conversely, on the frontier this holds between the systems, and the frontier is where one of the
vertices that no tetrahedron misses has coordinate zero. -/
structure FiveCoordinates (M : ModelBall C ι n)
    (missing : ∀ i, Fin (M.system i).card ↪ Fin 5) : Prop where
  cell_eq_iff : ∀ i t t' y y', (M.system i).cell t y = (M.system i).cell t' y' ↔
    point (missing i t) y = point (missing i t') y'
  point_eq_of_frontier : ∀ i i' t t' y y', (M.system i).cell t y = (M.system i').cell t' y' →
    ((M.system i).cell t y : ℝ × ℝ × ℝ) ∈ frontier M.space →
    point (missing i t) y = point (missing i' t') y'
  mem_frontier_iff : ∀ i t y, ((M.system i).cell t y : ℝ × ℝ × ℝ) ∈ frontier M.space ↔
    ∃ l, l ∉ range (missing i) ∧ point (missing i t) y l = 0

namespace FiveCoordinates

variable {M : ModelBall C ι n} {missing : ∀ i, Fin (M.system i).card ↪ Fin 5}
  (h : M.FiveCoordinates missing)

include h in
/-- **Maps of the tetrahedra of one system with the identifications of the five coordinates give
an embedding of the ball.** -/
theorem exists_embedding {W : Type*} [TopologicalSpace W] (i : ι)
    (f : Fin (M.system i).card → C(stdSimplex ℝ (Fin 4), W))
    (hf : ∀ t t' y y', f t y = f t' y' ↔ point (missing i t) y = point (missing i t') y') :
    ∃ E : C(M.space, W), Function.Injective E ∧ ∀ t y, E ((M.system i).cell t y) = f t y := by
  have : CompactSpace M.space := isCompact_iff_compactSpace.1 M.isCompact_space
  let q : C((Σ _ : Fin (M.system i).card, stdSimplex ℝ (Fin 4)), M.space) :=
    ⟨fun z => (M.system i).cell z.1 z.2, continuous_sigma fun t => ((M.system i).cell t).continuous⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous (fun x => by
    obtain ⟨t, y, hy⟩ := (M.system i).cell_surjective x
    exact ⟨⟨t, y⟩, hy⟩) q.continuous
  let F : C((Σ _ : Fin (M.system i).card, stdSimplex ℝ (Fin 4)), W) :=
    ⟨fun z => f z.1 z.2, continuous_sigma fun t => (f t).continuous⟩
  have hF : FactorsThrough F q := fun z z' e =>
    (hf _ _ _ _).2 ((h.cell_eq_iff i _ _ _ _).1 e)
  have hE : ∀ t y, hq.lift F hF ((M.system i).cell t y) = f t y := fun t y =>
    DFunLike.congr_fun (hq.lift_comp F hF) ⟨t, y⟩
  refine ⟨hq.lift F hF, fun x x' e => ?_, hE⟩
  obtain ⟨t, y, rfl⟩ := (M.system i).cell_surjective x
  obtain ⟨t', y', rfl⟩ := (M.system i).cell_surjective x'
  rw [hE, hE] at e
  exact (h.cell_eq_iff i _ _ _ _).2 ((hf _ _ _ _).1 e)

include h in
/-- **The five coordinates on the ball.** -/
theorem exists_coord (i : ι) : ∃ c : C(M.space, stdSimplex ℝ (Fin 5)), Function.Injective c ∧
    ∀ t y, c ((M.system i).cell t y) = point (missing i t) y :=
  h.exists_embedding i (fun t => ⟨point (missing i t), continuous_point _⟩) fun _ _ _ _ => Iff.rfl

end FiveCoordinates

end DefectTQFT.ModelBall

end
