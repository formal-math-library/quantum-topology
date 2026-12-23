/-
Three-dimensional diagrams of a defect theory and their evaluation.
-/
import Canon.Lemmas.DefectTQFT.Gray.SphereTransition

/-!
# Evaluation of 3d diagrams

A 3d diagram for a defect theory `Z` is a progressive diagram in a box whose vertices carry
3-morphisms. Removing a small cube around each vertex leaves a defect bordism from the spheres of
the vertices to the sphere between the bottom and the top of the box; its value on the decorations
is the evaluation of the diagram.

## Main definitions

* `DefectTQFT.Diagram3d Z X X'`: the 3d diagrams from `X` to `X'`.
* `DefectTQFT.Diagram3d.eval`: the 3-morphism to which such a diagram evaluates.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Topology
open scoped TensorProduct

namespace DefectTQFT

universe v u

attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable {D : DefectData.{u} 3}

/-- The disjoint union of a finite family, bracketed from the right. -/
def DefectObj.tensorFamily : ∀ {n : ℕ}, (Fin n → DefectObj D) → DefectObj D
  | 0, _ => .empty D
  | 1, S => S 0
  | _ + 2, S => (S 0).tensor (tensorFamily fun i => S i.succ)

/-- The vertex of the disjoint union of a finite family that comes from the vertex `w` of its
member `i`. -/
def summandVertex : ∀ {n : ℕ}, Fin n → ℕ → ℕ
  | 0, i => i.elim0
  | 1, _ => id
  | _ + 2, i => Fin.cases firstSummand (fun j => secondSummand ∘ summandVertex j) i

/-- The object with the chart `ψ` on the boundary of the unit cube is attached by `m` as the
boundary of the inner cube of the unit cube at the corner `o`: faces go to the same faces, the
whole boundary is covered, and on the horizontal faces and those of the middle coordinate the
lines parallel to the first axis go to such lines. -/
def StratifiedComplex.PictureIso.IsHoleBoundary {S : DefectObj D} {W : StratifiedComplex D.Label 0}
    {B : Set (Fin 3 → ℝ)} {μ ν : (Fin 3 → ℝ) → Mark D.Label}
    {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (φ : W.PictureIso B μ n)
    (ψ : S.complex.PictureIso cubeBoundary ν n') (m : ℕ → ℕ) (o : Fin 3 → ℝ) : Prop :=
  (∀ x, ∃ r, φ.SitsAt m x r ∧ ∀ i, ((ψ.toHomeomorph x).1 i = 0 → r i = o i + 1 / 4) ∧
      ((ψ.toHomeomorph x).1 i = 1 → r i = o i + 3 / 4)) ∧
    (∀ r : Fin 3 → ℝ, (∀ i, r i ∈ Set.Icc (o i + 1 / 4) (o i + 3 / 4)) →
      (∃ i, r i = o i + 1 / 4 ∨ r i = o i + 3 / 4) → ∃ x, φ.SitsAt (M := S) m x r) ∧
    ∀ x x' r r', φ.SitsAt m x r → φ.SitsAt m x' r' →
      ∀ i ∈ ({1, 2} : Finset (Fin 3)),
        ((ψ.toHomeomorph x).1 i = 0 ∨ (ψ.toHomeomorph x).1 i = 1) →
          (∀ j, j ≠ 0 → (ψ.toHomeomorph x').1 j = (ψ.toHomeomorph x).1 j) →
            ∀ j, j ≠ 0 → r' j = r j

variable {A : AdjacencyReading D}

variable {k : Type v} [Field k] {a b : A.data.D3} {f g : SurfaceWord A.data a b}

/-- A 3d diagram for the defect theory `Z` with bottom `X` and top `X'`: a progressive diagram in
a box with finitely many vertices, each the centre of a small cube that holds no other vertex,
with the decorations of a defect bordism on its strata of positive dimension, no stratum of
dimension zero besides the vertices, and at each vertex
a 3-morphism from the 2-morphism on the bottom of its small cube to the one on the top. The box
less the small cubes is a defect bordism from the spheres of the vertices to the sphere of `X` and
`X'`, read through a chart in which the surfaces project regularly to the last two coordinates
and the lines to the last one.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.31
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35

Convention: diagrams are piecewise linear like the bordisms and recorded with the vertices cut out, as cones in the small cubes; the box is scaled so that these have side one half; on a face a string diagram is that of its sequence up to maps keeping faces and lines across the surfaces. -/
structure Diagram3d (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]
    (X X' : StepSequence LineLabel f g) : Type (max u v) where
  /-- The number of vertices. -/
  order : ℕ
  /-- The bulk label in front of each vertex. -/
  front : Fin order → A.data.D3
  /-- The bulk label behind each vertex. -/
  back : Fin order → A.data.D3
  /-- The word at the high end of the middle coordinate of each small cube. -/
  start : ∀ ν, SurfaceWord A.data (front ν) (back ν)
  /-- The word at its low end. -/
  finish : ∀ ν, SurfaceWord A.data (front ν) (back ν)
  /-- The source of each vertex. -/
  bottom : ∀ ν, StepSequence LineLabel (start ν) (finish ν)
  /-- The target of each vertex. -/
  top : ∀ ν, StepSequence LineLabel (start ν) (finish ν)
  /-- The sides of the box. -/
  size : Fin 3 → ℝ
  size_pos : ∀ i, 0 < size i
  /-- The corner of the unit cube in whose middle a vertex lies. -/
  corner : Fin order → Fin 3 → ℝ
  corner_mem : ∀ ν i, 0 ≤ corner ν i ∧ corner ν i + 1 ≤ size i
  pairwise_corner : Pairwise fun ν ν' =>
    ∃ i, corner ν i + 1 ≤ corner ν' i ∨ corner ν' i + 1 ≤ corner ν i
  /-- What is drawn at the points outside the small cubes. -/
  mark : (Fin 3 → ℝ) → Mark D.Label
  no_crease : ∀ q ∈ boxWithHoles size (List.ofFn corner), ∀ x, mark q ≠ .crease x
  no_point : ∀ q ∈ boxWithHoles size (List.ofFn corner), ∀ P σ, mark q ≠ .point P σ
  steady : ∀ q ∈ boxWithHoles size (List.ofFn corner),
    ∀ᶠ r in 𝓝[boxWithHoles size (List.ofFn corner)] q,
      (mark r).stratum = (mark q).stratum → mark r = mark q
  finite_surface : ∀ y z, {q ∈ boxWithHoles size (List.ofFn corner) |
    q 1 = y ∧ q 2 = z ∧ (mark q).stratum.1 = 2}.Finite
  finite_line : ∀ z, {q ∈ boxWithHoles size (List.ofFn corner) |
    q 2 = z ∧ (mark q).stratum.1 = 1}.Finite
  /-- The sphere around each vertex. -/
  sphere : ∀ ν, SphereDiagram LineLabel.glyph (bottom ν) (top ν)
  /-- The sphere on the boundary of the box. -/
  outer : SphereDiagram LineLabel.glyph X X'
  /-- The diagram with the small cubes removed. -/
  cut : DefectBordism (DefectObj.tensorFamily fun ν => (sphere ν).obj) outer.obj
  /-- Its chart on the box less the small cubes. -/
  chart : cut.complex.PictureIso (boxWithHoles size (List.ofFn corner)) mark fun _ => []
  isOuterBoundary : chart.IsOuterBoundary outer.chart cut.outMap size
  isHoleBoundary : ∀ ν, chart.IsHoleBoundary (sphere ν).chart
    (fun w => cut.inMap (summandVertex ν w)) (corner ν)
  /-- The decorations of the vertices. -/
  deco : ∀ ν, threeMorphisms LineLabel.glyph Z (bottom ν) (top ν)

variable (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]

/-- The product of a family of vectors in the value of `Z` on the disjoint union. -/
def tensorVector : ∀ {n : ℕ} (S : Fin n → DefectObj D), (∀ i, Z.obj (S i)) →
    Z.obj (DefectObj.tensorFamily S)
  | 0, _, _ => ε Z (1 : k)
  | 1, _, x => x 0
  | _ + 2, S, x => μ Z (S 0) (DefectObj.tensorFamily fun i => S i.succ)
      (x 0 ⊗ₜ[k] tensorVector (fun i => S i.succ) fun i => x i.succ)

variable {Z}

/-- The evaluation of a 3d diagram: the value of `Z` on the bordism that is left when the small
cubes are removed, applied to the product of the decorations of the vertices read on the spheres
around them, as a 3-morphism from the bottom to the top.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35 -/
def Diagram3d.eval {X X' : StepSequence LineLabel f g} (Γ : Diagram3d Z X X') :
    threeMorphisms LineLabel.glyph Z X X' :=
  threeMorphisms.extend Γ.outer (Z.map Γ.cut.toHom
    (tensorVector Z (fun ν => (Γ.sphere ν).obj) fun ν => (Γ.deco ν).1 (Γ.sphere ν)))

end DefectTQFT

end
