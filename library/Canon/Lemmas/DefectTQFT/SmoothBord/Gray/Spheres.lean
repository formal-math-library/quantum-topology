/-
Spheres and balls with smooth strata that are drawn by diagrams.
-/
import Canon.DefectTQFT.Gray.DualPresentation
import Canon.DefectTQFT.Gray.ThreeMorphisms
import Canon.Lemmas.DefectTQFT.SmoothBord.Equivalence

/-!
# Spheres and balls with smooth strata

Two parallel 2-morphisms `X` and `X'` of the Gray category of a defect theory are drawn on the
bottom and on the top of a cube.  A surface with decorated smooth strata represents the sphere
`S_{X,X'}` when a homeomorphism carries it to the boundary of this cube.  A theory on the category
of decorated manifolds with smooth strata has a value on each of these surfaces, and the 3-morphisms
from `X` to `X'` are the compatible families of vectors.  They are composed along balls with smooth
strata.

## Main definitions

* `DefectTQFT.SmoothSphere F glyph X X'`: the surfaces that represent the sphere.
* `DefectTQFT.SmoothSphere.IsTransition`: the cylinders between two of them.
* `DefectTQFT.SmoothSphere.IsBall`, `DefectTQFT.SmoothSphere.IsBallWithHoles`,
  `DefectTQFT.SmoothSphere.IsStraighteningBall`: the balls of the operations.
* `DefectTQFT.smoothThreeMorphisms glyph Z X X'`: the space of 3-morphisms from `X` to `X'`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace DefectTQFT

open StratifiedComplex

universe v u

variable {D : DefectData.{u} 3} (F : (adjacencyLevel.{u} 3).Maps D.Label) {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {a b a₁ b₁ a₂ b₂ : A.data.D3} {f g : SurfaceWord A.data a b} {f₁ g₁ : SurfaceWord A.data a₁ b₁}
  {f₂ g₂ : SurfaceWord A.data a₂ b₂}

/-- A sphere `S_{X,X'}` with smooth strata, for parallel sequences `X` and `X'`: a closed surface
with decorated smooth strata and a homeomorphism onto the boundary of the unit cube that carries the
strata, their labels and their orientations to those of the drawing with `X` on the bottom, `X'` on
the top and their common side faces on the rest.  The drawing is given by any of its
triangulations. -/
structure SmoothSphere (glyph : Glyph A G) (X X' : StepSequence G f g) where
  /-- The decorated surface. -/
  surface : DecoratedClosed F
  /-- Its homeomorphism onto the boundary of the cube. -/
  chart : surface.carrier ≃ₜ cubeBoundary
  exists_drawing : ∃ r : SphereDiagram glyph X X', IsLabelledTriangulation r.obj.complex
    surface.strat surface.label (r.chart.toHomeomorph.trans chart.symm)

variable {F}

namespace SmoothSphere

variable {glyph : Glyph A G} {X X' : StepSequence G f g} {Y Y' : StepSequence G f₁ g₁}
  {W W' : StepSequence G f₂ g₂}

/-- The triangulated drawings of a sphere with smooth strata. -/
def Drawing (S : SmoothSphere F glyph X X') : Type u :=
  {r : SphereDiagram glyph X X' // IsLabelledTriangulation r.obj.complex S.surface.strat
    S.surface.label (r.chart.toHomeomorph.trans S.chart.symm)}

/-- A drawing triangulates the sphere. -/
def Drawing.mark {S : SmoothSphere F glyph X X'} (r : S.Drawing) :
    Triangulation r.1.obj S.surface :=
  ⟨_, r.2⟩

/-- The morphism `h` is the cylinder `S² × [0,1]` between two spheres with smooth strata that an
isotopy of their diagrams sweeps out: it is triangulated by such a cylinder between two drawings. -/
def IsTransition (S S' : SmoothSphere F glyph X X') (h : S.surface ⟶ S'.surface) : Prop :=
  ∃ (r : S.Drawing) (r' : S'.Drawing) (t : r.1.obj ⟶ r'.1.obj),
    r.1.IsTransition r'.1 t ∧ Triangulates r.mark r'.mark t h

/-- The morphism `h` is the ball with the marks `μ` on the box of the given size and with the sphere
`S` on its boundary: it is triangulated by such a ball that bounds a drawing of the sphere. -/
def IsBall (S : SmoothSphere F glyph X X') (μ : (Fin 3 → ℝ) → Mark D.Label) (size : Fin 3 → ℝ)
    (h : 𝟙_ (DecoratedClosed F) ⟶ S.surface) : Prop :=
  ∃ (r : S.Drawing) (V : DefectBordism (DefectObj.empty D) r.1.obj),
    V.IsBall μ size r.1.chart ∧ Triangulates (Triangulation.empty D F) r.mark V.toHom h

/-- The morphism `h` is the ball with the marks `μ` on the box of the given size, from which the
inner cubes at the corners `o` and `o'` are removed, with the sphere `T` on the boundary of the box
and the spheres `R` and `S` around the holes: it is triangulated by such a ball between drawings of
the spheres. -/
def IsBallWithHoles (T : SmoothSphere F glyph W W') (μ : (Fin 3 → ℝ) → Mark D.Label)
    (size : Fin 3 → ℝ) (R : SmoothSphere F glyph X X') (o : Fin 3 → ℝ)
    (S : SmoothSphere F glyph Y Y') (o' : Fin 3 → ℝ) (h : R.surface ⊗ S.surface ⟶ T.surface) :
    Prop :=
  ∃ (r : R.Drawing) (s : S.Drawing) (t : T.Drawing)
    (V : DefectBordism (r.1.obj.tensor s.1.obj) t.1.obj),
    V.IsBallWithHoles μ size t.1.chart r.1.chart o s.1.chart o' ∧
      Triangulates (r.mark.tensor s.mark) t.mark V.toHom h

/-- The morphism `h` is the ball of the triangulator of the word `f`, in which the Z of `f` on the
boundary is pulled straight: it is triangulated by such a ball that bounds a drawing of the
sphere. -/
def IsStraighteningBall {f : SurfaceWord A.data a b}
    (S : SmoothSphere F FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f))
    (h : 𝟙_ (DecoratedClosed F) ⟶ S.surface) : Prop :=
  ∃ (r : S.Drawing) (V : DefectBordism (DefectObj.empty D) r.1.obj),
    V.IsStraighteningBall f r.1.chart ∧ Triangulates (Triangulation.empty D F) r.mark V.toHom h

end SmoothSphere

/-- The space of 3-morphisms from `X` to `X'` for a theory `Z` on decorated manifolds with smooth
strata: the limit of the vector spaces `Z(S)` over all spheres `S` with smooth strata between `X`
and `X'` along the isomorphisms `Z(C)` of the cylinders `C` between them. -/
def smoothThreeMorphisms {k : Type v} [Field k] (glyph : Glyph A G)
    (Z : DecoratedClosed F ⥤ ModuleCat.{v} k) (X X' : StepSequence G f g) :
    Submodule k (∀ S : SmoothSphere F glyph X X', Z.obj S.surface) where
  carrier := {φ | ∀ (S S' : SmoothSphere F glyph X X') (h : S.surface ⟶ S'.surface),
    S.IsTransition S' h → Z.map h (φ S) = φ S'}
  add_mem' {φ ψ} hφ hψ S S' h hh := by
    simp only [Pi.add_apply, map_add, hφ S S' h hh, hψ S S' h hh]
  zero_mem' S S' h _ := by simp only [Pi.zero_apply, map_zero]
  smul_mem' x φ hφ S S' h hh := by simp only [Pi.smul_apply, map_smul, hφ S S' h hh]

end DefectTQFT

end
