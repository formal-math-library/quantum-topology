/-
The spaces of 3-morphisms of a defect theory.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.DefectTQFT.Gray.Presentation
import Canon.DefectTQFT.Gray.SphereDiagram
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The 3-morphisms of the Gray category of a defect theory

Let `X` and `X'` be parallel 2-morphisms of `T'_Z`. Every choice of representing diagrams with
equal side faces gives a defect sphere, drawn on the boundary of the unit cube with `X` at the
bottom and `X'` at the top. Any two such spheres are joined by one cylinder, so the values of the
theory on them form a system of isomorphisms, and a 3-morphism is a compatible family of vectors,
one for each sphere.

## Main definitions

* `DefectTQFT.SphereDiagram.IsTransition`: the cylinders between two spheres.
* `DefectTQFT.threeMorphisms glyph Z X X'`: the space of 3-morphisms from `X` to `X'`.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT

universe v u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {a b : A.data.D3} {f g : SurfaceWord A.data a b} {k : Type v} [Field k]

/-- The morphism `t` is the cylinder `S² × [0,1]` between two spheres `r` and `r'` of `X` and `X'`
that an isotopy of their diagrams sweeps out: the cube less its inner cube, with `r` around the
inner cube and `r'` on the boundary. Each point is marked like the nearest point of the inner cube,
on whose boundary the diagrams of `X` and `X'` are drawn. -/
def SphereDiagram.IsTransition {glyph : Glyph A G} {X X' : StepSequence G f g}
    (r r' : SphereDiagram glyph X X') (t : r.obj ⟶ r'.obj) : Prop :=
  ∃ (C : DefectBordism r.obj r'.obj)
    (φ : C.complex.PictureIso (boxWithHoles ![1, 1, 1] [0]) (cellMark glyph X X') fun _ => []),
    φ.FillsHole r.chart C.inMap 0 ∧ φ.IsOuterBoundary r'.chart C.outMap ![1, 1, 1] ∧ t = C.toHom

/-- The space of 3-morphisms from `X` to `X'` in the Gray category of the defect theory `Z`: the
limit of the vector spaces `Z(S)` over all representing spheres `S` of the two 2-morphisms along
the isomorphisms `Z(C)` of the cylinders `C` between them
(`DefectTQFT.threeMorphisms.existsUnique_lift`), that is, the families of vectors, one for each
sphere, that every such isomorphism carries to one another. The 2-morphisms are parallel, from the
word `f` to the word `g`, and as there is just one cylinder between two spheres a family is
determined by any of its members (`DefectTQFT.threeMorphisms.bijective_apply`), so the space is also
the colimit (`DefectTQFT.threeMorphisms.existsUnique_desc`).

See more: standard textbooks
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.33
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.32

Convention: a representing pair of diagrams is a surface with a piecewise linear chart on the standard picture of the two; the round sphere is the cube's boundary by radial projection, oriented as boundary; 2-morphisms are step sequences recording classes; `glyph` draws lines for `T'`, lines and folds for `T`. Here `T'` is drawn with `LineLabel.glyph` (p.39). -/
def threeMorphisms (glyph : Glyph A G) (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]
    (X X' : StepSequence G f g) : Submodule k (∀ r : SphereDiagram glyph X X', Z.obj r.obj) where
  carrier := {φ | ∀ (r r' : SphereDiagram glyph X X') (t : r.obj ⟶ r'.obj),
    r.IsTransition r' t → Z.map t (φ r) = φ r'}
  add_mem' {φ ψ} hφ hψ r r' t ht := by
    simp only [Pi.add_apply, map_add, hφ r r' t ht, hψ r r' t ht]
  zero_mem' r r' t _ := by simp only [Pi.zero_apply, map_zero]
  smul_mem' x φ hφ r r' t ht := by simp only [Pi.smul_apply, map_smul, hφ r r' t ht]

end DefectTQFT

end
