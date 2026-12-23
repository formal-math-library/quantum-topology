/-
The cylinders between the spheres of two diagrams.
-/
import Canon.DefectTQFT.Gray.ThreeMorphisms
import Canon.Lemmas.DefectTQFT.Gray.Realise.PicturedCylinder

/-!
# Cylinders between representing spheres

Any two surfaces that represent the sphere between `X` and `X'` are joined by exactly one cylinder,
the transfer that keeps the places on the sphere. So a vector on one of them extends to one family
of compatible vectors.

## Main definitions

* `DefectTQFT.SphereDiagram.transition`: the cylinder.
* `DefectTQFT.threeMorphisms.extend`: the 3-morphism through a vector.

## Main results

* `DefectTQFT.SphereDiagram.exists_isTransition`: there is a cylinder.
* `DefectTQFT.SphereDiagram.isTransition_iff`: it is the transfer that keeps the places.
* `DefectTQFT.SphereDiagram.IsTransition.unique`: there is only one.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT

universe v u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {a b : A.data.D3} {f g : SurfaceWord A.data a b}

namespace SphereDiagram

variable {X X' : StepSequence G f g} {r r' r'' : SphereDiagram glyph X X'} {t t' : r.obj ⟶ r'.obj}

/-- The generators of a sphere are drawn as lines or turns. -/
theorem isLineOrTurn (r : SphereDiagram glyph X X') : glyph.IsLineOrTurn :=
  Glyph.IsLineOrFold.isLineOrTurn r.isLineOrFold

/-- Any two representing spheres are joined by a cylinder. -/
theorem exists_isTransition (r r' : SphereDiagram glyph X X') :
    ∃ t : r.obj ⟶ r'.obj, r.IsTransition r' t := by
  obtain ⟨C, φ, hin, hout⟩ := exists_picturedCylinder r.isLineOrFold r.chart r'.chart
  exact ⟨_, C, φ, hin, hout, rfl⟩

/-- A cylinder is the transfer between its two spheres. -/
theorem IsTransition.isSphereTransfer (h : r.IsTransition r' t) :
    IsSphereTransfer (sphereMark glyph X X') (fun x => (r.chart.toHomeomorph x).1)
      (fun x => (r'.chart.toHomeomorph x).1) t := by
  obtain ⟨C, φ, hin, hout, rfl⟩ := h
  exact isSphereTransfer_picturedCylinder r.isLineOrFold hin hout

/-- There is only one transfer between two representing spheres. -/
theorem sphereTransfer_unique
    (h : IsSphereTransfer (sphereMark glyph X X') (fun x => (r.chart.toHomeomorph x).1)
      (fun x => (r'.chart.toHomeomorph x).1) t)
    (h' : IsSphereTransfer (sphereMark glyph X X') (fun x => (r.chart.toHomeomorph x).1)
      (fun x => (r'.chart.toHomeomorph x).1) t') : t = t' := by
  obtain ⟨_, _, _, _, hn, hb⟩ := exists_isNormal_id_sphere r.isLineOrTurn X X' r.chart
  exact IsSphereTransfer.unique h h' hn hb

/-- The cylinders are the transfers. -/
theorem isTransition_iff : r.IsTransition r' t ↔
    IsSphereTransfer (sphereMark glyph X X') (fun x => (r.chart.toHomeomorph x).1)
      (fun x => (r'.chart.toHomeomorph x).1) t := by
  refine ⟨fun h => h.isSphereTransfer, fun h => ?_⟩
  obtain ⟨u, hu⟩ := r.exists_isTransition r'
  rwa [sphereTransfer_unique h hu.isSphereTransfer]

/-- There is only one cylinder between two representing spheres. -/
theorem IsTransition.unique (h : r.IsTransition r' t) (h' : r.IsTransition r' t') : t = t' :=
  sphereTransfer_unique h.isSphereTransfer h'.isSphereTransfer

/-- The identity is the cylinder of a representing sphere with itself. -/
theorem isTransition_id (r : SphereDiagram glyph X X') : r.IsTransition r (𝟙 r.obj) :=
  isTransition_iff.2 (IsSphereTransfer.refl _ _)

/-- Cylinders compose. -/
theorem IsTransition.trans {t' : r'.obj ⟶ r''.obj} (h : r.IsTransition r' t)
    (h' : r'.IsTransition r'' t') : r.IsTransition r'' (t ≫ t') :=
  isTransition_iff.2 (h.isSphereTransfer.trans h'.isSphereTransfer)

/-- The cylinder between two representing spheres. -/
def transition (r r' : SphereDiagram glyph X X') : r.obj ⟶ r'.obj :=
  (r.exists_isTransition r').choose

/-- The chosen cylinder is one. -/
theorem isTransition_transition (r r' : SphereDiagram glyph X X') :
    r.IsTransition r' (r.transition r') :=
  (r.exists_isTransition r').choose_spec

/-- The chosen cylinder is every cylinder. -/
theorem IsTransition.eq_transition (h : r.IsTransition r' t) : t = r.transition r' :=
  h.unique (r.isTransition_transition r')

end SphereDiagram

/-- The representing sphere that a presentation of lines chooses. -/
abbrev Presentation.sphereDiagram (P : Presentation (LineLabel.glyph (A := A)))
    (X X' : StepSequence LineLabel f g) : SphereDiagram LineLabel.glyph X X' :=
  ⟨P.sphere X X', P.sphereChart X X', LineLabel.isLineOrFold_glyph⟩

/-- The family through a vector on one representing sphere. -/
def threeMorphisms.extend {k : Type v} [Field k] {Z : DefectObj D ⥤ ModuleCat.{v} k} [Z.Braided]
    {X X' : StepSequence G f g} (r : SphereDiagram glyph X X') (v : Z.obj r.obj) :
    threeMorphisms glyph Z X X' :=
  ⟨fun r' => Z.map (r.transition r') v, fun r' r'' t ht => by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ((r.isTransition_transition r').trans ht).eq_transition]⟩

end DefectTQFT

end
