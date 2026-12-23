/-
Foams with ribbon graphs of bimodules with crossings.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.FurtherTheorems.GeneralisedOrbifolds.Calculus
import Canon.FurtherTheorems.GeneralisedOrbifolds.PointLabel

/-!
# Foams with ribbon graphs

A special orbifold datum `A` turns a surface with punctures and a bordism with a ribbon graph, both
coloured by the category `C_A` of bimodules with crossings, into a surface and a bordism with foams.
The surface is triangulated so that every puncture is the point dual to a triangle.  The foam of the
bordism is dual to a triangulation, and its ribbon graph is drawn on the foam, beside the lines.
The ribbonisation of the foam is a ribbon graph coloured by `C`.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.Skeleton S`: the skeleta of a surface with punctures.
* `FurtherTheorems.GeneralisedOrbifolds.Skeleton.surface`: the points of a skeleton as punctures.
* `FurtherTheorems.GeneralisedOrbifolds.IsRibbonDiagram θ' L M t m γ a`: the foam dual to the
  triangulation `t`, with the labels `m`, `γ` and `a`, is a ribbon diagram of the bordism `M`.
* `FurtherTheorems.GeneralisedOrbifolds.IsFoamification θ' L M t Γ`: the foam of a bordism with its
  ribbon graph, ribbonised.
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR MonoidalCategory

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Bimodule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R R' S S' M N : C} [MonObj R]
  [MonObj R'] [MonObj S] [MonObj S']

/-- The bimodule `M ⊗ N` with the left action on `M` and the right action on `N`. -/
def outerBimodule (P : BimoduleStructure R R' M) (Q : BimoduleStructure S S' N) :
    BimoduleStructure R S' (M ⊗ N) where
  actLeft := actFirstLeft P.actLeft N
  actRight := actSecondRight Q.actRight M
  one_actLeft := by
    rw [actFirstLeft, associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.one_actLeft]
    monoidal
  mul_actLeft := by
    rw [actFirstLeft, associator_inv_naturality_left_assoc, ← comp_whiskerRight, P.mul_actLeft]
    monoidal
  actRight_one := by
    rw [actSecondRight, associator_naturality_right_assoc, ← whiskerLeft_comp, Q.actRight_one]
    monoidal
  actRight_mul := by
    rw [actSecondRight, associator_naturality_right_assoc, ← whiskerLeft_comp, Q.actRight_mul]
    monoidal
  actLeft_actRight := by
    rw [actFirstLeft, actSecondRight]
    calc _ = 𝟙 _ ⊗≫ (P.actLeft ▷ (N ⊗ S') ≫ M ◁ Q.actRight) := by monoidal
      _ = 𝟙 _ ⊗≫ ((R ⊗ M) ◁ Q.actRight ≫ P.actLeft ▷ N) := by rw [whisker_exchange]
      _ = _ := by monoidal

end Bimodule

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- The line `T` with the strand `x` on its left, which may be missing, as the label of one line.
The disc on the left acts on the strand, if there is one, and those on the right act on `T`. -/
def lineLabel (x : Option D.CrossingObject) : D.LineLabel where
  fst := lineWith x
  snd := match x with
    | none => D.bimodule
    | some X => outerBimodule X.bimodule D.bimodule

/-- An `A`-coloured **skeleton** of a surface `S` with punctures coloured by `C_A`: the dual of an
ordered triangulation of `S`, where every puncture is the point dual to a triangle, with its sign
and framing.

See more: cmrss-reshetikhin-turaev-tqfts p.21; cmrss-reshetikhin-turaev-tqfts p.22
Convention: only duals of ordered triangulations; a puncture lies at the point dual to a triangle, not beside it on an `A`-line: the two are drawn as one. -/
structure Skeleton (S : DecoratedSurface D.CrossingObject) where
  /-- The triangulation. -/
  triangulation : OrderedTriangulation S.surface
  /-- The colour of the puncture at the point dual to a triangle, if there is one. -/
  puncture : triangulation.toTriangulation.Simplex 2 → Option D.CrossingObject
  /-- These are the punctures of `S`. -/
  marks_eq : S.marks = {p | ∃ F, ∃ X ∈ puncture F, p = dualPuncture triangulation F X}

/-- The surface `S` with the punctures, coloured by `C`, that the skeleton `G` gives to it: the
points dual to the triangles, of the colour `T` or, at a puncture `X` of `S`, of the colour `X ⊗ T`.
The lines of the skeleton, which have no points, are left out. -/
def Skeleton.surface {S : DecoratedSurface D.CrossingObject} (G : Skeleton S) :
    DecoratedSurface C where
  toExtendedSurface := S.toExtendedSurface
  marks := Set.range fun F => dualPuncture G.triangulation F (lineWith (G.puncture F))
  finite_marks := Set.finite_range _
  injOn_pt := by
    rintro _ ⟨F, rfl⟩ _ ⟨F', rfl⟩ h
    rw [triangleLine_zero_injective h]

variable [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] (θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject)
  (L : (CrossingObject.forget D).LaxMonoidal) {S S' : DecoratedSurface D.CrossingObject}

/-- The foam dual to the triangulation `t` is an **`A`-coloured ribbon diagram** of the bordism `M`
with its ribbon graph, which is coloured by `C_A` with its canonical ribbon structure.  The discs of
the foam have the label `A` and points with the labels `γ`, its lines have the labels `m` and its
other points the labels `a`.

The graph is drawn on the foam: up to graphical calculus it has a strand `x F` beside the line dual
to every triangle `F`, or none, and a coupon at the point dual to every tetrahedron.  The line has
the label `T`, with the strand beside it, and the point the label `α` or `ᾱ`, with the coupon and
with the crossings `τ` and `τ̄` of its strands and the lines.  The discs have the points `ψ²`, and
half-discs `ψ`.

Strands have the direction of their lines: one of the colour `X` against it is drawn as one of the
dual colour `Xᘁ` along it.

See more: cmrss-reshetikhin-turaev-tqfts p.21
Convention: the skeleton is the dual of an ordered triangulation; strands run only beside its lines, one at most, and meet in one coupon, maybe an identity, at each point; they cross lines only there; the graph is moved onto the skeleton by graphical calculus, not by isotopy alone; the labels near a point are composed to one; the points `φ` of the 3-strata are a factor, `volumeFactor`. -/
def IsRibbonDiagram {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
    (M : DecoratedCobordism S S') (t : BordismTriangulation M.toBordismB τ τ')
    (m : t.toTriangulation.Simplex 2 → D.LineLabel) (γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A))
    (a : t.toTriangulation.Simplex 3 → Arrow C) : Prop :=
  D.IsCanonicalStructure θ' L ∧
  ∃ (R : CobordismGraph (S := S) (S' := S') M.toBordismB)
    (line : Fin R.diagram.graph.ribbons ↪ t.toTriangulation.Simplex 2)
    (point : Fin R.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
    (x : t.toTriangulation.Simplex 2 → Option D.CrossingObject),
    IsEqualInCalculus k θ' M ⟨M.toBordismB, R, M.weight⟩ ∧ IsAlongDual t R line point ∧
    (∀ ρ, x (line ρ) = some (R.diagram.colouring.ribbon ρ)) ∧ (∀ F ∉ Set.range line, x F = none) ∧
    (∀ F, m F = lineLabel (x F)) ∧ (∀ e, γ e = D.discLabel t e) ∧
    ∀ c, IsPointLabel L (t.sign (point c)) (fun i => x ((point c).face i))
      (Arrow.mk (R.diagram.colouring.coupon c)) (a (point c))

/-- The ribbon graph `Γ` is a ribbonisation of the **foamification** `F(M, 𝒯)` of the bordism `M`
with its `C_A`-coloured ribbon graph.  Here `𝒯 = (m, γ, a)` is an `A`-coloured ribbon diagram of
`M`, on the foam dual to the triangulation `t`, between skeleta of the ends of `M`.

See more: cmrss-reshetikhin-turaev-tqfts p.22; cmrss-reshetikhin-turaev-tqfts p.21; cmrss-reshetikhin-turaev-tqfts p.17
Convention: a strand and the line beside it are drawn as one ribbon `X ⊗ T`, the labels near a point as one coupon, which holds the projector onto `X ⊗_A T`; the points `φ` of the 3-strata are a factor, `volumeFactor`. -/
def IsFoamification {G : Skeleton S} {G' : Skeleton S'} (M : DecoratedCobordism S S')
    (t : BordismTriangulation M.toBordismB G.triangulation G'.triangulation)
    (Γ : CobordismGraph (S := G.surface) (S' := G'.surface) M.toBordismB) : Prop :=
  ∃ (m : t.toTriangulation.Simplex 2 → D.LineLabel) (γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A))
    (a : t.toTriangulation.Simplex 3 → Arrow C),
    IsRibbonDiagram θ' L M t m γ a ∧ D.IsRibbonisation t m γ a Γ

end FurtherTheorems.GeneralisedOrbifolds

end
