/-
Bar-Natan's relations on the 1-labelled facets of foams between ladders.
-/
import Canon.BarNatan.DottedCobordism
import Canon.FoamCategories.Sl2.FoamTwoCategory
import Canon.Lemmas.FoamCategories.Sl2.FoamCalculus

/-!
# Bar-Natan's relations for foams between ladders

The edges of a ladder run upwards, so it has no closed curves labelled `1`, and closed surfaces and
necks labelled `1` are not among the elementary foams. They are adjoined here: closed dotted
surfaces in every region, and dotted surfaces with the boundary of a sheet labelled `1` in place of
the sheet. Bar-Natan's relations are imposed on them, beside the relations of foams between ladders.

* `FoamCat.Sl2.Place.relations`: Bar-Natan's relations for the dotted surfaces at one place.
* `FoamCat.Sl2.surfaceIdeal`: what vanishes by all relations of foams with dotted surfaces.
* `FoamCat.Sl2.SatisfiesBarNatan E`: all these relations hold for the equality `E` of composable
  combinations of foams between ladders.
-/

open BarNatan PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- The sphere with three dots, a surface over the empty curve. -/
def threeDottedSphere : Σ (k : ℕ) (O : Smoothing k), DottedCobordism O O :=
  ⟨0, ⟨![], by decide, by decide, by decide, Fin 0⟩, (DottedCobordism.id _).addClosed 0 3⟩

/-- The sheet over an arc, with one dot. -/
def dottedSheet : Σ (k : ℕ) (O : Smoothing k), DottedCobordism O O :=
  ⟨2, ⟨![1, 0], by decide, by decide, by decide, Fin 0⟩,
    { DottedCobordism.id _ with dots := fun _ => 1, dots_congr := fun _ _ _ => rfl }⟩

/-- The elementary foams from a ladder to itself: the parameter in a region, and a dot on a sheet
labelled `1`, over an upright or a rung. Each marks a place for dotted surfaces labelled `1`: in the
region they are closed, and on the sheet they have the boundary of the sheet. -/
abbrev Place (m : ℕ) : Type := {g : Gen m // g.dom = g.cod}

namespace Place

variable (p : Place m)

/-- The elementary foam at a place as a dotted surface from a curve to itself. -/
def shape : Σ (k : ℕ) (O : Smoothing k), DottedCobordism O O :=
  match p.1.1.2 with
  | ⟨_, _, .param⟩ => threeDottedSphere
  | _ => dottedSheet

/-- The curve at the bottom and at the top of the surfaces at a place. -/
abbrev curve : Smoothing p.shape.1 := p.shape.2.1

/-- The dotted surfaces at a place. -/
abbrev Surface : Type := DottedCobordism p.curve p.curve

end Place

/-- The elementary foams of ladders, and the dotted surfaces labelled `1` at their places. -/
abbrev SurfaceGen (m : ℕ) : Type := Gen m ⊕ Σ p : Place m, p.Surface

/-- The elementary foam between the same ladders: the foam itself, or that at the place of the
surface. -/
def SurfaceGen.gen : SurfaceGen m → Gen m := Sum.elim id fun s => s.1.1

/-- The combinations of diagrams of elementary foams and dotted surfaces. -/
abbrev SurfaceCell (m : ℕ) : Type := PreCell ℤ (Rung m) (SurfaceGen m)

/-- A combination of foams between ladders as one of foams with dotted surfaces. -/
def ladderFoam : Cell m →ₐ[ℤ] SurfaceCell m :=
  FreeAlgebra.lift ℤ fun l => FreeAlgebra.ι ℤ (l.1, Sum.inl l.2.1, l.2.2)

/-- The foam that is the dotted surface `C` at the place `p`. -/
def Place.foam (p : Place m) (C : p.Surface) : SurfaceCell m :=
  FreeAlgebra.ι ℤ ([], Sum.inr ⟨p, C⟩, [])

/-- The relations of the dotted surfaces at the place `p`; each member `ρ` stands for `ρ = 0`.

* The plain surface is the identity foam, and surfaces are composed by gluing.
* The elementary foam at the place is the surface `Place.shape`.
* A sphere is `0`, and a sphere with one dot is `1`.
* A surface with two dots on one component is `0`, so also the parameter.
* A neck is the sum of the two ways of cutting it with a dot on one side of the cut. -/
def Place.relations (p : Place m) : Set (SurfaceCell m) :=
  {ρ | ρ = p.foam (.id _) - 1 ∨
    (∃ C D, ρ = p.foam C * p.foam D - p.foam (C.comp D)) ∨
    ρ = p.foam p.shape.2.2 - ladderFoam (FreeAlgebra.ι ℤ ([], p.1, [])) ∨
    (∃ C : p.Surface, ρ = p.foam (C.addClosed 0 0)) ∨
    (∃ C : p.Surface, ρ = p.foam (C.addClosed 0 1) - p.foam C) ∨
    (∃ C : p.Surface, ((∃ q, 1 < C.dots q) ∨ ∃ c ∈ C.closed, 1 < c.2) ∧ ρ = p.foam C) ∨
    ∃ D, ρ = p.foam ((DottedCobordism.neck p.curve).comp D) -
      (p.foam ((DottedCobordism.caps p.curve ![1, 0]).comp D) +
        p.foam ((DottedCobordism.caps p.curve ![0, 1]).comp D))}

/-- The combinations of foams with dotted surfaces, from the ladder `u` to the ladder `v` over `x`,
that vanish by the relations of foams between ladders, on facets labelled `1` and `2`, and by those
of the dotted surfaces. -/
abbrev surfaceIdeal (x : Option (Labels m)) (u v : List (Rung m)) : Submodule ℤ (SurfaceCell m) :=
  ideal ℤ Rung.act (·.gen.reg) (·.gen.dom) (·.gen.cod)
    (fun x u v => {ρ | (∃ σ ∈ relations x u v, ρ = ladderFoam σ) ∨
      ∃ p : Place m, x = p.1.reg ∧ u = p.1.dom ∧ v = p.1.cod ∧ ρ ∈ p.relations}) x u v

/-- An equality `E x u v` of the combinations of composable foams from the ladder `u` to the ladder
`v` over `x` satisfies the relations of `sl_2` foams with parameter `0`: it holds wherever foams
with parameter `0` are equal (`FurtherTheory.BarNatan.satisfiesBarNatan_iff`).

On facets labelled `1` these relations are Bar-Natan's: in regions and at uprights the adjoined
dotted surfaces obey those of his category and no others
(`FurtherTheory.BarNatan.sum_foam_mem_iff`).  Imposed together with them are the relations of foams
between ladders, which also involve facets labelled `2`. Whatever follows from both for foams
between ladders holds for `E`.

See more: lqr-khovanov-homology-skew p.48
See more: lqr-khovanov-homology-skew p.50
See more: lqr-khovanov-homology-skew p.160
Convention: closed surfaces and necks labelled `1`, which no ladder sweeps, are adjoined; facets labelled `2` obey the relations of foams between ladders; with parameter `0` two dots are `0`. That is the case of p. 160; pp. 48, 50 leave two dots on a facet labelled `1` a free parameter. -/
def SatisfiesBarNatan
    (E : ∀ (x : Option (Labels m)) (u v : List (Rung m)),
      foamCells x u v → foamCells x u v → Prop) : Prop :=
  ∀ (x : Option (Labels m)) (u v : List (Rung m)) (ρ σ : foamCells x u v),
    ladderFoam (ρ.1 - σ.1) ∈ surfaceIdeal x u v → E x u v ρ σ

end FoamCat.Sl2

end
