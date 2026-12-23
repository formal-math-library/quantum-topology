/-
The Khovanov bracket of a drawn tangle diagram, with embedded cobordisms.
-/
import Canon.BarNatan.Bracket.EmbeddedCob3Local
import Canon.BarNatan.TangleAct
import Canon.Lemmas.BarNatan.ArcDrawing.CrossingStack
import Canon.Lemmas.BarNatan.CubeComplex

/-!
# The Khovanov bracket of a drawn tangle diagram

If a tangle diagram is drawn in the disc, then its smoothings are curves in the disc, and the edges
of its cube are embedded surfaces in the cylinder over the disc. The square faces of the cube
commute, since distant saddles may be moved up and down by an isotopy.

## Main definitions

* `RefinedNotions.TanglePicture T p`: the pictures of the tangle diagram `T`.
* `RefinedNotions.drawnBracket`: the Khovanov bracket of a drawn tangle diagram.
-/

open CategoryTheory Set BarNatan BarNatan.EmbeddedCob3

noncomputable section

namespace RefinedNotions

namespace ArcPicture

variable {n k : ℕ} {p : Fin k → ℂ} (P : ArcPicture (fun _ : Fin n => 4) p) (oddOver : Fin n → Bool)

/-- The smoothing of a picture in a state. -/
def smoothing (σ : Fin n → Bool) : BarNatan.EmbeddedCob3 (range p) :=
  of (P.curve fun c => crossingCurve (oddOver c) (σ c))
    (P.isSmoothing_curve fun c => isSmoothing_crossingCurve (oddOver c) (σ c))

/-- The surface between two smoothings of a picture, with saddles at the crossings where the states
differ. -/
def cobordism (σ σ' : Fin n → Bool) : P.smoothing oddOver σ ⟶ P.smoothing oddOver σ' :=
  homMk (P.surface fun c => crossingSurface (oddOver c) (σ c) (σ' c))
    (P.isCobordism_surface fun c => isCobordism_crossingSurface (oddOver c) (σ c) (σ' c))
    (P.isVertical_surface
      (fun c => (isCobordism_crossingSurface (oddOver c) (σ c) (σ' c)).2.2.2.1)
      fun c => isVertical_crossingSurface (oddOver c) (σ c) (σ' c))

/-- The crossings may change one after the other. -/
theorem cobordism_comp {σ τ υ : Fin n → Bool} (h : ∀ c, τ c = σ c ∨ τ c = υ c) :
    P.cobordism oddOver σ τ ≫ P.cobordism oddOver τ υ = P.cobordism oddOver σ υ :=
  Quotient.sound (P.boundaryIsotopic_stack_crossingSurface oddOver h)

/-- **The square faces of the cube of a picture commute.** -/
theorem isCommCube_cobordism :
    IsCommCube fun σ τ => EmbeddedCob3l.homMk (P.cobordism oddOver σ τ) := by
  have key : ∀ {σ τ υ : Fin n → Bool}, IsCubeEdge σ τ → IsCubeEdge τ υ →
      ∀ c, τ c = σ c ∨ τ c = υ c := fun {σ τ υ} h h' c => by
    have h1 := h.1 c
    have h2 := h'.1 c
    cases hσ : σ c <;> cases hτ : τ c <;> simp_all
  intro σ τ τ' υ h₁ h₂ h₁' h₂'
  rw [EmbeddedCob3l.homMk_comp, EmbeddedCob3l.homMk_comp, P.cobordism_comp oddOver (key h₁ h₂),
    P.cobordism_comp oddOver (key h₁' h₂')]

end ArcPicture

/-- The **pictures of the tangle diagram** `T` in the unit disc with the end points `p`. A picture
shows the strands outside small discs around the crossings.

See more: bar-natan-tangles-cobordisms p.22
Convention: a tangle diagram is a class of pictures up to planar isotopy; these are the pictures themselves. Which strand passes over at a crossing is not a part of the picture but of `T`. -/
abbrev TanglePicture {s : List Bool} (T : OrientedTangleDiagram s) (p : Fin s.length → ℂ) : Type :=
  PictureOf (.mk T.toTangleDiagram.outside) p

/-- The **Khovanov bracket of a drawn tangle diagram** `T`, a formal complex over the additive
closure of `Cob³/l(∂T)`. The tangle diagram is drawn as in the picture `P`.

* The chain object in degree `r - n₋`, where `n₋` is the number of negative crossings, is the formal
  direct sum of the smoothings in which `r` crossings are smoothed by their `1`-smoothing. They are
  curves in the disc, listed in the order `so`.
* The differential consists of the edges of the cube: embedded surfaces with a saddle at one
  crossing, vertical elsewhere, with the signs of `BarNatan.cubeSign` for the order `lo` of the
  crossings.

See more: bar-natan-tangles-cobordisms p.10
See more: bar-natan-tangles-cobordisms p.11
See more: bar-natan-tangles-cobordisms p.12
Convention: the complex is regarded over the category modulo the local relations, and it depends on the picture `P` and on the orders `lo` of the crossings and `so` of the states. -/
def drawnBracket {s : List Bool} (T : OrientedTangleDiagram s) {p : Fin s.length → ℂ}
    (P : TanglePicture T p) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Kom (Mat_ (EmbeddedCob3l (range p))) :=
  ⟨cubeComplex _ (P.isCommCube_cobordism T.oddOver) lo so T.numNegative,
    finiteLength_cubeComplex _ _ lo so T.numNegative⟩

end RefinedNotions
