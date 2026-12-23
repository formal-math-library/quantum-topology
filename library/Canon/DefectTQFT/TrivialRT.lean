import Canon.DefectTQFT.Bord.Category
import Canon.DefectTQFT.TrivialRT.DefectData
import Canon.DefectTQFT.TrivialRT.StateSum
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The trivial Reshetikhin–Turaev defect theory by state sums

When colourings and numberings of two surfaces agree along a map of vertices, and the Euler-completed
trivial Reshetikhin–Turaev theory in the form that its construction uses: its spaces lie in the
spaces of colourings as the images of the state sums of cylinders, and its maps are the state sums.
`DefectTQFT.IsTrivialRTTheory` describes the same functors by ribbon graphs.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe u

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k]

/-- The colourings and markings `(μ, a)` of `M` and `(μ', a')` of `N` agree along the map of
vertices `f`. -/
def AgreeAlong {M N : StratifiedComplex (trivialRTLabel k) 1} (f : ℕ → ℕ) (μ : ObjectMarking M)
    (a : ObjectColouring M) (μ' : ObjectMarking N) (a' : ObjectColouring N) : Prop :=
  (∀ (s : SurfaceCell M) (s' : SurfaceCell N), s'.cell = s.cell.image f →
      (a'.1 s' : ℕ) = a.1 s) ∧
    ∀ (p : LineCell M) (p' : LineCell N), p'.cell = p.cell.image f →
      (a'.2 p' : ℕ) = a.2 p ∧
        ∀ (t : {t : SurfaceCell M // p.cell ⊆ t.cell})
          (t' : {t : SurfaceCell N // p'.cell ⊆ t.cell}), t'.1.cell = t.1.cell.image f →
            ((μ' p').number t' : ℕ) = (μ p).number t

/-- The colouring and marking `(ρ, c)` of a disjoint union restrict to `(μ, a)` on its first and to
`(ν, b)` on its second part. -/
def RestrictsToParts (X Y : DefectObj (trivialRTData k)) (μ : ObjectMarking X.complex)
    (ν : ObjectMarking Y.complex) (ρ : ObjectMarking (X.tensor Y).complex)
    (a : ObjectColouring X.complex) (b : ObjectColouring Y.complex)
    (c : ObjectColouring (X.tensor Y).complex) : Prop :=
  AgreeAlong (2 * ·) μ a ρ c ∧ AgreeAlong (2 * · + 1) ν b ρ c

/-- The functor `Z` is the Euler-completed trivial Reshetikhin–Turaev theory, by state sums: for every
object and every numbering of the sheets at its points its space is embedded in the functions on the
colourings of the object, so that

* the image is that of the state sum of every triangulated cylinder on the object;
* the map of a bordism is the state sum of each of its decorations;
* the unit goes to the function one on the empty colouring, and the product of two objects to
  the product of the functions. -/
def Prebordism.IsTrivialRTTheory (Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k) [Z.Braided] : Prop :=
  ∃ ι : ∀ X : DefectObj (trivialRTData k),
      ObjectMarking X.complex → (Z.obj X →ₗ[k] (ObjectColouring X.complex → k)),
    (∀ X μ, Function.Injective (ι X μ)) ∧
    (∀ (X : DefectObj (trivialRTData k)) (μ : ObjectMarking X.complex) (W : DefectBordism X X)
      (d : Decoration W.complex W.inMap W.outMap μ μ), W.toHom = 𝟙 X →
        LinearMap.range (ι X μ) = LinearMap.range d.stateSumMap) ∧
    (∀ (X Y : DefectObj (trivialRTData k)) (μ : ObjectMarking X.complex)
      (ν : ObjectMarking Y.complex) (W : DefectBordism X Y)
      (d : Decoration W.complex W.inMap W.outMap μ ν) (z : Z.obj X),
        ι Y ν ((Z.map W.toHom).hom z) = d.stateSumMap (ι X μ z)) ∧
    (∀ (m : ObjectMarking (DefectObj.empty (trivialRTData k)).complex) (c),
      ι _ m ((ε Z).hom 1) c = 1) ∧
    ∀ (X Y : DefectObj (trivialRTData k)) (μ : ObjectMarking X.complex)
      (ν : ObjectMarking Y.complex) (ρ : ObjectMarking (X.tensor Y).complex)
      (a : ObjectColouring X.complex) (b : ObjectColouring Y.complex)
      (c : ObjectColouring (X.tensor Y).complex),
      RestrictsToParts X Y μ ν ρ a b c →
      ∀ (y : Z.obj X) (z : Z.obj Y),
        ι (X.tensor Y) ρ ((Functor.LaxMonoidal.μ Z X Y).hom (y ⊗ₜ z)) c = ι X μ y a * ι Y ν z b

end DefectTQFT
