import Canon.DefectTQFT.TrivialRT.PointedData
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Data.Nat.BinaryRec

/-!
# The trivial Reshetikhin–Turaev defect theory

The theory of the modular category of vector spaces assigns to a decorated surface the colimit of
the spaces of its ribbonisations, to a decorated bordism the value of its ribbonisation and to a
ball around a point the state that labels the point.

## Main definitions

* `DefectTQFT.IsTrivialRTTheory Z`: the functor `Z` is this theory.
-/

universe u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace DefectTQFT

open Ribbonisation

/-- The bordism `B` is the ball on its outgoing end `S` around a point with the label `x` and the
sign `ε`: the cone on `S`, with that point as its apex. -/
def IsPointBall {D : DefectData.{u} 3} {S : DefectObj D} (B : DefectBordism (DefectObj.empty D) S)
    (x : D.Label 0) (ε : ℤˣ) : Prop :=
  ∃ a, B.complex.label {a} = some ⟨0, x⟩ ∧ B.complex.orient {a} = ε ∧
    ∀ s : Finset ℕ, s.Nonempty → a ∉ s → B.complex.label (insert a s) = B.complex.label s ∧
      (s ∈ B.complex.faces → ∃ t ∈ S.complex.faces, t.image B.outMap = s)

variable {k : Type u} [Field k]

/-- The surface `S` in the data with points: the one object with its complex. -/
abbrev PointedSurface (S : DefectObj (eulerRTData k)) : Type (u + 1) :=
  {X : DefectObj (trivialRTData k) // X.complex = S.complex.mapLabel pointedLabel}

/-- Framings and basis indices `(μ, a)` of a surface and `(μ', a')` of another one agree along the
map of vertices `f`. -/
def Ribbonisation.AgreeAlong {P P' : Type (u + 1)} {M : StratifiedComplex (trivialRTLabels k P) 1}
    {M' : StratifiedComplex (trivialRTLabels k P') 1} (f : ℕ → ℕ) (μ : EndFraming M)
    (a : EndColouring M) (μ' : EndFraming M') (a' : EndColouring M') : Prop :=
  (∀ (s : SurfaceCell M) (s' : SurfaceCell M'), s'.cell = s.cell.image f →
      (a'.1 s' : ℕ) = a.1 s) ∧
    ∀ (p : LineCell M) (p' : LineCell M'), p'.cell = p.cell.image f →
      (a'.2 p' : ℕ) = a.2 p ∧
        ∀ (t : {t : SurfaceCell M // p.cell ⊆ t.cell})
          (t' : {t : SurfaceCell M' // p'.cell ⊆ t.cell}), t'.1.cell = t.1.cell.image f →
            ((μ' p').number t' : ℕ) = (μ p).number t

/-- The symmetric monoidal functor `Z` is the **trivial Reshetikhin–Turaev defect theory**,
completed by Euler weights and point defects. Its spaces are the colimits of the spaces of the
ribbonisations along the values of the cylinders, and its maps of bordisms without points are those
that the values of the ribbonisations induce: `DefectTQFT.IsTrivialRTTheory.exists_colimit`.

Convention: the trivial theory of p.69 (`C = vect`) with both completions of p.12, Euler weights and points; with weights one and no points it is the source's theory (proved). Points are labelled by states on the spheres around them, one for either sign, like `α`, `ᾱ` on p.79 (for positive points alone on p.26 of carqueville-runkel-schaumann-orbifolds-defect-tqft); all values are fixed up to monoidal isomorphism (proved).

For every triangulated surface and numbering of the sheets at its points, `ι` embeds its space in
that of its ribbonisation, the functions on the basis indices at edges and points, so that

* the image is that of the idempotent of every cylinder;
* the map of a bordism without points is the value of its ribbonisation;
* the product of vectors is that of their functions;
* the ball around a point goes to the state of its label for its sign.

On bordisms without points it agrees with every theory that extends the trivial theory without
points: `DefectTQFT.exists_isTrivialRTTheory`. Two such theories are isomorphic as monoidal
functors: `DefectTQFT.IsTrivialRTTheory.exists_monoidal_iso`.

See more: crs-orbifolds-reshetikhin-turaev p.69
See more: cmrss-reshetikhin-turaev-tqfts p.17
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.26
See more: crs-orbifolds-reshetikhin-turaev p.79
See more: crs-orbifolds-reshetikhin-turaev p.13
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.34
See more: crs-orbifolds-reshetikhin-turaev p.12
See more: crs-orbifolds-reshetikhin-turaev p.14 -/
def IsTrivialRTTheory (Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k) [Z.Braided] : Prop :=
  ∃ ι : ∀ {S : DefectObj (eulerRTData k)} (X : PointedSurface S), EndFraming S.complex →
      Z.obj X.1 →ₗ[k] (EndColouring S.complex → k),
    (∀ {S} (X : PointedSurface S) μ, Function.Injective (ι X μ)) ∧
    (∀ {S} (X : PointedSurface S) μ (W : DefectBordism S S)
      (d : Framing W.complex W.inMap W.outMap μ μ), W.toHom = 𝟙 S →
        LinearMap.range (ι X μ) = LinearMap.range (value d)) ∧
    (∀ {S T} (X : PointedSurface S) (Y : PointedSurface T) μ ν (W : DefectBordism S T)
      (d : Framing W.complex W.inMap W.outMap μ ν) (V : DefectBordism X.1 Y.1),
      V.toPrebordism = .mk (W.complex.mapLabel pointedLabel) W.inMap W.outMap →
        ∀ z, ι Y ν ((Z.map V.toHom).hom z) = value d (ι X μ z)) ∧
    (∀ {S T} (X : PointedSurface S) (Y : PointedSurface T) h μ ν ρ a b c,
      AgreeAlong (M := S.complex) (M' := (S.tensor T).complex) (Nat.bit false) μ a ρ c →
      AgreeAlong (M := T.complex) (M' := (S.tensor T).complex) (Nat.bit true) ν b ρ c →
        ∀ (y : Z.obj X.1) (z : Z.obj Y.1), ι (S := S.tensor T) ⟨X.1.tensor Y.1, h⟩ ρ
          ((Functor.LaxMonoidal.μ Z X.1 Y.1).hom (y ⊗ₜ z)) c = ι X μ y a * ι Y ν z b) ∧
    ∀ (x : SignedPointDefect k) (ε : ℤˣ) {S} (X : PointedSurface S)
      (B : DefectBordism (DefectObj.empty (trivialRTData k)) X.1), IsPointBall B x ε → ∀ hS μ,
        ι X μ ((Functor.LaxMonoidal.ε Z ≫ Z.map B.toHom).hom (1 : k)) = (x.1 ε).state S hS μ

end DefectTQFT
