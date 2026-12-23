import Canon.DefectTQFT.FRS.SurfaceCut
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.DefectTQFT.RT.Theory
import Canon.TensorCat.Modular
import Mathlib.Data.Real.Sign

/-!
# The gluing maps between the state spaces of doubles

The double of a world sheet `X` is cut twice along the circles over a circle or an interval of `X`.
This gives the double of the cut sheet and some spheres, and the cobordism back to the double of
`X`, with the spheres filled by balls with one arc each, gives a linear map from the state space of
the first double to that of the second.

## Main definitions

* `FurtherTheory.FRSGluing.IsOutwardArcBalls sphere U U' coupon B`: balls with arcs directed
  outwards filling spheres.
* `FurtherTheory.FRSGluing.IsIntervalGluingMap Z Y e D D' g`: the gluing map for an interval.
* `FurtherTheory.FRSGluing.IsCircleGluingMap Z Y e e' D D' g`: the gluing map for a circle.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set TensorCat
open DefectTQFT DefectTQFT.FRS
open DefectTQFT.RoundSphere (S2)
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- `B` fills the surface `H`, whose components are the round spheres `sphere i`, with as many round
balls, in weight `0`: in ball `i` the band over the `z`-axis to the north pole, coloured `U' i`, and
the band to the south pole, coloured `U i`, both directed outwards and framed by `∂y`, start at a
coupon in the plane `y = 0` coloured `coupon i`.

See more: ffrs-tft-construction-rcft p.16
See more: frs-tft-construction-rcft p.23
Convention: `B⁻` with ends having outward normals: orientations are the source's reversed, its `(U, -)`, core out of the ball, is `positive = true`; the coupon is `λ̄` read as `U'ᘁ ⟶ U`; a generalisation to any number of balls and any colours, the source's being `U_k`, `U_k̄`. -/
def IsOutwardArcBalls {H : DecoratedSurface C} {ι : Type} (sphere : ι → S2 → H.surface.carrier)
    (U U' : ι → C) (coupon : ∀ i, (U' i)ᘁ ⟶ U i)
    (B : DecoratedCobordism DecoratedSurface.empty H) : Prop :=
  B.weight = 0 ∧ ∃ Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ),
    (∀ i, IsOpen {x | (Ψ x).1 = i}) ∧ Function.Injective Ψ ∧ range Ψ = univ ×ˢ roundBall ∧
    ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun x => (Ψ x).2) ∧
    B.toBordismB.orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (fun x => (Ψ x).2) ∧
    (∀ i u, Ψ (B.toBordismB.outEnd (sphere i u)) = (i, spacePoint u)) ∧
    B.graph.figure.1 =
      {z | ∃ (i : ι) (b : Bool), ∃ r ∈ Ico (1 / 4 : ℝ) 1, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ),
        ∃ c : ℝ, Ψ z.1 = (i, (0, 0, side b * r)) ∧ z.2.2.2 = (if b then U' i else U i) ∧
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.1 =
            ((0 : ℝ), (0 : ℝ), a * side b) ∧
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.2.1 = ((0 : ℝ), d, c)} ∧
    ∃ δ ∈ Ioo (0 : ℝ) 1, B.graph.figure.2 =
      {w | ∃ i, w.2 = Arrow.mk (coupon i) ∧ IsSameCoupon
        (fun q : unitSquare =>
          (i, (δ * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ), (1 / 4) * (1 - 2 * (q : ℝ × ℝ).2))))
        (Ψ ∘ w.1)}

variable {k : Type v} [Field k] [BraidedCategory C] [Preadditive C] [Linear k C]

/-- The map `v ↦ ĝ (v ⊗ Z(B)(1))` of a twice cut surface, for a filling `B` of the spheres and the
map `ĝ` of the composite of the two cobordisms. -/
def TwiceCut.gluingMap {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d) {E S H : DecoratedSurface C}
    {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}
    (T : TwiceCut E f ε U U' S H) (B : DecoratedCobordism DecoratedSurface.empty H) :
    Z.obj S ⟶ Z.obj E :=
  (ρ_ (Z.obj S)).inv ≫ (Z.obj S ◁ (Z.unit.hom ≫ Z.map B)) ≫ (Z.μ S H).hom ≫
    Z.map T.second.cobordism ≫ Z.map T.first.cobordism

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A}

/-- The point over `x` of the double `D`, on the sheet of the sign of `σ`, in `X × ℝ`. -/
def sheetPoint (D : Double X) (x : X.carrier) (σ : ℝ) : X.carrier × ℝ :=
  (x, Real.sign σ * √(D.height x))

/-- The linear map `g` is the **gluing map** in the theory `Z` for a world sheet `Y` that is `X` cut
along an interval, from the state space of the double `D'` of `Y` to that of the double `D` of `X`.
The strip `f` about the interval gives the annulus of `D` whose point `(x, y, z)` lies over
`f (x, z)`, on the sheet of the sign of `y`.  Cut twice along its circle, with hemispheres coloured
`U` and `U'`, the surface `D` becomes `D'` and one sphere: the hemispheres of `D'` lie over the
half-discs of `Y` in the same way, and what is left of `D` keeps its sheet.  The sphere is filled by
a ball with one arc, whose coupon is dual to `e`, and `g` comes from the cobordism back to `D`.

See more: ffrs-tft-construction-rcft p.17
See more: ffrs-tft-construction-rcft p.16
See more: ffrs-tft-construction-rcft p.13
Convention: `e` is the source's `λ` as `U ≅ U'ᘁ` and the coupon `(dim U)⁻¹ e⁻¹` its dual `λ̄`; `U'` is `k̄` for `U = k`; a generalisation to any colours of non-zero dimension, at dimension `0` the coupon being `0`; the sheet `t > 0` is `[p, or₂]`, as in `Double`; a relation, the choices of cobordisms being harmless by the theorem on factorisation. -/
def IsIntervalGluingMap {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d) {f : ℝ × ℝ → X.carrier}
    {ε : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    (Y : IntervalCut X f ε M N U U' ψ ψ') (e : U ≅ U'ᘁ) (D : Double X) (D' : Double Y.sheet)
    (g : Z.obj D'.surface ⟶ Z.obj D.surface) : Prop :=
  ∃ (F : Unit → S2 → D.surface.surface.carrier) (H : DecoratedSurface C)
    (T : TwiceCut D.surface F ε (fun _ => U) (fun _ => U') D'.surface H)
    (B : DecoratedCobordism DecoratedSurface.empty H),
    (∀ i u, |height u| < ε → let p := spacePoint u
      D.incl (F i u) = sheetPoint D (f (p.1, p.2.2)) p.2.1) ∧
    (∀ i b, ∀ u ∈ polarCap ε b, let p := spacePoint u
      D'.incl (T.cap i b u) = sheetPoint D' (Y.cap b (p.1, p.2.2)) p.2.1) ∧
    (∀ s ∉ equators F, D'.incl (T.rest s) = sheetPoint D' (Y.rest (D.incl s).1) (D.incl s).2) ∧
    IsOutwardArcBalls T.sphere (fun _ => U) (fun _ => U')
      (fun _ => (ribbonScalarDim k θ U)⁻¹ • e.inv) B ∧
    g = T.gluingMap Z B

/-- The coupons of the balls for a cut circle, dual to `e` on the upper and to `e'` on the lower
sheet. -/
def circleCoupon (θ : 𝟭 C ≅ 𝟭 C) {i j i' j' : C} (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) :
    ∀ n : Fin 2, (![i', j'] n)ᘁ ⟶ ![i, j] n
  | 0 => (ribbonScalarDim k θ i)⁻¹ • e.inv
  | 1 => (ribbonScalarDim k θ j)⁻¹ • e'.inv

/-- The linear map `g` is the **gluing map** in the theory `Z` for a world sheet `Y` that is `X` cut
along a circle, from the state space of the double `D'` of `Y` to that of the double `D` of `X`.
The annulus `f` about the circle gives two annuli of `D`: one over `f (x, y, z)` on the upper and one
over `f (x, -y, z)` on the lower sheet.  Cut twice along their circles, with hemispheres coloured
`i`, `i'` and `j`, `j'`, the surface `D` becomes `D'` and two spheres: the hemispheres of `D'` lie
over the caps of `Y` in the same way, and what is left of `D` keeps its sheet.  The spheres are
filled by balls with one arc each, whose coupons are dual to `e` and `e'`, and `g` comes from the
cobordism back to `D`.

See more: ffrs-tft-construction-rcft p.20
See more: ffrs-tft-construction-rcft p.16
See more: ffrs-tft-construction-rcft p.13
Convention: both circles are cut at once, where the source cuts one after the other; `e`, `e'` are the source's `λ` as `i ≅ i'ᘁ`, `j ≅ j'ᘁ`, the coupons `(dim i)⁻¹ e⁻¹`, `(dim j)⁻¹ e'⁻¹` the dual `λ̄`; `i'`, `j'` are `ī`, `j̄`; a generalisation to any colours of non-zero dimension, at dimension `0` the coupon being `0`; the sheet `t > 0` is `[p, or₂]`, as in `Double`; a relation, the choices of cobordisms being harmless by the theorem on factorisation. -/
def IsCircleGluingMap {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d) {f : ℝ × ℝ × ℝ → X.carrier}
    {ε : ℝ} {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
    (Y : CircleCut X f ε i j i' j' φ φ') (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) (D : Double X)
    (D' : Double Y.sheet) (g : Z.obj D'.surface ⟶ Z.obj D.surface) : Prop :=
  ∃ (F : Fin 2 → S2 → D.surface.surface.carrier) (H : DecoratedSurface C)
    (T : TwiceCut D.surface F ε ![i, j] ![i', j'] D'.surface H)
    (B : DecoratedCobordism DecoratedSurface.empty H),
    (∀ u, |height u| < ε → let p := spacePoint u
      D.incl (F 0 u) = sheetPoint D (f p) 1 ∧
      D.incl (F 1 u) = sheetPoint D (f (p.1, -p.2.1, p.2.2)) (-1)) ∧
    (∀ b, ∀ u ∈ polarCap ε b, let p := spacePoint u
      D'.incl (T.cap 0 b u) = sheetPoint D' (Y.cap b p) 1 ∧
      D'.incl (T.cap 1 b u) = sheetPoint D' (Y.cap b (p.1, -p.2.1, p.2.2)) (-1)) ∧
    (∀ s ∉ equators F, D'.incl (T.rest s) = sheetPoint D' (Y.rest (D.incl s).1) (D.incl s).2) ∧
    IsOutwardArcBalls T.sphere ![i, j] ![i', j'] (circleCoupon (k := k) θ e e') B ∧
    g = T.gluingMap Z B

end FurtherTheory.FRSGluing

end
