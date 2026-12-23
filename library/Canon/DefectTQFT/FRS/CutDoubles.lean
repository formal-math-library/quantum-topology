import Canon.DefectTQFT.FRS.Double
import Canon.FurtherNotions.SurfaceGluing.CutTwice
import Mathlib.Data.Real.Sign

/-!
# Doubles that are cut twice

The double of a world sheet is cut twice, along the two circles over a circle of the sheet or along
the one over an interval.  This gives the double of the cut sheet and a sphere for each circle,
which is filled by a ball.  These are the data of the gluing homomorphisms, from the state space of
the double of the cut sheet to that of the double of the sheet.

## Main definitions

* `DefectTQFT.FRS.CircleCut.IsHandleData`: these data for a sheet cut along a circle.
* `DefectTQFT.FRS.IntervalCut.IsHandleData`: these data for a sheet cut along an interval.
-/

open CategoryTheory MonoidalCategory MonObj DGGPR
open DefectTQFT.RoundSheets (spacePoint)
open FurtherNotions.SurfaceGluing

noncomputable section

universe w v u

namespace Supplements

/-- The morphism `λ̄` on the coupon of the ball `i` of a filling. -/
def fillingCoupon {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {E S : DecoratedSurface C} {ι : Type} {ε : ℝ} {U U' : ι → C}
    {P : DefectTQFT.FRS.CapPairs (E := E) (ε := ε) (U := U) (U' := U') S} (B : P.Filling k θ)
    (i : ι) : 𝟙_ C ⟶ U i ⊗ U' i :=
  copairing k θ (B.pairing i)

end Supplements

open Supplements

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A}

/-- The point of the double `D` over the point `x` of `X`, on the sheet of the sign of `σ`. -/
def Double.over (D : Double X) (x : X.carrier) (σ : ℝ) : X.carrier × ℝ :=
  (x, Real.sign σ * √(D.height x))

/-- The data of the **gluing homomorphism** for a sheet `X` that is cut along a circle.  The double
`D` of `X`, cut twice along both circles over this circle, is the double `D'` of the cut sheet
beside two spheres, and `B` fills these by balls.
* The circles are `f (x, y, z)` on the upper and `f (x, -y, z)` on the lower sheet of `D`.
* What is left of `D`, and the new hemispheres, lie in `D'` over what is left of `X` and over the
  caps of the cut, on the same sheets.
* The coupons of the balls are the morphisms `λ̄` dual to `e` and `e'`: their inverses divided by
  the dimension, and `0` where the dimension is `0`, which the source excludes.

See more: ffrs-tft-construction-rcft p.20
See more: ffrs-tft-construction-rcft p.16
See more: ffrs-tft-construction-rcft p.14
See more: ffrs-tft-construction-rcft p.13
Convention: the map is the value of `IsGluingCobordism P B`; `P` is `Y_ij ≅ X̂'_ij ⊔ H⁻ ⊔ H⁻`, both cuts at once; `B` is `B⁻ ⊗ B⁻` with the fixed `λ` as `e`, `e'`; `λ̄` is `λ⁻¹` over the dimension, `0` if that is `0`; any labels, `C`, `θ`: in the source `i'`, `j'` are dual to the simple `i`, `j`, `C` modular. -/
def CircleCut.IsHandleData {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {i j i' j' : C}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
    (Y : CircleCut X f ε i j i' j' φ φ') (θ : 𝟭 C ≅ 𝟭 C) (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ)
    (D : Double X) (D' : Double Y.sheet)
    (P : CapPairs (E := D.surface) (ε := ε) (U := ![i, j]) (U' := ![i', j']) D'.surface)
    (B : P.Filling k θ) : Prop :=
  (∀ u, spacePoint u ∈ equatorialAnnulus ε → let p := spacePoint u
    D.incl (P.circle 0 u) = D.over (f p) 1 ∧
    D.incl (P.circle 1 u) = D.over (f (p.1, -p.2.1, p.2.2)) (-1)) ∧
  (∀ b, ∀ u ∈ polarCap ε b, let p := spacePoint u
    D'.incl (P.cap 0 b u) = D'.over (Y.cap b p) 1 ∧
    D'.incl (P.cap 1 b u) = D'.over (Y.cap b (p.1, -p.2.1, p.2.2)) (-1)) ∧
  (∀ s ∉ equators P.circle,
    D'.incl (P.rest s) = D'.over (Y.rest (D.incl s).1) (D.incl s).2) ∧
  fillingCoupon B 0 = copairing k θ e ∧ fillingCoupon B 1 = copairing k θ e'

/-- The data of the **gluing homomorphism** for a sheet `X` that is cut along an interval.  The
double `D` of `X`, cut twice along the circle over this interval, is the double `D'` of the cut
sheet beside a sphere, and `B` fills this by a ball.
* The circle has `(x, y, z)` over `f (x, z)`, on the sheet of `D` of the sign of `y`.
* What is left of `D`, and the new hemispheres, lie in `D'` over what is left of `X` and over the
  half-discs of the cut, on the same sheets.
* The coupon of the ball is the morphism `λ̄` dual to `e`: its inverse divided by the dimension, and
  `0` where the dimension is `0`, which the source excludes.

See more: ffrs-tft-construction-rcft p.17
See more: ffrs-tft-construction-rcft p.16
See more: ffrs-tft-construction-rcft p.14
See more: ffrs-tft-construction-rcft p.13
Convention: the map is the value of `IsGluingCobordism P B`; `P` is the canonical `Γ̂(X̂) ≅ X̂'_k ⊔ H⁻`; `B` is `B⁻` with the fixed `λ` as `e`; `λ̄` is `λ⁻¹` over the dimension, `0` if that is `0`; any labels, `C`, `θ`: in the source `U'` is dual to the simple `U`, and `C` is modular with twist `θ`. -/
def IntervalCut.IsHandleData {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A} {U U' : C}
    {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    (Y : IntervalCut X f ε M N U U' ψ ψ') (θ : 𝟭 C ≅ 𝟭 C) (e : U ≅ U'ᘁ)
    (D : Double X) (D' : Double Y.sheet)
    (P : CapPairs (E := D.surface) (ε := ε) (U := fun _ : Unit => U) (U' := fun _ => U') D'.surface)
    (B : P.Filling k θ) : Prop :=
  (∀ i u, spacePoint u ∈ equatorialAnnulus ε → let p := spacePoint u
    D.incl (P.circle i u) = D.over (f (p.1, p.2.2)) p.2.1) ∧
  (∀ i b, ∀ u ∈ polarCap ε b, let p := spacePoint u
    D'.incl (P.cap i b u) = D'.over (Y.cap b (p.1, p.2.2)) p.2.1) ∧
  (∀ s ∉ equators P.circle,
    D'.incl (P.rest s) = D'.over (Y.rest (D.incl s).1) (D.incl s).2) ∧
  ∀ i, fillingCoupon B i = copairing k θ e

end DefectTQFT.FRS

end
