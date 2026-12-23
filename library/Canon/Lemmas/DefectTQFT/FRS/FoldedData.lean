import Canon.DefectTQFT.FRS.Cut
import Canon.DefectTQFT.FRS.Double
import Canon.Lemmas.DefectTQFT.FRS.ArcPairs
import Canon.TensorCat.Modular
import Mathlib.Data.Real.Sign

/-!
# The hemispheres in the double of a cut world sheet

Cutting a world sheet along a circle puts two pairs of hemispheres in its double, one on each sheet;
cutting along an interval puts in one pair.  At these pairs the cylinder over the double is folded.

## Main definitions

* `DefectTQFT.FRS.CircleCut.IsFoldedData`: the hemispheres over a cut circle.
* `DefectTQFT.FRS.IntervalCut.IsFoldedData`: the hemispheres over a cut interval.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DGGPR
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A}

/-- The hemispheres `P` of the double of a sheet cut along a circle lie over the caps of the cut:
the pair `0` on the upper sheet and the pair `1` on the lower sheet, over the reflections in
`y = 0`, with the coupons `(dim i)⁻¹ e⁻¹` and `(dim j)⁻¹ e'⁻¹`.  Off them the map `glue` to the
double of `X` is continuous and keeps the point of `X` and the sheet. -/
def CircleCut.IsFoldedData {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {i j i' j' : C}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
    (Y : CircleCut X f ε i j i' j' φ φ') (θ : 𝟭 C ≅ 𝟭 C) (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ)
    (D : Double X) (D' : Double Y.sheet) (P : ArcPairs D'.surface)
    (glue : D'.surface.surface.carrier → D.surface.surface.carrier) : Prop :=
  ∃ h : P.num = 2,
    (∀ b, ∀ p ∈ hemisphere b,
      D'.incl (P.cap (Fin.cast h.symm 0) b p) =
        (Y.cap b p, Real.sqrt (D'.height (Y.cap b p))) ∧
      D'.incl (P.cap (Fin.cast h.symm 1) b p) =
        (Y.cap b (p.1, -p.2.1, p.2.2), -Real.sqrt (D'.height (Y.cap b (p.1, -p.2.1, p.2.2))))) ∧
    Arrow.mk (P.coupon (Fin.cast h.symm 0)) =
      Arrow.mk ((TensorCat.ribbonScalarDim k θ i)⁻¹ • e.inv) ∧
    Arrow.mk (P.coupon (Fin.cast h.symm 1)) =
      Arrow.mk ((TensorCat.ribbonScalarDim k θ j)⁻¹ • e'.inv) ∧
    ContinuousOn glue P.openCapsᶜ ∧
    ∀ s ∉ P.openCaps, ∀ x ∉ f '' equator, (D'.incl s).1 = Y.rest x →
      (D.incl (glue s)).1 = x ∧
        SignType.sign (D.incl (glue s)).2 = SignType.sign (D'.incl s).2

/-- The hemispheres `P` of the double of a sheet cut along an interval are one pair, whose point
`(x, y, z)` lies over the point `(x, z)` of the half-discs of the cut, on the sheet of the sign of
`y`, with the coupon `(dim U)⁻¹ e⁻¹`.  Off them the map `glue` to the double of `X` is continuous
and keeps the point of `X` and the sheet. -/
def IntervalCut.IsFoldedData {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A} {U U' : C}
    {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    (Y : IntervalCut X f ε M N U U' ψ ψ') (θ : 𝟭 C ≅ 𝟭 C) (e : U ≅ U'ᘁ)
    (D : Double X) (D' : Double Y.sheet) (P : ArcPairs D'.surface)
    (glue : D'.surface.surface.carrier → D.surface.surface.carrier) : Prop :=
  ∃ h : P.num = 1,
    (∀ b, ∀ p ∈ hemisphere b,
      D'.incl (P.cap (Fin.cast h.symm 0) b p) =
        (Y.cap b (p.1, p.2.2), Real.sign p.2.1 * Real.sqrt (D'.height (Y.cap b (p.1, p.2.2))))) ∧
    Arrow.mk (P.coupon (Fin.cast h.symm 0)) =
      Arrow.mk ((TensorCat.ribbonScalarDim k θ U)⁻¹ • e.inv) ∧
    ContinuousOn glue P.openCapsᶜ ∧
    ∀ s ∉ P.openCaps, ∀ x ∉ f '' chord, (D'.incl s).1 = Y.rest x →
      (D.incl (glue s)).1 = x ∧
        SignType.sign (D.incl (glue s)).2 = SignType.sign (D'.incl s).2

end DefectTQFT.FRS

end
