/-
Glued values of cut sheets do not depend on the cuts, the doubles and the gluing cobordisms.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleLift
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluedValues
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.Main
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.Transport
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalLift

/-!
# Uniqueness of glued values

Two choices of a cut sheet with its double, caps and gluing cobordism differ by a lift which
carries caps to caps and commutes with the gluing maps.  Its operator carries correlator to
correlator, and the second gluing cobordism read through it is diffeomorphic to the first, so the
glued values agree.

## Main results

* `DefectTQFT.FRS.IsCircleValue.eq`, `DefectTQFT.FRS.IsIntervalValue.eq`: uniqueness.
-/

open CategoryTheory DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {Z : RTTheory k θ d} {Xd : Double X}
  (hW : ∀ (W : WorldSheet k A) (Wd : Double W), ∃! x, IsCorrelator Z Wd x)

include hW

/-- Two gluing cobordisms over surfaces related by a lift give the same glued value. -/
theorem map_eq_map_of_lift {Y Y' : WorldSheet k A} {Yd : Double Y} {Yd' : Double Y'}
    {g₀ : WorldSheet.Iso Y Y'}
    {g : Yd.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Yd'.surface.surface.carrier}
    (hg : Yd.IsLift Yd' g₀ g)
    (hr : MappingCylinder.SameRays (MarkedPoint.map g '' Yd.surface.marks) Yd'.surface.marks)
    {P : ArcPairs Yd.surface} {P' : ArcPairs Yd'.surface}
    {glue : Yd.surface.surface.carrier → Xd.surface.surface.carrier}
    {glue' : Yd'.surface.surface.carrier → Xd.surface.surface.carrier} (hn : P.num = P'.num)
    (hcap : ∀ l b, ∀ p ∈ hemisphere b, g (P.cap l b p) = P'.cap (Fin.cast hn l) b p)
    (hcoupon : ∀ l, Arrow.mk (P'.coupon (Fin.cast hn l)) = Arrow.mk (P.coupon l))
    (hglue : Set.EqOn (glue' ∘ g) glue P.openCapsᶜ)
    {N : DecoratedCobordism Yd.surface Xd.surface} {N' : DecoratedCobordism Yd'.surface Xd.surface}
    (hN : IsFoldedCobordism P glue N) (hN' : IsFoldedCobordism P' glue' N')
    {y : Z.obj Yd.surface} {y' : Z.obj Yd'.surface} (hy : IsCorrelator Z Yd y)
    (hy' : IsCorrelator Z Yd' y') : Z.map N y = Z.map N' y' := by
  obtain ⟨B, hB, rfl⟩ := exists_operator_eq Z.isGraphTQFT.1 hg hr (hW _ Yd') hy hy'
  have hT := hN'.exists_transport hg.preserves (Double.comap_lagrangian hg) hr hn hcap hcoupon
    hglue
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((Z.isGraphTQFT.1.map_congr _ _ (hN.isDiffeomorphic hT)).trans
      (MappingCylinder.map_relabelIn_rayIso Z.isGraphTQFT.1 hg.preserves
        (Double.comap_lagrangian hg) hr hB N'))) y

/-- **Glued values on a circle are unique.** -/
theorem IsCircleValue.eq {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} (hf : IsCircleCollar X f r)
    {i j i' j' : C} {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ} {φ : bulkFields k A i j}
    {φ' : bulkFields k A i' j'} {w w' : Z.obj Xd.surface}
    (h : IsCircleValue Z Xd f r e e' φ φ' w) (h' : IsCircleValue Z Xd f r e e' φ φ' w') :
    w = w' := by
  obtain ⟨Y, Yd, P, glue, N, y, hH, hN, hy, rfl⟩ := h
  obtain ⟨Y', Yd', P', glue', N', y', hH', hN', hy', rfl⟩ := h'
  obtain ⟨g₀, g, hn, hg, hcap, hcoupon, hglue, hr⟩ := CircleCut.exists_lift hf hH hH' hN hN'
  exact map_eq_map_of_lift hW hg hr hn hcap hcoupon hglue hN hN' hy hy'

/-- **Glued values on an interval are unique.** -/
theorem IsIntervalValue.eq {f : ℝ × ℝ → X.carrier} {r : ℝ} {M M' : Mod C A}
    (hf : IsIntervalCollar X f r M M') {U U' : C} {e : U ≅ U'ᘁ} {ψ : boundaryFields k M M' U}
    {ψ' : boundaryFields k M' M U'} {w w' : Z.obj Xd.surface}
    (h : IsIntervalValue Z Xd f r e ψ ψ' w) (h' : IsIntervalValue Z Xd f r e ψ ψ' w') :
    w = w' := by
  obtain ⟨Y, Yd, P, glue, N, y, hH, hN, hy, rfl⟩ := h
  obtain ⟨Y', Yd', P', glue', N', y', hH', hN', hy', rfl⟩ := h'
  obtain ⟨g₀, g, hn, hg, hcap, hcoupon, hglue, hr⟩ := IntervalCut.exists_lift hf hH hH' hN hN'
  exact map_eq_map_of_lift hW hg hr hn hcap hcoupon hglue hN hN' hy hy'

end DefectTQFT.FRS

end
