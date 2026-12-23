/-
The class of a simple closed curve in the two skein algebras of a surface.
-/
import Canon.Bridge.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Skein.ChebyshevFrobenius
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# The skein of a simple closed curve in the two thickenings

A simple closed curve of a surface lifts to a framed knot of `F × (0, 1)` at height `1/2` with the
vertical framing.  In `F × ℝ` it becomes the annulus of vertical segments over the curve, so the
comparison of the skein algebras takes the skein of a curve to its class
`Skein.curveClass`.

## Main results

* `Skein.OtherBridge.thickeningClass_flatLift`: the class of the flat lift.
* `Skein.OtherBridge.algEquivOfThickens_skein`: the skein of a curve goes to the class of the
  curve.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [T2Space F] [BoundarylessManifold I F]

omit [T2Space F] [TopologicalSpace F] in
/-- A band and the band with the opposite width sweep out the same set. -/
theorem bandSet_thinBand_neg {n : ℕ} (w : ℝ) (b : Fin n → ℝ × ℝ → F × ℝ) :
    bandSet (thinBand (-w) b) = bandSet (thinBand w b) := by
  ext x
  constructor <;>
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, -t, by rwa [abs_neg], by simp [thinBand_apply]⟩

omit [FiniteDimensional ℝ E] [BoundarylessManifold I F] in
/-- The class of a germ is unchanged when its width is scaled by a non-zero factor. -/
theorem germClass_thinBand_of_ne_zero {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandGerm (I.prod 𝓘(ℝ)) b) {c : ℝ} (hc : c ≠ 0) :
    germClass (I := I.prod 𝓘(ℝ)) (thinBand c b) = germClass b := by
  rcases hc.lt_or_gt with h | h
  · rw [germClass_eq_of_bandSet (IsBandGerm.thinBand hb hc)
      (IsBandGerm.thinBand hb (neg_ne_zero.2 hc)) fun w _ => ?_,
      germClass_thinBand hb (neg_pos.2 h)]
    rw [thinBand_thinBand, thinBand_thinBand, neg_mul, bandSet_thinBand_neg]
  · exact germClass_thinBand hb h

/-- The flat lift of a simple closed curve, carried to `F × ℝ` and thickened along its framing, is
the annulus of vertical segments over the curve. -/
theorem thickeningClass_flatLift (γ : Canon.SimpleClosedCurve I F) :
    thickeningClass γ.flatLift = Quotient.mk _
      (FramedLink.ofSet (I.prod 𝓘(ℝ)) (γ.range ×ˢ Icc (-1 : ℝ) 1)) := by
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ.toFun t ≠ 0 := fun t h0 =>
    γ.immersion t (by rw [h0]; rfl)
  obtain ⟨hv, hK⟩ := isBandFamily_verticalBand_standard γ.contMDiff_toFun γ.periodic himm
    γ.injective_mod fun t => BoundarylessManifold.isInteriorPoint
  set v : Fin 1 → ℝ × ℝ → F × ℝ := fun _ => verticalBand γ.toFun (fun _ => 0) 1
  set c : ℝ := mfderiv 𝓘(ℝ) 𝓘(ℝ) lineHeight Canon.middleHeight (1 : ℝ)
  have hline : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) lineHeight Canon.middleHeight :=
    contMDiff_lineHeight.mdifferentiableAt (by simp)
  have hfr : ∀ x : F, mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
      (fromThickening : F × Canon.openUnitInterval → F × ℝ) (x, Canon.middleHeight)
      (((0 : E), (1 : ℝ)) : E × ℝ) = (((0 : E), c) : E × ℝ) := by
    intro x
    show mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id lineHeight) (x, Canon.middleHeight)
      (((0 : E), (1 : ℝ)) : E × ℝ) = _
    rw [mfderiv_prodMap mdifferentiableAt_id hline, mfderiv_id]
    rfl
  have hc0 : c ≠ 0 := by
    intro h
    have hz : mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ))
        (fromThickening : F × Canon.openUnitInterval → F × ℝ) (γ.toFun 0, Canon.middleHeight)
        (((0 : E), (1 : ℝ)) : E × ℝ) = 0 := by
      rw [hfr, h]
      rfl
    have h1 := injective_mfderiv_fromThickening (I := I) (γ.toFun 0, Canon.middleHeight)
      (hz.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd h1 : (1 : ℝ) = 0)
  have hgerm := IsBandGerm.thinBand hv.isBandGerm hc0
  have hb : IsGermOf (γ.flatLift.map contMDiff_fromThickening fromThickening_injective
      (injective_mfderiv_fromThickening (I := I))) (thinBand c v) := by
    refine ⟨hgerm, fun i t => (tangentMap_core_eq_iff _ i t _).2 ⟨?_, ?_⟩⟩
    · show (γ.toFun t, (0 : ℝ) + 1 * (0 + c * 0)) = (γ.toFun t, lineHeight Canon.middleHeight)
      simp [lineHeight, Canon.middleHeight]
      norm_num
    · show mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (thinBand c v i) (t, 0) ((0 : ℝ), (1 : ℝ)) =
        mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) fromThickening (γ.toFun t, Canon.middleHeight)
          (((0 : E), (1 : ℝ)) : E × ℝ)
      rw [hfr]
      have heq : thinBand c v i = fun p : ℝ × ℝ => (γ.toFun p.1, c * p.2) :=
        funext fun p => by simp [thinBand, v, widthAffine]
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => γ.toFun p.1) (t, 0) :=
        (γ.contMDiff_toFun.comp contDiff_fst.contMDiff).mdifferentiableAt (by simp)
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => c * p.2) (t, 0)
          (c • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
        (hasFDerivAt_snd.const_mul c).hasMFDerivAt
      have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => γ.toFun p.1) (t, 0)
          ((0 : ℝ), (1 : ℝ)) = 0 := by
        have := (γ.contMDiff_toFun.mdifferentiableAt (by simp) :
          MDifferentiableAt 𝓘(ℝ, ℝ) I γ.toFun t).hasMFDerivAt.comp ((t, 0) : ℝ × ℝ)
            (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ)))).hasMFDerivAt
        rw [show (fun p : ℝ × ℝ => γ.toFun p.1) = γ.toFun ∘ Prod.fst from rfl, this.mfderiv]
        change (mfderiv 𝓘(ℝ, ℝ) I γ.toFun t) (0 : ℝ) = 0
        exact (mfderiv 𝓘(ℝ, ℝ) I γ.toFun t).map_zero
      rw [heq, mfderiv_prodMk h1 h2.mdifferentiableAt, h2.mfderiv]
      refine Prod.ext h3 ?_
      show c • (1 : ℝ) = c
      rw [smul_eq_mul, mul_one]
  rw [thickeningClass, linkClass_eq_germClass hb]
  exact (germClass_thinBand_of_ne_zero hv.isBandGerm hc0).trans
    (germClass_eq_of_isBandFamily hv _ hK)

variable (o : Manifold.Orientation I F) {R : Type*} [CommRing R] {A : Rˣ}
  (e : Canon.SkeinModule (thickenedOrientation o).toOther R A ≃ₗ[R]
    SkeinModule (thickenedOrientation o) R A)
  (he : ∀ K U, linkClass K = Quotient.mk _ U →
    e (Canon.SkeinModule.mk _ R A K) = SkeinModule.mk (thickenedOrientation o) R A U)

/-- The comparison of the skein algebras takes the skein of a simple closed curve to the class of
the curve. -/
theorem algEquivOfThickens_skein (γ : Canon.SimpleClosedCurve I F) :
    algEquivOfThickens o e he (γ.skein o.toOther R A) = curveClass o R A γ.range := by
  rw [curveClass_of_boundaryless]
  exact algEquivOfThickens_mk o e he _ _ (thickeningClass_flatLift γ)

end Skein.OtherBridge
