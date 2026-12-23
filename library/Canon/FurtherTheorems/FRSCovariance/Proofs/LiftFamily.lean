/-
Lifts of smooth families of isomorphisms of world sheets to the doubles.
-/
import Canon.DefectTQFT.Proofs.FRS.Lift
import Canon.Lemmas.FurtherTheorems.FRSCovariance.RatioFamily

/-!
# Lifts of families of isomorphisms

The lifts to the doubles of a smooth family of isomorphisms of world sheets form a smooth family.

## Main results

* `FurtherTheorems.FRSCovariance.contMDiff_lifts`: the lifts of a smooth family are a smooth
  family.
-/

open CategoryTheory MonoidalCategory MonObj Set
open DefectTQFT.FRS
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FurtherTheorems.FRSCovariance

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A} {D : Double X} {D' : Double Y}

/-- **The lifts of a smooth family of isomorphisms of world sheets are a smooth family.** -/
theorem contMDiff_lifts {F : ℝ → WorldSheet.Iso X Y}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × X.carrier => (F p.1).toDiffeomorph p.2)
    {G : ℝ → D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    (hG : ∀ t, D.IsLift D' (F t) (G t)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × D.surface.surface.carrier => G p.1 p.2 := by
  choose r Φ hr hΦ hh _ using fun t => Double.exists_ambient D D' (F t)
  have hrc : ∀ t, Continuous (r t) := fun t => by
    have h : r t = fun x => (Φ t (x, (1 : ℝ))).2 := funext fun x => by
      rw [hΦ, _root_.mul_one]
    rw [h]
    exact continuous_snd.comp ((Φ t).continuous.comp (Continuous.prodMk_left (1 : ℝ)))
  -- the factor is smooth in both variables
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
      fun z : ℝ × X.carrier => r z.1 z.2 ^ 2 := by
    refine contMDiff_ratio D.isBoundaryDefining.contMDiff D.isBoundaryDefining.nonneg
      D.isBoundaryDefining.eq_zero_iff D.isBoundaryDefining.mfderiv_ne_zero
      (H := fun z => D'.height ((F z.1).toDiffeomorph z.2))
      (D'.isBoundaryDefining.contMDiff.comp hF) (fun t x hx => ?_) (fun t => (hrc t).pow 2)
      fun z => hh z.1 z.2
    show D'.height ((F t).toDiffeomorph x) = 0
    rw [hh, (D.isBoundaryDefining.eq_zero_iff x).2 hx, mul_zero]
  have hrs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
      fun z : ℝ × X.carrier => r z.1 z.2 := fun z => by
    have h := ContDiffAt.comp_contMDiffAt (f := fun z : ℝ × X.carrier => r z.1 z.2 ^ 2) (x := z)
      (Real.contDiffAt_sqrt (n := ∞) (pow_pos (hr z.1 z.2) 2).ne') (hq z)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    exact (Real.sqrt_sq (hr y.1 y.2).le).symm
  have hincl : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (D'.incl ∘ fun p : ℝ × D.surface.surface.carrier => G p.1 p.2) := by
    have e : (D'.incl ∘ fun p : ℝ × D.surface.surface.carrier => G p.1 p.2) =
        fun p => ((F p.1).toDiffeomorph (D.incl p.2).1,
          r p.1 (D.incl p.2).1 * (D.incl p.2).2) := funext fun p => by
      refine (Double.IsLift.incl_apply (hr p.1) (hΦ p.1) (hh p.1) (hG p.1) p.2).trans (hΦ _ _)
    rw [e]
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
        fun p : ℝ × D.surface.surface.carrier => (p.1, (D.incl p.2).1) :=
      contMDiff_fst.prodMk (contMDiff_fst.comp (D.contMDiff_incl.comp contMDiff_snd))
    exact (hF.comp h1).prodMk (ContMDiff.mul (hrs.comp h1)
      (contMDiff_snd.comp (D.contMDiff_incl.comp contMDiff_snd)))
  refine Manifold.contMDiff_of_comp_immersion D'.contMDiff_incl D'.injective_mfderiv_incl ?_ hincl
  rw [(D'.contMDiff_incl.continuous.isClosedEmbedding D'.injective_incl).isEmbedding.continuous_iff]
  exact hincl.continuous

end FurtherTheorems.FRSCovariance

end
