/-
Values of fillings with a dotted sphere centred on a cocore; positions of the cocores.
-/
import Canon.Lasagna.CabledHomology.Proofs.CoreSlide.BornDiagram
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Dotted
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Lens.AtStandard
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ShiftValue

/-!
# Spheres on cocores, and the positions of the cocores

A dotted sphere centred on a cocore counts like one off the cocores: beside a standard body it is
moved to a born sphere, whose value is that of the body.  With this the last step of neck cutting
at a fold is done, so values do not depend on the positions of the cocores.

## Main results

* `Lasagna.HandleChart.hasValue_dottedSphere_onCocore`: the value of the sphere and its body.
* `Lasagna.HandleChart.hasValue_shift_iff_of_isNeckCutting`: values at two positions are equal.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

open FoldModel BornSphere

variable {R' : Type w} [CommRing R'] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}
  {H : HandleChart o g η T} {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}

namespace HandleChart

/-- **The value of a dotted sphere centred on a cocore** is that of its body, and it vanishes on
lower labels of the dot. -/
theorem hasValue_dottedSphere_onCocore {A : Theory.{v} R' N} (hm : IsHandleMaps o T g η)
    (hA : A.IsNeckCutting) {i : Fin m} {q : FoldModel.Space → W} {c : FoldModel.Space} {ρ R : ℝ}
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim roundUnknot Ls}
    (hl : H.IsLensSphere i q c ρ R F)
    (hF : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    {F₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} (hb : IsBody q c R F₀ F)
    {d : ι → ℤ × ℤ} {v : ∀ j, A.space (Ls j) (d j)} {x : ⨁ α : Fin m → ℤ, CabledHomology A T α}
    (huniq : ∀ y, H.HasValue A F₀ d v y → y = x) :
    letI := optionOrder ι
    (∀ e : A.space roundUnknot (0, (N : ℤ) - 1), A.IsDot e →
      H.HasValue A F (fun j : Option ι => j.elim (0, (N : ℤ) - 1) d) (insertLabel v e) x) ∧
    ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), p.2 < (N : ℤ) - 1 →
      H.HasValue A F (fun j : Option ι => j.elim p d) (insertLabel v y) 0 := by
  let _ : LinearOrder (Option ι) := optionOrder ι
  obtain ⟨k, r, D₀, G₀, q', ρ', R'', F', hr, hD₀, rfl, hqc, hl', hb', hiso⟩ :=
    hl.exists_besideStandard hm hF hb huniq
  obtain ⟨δ, η', hbox⟩ := exists_arcBox k i
  -- the chart made standard at a small radius
  obtain ⟨e, e', ρ₅, R₅, F₅, he, he', hρ₅, hsub, hl₅, hb₅, hiso₅⟩ :=
    hl'.exists_standardChart hiso.isTransverse.2 hb' hbox
      (U := ball 0 (2 - r / 2) ×ˢ arcBox δ η') (isOpen_ball.prod (isOpen_arcBox _ _))
      ⟨by simp; linarith [hr.2], by
        simp only [mem_preimage, Complex.ofReal_re]
        exact ⟨by linarith [hbox.pos], by linarith [hbox.pos]⟩, by simp [hbox.thick_pos]⟩
      (prod_mono (ball_subset_ball (by linarith [hr.1])) Subset.rfl) hqc one_half_pos
  -- the born sphere
  obtain ⟨F₆, hiso₆, hsome, hin, hfar, hmiss, hflat, hc, hf, hn⟩ :=
    exists_bornDotted hm hr hbox he he' hρ₅ hsub hD₀ hl₅ hb₅ hiso₅.isTransverse.2
  have hall := (hiso.trans hiso₅).trans hiso₆
  obtain ⟨h1, h2⟩ := hasValue_bornSphere hA hm hr hD₀ hsome hin hfar hmiss hflat hc hf hn d v
  exact ⟨fun e he => (h1 e he).of_transverseIsotopic hall,
    fun p y hp => (h2 p y hp).of_transverseIsotopic hall⟩

variable {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {A : Theory.{v} R' N}
  {d : ι → ℤ × ℤ} {v : ∀ j, A.space (Ls j) (d j)}
  {P P' : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
  {hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w} {hP' : ∀ j w, 1 ≤ ‖w‖ → P' j w = w}

/-- **Values do not depend on the positions of the cocores.** -/
theorem hasValue_shift_iff_of_isNeckCutting (hm : IsHandleMaps o T g η) (hA : A.IsNeckCutting)
    (hT : TwistModel.TwistInvariant A T)
    (hFP : (H.shift P hP).IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (hFP' : (H.shift P' hP').IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (x : ⨁ α : Fin m → ℤ, CabledHomology A T α) :
    (H.shift P hP).HasValue A F d v x ↔ (H.shift P' hP').HasValue A F d v x :=
  hasValue_shift_iff_of_lens hm hA hT
    (fun H i q F₂ F₀ hd hcocore hother hF₂ hball hc hf hn d₀ u x hx => by
      let _ : LinearOrder (Unit ⊕ ι) := sumOrder Unit ι
      exact hasValue_dottedSphere_onCocore hm hA (i := i)
        ⟨hd, fun y hy l => ⟨fun ⟨z, hz, e⟩ => by
            by_cases hl : l = i
            · subst hl
              exact ⟨rfl, (hcocore y hy).1 ⟨z, hz, e⟩⟩
            · exact absurd ⟨y, hy, e⟩ (hother l hl z hz),
          fun ⟨hl, hy'⟩ => hl ▸ (hcocore y hy).2 hy'⟩⟩
        hF₂ ⟨hball, hc, hf, hn⟩ fun y hy => hy.eq hm hT hx)
    hFP hFP' x

end HandleChart

end Lasagna

end
