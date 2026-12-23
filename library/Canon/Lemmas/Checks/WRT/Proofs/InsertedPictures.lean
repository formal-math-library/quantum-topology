/-
Diagrams put in at banded points are drawn there, after a change of levels.
-/
import Canon.Lemmas.CGP.BordismGluingCongr
import Canon.Lemmas.Checks.WRT.Proofs.FlatPictures
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StackedCylinders

/-!
# Flat pictures at banded points

A flat picture over a banded point may be straight near the edges of its strip only, where a drawing
consists of straight lines far inside.  A change of the levels of the cylinder makes the one the
other, and leaves the 3-manifold as it is.

## Main results

* `Checks.ColouredGraphs.exists_isDrawnTangle_of_isInsertion`: the tangles with diagrams put in are
  drawn.
-/

noncomputable section

open BordismB Function Set GilmerMasbaum WRT
open FurtherTheorems.GraphLikeBasis
open FurtherNotions.QuantumAction (deriv_sigmoid_pos sigmoid_mem_Ioo)
open TemperleyLiebB (Diagram)
open scoped Manifold ContDiff

namespace Checks.ColouredGraphs

/-- There are levels of the strip which stay near the edges below `-2` and above `9`. -/
theorem exists_steepLevels {η : ℝ} (hη : 0 < η) : ∃ θ, IsPictureLevels θ 1 ∧
    (∀ v ∈ Icc (-24 : ℝ) (-2), 1 - η < θ v) ∧ ∀ v ∈ Icc (9 : ℝ) 24, θ v < η := by
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℝ, 0 < k ∧ Real.sigmoid (-(k * (11 / 2))) < η := by
    have h1 : Filter.Tendsto (fun k : ℝ => Real.sigmoid (-(k * (11 / 2)))) Filter.atTop (nhds 0) :=
      Real.tendsto_sigmoid_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.atTop_mul_const (by norm_num)))
    exact ((Filter.eventually_gt_atTop 0).and (h1.eventually_lt_const hη)).exists
  obtain ⟨θ, hθ, hθ'⟩ := exists_isPictureLevels (τ := fun v => Real.sigmoid (k * (7 / 2 - v)))
    ((contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    (fun v => by
      have h1 : HasDerivAt (fun v : ℝ => k * (7 / 2 - v)) (k * -1) v :=
        ((hasDerivAt_id v).const_sub _).const_mul k
      have h2 := (differentiable_sigmoid (k * (7 / 2 - v))).hasDerivAt.comp v h1
      rw [show (fun v => Real.sigmoid (k * (7 / 2 - v))) = Real.sigmoid ∘ fun v => k * (7 / 2 - v)
        from rfl, h2.deriv]
      nlinarith [mul_pos hk (deriv_sigmoid_pos (k * (7 / 2 - v)))])
    fun v => sigmoid_mem_Ioo _
  have hanti := hθ.bounds.2.2.1.antitoneOn
  refine ⟨θ, hθ, fun v hv => ?_, fun v hv => ?_⟩
  · refine lt_of_lt_of_le ?_ (hanti ⟨hv.1, by linarith [hv.2]⟩
      (⟨by norm_num, by norm_num⟩ : (-2 : ℝ) ∈ Icc (-24 : ℝ) 24) hv.2)
    rw [hθ' _ ⟨by norm_num, by norm_num⟩, show k * (7 / 2 - -2) = k * (11 / 2) by ring]
    linarith [Real.sigmoid_neg (k * (11 / 2))]
  · refine lt_of_le_of_lt (hanti (⟨by norm_num, by norm_num⟩ : (9 : ℝ) ∈ Icc (-24 : ℝ) 24)
      ⟨by linarith [hv.1], hv.2⟩ hv.1) ?_
    rwa [hθ' _ ⟨by norm_num, by norm_num⟩, show k * (7 / 2 - 9) = -(k * (11 / 2)) by ring]

variable {S : ExtendedSurface} {P : BandedPoints S} {F G : PointFilling P}
  {D : ∀ i, Diagram (P.colour i) (P.colour i)}

/-- **Diagrams put in at the points are drawn there.** -/
theorem exists_isDrawnTangle_of_isInsertion (h : F.IsInsertion D G) :
    ∃ (T : Fin P.count → Set (ℝ × ℝ)) (V : Set (BordismB.cylinder S.surface).carrier)
      (X : ExtendedBordismB F.1.1 S) (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier)
      (hX : P.IsTangle X.toBordismB.outCollar (j₁ '' F.2.2.1 ∪ j₂ '' V)),
      F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) X j₁ j₂ ∧
      (∀ i, IsDrawing (Diagram.toMatching (D i)) 0 (T i)) ∧ IsDrawnTangle P P.colour P.colour T V ∧
      G = ⟨F.1, X, _, hX⟩ := by
  obtain ⟨X, j₁, j₂, B, ⟨L, hL⟩, hj, hB, e, rfl⟩ := h
  choose η hη hflat using fun i => (hB i).exists_flatPicture
  obtain ⟨η₀, hη₀, hle⟩ : ∃ η₀ > 0, ∀ i, η₀ ≤ η i := by
    rcases isEmpty_or_nonempty (Fin P.count) with h0 | h0
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min η
      exact ⟨η i, hη i, hi⟩
  obtain ⟨θ, hθ, hlow, hup⟩ := exists_steepLevels hη₀
  choose N M b a T hp hT hset using fun i => hflat i θ hθ
    (fun v hv => lt_of_le_of_lt (sub_le_sub_left (hle i) 1) (hlow v hv))
    fun v hv => lt_of_lt_of_le (hup v hv) (hle i)
  obtain ⟨ψ, Ψ, -, hψθ, hΨ, hΨψ, ε, hε, hc⟩ := exists_levelExchange S.surface stripLevel_spec.1 hθ
  have hV : ∀ i, (j₂ ∘ Ψ) '' (pictureChart P stripLevel i '' (Skein.bandSet (b i) ∪
      Skein.arcSet (a i))) = (fun q : ℝ × ℝ => j₂ ((cylinderDiffeomorph S.surface).symm
        (projIcc 0 1 zero_le_one q.2, P.interval i q.1))) '' B i := fun i => by
    rw [← hset i, image_image, image_image]
    refine image_congr fun p hpm => congrArg j₂ ?_
    have hp2 : p.2 ∈ Icc (-24 : ℝ) 24 := (hp i).param.subset hpm
    exact (hΨψ _ (stripLevel_spec.1.bounds.2.2.2 _ hp2) _).trans
      (congrArg (CGP.cylinderPoint S.surface · _) (hψθ _ hp2))
  have hV' : L = j₁ '' F.2.2.1 ∪ (j₂ ∘ Ψ) '' ⋃ i, pictureChart P stripLevel i ''
      (Skein.bandSet (b i) ∪ Skein.arcSet (a i)) := by
    rw [image_iUnion, iUnion_congr hV]
    exact e
  subst hV'
  exact ⟨T, _, X, j₁, j₂ ∘ Ψ, hL, ⟨hj.1.congr_right ⟨hΨ, ⟨ε, hε, fun q hq => (hc q hq).1⟩,
    ε, hε, fun q hq => (hc q hq).2⟩, hj.2⟩, hT, ⟨N, M, b, a, hp, rfl⟩, rfl⟩

end Checks.ColouredGraphs
