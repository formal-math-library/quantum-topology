/-
The patterns that decorate framed links.
-/
import Canon.Knot.SatelliteLink
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.ProductCurve
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# The patterns of satellite links

A pattern of a satellite is any link in a family of solid tori, one for each component of the
companion (Przytycki, p. 4).  `Knot.IsSatelliteLink` takes a family of smooth curves in solid tori
and leaves the word link to the image.  Here it is shown that this is the same: a family of curves
decorates a given framed link, whatever that link and its framing are, exactly when the curves are
closed, immersed and embedded disjointly in the solid tori.

## Main result

* `Checks.exists_isSatelliteLink_iff`
-/

open scoped Manifold ContDiff
open Metric (sphere)
open Knot Real

namespace Checks

variable {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {l m : ℕ}
  {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {f : Fin l → ℤ} {c : Fin m → Fin l}
  {P : Fin m → ℝ → ℝ × ℂ}

/-- A tube has every multiple of `2π` as a period. -/
private theorem tube_eq_of_sub_eq (T : Tube L) (j : Fin l) {s t : ℝ} {k : ℤ}
    (h : s - t = k * (2 * π)) (w : ℂ) : T j (s, w) = T j (t, w) := by
  have hp : Function.Periodic (fun t => T j (t, w)) (2 * π) := fun t => T.periodic j t w
  have := hp.int_mul k t
  rwa [← h, add_sub_cancel] at this

/-- Every link has a tube with any given framings that preserves orientation: a zero-framed one,
twisted. -/
private theorem exists_framed_tube
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) (f : Fin l → ℤ) :
    ∃ T : Tube L, (∀ j, T.HasFraming j (f j)) ∧ T.PreservesOrientation o := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T₀, -⟩ := Tube.exists_isZeroFramed_sphere L
  obtain ⟨T, hz, ho, -⟩ := T₀.exists_isZeroFramed_preservesOrientation o
  refine ⟨T.twist f, fun j => ?_, fun j => (Tube.twist_preserves_iff f).2 (ho j)⟩
  simpa using (T.hasFraming_twist_iff f j 0).2 (T.isZeroFramed_iff_forall_hasFraming_zero.1 hz j)

/-- A continuous function whose values over a period differ by multiples of `2π` gains the same
multiple in each period. -/
private theorem exists_int_of_forall {u : ℝ → ℝ} (hu : Continuous u)
    (h : ∀ s, ∃ k : ℤ, u (s + 2 * π) - u s = k * (2 * π)) :
    ∃ w : ℤ, ∀ s, u (s + 2 * π) = u s + w * (2 * π) := by
  choose k hk using h
  have hc : Continuous fun s => (k s : ℝ) := by
    have : (fun s => (k s : ℝ)) = fun s => (u (s + 2 * π) - u s) / (2 * π) :=
      funext fun s => by rw [hk, mul_div_cancel_right₀ _ two_pi_pos.ne']
    rw [this]
    fun_prop
  have hk₀ : ∀ s, k s = k 0 := fun s => PreconnectedSpace.constant inferInstance
    (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc)
  exact ⟨k 0, fun s => by rw [← hk₀ s, ← hk, add_sub_cancel]⟩

/-- **The patterns are the links in solid tori.**  Smooth curves in the interiors of solid tori,
`P i` in the torus of the component `c i`, are the pattern of some satellite of the framed link
`(L, f)` exactly when each goes a whole number of times around its torus in a period, has a velocity
that vanishes nowhere, and meets neither itself nor another curve of its torus. -/
theorem exists_isSatelliteLink_iff (hP : ∀ i, ContDiff ℝ ∞ (P i)) (hn : ∀ i s, ‖(P i s).2‖ < 1) :
    (∃ S, IsSatelliteLink o L f c P S) ↔
      (∀ i, ∃ w : ℤ, ∀ s, P i (s + 2 * π) = P i s + ((w : ℝ) * (2 * π), 0)) ∧
        (∀ i s, deriv (P i) s ≠ 0) ∧
          ∀ i j s t, c i = c j → (P i s).2 = (P j t).2 →
            (∃ k : ℤ, (P i s).1 - (P j t).1 = k * (2 * π)) →
              i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  constructor
  · rintro ⟨S, h⟩
    refine ⟨fun i => ?_, fun i s h₀ => ?_, fun i j s t hc h₂ ⟨k, h₁⟩ => ?_⟩
    · obtain ⟨-, -, T, -, -, D, hD, -⟩ := h
      have hT : ∀ s, T (c i) (P i (s + 2 * π)) = T (c i) (P i s) := fun s => by
        rw [← hD, ← hD]
        exact D.periodic i s
      obtain ⟨w, hw⟩ := exists_int_of_forall (hP i).continuous.fst
        fun s => (T.injective (hT s)).2.2
      exact ⟨w, fun s => Prod.ext (hw s) ((T.injective (hT s)).2.1.trans (add_zero _).symm)⟩
    · obtain ⟨-, -, T, -, -, D, hD, -⟩ := h
      have e : D i = T (c i) ∘ fun t => ((P i t).1, (P i t).2) := funext fun s => hD i s
      have hd : HasFDerivAt (P i) (0 : ℝ →L[ℝ] ℝ × ℂ) s := by
        have := ((hP i).differentiable (by simp) s).hasDerivAt.hasFDerivAt
        rwa [h₀, ContinuousLinearMap.toSpanSingleton_zero] at this
      have hm := hd.fst.hasMFDerivAt.prodMk hd.snd.hasMFDerivAt
      refine D.mfderiv_ne_zero i s ?_
      have := ((T.contMDiff (c i)).mdifferentiable (by simp) _).hasMFDerivAt.comp s hm
      rw [e, this.mfderiv, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
      exact ContinuousLinearMap.ext fun _ =>
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T (c i)) ((P i s).1, (P i s).2)).map_zero
    · obtain ⟨-, -, T, -, -, D, hD, -⟩ := h
      refine D.injective (i := i) (j := j) ?_
      rw [hD, hD, hc, ← Prod.mk.eta (p := P i s), ← Prod.mk.eta (p := P j t), h₂]
      exact tube_eq_of_sub_eq T _ h₁ _
  · rintro ⟨hper, hder, hinj⟩
    obtain ⟨T, hf, ho⟩ := exists_framed_tube o L f
    let D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m :=
      { isManifold := L.isManifold
        t2Space := L.t2Space
        toFun i s := T (c i) (P i s)
        contMDiff' i := Tube.contMDiff_comp_curve (T.contMDiff (c i)) (hP i).fst (hP i).snd
        periodic' i s := by
          obtain ⟨w, hw⟩ := hper i
          change T (c i) (P i (s + 2 * π)) = _
          rw [hw]
          change T (c i) ((P i s).1 + w * (2 * π), (P i s).2 + 0) = _
          rw [add_zero]
          exact tube_eq_of_sub_eq T (c i) (add_sub_cancel_left _ _) _
        mfderiv_ne_zero' i s := by
          have hd := ((hP i).differentiable (by simp) s).hasDerivAt
          have h₁ : HasDerivAt (fun t => (P i t).1) (deriv (P i) s).1 s :=
            (hasFDerivAt_fst (𝕜 := ℝ) (p := P i s)).comp_hasDerivAt s hd
          have h₂ : HasDerivAt (fun t => (P i t).2) (deriv (P i) s).2 s :=
            (hasFDerivAt_snd (𝕜 := ℝ) (p := P i s)).comp_hasDerivAt s hd
          refine Tube.mfderiv_comp_ne_zero (T.contMDiff (c i)) h₁ h₂ ?_ (T.mfderiv_injective _ _)
          by_contra! h
          exact hder i s (Prod.ext h.1 h.2)
        injective' i j s t h := by
          obtain ⟨h₁, h₂, h₃⟩ := T.injective h
          exact hinj i j s t h₁ h₂ h₃ }
    exact ⟨D, hP, hn, T, hf, ho, D, fun i s => rfl, .refl D⟩

end Checks
