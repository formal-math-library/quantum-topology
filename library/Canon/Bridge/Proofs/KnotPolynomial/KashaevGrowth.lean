/-
Growth of coloured Jones values under Kashaev's conjecture, for knots of the 3-sphere.
-/
import Canon.Bridge.Proofs.Hyperbolic.KnotClasses
import Canon.Bridge.Proofs.Knot.ConnectedSum
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Volume
import Canon.Other.Proofs.Lemmas.Knot.TorusKnotSeifert
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.KashaevReduction
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.JSJTransport
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NotSeifert

/-!
# Kashaev's conjecture and the growth of coloured Jones values

Kashaev's conjecture for the hyperbolic knots of the 3-sphere is the conjecture for their
representatives of period one. So it gives, for a hyperbolic knot and for a connected sum of
hyperbolic knots, that the values at the roots of unity of the coloured Jones polynomials do not
vanish for large colours and grow with the total hyperbolic volume of the torus decomposition of
the complement.

## Main results

* `Knot.Link.tendsto_kashaevInvariant_of_kashaev`: the conjecture for period-one knots.
* `Knot.Link.exists_hasJSJVolume_and_tendsto_of_kashaev`: the growth rate of hyperbolic knots and
  of their sums is a total hyperbolic volume of the complement.
-/

noncomputable section

open scoped Manifold
open Filter Topology Real LaurentPolynomial

namespace Knot.Link

/-- Kashaev's conjecture for the hyperbolic knots of the 3-sphere gives it for the hyperbolic
knots of period one and all braid words that close to them. -/
theorem tendsto_kashaevInvariant_of_kashaev
    (hKashaev : ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.IsHyperbolic →
      ∃ L : ℝ,
        Tendsto (fun N : ℕ => Real.log ‖Kashaev.ofLink K N‖ / N) atTop (𝓝 L) ∧
        ((Hyperbolic.volume ↥K.complement : ENNReal) : EReal) =
          ((2 * Real.pi * L : ℝ) : EReal))
    (P : Canon.Knot) (v : ℝ) (hP : Canon.IsHyperbolicKnot P.1.sphereImage)
    (hv : Canon.HasHyperbolicVolume ↥(P.1.sphereImage)ᶜ v) (n : ℕ)
    (w : Canon.BraidWord (n + 1)) (hw : w.closureDiagram.Represents P.1) :
    Tendsto (fun N : ℕ => 2 * π * (log ‖w.kashaevInvariant N‖ / N)) atTop (𝓝 v) := by
  obtain ⟨K₀, hK₀, hhyp, hvol⟩ := Canon.IsHyperbolicKnot.exists_toPeriodOneKnot_eq hP hv
  obtain ⟨L, hL, heq⟩ := hKashaev _ hhyp
  rw [hvol, EReal.coe_ennreal_ofReal, max_eq_left hv.1, EReal.coe_eq_coe_iff] at heq
  rw [heq]
  refine (hL.const_mul (2 * π)).congr fun N => ?_
  rw [Kashaev.ofLink_eq_kashaevInvariant (IsotopicB.refl K₀.toSphere) (hK₀ ▸ hw)]

/-- Under Kashaev's conjecture a hyperbolic knot of the 3-sphere, or a connected sum of such
knots, has non-vanishing coloured Jones values at the roots of unity for large colours, and their
logarithms grow with `v / 2π`, `v` a total hyperbolic volume of the complement. -/
theorem exists_hasJSJVolume_and_tendsto_of_kashaev
    (hKashaev : ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.IsHyperbolic →
      ∃ L : ℝ,
        Tendsto (fun N : ℕ => Real.log ‖Kashaev.ofLink K N‖ / N) atTop (𝓝 L) ∧
        ((Hyperbolic.volume ↥K.complement : ENNReal) : EReal) =
          ((2 * Real.pi * L : ℝ) : EReal))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic ∨
      ∃ (Ks : List (Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1))
        (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        (∀ P ∈ Ks, P.toSphere.IsHyperbolic) ∧ Knot.IsIteratedConnectedSum Ks K₀ ∧
          K₀.toSphere.IsotopicB K) :
    ∃ v : ℝ, Canon.HasJSJVolume ↥K.complement v ∧
      (∀ᶠ N : ℕ in atTop,
        eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * π * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ColoredJones.ofLink K N) ≠ 0) ∧
      Tendsto (fun N : ℕ =>
        Real.log ‖eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * π * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ColoredJones.ofLink K N)‖ / N) atTop (𝓝 (v / (2 * π))) := by
  have hkash := tendsto_kashaevInvariant_of_kashaev hKashaev
  suffices h : ∃ (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (v : ℝ),
      K₀.toSphere.IsotopicB K ∧ Canon.HasJSJVolume ↥(K₀.toPeriodOne.sphereImage)ᶜ v ∧
        ∀ D : Canon.LinkDiagram, D.Represents K₀.toPeriodOne →
          (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * π * Complex.I / N) ≠ 0) ∧
          Tendsto (fun N : ℕ => log ‖D.reducedColoredJonesValue N (2 * π * Complex.I / N)‖ / N)
            atTop (𝓝 (v / (2 * π))) by
    obtain ⟨K₀, v, hiso, hv, hgrowth⟩ := h
    obtain ⟨D, hD⟩ := K₀.toPeriodOne.exists_represents
    obtain ⟨e⟩ := nonempty_homeomorph_complement_toSphere K₀
    obtain ⟨e'⟩ := hiso.nonempty_homeomorph_complement
    obtain ⟨h0, ht⟩ := hgrowth D hD
    have heq : ∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * π * Complex.I / N) =
        eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * π * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (ColoredJones.ofLink K N) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (ColoredJones.eval₂_ofLink_eq_reducedColoredJonesValue hiso hD
        (Nat.one_le_iff_ne_zero.1 hN) _).symm
    refine ⟨v, hv.congr (e.trans e'), ?_, ht.congr' ?_⟩
    · filter_upwards [h0, heq] with N hN h
      rwa [← h]
    · filter_upwards [heq] with N h
      rw [h]
  rcases hK with hhyp | ⟨Ks, K₀, hP, hsum, hiso⟩
  · obtain ⟨K₀, hK₀⟩ := exists_isotopic_toSphere K
    obtain ⟨hk, hv⟩ := hhyp.isHyperbolicKnot_and_hasHyperbolicVolume hK₀.symm
    exact ⟨K₀, _, hK₀.symm, hv.hasJSJVolume_iff.2 hv,
      Canon.Knot.tendsto_log_norm_of_kashaev_of_isHyperbolicKnot hkash
        (K := K₀.toPeriodOneKnot) hk hv⟩
  · have hL := hsum.toPeriodOneKnot
    have hPs : ∀ P ∈ Ks.map toPeriodOneKnot, Canon.IsHyperbolicKnot P.1.sphereImage := by
      intro P hPm
      obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.1 hPm
      exact isHyperbolic_toSphere_iff_isHyperbolicKnot.1 (hP P₀ hP₀)
    have hvol : ∀ P : Canon.Knot, ∃ v : ℝ, P ∈ Ks.map toPeriodOneKnot →
        Canon.HasHyperbolicVolume ↥(P.1.sphereImage)ᶜ v := by
      intro P
      by_cases hPm : P ∈ Ks.map toPeriodOneKnot
      · exact (hPs P hPm).2.imp fun _ h _ => h
      · exact ⟨0, fun h => absurd h hPm⟩
    choose vol hvol using hvol
    refine ⟨K₀, ((Ks.map toPeriodOneKnot).map vol).sum, hiso, ?_,
      hL.tendsto_log_norm_of_kashaev hkash hPs hvol⟩
    match Ks, hsum, hL, hvol with
    | [], h, _, _ =>
      have hU : K₀.toPeriodOne.IsUnknot := isUnknot_toPeriodOne_iff.2 h
      have := K₀.toPeriodOne.pathConnectedSpace_compl_sphereImage
      simpa using Canon.hasJSJVolume_zero_of_isSeifertFibred hU.isSeifertFibred_compl
    | [P], _, hL, hvol =>
      obtain ⟨e⟩ := Canon.Knot.IsConnectedSumList.nonempty_compl_homeomorph_singleton
        (K := K₀.toPeriodOneKnot) hL
      have hv : Canon.HasHyperbolicVolume ↥(K₀.toPeriodOne.sphereImage)ᶜ
          (vol P.toPeriodOneKnot) := (hvol _ (List.mem_singleton_self _)).congr e
      simpa using hv.hasJSJVolume_iff.2 hv
    | _ :: _ :: _, _, hL, hvol => exact hL.hasJSJVolume (by simp) hvol

end Knot.Link

end
