/-
The tame symbol at a point of a Riemann surface.
-/
import Canon.Lemmas.ComplementaryLemmas.KTwo.FunctionField
import Canon.Lemmas.ComplementaryLemmas.KTwo.Tame
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The tame symbol at a point of a Riemann surface

## Main result

* `ComplementaryLemmas.IsFunctionField.exists_tendsto`: if the symbol of two functions on a compact
  connected Riemann surface is torsion, its tame symbol at each point is a root of unity.
-/

noncomputable section

open Filter Set EynardOrantin
open scoped Topology

namespace ComplementaryLemmas

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {F : Type*} [Field F] [Algebra ℂ F] {a b : Fˣ}

/-- A polynomial in the two functions that is not zero in the field that they generate does not
vanish near a point. -/
theorem IsFunctionField.eventually_ne (h : IsFunctionField x ℓ a b)
    (hx : RiemannSurface.MeromorphicOn x univ) (hℓ : RiemannSurface.MeromorphicOn ℓ univ)
    {P : MvPolynomial (Fin 2) ℂ} (hP : MvPolynomial.aeval ![(a : F), (b : F)] P ≠ 0) (p : X) :
    ∀ᶠ z in 𝓝[≠] chartAt ℂ p p, evalPolynomial x ℓ P ((chartAt ℂ p).symm z) ≠ 0 := by
  have h1 := meromorphicOn_evalPolynomial hx hℓ P
  have h2 := mt (finite_setOf_ne_zero_iff h1 p).2 (mt (h.2 P).2 hP)
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h1 p trivial)).1 h2

/-- A polynomial in the two functions that is zero in the field that they generate vanishes near a
point. -/
theorem IsFunctionField.eventually_eq (h : IsFunctionField x ℓ a b)
    (hx : RiemannSurface.MeromorphicOn x univ) (hℓ : RiemannSurface.MeromorphicOn ℓ univ)
    {P : MvPolynomial (Fin 2) ℂ} (hP : MvPolynomial.aeval ![(a : F), (b : F)] P = 0) (p : X) :
    ∀ᶠ z in 𝓝[≠] chartAt ℂ p p, evalPolynomial x ℓ P ((chartAt ℂ p).symm z) = 0 :=
  meromorphicOrderAt_eq_top_iff.1 ((finite_setOf_ne_zero_iff
    (meromorphicOn_evalPolynomial hx hℓ P) p).1 ((h.2 P).1 hP))

/-- Each element of the field is a meromorphic function near a point. -/
theorem IsFunctionField.exists_realisation (h : IsFunctionField x ℓ a b)
    (hx : RiemannSurface.MeromorphicOn x univ) (hℓ : RiemannSurface.MeromorphicOn ℓ univ) (p : X) :
    ∃ u : F → ℂ → ℂ, (∀ f, MeromorphicAt (u f) (chartAt ℂ p p)) ∧
      (∀ f g, u (f + g) =ᶠ[𝓝[≠] chartAt ℂ p p] u f + u g) ∧
      (∀ f g, u (f * g) =ᶠ[𝓝[≠] chartAt ℂ p p] u f * u g) ∧
      ∀ P, u (MvPolynomial.aeval ![(a : F), (b : F)] P) =ᶠ[𝓝[≠] chartAt ℂ p p]
        evalPolynomial x ℓ P ∘ (chartAt ℂ p).symm := by
  have h1 (f : F) : ∃ P Q : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.aeval ![(a : F), (b : F)] Q ≠ 0 ∧
        f * MvPolynomial.aeval ![(a : F), (b : F)] Q =
          MvPolynomial.aeval ![(a : F), (b : F)] P := by
    have h2 : f ∈ IntermediateField.adjoin ℂ (range ![(a : F), (b : F)]) := by
      rw [Matrix.range_cons_cons_empty, h.1]
      trivial
    obtain ⟨P, Q, hf⟩ := (IntermediateField.mem_adjoin_range_iff ℂ _ f).1 h2
    by_cases hQ : MvPolynomial.aeval ![(a : F), (b : F)] Q = 0
    · exact ⟨0, 1, by simp, by simp [hf, hQ]⟩
    · exact ⟨P, Q, hQ, by rw [hf, div_mul_cancel₀ _ hQ]⟩
  choose P Q hQ hP using h1
  have h2 : ∀ (f : F) (N D : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.aeval ![(a : F), (b : F)] D ≠ 0 →
        f * MvPolynomial.aeval ![(a : F), (b : F)] D = MvPolynomial.aeval ![(a : F), (b : F)] N →
          ∀ᶠ z in 𝓝[≠] chartAt ℂ p p, evalPolynomial x ℓ (P f) ((chartAt ℂ p).symm z) /
            evalPolynomial x ℓ (Q f) ((chartAt ℂ p).symm z) =
              evalPolynomial x ℓ N ((chartAt ℂ p).symm z) /
                evalPolynomial x ℓ D ((chartAt ℂ p).symm z) := fun f N D hD hN => by
    have h3 := h.eventually_eq hx hℓ (P := P f * D - N * Q f) (by
      rw [map_sub, map_mul, map_mul, ← hP, ← hN]
      ring) p
    filter_upwards [h3, h.eventually_ne hx hℓ (hQ f) p, h.eventually_ne hx hℓ hD p] with z h4 h5 h6
    rw [div_eq_div_iff h5 h6, ← sub_eq_zero, ← h4]
    simp [evalPolynomial]
  refine ⟨fun f z => evalPolynomial x ℓ (P f) ((chartAt ℂ p).symm z) /
    evalPolynomial x ℓ (Q f) ((chartAt ℂ p).symm z), fun f => ?_, fun f g => ?_, fun f g => ?_,
    fun N => ?_⟩
  · exact (meromorphicOn_evalPolynomial hx hℓ _ p trivial).div
      (meromorphicOn_evalPolynomial hx hℓ _ p trivial)
  · filter_upwards [h2 (f + g) (P f * Q g + P g * Q f) (Q f * Q g)
      (by rw [map_mul]; exact mul_ne_zero (hQ f) (hQ g)) (by
        rw [map_mul, map_add, map_mul, map_mul, ← hP, ← hP]
        ring), h.eventually_ne hx hℓ (hQ f) p, h.eventually_ne hx hℓ (hQ g) p] with z h3 h4 h5
    rw [h3, Pi.add_apply, div_add_div _ _ h4 h5]
    simp [evalPolynomial, mul_comm]
  · filter_upwards [h2 (f * g) (P f * P g) (Q f * Q g)
      (by rw [map_mul]; exact mul_ne_zero (hQ f) (hQ g)) (by
        rw [map_mul, map_mul, ← hP, ← hP]
        ring)] with z h3
    rw [h3, Pi.mul_apply, div_mul_div_comm]
    simp [evalPolynomial]
  · filter_upwards [h2 (MvPolynomial.aeval ![(a : F), (b : F)] N) N 1 (by simp) (by simp)] with z h3
    rw [h3]
    simp [evalPolynomial]

/-- A point of the surface is a place of the field. -/
theorem IsFunctionField.exists_isPlace (h : IsFunctionField x ℓ a b)
    (hx : RiemannSurface.MeromorphicOn x univ) (hℓ : RiemannSurface.MeromorphicOn ℓ univ) (p : X) :
    ∃ (v : Fˣ → ℤ) (r : Fˣ → ℂˣ), KTwo.IsPlace v r ∧
      (v a = (RiemannSurface.order x p).untop₀ ∧
        r a = meromorphicTrailingCoeffAt (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) ∧
      v b = (RiemannSurface.order ℓ p).untop₀ ∧
        r b = meromorphicTrailingCoeffAt (ℓ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := by
  obtain ⟨u, hu, hadd, hmul, hP⟩ := h.exists_realisation hx hℓ p
  have h1 : u 1 =ᶠ[𝓝[≠] chartAt ℂ p p] 1 := by
    filter_upwards [hP 1] with z hz
    simpa [evalPolynomial] using hz
  have h2 : u (-1) =ᶠ[𝓝[≠] chartAt ℂ p p] -1 := by
    filter_upwards [hP (-1)] with z hz
    simpa [evalPolynomial] using hz
  have hne : ∀ f : Fˣ, meromorphicOrderAt (u f) (chartAt ℂ p p) ≠ ⊤ := fun f hf => by
    have h3 := meromorphicOrderAt_congr (hmul f (f⁻¹ : Fˣ))
    rw [meromorphicOrderAt_mul (hu _) (hu _), hf, top_add, Units.mul_inv,
      meromorphicOrderAt_eq_top_iff] at h3
    obtain ⟨z, h4, h5⟩ := (h3.and h1).exists
    exact one_ne_zero (h5.symm.trans h4)
  refine ⟨fun f => (meromorphicOrderAt (u f) (chartAt ℂ p p)).untop₀, fun f =>
    Units.mk0 _ ((hu f).meromorphicTrailingCoeffAt_ne_zero (hne f)), ⟨fun f g => ?_, fun f g => ?_,
      ?_, fun f g k hk hlt => ?_⟩, ?_, ?_⟩
  · rw [Units.val_mul, meromorphicOrderAt_congr (hmul f g), meromorphicOrderAt_mul (hu _) (hu _),
      WithTop.untop₀_add (hne f) (hne g)]
  · exact Units.ext ((meromorphicTrailingCoeffAt_congr_nhdsNE (hmul f g)).trans
      ((hu f).meromorphicTrailingCoeffAt_mul (hu g)))
  · refine Units.ext ((meromorphicTrailingCoeffAt_congr_nhdsNE h2).trans ?_)
    exact meromorphicTrailingCoeffAt_const (e := -1)
  · have h3 : meromorphicOrderAt (u f) (chartAt ℂ p p) <
        meromorphicOrderAt (u g) (chartAt ℂ p p) := by
      rw [← WithTop.coe_untop₀_of_ne_top (hne f), ← WithTop.coe_untop₀_of_ne_top (hne g)]
      exact_mod_cast hlt
    have h4 : u k =ᶠ[𝓝[≠] chartAt ℂ p p] u f + u g := hk ▸ hadd f g
    exact ⟨by rw [meromorphicOrderAt_congr h4, meromorphicOrderAt_add_eq_left_of_lt (hu g) h3],
      Units.ext ((meromorphicTrailingCoeffAt_congr_nhdsNE h4).trans
        ((hu g).meromorphicTrailingCoeffAt_add_eq_left_of_lt h3))⟩
  · have h3 : u a =ᶠ[𝓝[≠] chartAt ℂ p p] x ∘ (chartAt ℂ p).symm := by
      filter_upwards [hP (.X 0)] with z hz
      simpa [evalPolynomial] using hz
    exact ⟨congrArg WithTop.untop₀ (meromorphicOrderAt_congr h3),
      meromorphicTrailingCoeffAt_congr_nhdsNE h3⟩
  · have h3 : u b =ᶠ[𝓝[≠] chartAt ℂ p p] ℓ ∘ (chartAt ℂ p).symm := by
      filter_upwards [hP (.X 1)] with z hz
      simpa [evalPolynomial] using hz
    exact ⟨congrArg WithTop.untop₀ (meromorphicOrderAt_congr h3),
      meromorphicTrailingCoeffAt_congr_nhdsNE h3⟩

/-- If the symbol of two functions is torsion, its tame symbol at each point, the limit of an
expression in the functions, is a root of unity. -/
theorem IsFunctionField.exists_tendsto (h : IsFunctionField x ℓ a b)
    (hab : IsOfFinAddOrder (KTwo.symbol a b)) (hx : RiemannSurface.MeromorphicOn x univ)
    (hℓ : RiemannSurface.MeromorphicOn ℓ univ) {p : X} {m k : ℤ} (hm : RiemannSurface.order x p = m)
    (hk : RiemannSurface.order ℓ p = k) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      Tendsto (fun q => (-1) ^ (m * k) * (x q ^ k / ℓ q ^ m)) (𝓝[≠] p) (𝓝 ζ) := by
  obtain ⟨v, r, hvr, ⟨h1, h2⟩, h3, h4⟩ := h.exists_isPlace hx hℓ p
  rw [hm, WithTop.untop₀_coe] at h1
  rw [hk, WithTop.untop₀_coe] at h3
  have h5 := hvr.isOfFinOrder hab
  refine ⟨KTwo.tameSymbol v r a b, Units.isOfFinOrder_val.2 h5, ?_⟩
  set φ := chartAt ℂ p
  have hX : MeromorphicAt (x ∘ φ.symm) (φ p) := hx p trivial
  have hL : MeromorphicAt (ℓ ∘ φ.symm) (φ p) := hℓ p trivial
  have hX' : meromorphicOrderAt (x ∘ φ.symm) (φ p) = m := hm
  have hL' : meromorphicOrderAt (ℓ ∘ φ.symm) (φ p) = k := hk
  have h6 : meromorphicOrderAt ((x ∘ φ.symm) ^ k * ((ℓ ∘ φ.symm) ^ m)⁻¹) (φ p) = 0 := by
    rw [meromorphicOrderAt_mul (hX.zpow k) (hL.zpow m).inv, meromorphicOrderAt_zpow hX,
      meromorphicOrderAt_inv, meromorphicOrderAt_zpow hL, hX', hL', ← WithTop.coe_mul,
      ← WithTop.coe_mul, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, mul_comm,
      add_neg_cancel, WithTop.coe_zero]
  have h7 := ((hX.zpow k).mul (hL.zpow m).inv).tendsto_nhds_meromorphicTrailingCoeffAt
  rw [h6, (hX.zpow k).meromorphicTrailingCoeffAt_mul (hL.zpow m).inv,
    hX.meromorphicTrailingCoeffAt_zpow, meromorphicTrailingCoeffAt_inv,
    hL.meromorphicTrailingCoeffAt_zpow, ← h2, ← h4, WithTop.untop₀_zero, neg_zero] at h7
  have hp := mem_chart_source ℂ p
  have h8 : Tendsto φ (𝓝[≠] p) (𝓝[≠] (φ p)) := tendsto_nhdsWithin_iff.2
    ⟨(φ.continuousAt hp).tendsto.mono_left nhdsWithin_le_nhds, φ.eventually_ne_nhdsWithin hp⟩
  refine (((h7.comp h8).const_mul ((-1) ^ (m * k))).congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [nhdsWithin_le_nhds (φ.eventually_left_inverse hp)] with q hq
    simp [hq, div_eq_mul_inv]
  · simp [KTwo.tameSymbol, h1, h3, div_eq_mul_inv]

end ComplementaryLemmas

end
