/-
Ambient isotopy of oriented knots, in the first and the second definition.
-/
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Knot.OrientedAmbient
import Canon.Lemmas.Topology.CircleOrderIso

/-!
# Oriented ambient isotopy in the two parts of the library

`Knot.OrientedAmbientIsotopic` allows a change of parameter homotopic to the identity and
`Canon.AreAmbientIsotopicOriented` one isotopic to it.  A homeomorphism of the circle homotopic to
the identity is covered by an increasing bijection `θ` of the line, and the bijections
`(1 - s) θ + s` join it to the identity, so the two notions agree.

## Main results

* `Knot.circle_isotopicB_refl_of_homotopic_id`: a homeomorphism of the circle homotopic to the
  identity is isotopic to it.
* `Knot.areAmbientIsotopicOriented_iff`: the two notions of oriented ambient isotopy agree on
  compact Hausdorff spaces.
-/

open Set unitInterval

namespace Knot

/-- An increasing continuous self-map of the line that commutes with the translation by `2π` is
onto. -/
theorem surjective_of_strictMono_of_add_two_pi {F : ℝ → ℝ} (hc : Continuous F)
    (hm : StrictMono F) (hper : ∀ t, F (t + 2 * Real.pi) = F t + 2 * Real.pi) :
    Function.Surjective F := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk : ∀ k : ℤ, F (k * (2 * Real.pi)) = F 0 + k * (2 * Real.pi) := fun k => by
    have h := Circle.map_add_intCast_mul hper 0 k
    rwa [zero_add] at h
  refine hc.surjective (hm.monotone.tendsto_atTop_atTop fun b => ?_)
    (hm.monotone.tendsto_atBot_atBot fun b => ?_)
  · obtain ⟨k, hk'⟩ := exists_int_gt ((b - F 0) / (2 * Real.pi))
    exact ⟨k * (2 * Real.pi), by linarith [hk k, (div_lt_iff₀ hpos).1 hk']⟩
  · obtain ⟨k, hk'⟩ := exists_int_lt ((b - F 0) / (2 * Real.pi))
    exact ⟨k * (2 * Real.pi), by linarith [hk k, (lt_div_iff₀ hpos).1 hk']⟩

/-- A homeomorphism of the circle that is homotopic to the identity is isotopic to it. -/
theorem circle_isotopicB_refl_of_homotopic_id (ψ : Circle ≃ₜ Circle)
    (hψ : (ψ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle)) :
    (Homeomorph.refl Circle).IsotopicB ψ := by
  obtain ⟨θ, hθ, hψθ⟩ := Circle.exists_orderIso_of_homotopic_id ψ hψ
  have hθc : Continuous θ := θ.continuous
  have hfac : Function.FactorsThrough (fun t => θ t - t) Circle.exp := by
    intro a b hab
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hab
    change θ (b + m * (2 * Real.pi)) - (b + m * (2 * Real.pi)) = θ b - b
    rw [Circle.map_add_intCast_mul hθ]
    ring
  let D : C(Circle, ℝ) :=
    Manifold.isQuotientMap_circleExp.lift ⟨fun t => θ t - t, hθc.sub continuous_id⟩ hfac
  have hD : ∀ t, D (Circle.exp t) = θ t - t := fun t =>
    congrArg (fun k : C(ℝ, ℝ) => k t) (Manifold.isQuotientMap_circleExp.lift_comp
      ⟨fun t => θ t - t, hθc.sub continuous_id⟩ hfac)
  have hval : ∀ (s t : ℝ), Circle.exp (s * D (Circle.exp t)) * Circle.exp t =
      Circle.exp (s * θ t + (1 - s) * t) := fun s t => by
    rw [hD, ← Circle.exp_add]
    congr 1
    ring
  have hone : ∀ z, Circle.exp ((1 : ℝ) * D z) * z = ψ z := fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hval, hψθ]
    simp
  refine ⟨⟨⟨⟨fun p : I × Circle => Circle.exp ((p.1 : ℝ) * D p.2) * p.2, by fun_prop⟩,
    fun z => by simp, fun z => by simpa using hone z⟩, fun s => ?_⟩⟩
  -- the slice at time `s` is covered by the increasing bijection `s θ + (1 - s)`
  have hper : ∀ t, (s : ℝ) * θ (t + 2 * Real.pi) + (1 - s) * (t + 2 * Real.pi) =
      (s : ℝ) * θ t + (1 - s) * t + 2 * Real.pi := fun t => by
    rw [hθ]
    ring
  have hmono : StrictMono fun t => (s : ℝ) * θ t + (1 - s) * t := by
    intro a b hab
    change (s : ℝ) * θ a + (1 - s) * a < (s : ℝ) * θ b + (1 - s) * b
    rcases s.2.1.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [θ.strictMono hab, s.2.2, mul_lt_mul_of_pos_left (θ.strictMono hab) h]
  let K : ℝ ≃o ℝ := hmono.orderIsoOfSurjective _
    (surjective_of_strictMono_of_add_two_pi (by fun_prop) hmono hper)
  change IsHomeomorph fun z => Circle.exp ((s : ℝ) * D z) * z
  have heq : (fun z => Circle.exp ((s : ℝ) * D z) * z) =
      Circle.homeomorphOfOrderIso K hper := by
    funext z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact (hval s t).trans (Circle.homeomorphOfOrderIso_exp K hper t).symm
  rw [heq]
  exact (Circle.homeomorphOfOrderIso K hper).isHomeomorph

variable {M : Type*} [TopologicalSpace M]

/-- On a compact Hausdorff space oriented ambient isotopy of the two parts of the library is the same. -/
theorem areAmbientIsotopicOriented_iff [CompactSpace M] [T2Space M] {γ γ' : Circle → M} :
    Canon.AreAmbientIsotopicOriented γ γ' ↔ OrientedAmbientIsotopic γ γ' := by
  constructor
  · rintro ⟨φ, hφ, g, hg, he⟩
    obtain ⟨F⟩ := Canon.AreIsotopic.isotopicB hφ
    exact ⟨g, φ, Canon.AreIsotopic.isotopicB hg, ContinuousMap.Homotopic.symm ⟨F.toHomotopy⟩, he⟩
  · rintro ⟨g, φ, hg, hφ, he⟩
    exact ⟨φ, Canon.areIsotopic_iff_isotopicB_of_compactSpace.2
      (circle_isotopicB_refl_of_homotopic_id φ hφ), g,
      Canon.areIsotopic_iff_isotopicB_of_compactSpace.2 hg, he⟩

end Knot
