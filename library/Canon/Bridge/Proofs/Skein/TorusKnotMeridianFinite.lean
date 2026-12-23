/-
The skein modules of the complements of the torus knots `T(2, 2p + 1)` are finitely generated
over the polynomials in the meridian.
-/
import Canon.Bridge.Proofs.Knot.Families.TorusKnot
import Canon.Bridge.Proofs.Skein.LocalizedSkein
import Canon.Lemmas.Knot.TorusKnotReflect
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.Skein.MeridianOperator.Transport
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalSkeinFinite
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.ModelGluing
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.PlatFamily

/-!
# The meridian spans the skeins of a two-strand torus knot up to finitely many

The torus knot `T(2, 2n + 1)` is carried by an orientation preserving diffeomorphism of the
sphere onto the plat of one twisted band, which is that of a twist word with denominator
`2n + 1`; so the skein module of its complement is finitely generated over the polynomials in
the meridian, at every `A` and for both orientations, and so is that of its mirror image.

## Main results

* `Skein.OtherBridge.exists_diffeomorph_torusKnot_plat`
* `Skein.OtherBridge.finite_aeval_meridian_torusKnot`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.OtherBridge

/-- An orientation preserving diffeomorphism of the sphere carries `T(2, 2n + 1)` onto a knot on
the plat of one twisted band. -/
theorem exists_diffeomorph_torusKnot_plat (n : ℕ) (h : Int.gcd 2 (2 * (n : ℤ) + 1) = 1) :
    ∃ (g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (K' : Canon.Knot),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        g '' (Knot.torusKnot 2 (2 * (n : ℤ) + 1) h).carrier = K'.1.sphereImage ∧
        K'.1.image = Canon.PlatModel.platSet
          (Canon.PlatModel.twistWord true [0, 2 * (n : ℤ) + 1]) := by
  have h' : Int.gcd (2 * (n : ℤ) + 1) 2 = 1 := Int.gcd_comm _ _ ▸ h
  obtain ⟨k, hk, hki⟩ := Knot.exists_torusKnot_eq_toSphere h'
  -- onto the knot of space
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ :=
    (Knot.torusKnot_isotopic_swap 2 (2 * (n : ℤ) + 1) h h').exists_diffeomorph_family_sphere
  have hA : ψ 1 '' (Knot.torusKnot 2 (2 * (n : ℤ) + 1) h).carrier = k.toPeriodOne.sphereImage := by
    rw [Knot.Link.sphereImage_toPeriodOne, hk, ← Knot.Link.carrier_mapDiffeo,
      show (Knot.torusKnot 2 (2 * (n : ℤ) + 1) h).mapDiffeo (ψ 1) =
        Knot.torusKnot (2 * (n : ℤ) + 1) 2 h' from Knot.Link.ext hψ1]
  -- onto the torus link, the model, and the plat
  obtain ⟨e, χ, r, H⟩ := hki
  obtain ⟨g₂, hg₂, hg₂v⟩ := χ.exists_preserving_sphereDiffeomorph k.toPeriodOne.isCompact_image
  have hB : g₂ '' k.toPeriodOne.sphereImage =
      (Canon.Link.torusLink 2 (2 * (n : ℤ) + 1)).sphereImage := by
    rw [Canon.Link.sphereImage, Canon.Link.sphereImage, image_image,
      ← Canon.Link.image_eq_of_isotopy e χ r H, image_image]
    exact image_congr hg₂v
  obtain ⟨g₃, hg₃, hC⟩ := Canon.TwoStrandTorusKnot.exists_diffeomorph_image_torusLink n
  obtain ⟨g₄, hg₄, hD, -⟩ := Canon.TwoStrandTorusKnot.exists_diffeomorph_platSet n
  obtain ⟨K', hK'⟩ := Canon.TwoStrandTorusKnot.exists_knot_platSet n
  refine ⟨(((ψ 1).trans g₂).trans g₃).trans g₄.symm, K', ?_, ?_, ?_⟩
  · have hp : ∀ {g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)},
        Canon.IsOrientationPreserving (Canon.ManifoldOrientation.sphere 3)
          (Canon.ManifoldOrientation.sphere 3) g →
        (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g := fun hg => by
      rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.toOther_sphereOrientation]
      exact hg
    have h1 := preserves_sphereOrientation_of_family ψ hψ hψ0 1
    exact (hp hg₄).diffeomorph_symm.comp ((hp hg₃).comp ((hp hg₂).comp h1
      (g₂.contMDiff.mdifferentiable (by simp)) ((ψ 1).contMDiff.mdifferentiable (by simp)))
      (g₃.contMDiff.mdifferentiable (by simp))
      ((g₂.contMDiff.comp (ψ 1).contMDiff).mdifferentiable (by simp)))
      (g₄.symm.contMDiff.mdifferentiable (by simp))
      ((g₃.contMDiff.comp (g₂.contMDiff.comp (ψ 1).contMDiff)).mdifferentiable (by simp))
  · rw [Diffeomorph.coe_trans, Diffeomorph.coe_trans, Diffeomorph.coe_trans, image_comp,
      image_comp, image_comp, hA, hB, hC, ← hD, image_image]
    simp only [Diffeomorph.symm_apply_apply, image_id']
    rw [← hK']
    rfl
  · rw [hK']
    refine congrArg Canon.PlatModel.platSet (Diffeomorph.ext fun x => ?_)
    simp [Canon.PlatModel.twistWord, Canon.PlatModel.baseTurn, Canon.PlatModel.bandCentre,
      Canon.PlatModel.bandPower, Canon.PlatModel.planeTwist_eq_twistTurn]

/-- **Finite generation over the meridian.**  For every integer `p`, every ring, every `A` and
either orientation, the skein module of the complement of `T(2, 2p + 1)` is finitely generated
over the polynomials in the operator that adds a meridian. -/
theorem finite_aeval_meridian_torusKnot (p : ℤ) (h : Int.gcd 2 (2 * p + 1) = 1) {R : Type}
    [CommRing R] {A : Rˣ}
    {o : Manifold.Orientation (𝓡 3) (Knot.torusKnot 2 (2 * p + 1) h).complement}
    {μ : Module.End R (SkeinModule o R A)}
    (hμ : IsMeridianOperator (Knot.torusKnot 2 (2 * p + 1) h) o A μ) :
    Module.Finite (Polynomial R) (Module.AEval' μ) := by
  have key : ∀ (n : ℕ) (h : Int.gcd 2 (2 * (n : ℤ) + 1) = 1) (A : Rˣ)
      (o : Manifold.Orientation (𝓡 3) (Knot.torusKnot 2 (2 * (n : ℤ) + 1) h).complement)
      (μ : Module.End R (SkeinModule o R A)),
      IsMeridianOperator (Knot.torusKnot 2 (2 * (n : ℤ) + 1) h) o A μ →
        Module.Finite (Polynomial R) (Module.AEval' μ) := fun n h A o μ hμ => by
    obtain ⟨g, K', hgo, hg, hK'⟩ := exists_diffeomorph_torusKnot_plat n h
    refine finite_aeval_meridian_of_orientation
      ((Manifold.sphereOrientation 3).restrictOpens _) (fun A μ hμ => ?_) hμ
    obtain ⟨μ₀, X, Ψ, hμ₀, hX, hΨ⟩ := exists_meridianOperators g hgo hg A
    have := Canon.PlatModel.finite_aeval_meridian_twistWord hK' (by
      simp [Canon.continuedFractionPair]
      omega) R A X hX
    obtain rfl : μ = μ₀ := (isMeridianOperator_iff.1 hμ).trans (isMeridianOperator_iff.1 hμ₀).symm
    exact Module.AEval'.finite_of_linearEquiv Ψ hΨ
  obtain ⟨n, hn | hn⟩ : ∃ n : ℕ, p = n ∨ p = -(n : ℤ) - 1 := by
    rcases le_or_gt 0 p with hp | hp
    · exact ⟨p.toNat, .inl (by omega)⟩
    · exact ⟨(-p - 1).toNat, .inr (by omega)⟩
  · subst hn
    exact key n h A o μ hμ
  · obtain ⟨m, hm, hm'⟩ : ∃ m, 2 * (n : ℤ) + 1 = m ∧ 2 * p + 1 = -m := ⟨_, rfl, by omega⟩
    have hgcd : Int.gcd 2 m = 1 := by rw [hm', Int.gcd_neg] at h; exact h
    revert o μ h
    rw [hm']
    intro h o μ hμ
    obtain ⟨D, hD⟩ := Knot.exists_diffeomorph_torusKnot_neg 2 m hgcd h
    subst hm
    exact finite_aeval_meridian_of_diffeomorph D hD (key n hgcd A) hμ

end Skein.OtherBridge
