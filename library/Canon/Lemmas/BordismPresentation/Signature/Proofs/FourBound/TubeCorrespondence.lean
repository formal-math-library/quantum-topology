/-
Tubes of isotopic framed links correspond near their cores by a diffeomorphism of the sphere.
-/
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique

/-!
# Tubes of isotopic framed links

Two gluings for surgery on isotopic framed links with their framing numbers are carried to one
another by diffeomorphisms of the sphere and of the results, which send thin tubes to thin tubes,
possibly with the discs conjugated, and commute with the exterior maps.

## Main results

* `BordismPresentation.Signature.exists_tubeCorrespondence`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Canon
open Canon.Link.IsOpenTubeFamily (sphereTube)

noncomputable section

namespace BordismPresentation.Signature

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o' : ManifoldOrientation (𝓡 3) N}

/-- **Tubes of isotopic framed links correspond**: a diffeomorphism of the sphere and one of the
results of surgery carry thin tubes to thin tubes and commute with the exterior maps. -/
theorem exists_tubeCorrespondence {K K' : SpatialFramedLink} (hKK : K.IsIsotopic K')
    {τ : Fin K.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin K.numComponents → ℝ × ℂ → M} (hτ : K.toLink.HasTubeFramings τ K.framingNumber)
    (g : K.toLink.IsSurgeryGluing o τ ψ σ)
    {τ' : Fin K'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ' : SphereThree → N}
    {σ' : Fin K'.numComponents → ℝ × ℂ → N} (hτ' : K'.toLink.HasTubeFramings τ' K'.framingNumber)
    (g' : K'.toLink.IsSurgeryGluing o' τ' ψ' σ') :
    ∃ (f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (Φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree)
      (e : Fin K.numComponents ≃ Fin K'.numComponents) (b : Fin K.numComponents → Bool) (δ : ℝ),
      0 < δ ∧ IsOrientationPreserving o o' f ∧
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) Φ ∧
      (∀ i (q : Circle × ℂ), ‖q.2‖ < δ →
        Φ (sphereTube τ i q) = sphereTube τ' (e i) (q.1, Link.discFlip (b i) q.2)) ∧
      ∀ q ∉ K.toLink.sphereImage, f (ψ q) = ψ' (Φ q) := by
  obtain ⟨e, ψ₀, h, H, hF⟩ := hKK
  have hnum : K'.framingNumber ∘ e = K.framingNumber :=
    funext fun i => SpatialFramedLink.framingNumber_eq_of_isotopy e ψ₀ h H hF i
  obtain ⟨θ, hθ⟩ := Link.exists_ambientIsotopy_curve_eq e ψ₀ h H
  obtain ⟨φ₀, hφ₀c, hφ₀⟩ := θ.exists_compactEnd_eqOn K.toLink.isCompact_image
  have H₀ : ∀ i t, φ₀.toFun 1 (K.curve i t) = K'.curve (e i) (CircleReparam.id.toFun t) :=
    fun i t => (hφ₀.self_of_nhdsSet (mem_iUnion.2 ⟨i, t, rfl⟩)).trans (hθ i t)
  have hpull := hτ'.pulledTube (g := fun _ => CircleReparam.id) H₀
  rw [hnum] at hpull
  obtain ⟨b, φ₁, hφ₁c, hφ₁⟩ := hτ.exists_hasTubeGerm hpull
  have hgerm : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t : ℝ,
      (φ₁.trans φ₀).toFun 1 (τ i (t, z)) = τ' (e i) (t, Link.discFlip (b i) z) := fun i => by
    filter_upwards [hφ₁ i] with z hz t
    show φ₀.toFun 1 (φ₁.toFun 1 (τ i (t, z))) = _
    rw [hz t, Link.discFlip_apply]
    show φ₀.toFun 1 (φ₀.invFun 1 (τ' (e i) (t, _))) = _
    rw [φ₀.right_inv]
  obtain ⟨f, Φ, hf, hΦ, -, hfψ⟩ := g.exists_diffeomorph_eqOn_of_germ g'
    (AmbientIsotopy.compactEnd_trans hφ₁c hφ₀c) hgerm
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hgerm)
  refine ⟨f, Φ, e, b, δ, hδ, hf, (φ₁.trans φ₀).isOrientationPreserving_of_toSphereThree Φ hΦ,
    fun i q hq => ?_, hfψ⟩
  simp only [sphereTube, comp_apply, Link.onSolidTorus, hΦ]
  exact congrArg toSphereThree (hball (by rwa [dist_zero_right]) i _)

end BordismPresentation.Signature
