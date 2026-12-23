/-
From the classification of free splittings to Waldhausen's theorem.
-/
import Canon.Bridge.Proofs.Heegaard.Waldhausen.PairIsotopy
import Canon.Bridge.Proofs.Waldhausen.RegularNeighbourhood
import Canon.Bridge.Proofs.Waldhausen.SmoothSplitting
import Canon.Lemmas.Manifold3.StabilisationImage
import Canon.Manifold3.WaldhausenSphere.Proofs.Standard

/-!
# From the classification of free splittings to Waldhausen's theorem

Suppose that any two free splittings of genus `g` of the three-sphere correspond under a
homeomorphism of the sphere.  Then a motion of the sphere carries the sides of either to those of
the other, through a splitting invariant under the reflection.  So the sides of every free
splitting form a smooth Heegaard splitting, the image of a standard one, and every smooth
splitting is isotopic to the splitting by a regular neighbourhood of a planar wedge of circles.

## Main results

* `WaldhausenSphere.exists_motion`: the motion between two free splittings.
* `WaldhausenSphere.isSmoothHeegaardSplitting_sides`: sides of free splittings are smooth.
* `WaldhausenSphere.isotopic_regularNeighbourhood`: Waldhausen's theorem given the classification.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- The unit sphere of four-space. -/
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {g : ℕ}

/-- If free splittings of genus `g` correspond under homeomorphisms, the end of a motion carries
the sides and the surface of one to those of the other. -/
theorem exists_motion
    (hclass : ∀ h k : S3 → ℝ, IsFreeSplitting h → HasGenus h g → IsFreeSplitting k →
      HasGenus k g → ∃ F : S3 ≃ₜ S3, (∀ x, 0 < h x ↔ 0 < k (F x)) ∧ ∀ x, h x = 0 ↔ k (F x) = 0)
    {h k : S3 → ℝ} (hh : IsFreeSplitting h) (hhg : HasGenus h g) (hk : IsFreeSplitting k)
    (hkg : HasGenus k g) :
    ∃ T : Canon.LinkMotion (𝓡 3) S3,
      T.toFun 1 '' {x | 0 ≤ h x} = {x | 0 ≤ k x} ∧ T.toFun 1 '' {x | h x ≤ 0} = {x | k x ≤ 0} ∧
      T.toFun 1 '' {x | h x = 0} = {x | k x = 0} := by
  obtain ⟨r, hr, hrg, hrefl, hpole⟩ := exists_reference g
  have step : ∀ f : S3 → ℝ, IsFreeSplitting f → HasGenus f g →
      ∃ T : Canon.LinkMotion (𝓡 3) S3,
        T.toFun 1 '' {x | 0 ≤ f x} = {x | 0 ≤ r x} ∧ T.toFun 1 '' {x | f x ≤ 0} = {x | r x ≤ 0} ∧
        T.toFun 1 '' {x | f x = 0} = {x | r x = 0} := fun f hf hfg => by
    obtain ⟨F, hFp, hFz⟩ := hclass f r hf hfg hr hrg
    exact Manifold3.exists_motion_of_homeomorph_sides hf.contMDiff hf.regular hr.contMDiff
      hr.regular hrefl hpole F hFp hFz
  obtain ⟨A, hA₁, hA₂, hA₀⟩ := step h hh hhg
  obtain ⟨B, hB₁, hB₂, hB₀⟩ := step k hk hkg
  have key : ∀ {P Q R : Set S3}, A.toFun 1 '' P = R → B.toFun 1 '' Q = R →
      (A.trans B.symm).toFun 1 '' P = Q := fun {P Q R} hP hQ => by
    show (fun x => B.invFun 1 (A.toFun 1 x)) '' P = Q
    rw [← image_image, hP, ← hQ, image_image]
    exact (image_congr fun x _ => B.left_inv 1 x).trans (image_id' Q)
  exact ⟨A.trans B.symm, key hA₁ hB₁, key hA₂ hB₂, key hA₀ hB₀⟩

/-- Given the classification, the end of a motion carries the pieces and the surface of a smooth
Heegaard splitting of genus `g` to those of any free splitting of genus `g`. -/
theorem exists_motion_of_isSmoothHeegaardSplitting
    (hclass : ∀ h k : S3 → ℝ, IsFreeSplitting h → HasGenus h g → IsFreeSplitting k →
      HasGenus k g → ∃ F : S3 ≃ₜ S3, (∀ x, 0 < h x ↔ 0 < k (F x)) ∧ ∀ x, h x = 0 ↔ k (F x) = 0)
    {H₁ H₂ : Set S3} (hH : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂) {k : S3 → ℝ}
    (hk : IsFreeSplitting k) (hkg : HasGenus k g) :
    ∃ T : Canon.LinkMotion (𝓡 3) S3, T.toFun 1 '' H₁ = {x | 0 ≤ k x} ∧
      T.toFun 1 '' H₂ = {x | k x ≤ 0} ∧ T.toFun 1 '' (H₁ ∩ H₂) = {x | k x = 0} := by
  obtain ⟨h, hh, hhg, h₁, h₂⟩ := exists_isFreeSplitting_sphere hH
  obtain ⟨T, hT₁, hT₂, hT₀⟩ := exists_motion hclass hh hhg hk hkg
  refine ⟨T, h₁ ▸ hT₁, h₂ ▸ hT₂, ?_⟩
  rw [← h₁, ← h₂, ← hT₀]
  congr 1
  ext x
  simp [le_antisymm_iff, and_comm]

/-- Given the classification, the sides of a free splitting of genus `g` are a smooth Heegaard
splitting, being the image of a standard one. -/
theorem isSmoothHeegaardSplitting_sides
    (hclass : ∀ h k : S3 → ℝ, IsFreeSplitting h → HasGenus h g → IsFreeSplitting k →
      HasGenus k g → ∃ F : S3 ≃ₜ S3, (∀ x, 0 < h x ↔ 0 < k (F x)) ∧ ∀ x, h x = 0 ↔ k (F x) = 0)
    {k : S3 → ℝ} (hk : IsFreeSplitting k) (hkg : HasGenus k g) :
    Manifold3.IsSmoothHeegaardSplitting g {x | 0 ≤ k x} {x | k x ≤ 0} := by
  obtain ⟨-, -, hstd⟩ := Manifold3.exists_isStandardHeegaardSplitting_proved
  obtain ⟨⟨K₁, K₂, hK⟩, hsplit⟩ := hstd g
  obtain ⟨T, h₁, h₂, -⟩ :=
    exists_motion_of_isSmoothHeegaardSplitting hclass (hsplit _ _ hK).1 hk hkg
  rw [← h₁, ← h₂]
  exact (hsplit _ _ hK).1.image
    { toEquiv := ⟨T.toFun 1, T.invFun 1, T.left_inv 1, T.right_inv 1⟩
      contMDiff_toFun := T.contMDiff_toFun_apply 1
      contMDiff_invFun := T.contMDiff_invFun_apply 1 }

/-- **Waldhausen's theorem given the classification.**  The boundary of a regular neighbourhood of
a planar wedge of `g` circles is a Heegaard surface of genus `g`, two such are ambient isotopic,
and every smooth splitting of genus `g` is isotopic to one by such a neighbourhood. -/
theorem isotopic_regularNeighbourhood
    (hclass : ∀ h k : S3 → ℝ, IsFreeSplitting h → HasGenus h g → IsFreeSplitting k →
      HasGenus k g → ∃ F : S3 ≃ₜ S3, (∀ x, 0 < h x ↔ 0 < k (F x)) ∧ ∀ x, h x = 0 ↔ k (F x) = 0)
    {Γ N : Set (EuclideanSpace ℝ (Fin 3))} (hΓ : Manifold3.IsPlanarCircleWedge g Γ)
    (hN : Manifold3.IsSmoothRegularNeighbourhood Γ N) :
    Manifold3.IsHeegaardSurface g (Knot.stereoInv '' frontier N) ∧
    (∀ {Γ' N' : Set (EuclideanSpace ℝ (Fin 3))}, Manifold3.IsPlanarCircleWedge g Γ' →
      Manifold3.IsSmoothRegularNeighbourhood Γ' N' →
      Skein.AmbientIsotopic (𝓡 3) (Knot.stereoInv '' frontier N)
        (Knot.stereoInv '' frontier N')) ∧
    ∀ {H₁ H₂ : Set S3}, Manifold3.IsSmoothHeegaardSplitting g H₁ H₂ →
      ∃ ψ : ℝ → S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
        ψ 1 '' (H₁ ∩ H₂) = Knot.stereoInv '' frontier N ∧
        ψ 1 '' H₁ = closure (Knot.stereoInv '' N)ᶜ ∧ ψ 1 '' H₂ = Knot.stereoInv '' N := by
  obtain ⟨k, hk, hkg, hneg, hpos, h0⟩ := exists_splitting_of_regularNeighbourhood hΓ hN
  refine ⟨⟨_, _, isSmoothHeegaardSplitting_sides hclass hk hkg, ?_⟩, fun {Γ' N'} hΓ' hN' => ?_,
    fun {H₁ H₂} hH => ?_⟩
  · rw [← h0]
    ext x
    simp [le_antisymm_iff, and_comm]
  · obtain ⟨k', hk', hkg', -, -, h0'⟩ := exists_splitting_of_regularNeighbourhood hΓ' hN'
    obtain ⟨T, -, -, hT⟩ := exists_motion hclass hk hkg hk' hkg'
    rw [← h0, ← h0', ← hT]
    exact Manifold3.ambientIsotopic_image_motion T _
  · obtain ⟨T, h₁, h₂, hT⟩ := exists_motion_of_isSmoothHeegaardSplitting hclass hH hk hkg
    obtain ⟨ψ, hψ, hψT⟩ := Manifold3.exists_isotopy_of_motion T
    simp only [← funext (hψT 1)] at h₁ h₂ hT
    exact ⟨ψ, hψ, hT.trans h0, h₁.trans hpos, h₂.trans hneg⟩

end WaldhausenSphere
