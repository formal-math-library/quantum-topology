import Canon.AlgebraicTopology.FactorizationHomology.Surface

namespace CornerDisc

open CategoryTheory Topology
open scoped ContDiff Manifold

/-- The quadrant model with corners `ℝ²_{≥0}`. -/
local notation "𝓠" => modelWithCornersEuclideanQuadrant 2

/-- For smooth local diffeomorphisms of oriented surfaces with corners, the sign of the
Jacobian of a composite is the product of the signs of the factors.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-def-disk2-s-b-algebra. -/
theorem cornerJacobianSign_comp {A B W : OrientedMfldCorners} {f : A.carrier → B.carrier}
    {g : B.carrier → W.carrier} (hf : IsLocalDiffeomorph 𝓠 𝓠 ∞ f)
    (hg : IsLocalDiffeomorph 𝓠 𝓠 ∞ g) (x : A.carrier) :
    cornerJacobianSign (g ∘ f) x = cornerJacobianSign g (f x) * cornerJacobianSign f x := by
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.2 ENat.top_ne_zero
  unfold cornerJacobianSign
  erw [mfderiv_comp x (hg.contMDiff.mdifferentiableAt hne) (hf.contMDiff.mdifferentiableAt hne)]
  rw [← sign_mul]
  exact congrArg _ (LinearMap.det_comp _ _)

/-- A map `G` out of a surface `S` is a local diffeomorphism at `s a` when `G ∘ s` is one
at `a` and `s` is a local diffeomorphism.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, §2.1, unnumbered.
Catalogue: qt-def-disk2-s-b-algebra. -/
theorem isLocalDiffeomorphAt_of_comp {A S W : OrientedMfldCorners} {s : A.carrier → S.carrier}
    {f : A.carrier → W.carrier} {G : S.carrier → W.carrier} {a : A.carrier}
    (hs : IsLocalDiffeomorph 𝓠 𝓠 ∞ s) (hf : IsLocalDiffeomorphAt 𝓠 𝓠 ∞ f a)
    (h : ∀ b, G (s b) = f b) : IsLocalDiffeomorphAt 𝓠 𝓠 ∞ G (s a) := by
  obtain ⟨Ψ, haΨ, hΨ⟩ := hs a
  obtain ⟨Φ, haΦ, hΦ⟩ := hf
  have hsa : s a = Ψ.toPartialEquiv a := hΨ haΨ
  refine ⟨Ψ.symm.trans Φ, ?_, ?_⟩
  · show s a ∈ Ψ.toPartialEquiv.target ∧ Ψ.toPartialEquiv.symm (s a) ∈ Φ.source
    rw [hsa, Ψ.toPartialEquiv.left_inv haΨ]
    exact ⟨Ψ.toPartialEquiv.map_source haΨ, haΦ⟩
  · rintro p ⟨hp₁, hp₂⟩
    change p ∈ Ψ.toPartialEquiv.target at hp₁
    change Ψ.toPartialEquiv.symm p ∈ Φ.source at hp₂
    have hq : Ψ.toPartialEquiv.symm p ∈ Ψ.source := Ψ.toPartialEquiv.map_target hp₁
    have hp : s (Ψ.toPartialEquiv.symm p) = p :=
      (hΨ hq).trans (Ψ.toPartialEquiv.right_inv hp₁)
    show G p = Φ.toPartialEquiv (Ψ.toPartialEquiv.symm p)
    calc G p = G (s (Ψ.toPartialEquiv.symm p)) := by rw [hp]
      _ = f (Ψ.toPartialEquiv.symm p) := h _
      _ = Φ.toPartialEquiv (Ψ.toPartialEquiv.symm p) := hΦ hp₂

end CornerDisc
