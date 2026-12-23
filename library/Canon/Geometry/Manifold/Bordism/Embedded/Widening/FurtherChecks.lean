import Canon.Geometry.Manifold.Bordism.Embedded

universe u

open Set

noncomputable section

namespace Manifold

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pushing `M ⊆ V × ℝ` into `V' × ℝ` along the inclusion of subspaces `V ≤ V'` keeps it
transverse to the level `c`: a witnessing curve is pushed along the same inclusion, which is
linear and keeps the height.
Catalogue: qt-con-precob-n. -/
theorem isTransverseAt_image_inclusion {V V' : Submodule ℝ W} (h : V ≤ V')
    {M : Set (V × ℝ)} {c : ℝ} (hM : IsTransverseAt V M c) :
    IsTransverseAt V' (Prod.map (Submodule.inclusion h) id '' M) c := by
  rintro _ ⟨x, hx, rfl⟩ hc
  obtain ⟨γ, hγ, h0, hev, hd⟩ := hM x hx hc
  let L : V × ℝ →L[ℝ] V' × ℝ :=
    (V.subtypeL.codRestrict V' fun v => h v.2).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hL : ∀ q, L q = Prod.map (Submodule.inclusion h) id q := fun _ => rfl
  have hγd : HasDerivAt γ (deriv γ 0) 0 :=
    ((hγ.differentiable (by simp)).differentiableAt).hasDerivAt
  refine ⟨L ∘ γ, L.contDiff.comp hγ, by simp only [Function.comp_apply, h0, hL], ?_, ?_⟩
  · exact hev.mono fun s hs => ⟨γ s, hs, (hL _).symm⟩
  · rw [(L.hasFDerivAt.comp_hasDerivAt 0 hγd).deriv]
    exact hd

end Manifold
