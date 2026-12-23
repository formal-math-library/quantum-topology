/-
Bordisms realised as smooth domains of a vector space: equivalences and gluings from ambient
diffeomorphisms.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.PlanarDomain.Diffeo.Basic

/-!
# Bordisms that are smooth domains of a vector space

For bordisms whose underlying manifolds are smooth domains of one oriented vector space `V`
(`Manifold.IsSmoothDomain`), equivalences and gluings can be produced from diffeomorphisms of the
ambient space.

## Main results

* `BordismB.Equiv.of_isSmoothDomain`: if an orientation-preserving diffeomorphism of `V` carries
  one domain onto another and matches the collars near the boundary, the two bordisms are
  equivalent.
* `BordismB.IsGluing.exists_of_isSmoothDomain`: if orientation-preserving diffeomorphisms of `V`
  place two composable domains inside a third one, so that they cover it, meet exactly along
  their common boundary, fit into a smooth bicollar there and match the collars of the third
  domain, then the third bordism is a gluing of the first two.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Two bordisms realised as smooth domains of one oriented vector space `V` are equivalent as
soon as an orientation-preserving diffeomorphism of `V` carries the first domain onto the second
and matches the collars near the boundary. -/
theorem Equiv.of_isSmoothDomain (oV : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
    {ι : W.carrier → V} {ι' : W'.carrier → V}
    (hι : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι) (hι' : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι')
    (ho : W.orientation.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, V) oV) ι)
    (ho' : W'.orientation.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, V) oV) ι')
    {F : V ≃ₜ V} (hF : PlaneDiffeo.IsOrientedDiffeo F) (hrange : F '' range ι = range ι')
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      F (ι (W.inCollar p)) = ι' (W'.inCollar p))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      F (ι (W.outCollar p)) = ι' (W'.outCollar p)) :
    W.Equiv W' := by
  have hmem : ∀ x, ∃ y, ι' y = F (ι x) := fun x => by
    have : F (ι x) ∈ range ι' := hrange ▸ mem_image_of_mem F (mem_range_self x)
    exact this
  have hmem' : ∀ y, ∃ x, ι x = F.symm (ι' y) := fun y => by
    have : ι' y ∈ F '' range ι := hrange ▸ mem_range_self y
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := this
    exact ⟨x, by rw [← hx, F.symm_apply_apply]⟩
  choose ψ hψ using hmem
  choose φ hφ using hmem'
  have hleft : ∀ x, φ (ψ x) = x := fun x => hι.injective (by rw [hφ, hψ, F.symm_apply_apply])
  have hright : ∀ y, ψ (φ y) = y := fun y => hι'.injective (by rw [hψ, hφ, F.apply_symm_apply])
  have hψs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ψ :=
    hι.contMDiff_of_ambient hι' hF.contDiff hψ
  have hφs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ :=
    hι'.contMDiff_of_ambient hι hF.contDiff_symm hφ
  refine ⟨⟨⟨ψ, φ, hleft, hright⟩, hψs, hφs⟩, fun x => ?_, ?_, ?_⟩
  · exact Manifold.IsSmoothDomain.preservesAt_of_ambient oV hψ (ho x) (ho' (ψ x))
      (hF.det_pos (ι x)) (hF.contDiff.differentiable (by simp) _)
      (hι.contMDiff.mdifferentiable (by simp) _) (hι'.contMDiff.mdifferentiable (by simp) _)
      (hψs.mdifferentiable (by simp) _)
  · obtain ⟨ε, hε, h⟩ := hin
    exact ⟨ε, hε, fun p hp => hι'.injective (by rw [← h p hp]; exact hψ _)⟩
  · obtain ⟨ε, hε, h⟩ := hout
    exact ⟨ε, hε, fun p hp => hι'.injective (by rw [← h p hp]; exact hψ _)⟩

variable {P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}

/-- Recognition of a gluing of bordisms realised as smooth domains of one oriented vector space
`V`.  Let `F₁` and `F₂` be orientation-preserving diffeomorphisms of `V` placing the domains of
`W₁ : BordismB M N` and `W₂ : BordismB N P` inside the domain of `X : BordismB M P`, so that the two
images cover it and meet exactly along `N`, the bicollar of `N` made of the two placed collars is
a local diffeomorphism of `ℝ × N` into `V` at the points of `N`, and the placed collars of `M`
and `P` are those of `X` near the boundary.  Then `X` is a gluing of `W₁` and `W₂`, along the
maps covered by `F₁` and `F₂`. -/
theorem IsGluing.exists_of_isSmoothDomain (oV : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
    {ι₁ : W₁.carrier → V} {ι₂ : W₂.carrier → V} {ι : X.carrier → V}
    (hι₁ : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι₁)
    (hι₂ : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι₂)
    (hι : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι)
    (ho₁ : W₁.orientation.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, V) oV) ι₁)
    (ho₂ : W₂.orientation.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, V) oV) ι₂)
    (ho : X.orientation.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, V) oV) ι)
    {F₁ F₂ : V ≃ₜ V} (hF₁ : PlaneDiffeo.IsOrientedDiffeo F₁)
    (hF₂ : PlaneDiffeo.IsOrientedDiffeo F₂)
    (hcover : F₁ '' range ι₁ ∪ F₂ '' range ι₂ = range ι)
    (hmeet : ∀ w₁ w₂, F₁ (ι₁ w₁) = F₂ (ι₂ w₂) ↔ ∃ y : N.carrier,
      w₁ = W₁.outCollar (Manifold.halfLineMk 0, y) ∧
        w₂ = W₂.inCollar (Manifold.halfLineMk 0, y))
    (hbi : ∀ y : N.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, V) ∞
      (bicollar W₁ W₂ (fun w => F₁ (ι₁ w)) (fun w => F₂ (ι₂ w))) (0, y))
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      F₁ (ι₁ (W₁.inCollar p)) = ι (X.inCollar p))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      F₂ (ι₂ (W₂.outCollar p)) = ι (X.outCollar p)) :
    ∃ (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      IsGluing W₁ W₂ X j₁ j₂ ∧ (∀ w, ι (j₁ w) = F₁ (ι₁ w)) ∧ ∀ w, ι (j₂ w) = F₂ (ι₂ w) := by
  have hmem₁ : ∀ w, ∃ x, ι x = F₁ (ι₁ w) := fun w => by
    have : F₁ (ι₁ w) ∈ range ι :=
      hcover ▸ Or.inl (mem_image_of_mem F₁ (mem_range_self w))
    exact this
  have hmem₂ : ∀ w, ∃ x, ι x = F₂ (ι₂ w) := fun w => by
    have : F₂ (ι₂ w) ∈ range ι :=
      hcover ▸ Or.inr (mem_image_of_mem F₂ (mem_range_self w))
    exact this
  choose j₁ hj₁ using hmem₁
  choose j₂ hj₂ using hmem₂
  have hj₁s : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ :=
    hι₁.contMDiff_of_ambient hι hF₁.contDiff hj₁
  have hj₂s : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ :=
    hι₂.contMDiff_of_ambient hι hF₂.contDiff hj₂
  have hc₁ : IsClosed (F₁ '' range ι₁) :=
    ((isCompact_range hι₁.contMDiff.continuous).image F₁.continuous).isClosed
  have hc₂ : IsClosed (F₂ '' range ι₂) :=
    ((isCompact_range hι₂.contMDiff.continuous).image F₂.continuous).isClosed
  -- images of `j₁`, `j₂` are neighbourhoods off the seam
  have hnhds₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} → range j₁ ∈ 𝓝 (j₁ w) := by
    intro w hw
    have hw' : ι (j₁ w) ∉ F₂ '' range ι₂ := by
      rintro ⟨_, ⟨w₂, rfl⟩, h⟩
      obtain ⟨y, rfl, -⟩ := (hmeet w w₂).1 ((hj₁ w).symm.trans h.symm)
      exact hw ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], rfl⟩
    have hopen : IsOpen (ι ⁻¹' (F₂ '' range ι₂)ᶜ) :=
      hc₂.isOpen_compl.preimage hι.contMDiff.continuous
    refine mem_of_superset (hopen.mem_nhds hw') ?_
    intro x hx
    have hx' : ι x ∈ F₁ '' range ι₁ ∪ F₂ '' range ι₂ := hcover ▸ mem_range_self x
    rcases hx' with ⟨_, ⟨w', rfl⟩, h⟩ | h
    · exact ⟨w', hι.injective ((hj₁ w').trans h)⟩
    · exact absurd h hx
  have hnhds₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} → range j₂ ∈ 𝓝 (j₂ w) := by
    intro w hw
    have hw' : ι (j₂ w) ∉ F₁ '' range ι₁ := by
      rintro ⟨_, ⟨w₁, rfl⟩, h⟩
      obtain ⟨y, -, rfl⟩ := (hmeet w₁ w).1 (h.trans (hj₂ w))
      exact hw ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], rfl⟩
    have hopen : IsOpen (ι ⁻¹' (F₁ '' range ι₁)ᶜ) :=
      hc₁.isOpen_compl.preimage hι.contMDiff.continuous
    refine mem_of_superset (hopen.mem_nhds hw') ?_
    intro x hx
    have hx' : ι x ∈ F₁ '' range ι₁ ∪ F₂ '' range ι₂ := hcover ▸ mem_range_self x
    rcases hx' with h | ⟨_, ⟨w', rfl⟩, h⟩
    · exact absurd h hx
    · exact ⟨w', hι.injective ((hj₂ w').trans h)⟩
  refine ⟨j₁, j₂, IsGluing.mk hj₁s.continuous hj₂s.continuous
    (hι₁.injective_of_ambient F₁.injective hj₁) (hι₂.injective_of_ambient F₂.injective hj₂)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, hj₁, hj₂⟩
  · -- cover
    refine eq_univ_of_forall fun x => ?_
    have hx' : ι x ∈ F₁ '' range ι₁ ∪ F₂ '' range ι₂ := hcover ▸ mem_range_self x
    rcases hx' with ⟨_, ⟨w', rfl⟩, h⟩ | ⟨_, ⟨w', rfl⟩, h⟩
    · exact Or.inl ⟨w', hι.injective ((hj₁ w').trans h)⟩
    · exact Or.inr ⟨w', hι.injective ((hj₂ w').trans h)⟩
  · -- the two images meet along the seam
    intro w₁ w₂
    rw [← hmeet w₁ w₂, ← hj₁, ← hj₂]
    exact ⟨fun h => congrArg ι h, fun h => hι.injective h⟩
  · intro w hw
    exact hι₁.isLocalDiffeomorphAt_of_ambient hι hF₁.contDiff hF₁.contDiff_symm hj₁
      (hnhds₁ w hw)
  · intro w _
    exact Manifold.IsSmoothDomain.preservesAt_of_ambient oV hj₁ (ho₁ w) (ho (j₁ w))
      (hF₁.det_pos (ι₁ w)) (hF₁.contDiff.differentiable (by simp) _)
      (hι₁.contMDiff.mdifferentiable (by simp) _) (hι.contMDiff.mdifferentiable (by simp) _)
      (hj₁s.mdifferentiable (by simp) _)
  · intro w hw
    exact hι₂.isLocalDiffeomorphAt_of_ambient hι hF₂.contDiff hF₂.contDiff_symm hj₂
      (hnhds₂ w hw)
  · intro w _
    exact Manifold.IsSmoothDomain.preservesAt_of_ambient oV hj₂ (ho₂ w) (ho (j₂ w))
      (hF₂.det_pos (ι₂ w)) (hF₂.contDiff.differentiable (by simp) _)
      (hι₂.contMDiff.mdifferentiable (by simp) _) (hι.contMDiff.mdifferentiable (by simp) _)
      (hj₂s.mdifferentiable (by simp) _)
  · -- the bicollar
    intro y
    obtain ⟨Φ, hy, hΦ⟩ := hbi y
    have hB : ∀ p : ℝ × N.carrier, ι (bicollar W₁ W₂ j₁ j₂ p) =
        bicollar W₁ W₂ (fun w => F₁ (ι₁ w)) (fun w => F₂ (ι₂ w)) p := by
      intro p
      unfold bicollar
      split_ifs
      · exact hj₁ _
      · exact hj₂ _
    refine hι.isLocalDiffeomorphAt (β := bicollar W₁ W₂ j₁ j₂) (γ := fun x => Φ.symm (ι x))
      (S := Φ.source) (U := ι ⁻¹' Φ.target) Φ.open_source
      (Φ.open_target.preimage hι.contMDiff.continuous) ?_ ?_ ?_ ?_ ?_ ?_ hy
    · intro p hp
      change ι (bicollar W₁ W₂ j₁ j₂ p) ∈ Φ.target
      rw [hB, hΦ hp]
      exact Φ.map_source hp
    · intro x hx
      exact Φ.map_target hx
    · intro p hp
      change Φ.symm (ι (bicollar W₁ W₂ j₁ j₂ p)) = p
      rw [hB, hΦ hp]
      exact Φ.left_inv hp
    · intro x hx
      apply hι.injective
      exact (hB _).trans ((hΦ (Φ.map_target hx)).trans (Φ.right_inv hx))
    · refine Φ.contMDiffOn_toFun.congr fun p hp => ?_
      change ι (bicollar W₁ W₂ j₁ j₂ p) = Φ p
      rw [hB, hΦ hp]
    · exact Φ.contMDiffOn_invFun.comp hι.contMDiff.contMDiffOn fun x hx => hx
  · obtain ⟨ε, hε, h⟩ := hin
    exact ⟨ε, hε, fun p hp => hι.injective ((hj₁ _).trans (h p hp))⟩
  · obtain ⟨ε, hε, h⟩ := hout
    exact ⟨ε, hε, fun p hp => hι.injective ((hj₂ _).trans (h p hp))⟩

end BordismB
