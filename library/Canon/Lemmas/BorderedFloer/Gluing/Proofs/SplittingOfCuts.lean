/-
Pointed Heegaard diagrams from cut balls on the two sides of an embedded surface.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBallHandlebody
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.Port.Topology.RadialExtension

/-!
# Splittings from cut balls

A closed surface with two families of circles is embedded, and two bodies that meet in it and cover
the space are cut into balls along the lower and the upper circles.  Then both are handlebodies
with the surface as frontier and the circles bound discs in them: the image is a pointed Heegaard
diagram of the space.

## Main result

* `BorderedFloer.Gluing.isPointedHeegaardDiagram_of_isBallCut`.
-/

noncomputable section

open Set Metric Function Topology

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The circle as the unit sphere of the plane. -/
private def circleSphere : Circle ≃ₜ sphere (0 : ℂ) 1 where
  toFun u := ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)⟩
  invFun z := ⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 z.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- A curve of a cut ball bounds a disc along any of its parametrisations. -/
theorem IsBallCut.exists_disc_of_circle {ι : Type*} {U F : Set M} {c : ι → Set M} {G : E3 → M}
    {d : ι × Bool → E2 → E3} (h : IsBallCut U F c G d) {i : ι} {γ : Circle → M}
    (hγ : IsEmbedding γ) (hr : range γ = c i) :
    ∃ D : closedBall (0 : ℂ) 1 → M, IsEmbedding D ∧ range D ⊆ U ∧
      (∀ z, D z ∈ F ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = γ u := by
  obtain ⟨D, hD, hDU, hDF, hDc⟩ := h.exists_spanningDisc i
  let b : sphere (0 : ℂ) 1 → M := fun z => D ⟨z, sphere_subset_closedBall z.2⟩
  have hb : IsEmbedding b := hD.comp (IsEmbedding.inclusion sphere_subset_closedBall)
  have hbr : range b = range γ := by
    rw [hr, ← hDc]
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.1 z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  let φ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := circleSphere.symm.trans
    ((hγ.toHomeomorph.trans (Homeomorph.setCongr hbr.symm)).trans hb.toHomeomorph.symm)
  have hφ : ∀ u, b (φ (circleSphere u)) = γ u := fun u => by
    have h1 : ∀ v, b (hb.toHomeomorph.symm v) = v := fun v =>
      congrArg Subtype.val (hb.toHomeomorph.apply_symm_apply v)
    show b (hb.toHomeomorph.symm _) = _
    rw [h1]
    rfl
  let R : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    (Port.radialHomeomorph φ).subtype fun z => by simp
  refine ⟨fun z => D (R z), hD.comp R.isEmbedding, (range_comp_subset_range _ _).trans hDU,
    fun z => ?_, fun z u hzu => ?_⟩
  · rw [hDF]
    exact iff_of_eq (congrArg (· = 1) (Port.norm_radialHomeomorph φ z))
  · rw [← hφ]
    refine congrArg D (Subtype.ext ?_)
    show Port.radialHomeomorph φ (z : ℂ) = _
    rw [hzu]
    exact Port.radialHomeomorph_coe φ (circleSphere u)

/-- A cut ball along the circles of a family with connected complement on an embedded surface is
a handlebody, and the circles bound discs in it. -/
private theorem exists_side {S : Type*} [TopologicalSpace S] [CompactSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) {θ : S → M} (hθ : IsEmbedding θ) {ι : Type*} (σ : Fin g ≃ ι)
    {γ : ι → Circle → S} (hγ : ∀ i, IsEmbedding (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hk : IsConnected (⋃ i, range (γ i))ᶜ) {A B : Set M} (hAB : A ∩ B = range θ) {G : E3 → M}
    {d : ι × Bool → E2 → E3}
    (h : IsBallCut A (range θ) (fun i => θ '' range (γ i)) G d) :
    (∃ e : A ≃ₜ Manifold3.handlebody g, ∀ x : A,
      (x : M) ∈ B ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)) ∧
    ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ A ∧
      (∀ z, F z ∈ B ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = (θ ∘ γ i) u := by
  have hmem : ∀ {x}, x ∈ A → (x ∈ B ↔ x ∈ range θ) := fun hx => by
    rw [← hAB]
    exact ⟨fun hB => ⟨hx, hB⟩, fun h' => h'.2⟩
  have hk' : IsConnected (range θ \ ⋃ i, θ '' range (γ i)) := by
    rw [← image_iUnion, ← image_univ, ← image_sdiff hθ.injective, ← compl_eq_univ_sdiff]
    exact hk.image θ hθ.continuous.continuousOn
  refine ⟨?_, fun i => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := h.exists_homeomorph_handlebody σ
      (isCompact_range hθ.continuous).isClosed (hS.of_homeomorph hθ.toHomeomorph)
      (fun i => ⟨fun u => ⟨θ (γ i u), mem_range_self _⟩,
        IsEmbedding.subtypeVal.of_comp_iff.1 (hθ.comp (hγ i)), by
          ext ⟨x, hx⟩
          simp [Subtype.ext_iff]⟩)
      (fun i j hij => (disjoint_image_iff hθ.injective).2 (hd hij)) hk'
    exact ⟨Φ, fun x => (hmem x.2).trans (hΦ x)⟩
  · obtain ⟨F, hF, hFA, hFr, hFc⟩ :=
      h.exists_disc_of_circle (i := i) (hθ.comp (hγ i)) (range_comp θ (γ i))
    exact ⟨F, hF, hFA, fun z => (hmem (hFA (mem_range_self z))).trans (hFr z), hFc⟩

/-- **A pointed Heegaard diagram from two cut balls**, for an embedded closed surface with two
families of circles that have connected complements and cross transversally. -/
theorem isPointedHeegaardDiagram_of_isBallCut {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {g : ℕ} (hS : Surface.IsOfType S g 0 0) {α β : Fin g → Circle → S} {w : S}
    (hα : ∀ i, IsEmbedding (α i)) (hβ : ∀ j, IsEmbedding (β j))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hβd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hαk : IsConnected (Manifold3.circleSet α)ᶜ) (hβk : IsConnected (Manifold3.circleSet β)ᶜ)
    (hw : w ∉ Manifold3.circleSet α ∪ Manifold3.circleSet β)
    (hc : ∀ p ∈ Manifold3.circleSet α ∩ Manifold3.circleSet β, ∃ c,
      Manifold3.IsCrossingChart univ (Manifold3.circleSet α) (Manifold3.circleSet β) p c)
    {θ : S → M} (hθ : IsEmbedding θ) {H₁ H₂ : Set M} (hr : range θ = H₁ ∩ H₂)
    (hun : H₁ ∪ H₂ = univ) {G₁ G₂ : E3 → M} {d₁ d₂ : Fin g × Bool → E2 → E3}
    (h₁ : IsBallCut H₁ (range θ) (fun i => θ '' range (α i)) G₁ d₁)
    (h₂ : IsBallCut H₂ (range θ) (fun i => θ '' range (β i)) G₂ d₂) :
    Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ (fun i => θ ∘ α i) (fun j => θ ∘ β j)
      fun _ => θ w := by
  obtain ⟨he₁, hd₁⟩ := exists_side hS hθ (Equiv.refl _) hα hαd hαk hr.symm h₁
  obtain ⟨he₂, hd₂⟩ := exists_side hS hθ (Equiv.refl _) hβ hβd hβk
    ((inter_comm H₂ H₁).trans hr.symm) h₂
  have hcs : ∀ γ : Fin g → Circle → S,
      Manifold3.circleSet (fun i => θ ∘ γ i) = θ '' Manifold3.circleSet γ := fun γ => by
    rw [Manifold3.circleSet, Manifold3.circleSet, image_iUnion]
    simp only [range_comp]
  have hα' : Manifold3.circleSet (ι := Fin (g + 1 - 1)) (fun i => θ ∘ α i) =
      θ '' Manifold3.circleSet α := hcs α
  have hβ' : Manifold3.circleSet (ι := Fin (g + 1 - 1)) (fun j => θ ∘ β j) =
      θ '' Manifold3.circleSet β := hcs β
  have hcomp : ∀ {L : Set S}, IsConnected Lᶜ → w ∉ L → ∀ x ∈ (H₁ ∩ H₂) \ θ '' L,
      ∃! _m : Fin 1, θ w ∈ connectedComponentIn ((H₁ ∩ H₂) \ θ '' L) x := by
    intro L hL hw x hx
    have hLi : (H₁ ∩ H₂) \ θ '' L = θ '' Lᶜ := by
      rw [← hr, ← image_univ, ← image_sdiff hθ.injective, ← compl_eq_univ_sdiff]
    rw [hLi] at hx ⊢
    exact ⟨0, (hL.image θ hθ.continuous.continuousOn).isPreconnected.subset_connectedComponentIn
      hx Subset.rfl (mem_image_of_mem θ hw), fun _ _ => Subsingleton.elim _ _⟩
  exact
  { isHeegaardSplitting := ⟨hun, he₁, he₂⟩
    lower_isEmbedding := fun i => hθ.comp (hα i)
    upper_isEmbedding := fun i => hθ.comp (hβ i)
    lower_subset := fun i => hr ▸ range_comp_subset_range _ _
    upper_subset := fun i => hr ▸ range_comp_subset_range _ _
    lower_disjoint := fun i j hij => by
      simpa only [range_comp] using (disjoint_image_iff hθ.injective).2 (hαd hij)
    upper_disjoint := fun i j hij => by
      simpa only [range_comp] using (disjoint_image_iff hθ.injective).2 (hβd hij)
    lower_bounds := hd₁
    upper_bounds := hd₂
    transverse := fun p hp => by
      rw [hα', hβ', ← image_inter hθ.injective] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨c, hc⟩ := hc q hq
      have hc' := hc.imageChart hθ
      rw [hα', hβ']
      have hS : θ '' univ = H₁ ∩ H₂ := by rw [image_univ, hr]
      rw [← hS]
      exact ⟨_, hc'⟩
    basepoint_pos := one_pos
    basepoint_injective := fun _ _ _ => Subsingleton.elim _ _
    basepoint_mem := fun _ => ⟨hr ▸ mem_range_self _, by
      rw [hα', hβ', ← image_union, hθ.injective.mem_set_image]
      exact hw⟩
    lower_component := by
      rw [hα']; exact hcomp hαk fun h => hw (.inl h)
    upper_component := by
      rw [hβ']; exact hcomp hβk fun h => hw (.inr h) }

end BorderedFloer.Gluing
