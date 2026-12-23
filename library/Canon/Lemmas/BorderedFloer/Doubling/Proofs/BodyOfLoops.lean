/-
A body in a handlebody with null-homotopic curves is a handlebody in which they bound discs.
-/
import Canon.Lemmas.BorderedFloer.Doubling.Proofs.HandlebodyInSphere
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.HandlebodyCut

/-!
# Bodies with null-homotopic curves

A compact part of a space which is a three-manifold embeddable in a handlebody is a handlebody as
soon as `g` disjoint curves of its boundary, a surface of genus `g` that stays connected without
them, are null-homotopic in it; and then they bound discs in it.

## Main result

* `BorderedFloer.Doubling.exists_handlebody_of_loops`.
-/

noncomputable section

open Set Function Metric Topology Canon

namespace BorderedFloer.Doubling

/-- **A body with null-homotopic curves** is a handlebody, in which the curves bound discs. -/
theorem exists_handlebody_of_loops {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*} {g : ℕ}
    {U F : Set X} (hUc : IsCompact U) (hU : TopManifold.IsTopologicalManifold 3 U) (hFU : F ⊆ U)
    (hb : TopManifold.boundary 3 U = (Subtype.val ⁻¹' F : Set U)) (hF : Surface.IsOfType F g 0 0)
    {n : ℕ} {i : U → Manifold3.handlebody n} (hi : IsEmbedding i) {c : ι → Set X} (σ : Fin g ≃ ι)
    (hcF : ∀ a, c a ⊆ F)
    (hloop : ∀ a, ∃ f : C(Circle, U), f.Nullhomotopic ∧ Injective f ∧
      (range fun u => (f u : X)) = c a)
    (hd : Pairwise fun a b => Disjoint (c a) (c b)) (hk : IsConnected (F \ ⋃ a, c a)) :
    (∃ Φ : U ≃ₜ Manifold3.handlebody g,
      ∀ x : U, (x : X) ∈ F ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)) ∧
    ∀ a, ∃ D : closedBall (0 : ℂ) 1 → X, IsEmbedding D ∧ range D ⊆ U ∧
      (∀ z, D z ∈ F ↔ ‖(z : ℂ)‖ = 1) ∧ D '' {z | ‖(z : ℂ)‖ = 1} = c a := by
  have := isCompact_iff_compactSpace.1 hUc
  obtain ⟨_, hi'⟩ := exists_isEmbedding_sphereThree hi
  choose f hfn hfi hfc using hloop
  have hfr : ∀ a, range (f a) = Subtype.val ⁻¹' c a := fun a => by
    rw [← hfc a]
    ext x
    exact ⟨fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
  have hfu : (⋃ a, range (f (σ a))) = (Subtype.val ⁻¹' (⋃ a, c a) : Set U) := by
    rw [σ.surjective.iUnion_comp fun a => range (f a), preimage_iUnion]
    exact iUnion_congr hfr
  have hFi : IsEmbedding (inclusion hFU) := IsEmbedding.inclusion hFU
  obtain ⟨Φ⟩ := nonempty_homeomorph_handlebody hU hi' (g := g) (f := fun a => f (σ a))
    (hF.of_homeomorph (hFi.toHomeomorph.trans (Homeomorph.setCongr (by
      rw [hb, range_inclusion]; rfl))))
    (fun a => ((f _).continuous.isClosedEmbedding (hfi _)).isEmbedding) (fun a => hfn _)
    (fun a => by rw [hb, hfr]; exact preimage_mono (hcF _))
    (fun a b hab => by
      show Disjoint (range (f (σ a))) (range (f (σ b)))
      rw [hfr, hfr]
      exact (hd (σ.injective.ne hab)).preimage _)
    (by
      rw [hfu, hb, ← preimage_sdiff]
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx⟩ := hk.nonempty
        exact ⟨⟨x, hFU hx.1⟩, hx⟩
      · refine IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (sdiff_subset.trans hFU)]
        exact hk.isPreconnected)
  have hΦ : ∀ x : U, (x : X) ∈ F ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) := fun x => by
    have h := Set.ext_iff.1 (Bridge.image_manifoldBoundary_eq_of_homeomorph_handlebody Φ) x
    rw [← hU.boundary_eq_other, hb, Subtype.image_preimage_coe, inter_eq_right.2 hFU] at h
    exact h.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
  obtain ⟨G, d, hG⟩ := Gluing.exists_isBallCut_of_loops hFU Φ hΦ σ (fun a => ⟨f a, hfn a, hfi a,
    fun u => hcF a ((hfc a).le (mem_range_self u)), hfc a⟩) hd hk
  exact ⟨⟨Φ, hΦ⟩, hG.exists_spanningDisc⟩

end BorderedFloer.Doubling
