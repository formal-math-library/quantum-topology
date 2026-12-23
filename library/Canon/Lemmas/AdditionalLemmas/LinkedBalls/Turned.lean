/-
Cobordisms of linked balls with turned surfaces.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Equivalence
import Canon.Lemmas.FurtherNotions.LinkedBalls.Colourings
import Canon.Lemmas.FurtherNotions.LinkedBalls.RelativeBoundary

/-!
# Turned surfaces

An equivalence of cobordisms of linked balls is done in steps: the surface is turned near the inner
sphere, an isotopy that is trivial near the outer sphere carries everything along, and the surface
is turned near the outer sphere.  Turning a surface near the middle sphere changes no composite,
since composites are straightened there.

## Main definitions and results

* `AdditionalLemmas.LinkedBalls.IsTurned`: the surface is carried by an isotopy that fixes a given set.
* `AdditionalLemmas.LinkedBalls.exists_isTurned`: an equivalence is done in steps.
* `AdditionalLemmas.LinkedBalls.isComposite_of_isTurned_outer`,
  `AdditionalLemmas.LinkedBalls.isComposite_of_isTurned_inner`: turned surfaces have the same composites.
-/

open FoamCat Set Function Manifold FurtherNotions.LinkedBalls
open scoped Manifold ContDiff Topology

noncomputable section

namespace AdditionalLemmas.LinkedBalls

variable {X Y Z : BallLink}

/-- The cobordism `f'` has the inner ball of `f` and its surface, carried by an isotopy that fixes
the set `S`. -/
def IsTurned (S : Set Y.space) (f f' : BallCobordism X Y) : Prop :=
  ∃ θ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space, IsIsotopyFixing S θ ∧
    f'.embedding = f.embedding ∧ θ 1 '' f.surface.carrier = f'.surface.carrier ∧
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1)) ''
      f.surface.frames = f'.surface.frames

/-- **Steps of an equivalence.**  Between equivalent cobordisms the surface is turned near the inner
sphere, everything is carried by an isotopy that is trivial near the outer sphere, the surface is
turned near the outer sphere, and everything is carried again. -/
theorem exists_isTurned {f f' : BallCobordism X Y} (h : f.Equivalent f') :
    ∃ (f₁ f₂ f₃ : BallCobordism X Y) (V U : Set Y.space),
      (IsOpen V ∧ (𝓡∂ 4).boundary Y.space ⊆ V ∧
        IsTurned (V ∪ f.embedding '' (𝓡∂ 4).boundary X.space) f f₁) ∧
      IsCarriedTo f₁ f₂ ∧
      (IsOpen U ∧ range f₂.embedding ⊆ U ∧ IsTurned (U ∪ (𝓡∂ 4).boundary Y.space) f₂ f₃) ∧
      IsCarriedTo f₃ f' := by
  obtain ⟨D, hD, -⟩ := exists_isRegionDiffeomorph h
  obtain ⟨V₀, ψ, hV₀, hbV₀, hψ, hfe⟩ := KhovanovStudies.Ball.exists_isotopy_carrying
    f.contMDiff_embedding' f'.contMDiff_embedding' f.injective_embedding' f'.injective_embedding'
    f.preserves_embedding' f'.preserves_embedding' f.range_subset_interior'
    f'.range_subset_interior'
  have ho : ∀ y ∈ (𝓡∂ 4).boundary Y.space, (ψ 1).symm y = y := fun y hy =>
    (ψ 1).injective (((ψ 1).apply_symm_apply y).trans (hψ.2.2 1 y (hbV₀ hy)).symm)
  have hb : ∀ x, (ψ 1).symm (f'.embedding x) = f.embedding x := fun x =>
    (ψ 1).injective (((ψ 1).apply_symm_apply _).trans (hfe x).symm)
  have hi : (ψ 1).symm '' (f'.embedding '' (𝓡∂ 4).interior X.space) =
      f.embedding '' (𝓡∂ 4).interior X.space :=
    (image_image _ _ _).trans (image_congr fun x _ => hb x)
  have hD' := hD.carry (ψ 1).symm ho (fun x _ => hb x) hi
  obtain ⟨θ, φ, η, V, V', U, O, ⟨hV, hbV, hθ, hθi⟩, ⟨hV', hbV', hφ, hφf⟩, ⟨hU, hfU, hη⟩, hO, hfO,
    hfac⟩ := hD'.exists_isotopies rfl
  let f₁ := carry f f (θ 1) (fun y hy => hθ.2.2 1 y (Or.inl (hbV hy)))
    (fun _ hx => hθ.2.2 1 _ (Or.inr (mem_image_of_mem _ hx))) hθi
  let f₂ := carry f₁ f (φ 1) (fun y hy => hφ.2.2 1 y (hbV' hy)) (fun x _ => hφf x)
    ((image_image _ _ _).trans (image_congr fun x _ => hφf x))
  let f₃ := carry f₂ f (η 1) (fun y hy => hη.2.2 1 y (Or.inr hy))
    (fun x _ => hη.2.2 1 _ (Or.inl (hfU (mem_range_self x))))
    ((image_congr fun y hy => hη.2.2 1 y (Or.inl (hfU (image_subset_range _ _ hy)))).trans
      (image_id' _))
  have hψψ : ⇑(ψ 1) ∘ ⇑(ψ 1).symm = id := funext (ψ 1).apply_symm_apply
  have hreg : ∀ p ∈ f.surface.frames, p.1.proj ∈ O ∩ region f ∧ p.2.proj ∈ O ∩ region f :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := FloerLinks.LinkedBall.UnitCoordinates.proj_eq_of_mem_frames hp
      exact ⟨⟨hfO h1, f.surface_subset' h1⟩, h2 ▸ ⟨hfO h1, f.surface_subset' h1⟩⟩
  refine ⟨f₁, f₂, f₃, V, U, ⟨hV, hbV, θ, hθ, rfl, rfl, rfl⟩,
    ⟨V', φ, hV', hbV', hφ, hφf, rfl, rfl, rfl⟩, ⟨hU, hfU, η, hη, rfl, rfl, rfl⟩, V₀, ψ, hV₀, hbV₀,
    hψ, hfe, ?_, ?_, by simp⟩
  · have e : f₃.surface.carrier = (ψ 1).symm '' f'.surface.carrier := by
      refine Eq.trans ?_ hD'.image_carrier
      show η 1 '' (φ 1 '' (θ 1 '' f.surface.carrier)) = _
      rw [image_image, image_image]
      exact image_congr fun y hy => (hfac y ⟨hfO hy, f.surface_subset' hy⟩).symm
    rw [e, ← image_comp, hψψ, image_id]
  · have e : f₃.surface.frames = Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1).symm)
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1).symm) '' f'.surface.frames := by
      refine Eq.trans ?_ hD'.image_frames
      have h4 : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (φ 1 ∘ θ 1) := (φ 1).contMDiff.comp (θ 1).contMDiff
      refine ((congrArg _ (image_frames_comp (φ 1).contMDiff (θ 1).contMDiff _)).trans
        (image_frames_comp (η 1).contMDiff h4 _)).trans (image_congr fun p hp => ?_)
      exact Prod.ext
        (tangentMapWithin_eq_of_eqOn ((η 1).contMDiff.comp h4) hO hfac (hreg p hp).1).symm
        (tangentMapWithin_eq_of_eqOn ((η 1).contMDiff.comp h4) hO hfac (hreg p hp).2).symm
    rw [e, image_frames_comp (ψ 1).contMDiff (ψ 1).symm.contMDiff, hψψ, tangentMap_id,
      Prod.map_id, image_id]

/-- Turning the outer surface near the middle sphere changes no composite. -/
theorem isComposite_of_isTurned_outer {f : BallCobordism X Y} {g g' : BallCobordism Y Z}
    {h : BallCobordism X Z} {V : Set Z.space} (hV : IsOpen V) (hbV : (𝓡∂ 4).boundary Z.space ⊆ V)
    (hg : IsTurned (V ∪ g.embedding '' (𝓡∂ 4).boundary Y.space) g g') (hc : h.IsComposite f g') :
    h.IsComposite f g := by
  obtain ⟨θ, hθ, he', hs, hf⟩ := hg
  obtain ⟨U, V', φ, χ, hU, hUe, hφ, hV', hbV', hχ, he, hc, hfr⟩ :=
    BallCobordism.isComposite_iff.1 hc
  rw [he'] at hχ he hc hfr
  refine BallCobordism.isComposite_iff.2 ⟨U, V' ∩ V, φ, fun t => (θ t).trans (χ t), hU, hUe, hφ,
    hV'.inter hV, subset_inter hbV' hbV, isIsotopyFixing_comp hχ hθ, he, ?_, ?_⟩
  · rw [hc, ← hs]
    exact congrArg (· ∪ _) (image_image _ _ _)
  · rw [hfr, ← hf]
    exact congrArg (· ∪ _) (image_frames_comp (χ 1).contMDiff (θ 1).contMDiff _)

/-- Turning the inner surface near the middle sphere changes no composite. -/
theorem isComposite_of_isTurned_inner {f f' : BallCobordism X Y} {g : BallCobordism Y Z}
    {h : BallCobordism X Z} {U : Set Y.space} (hU : IsOpen U) (hfU : range f.embedding ⊆ U)
    (hf : IsTurned (U ∪ (𝓡∂ 4).boundary Y.space) f f') (hc : h.IsComposite f' g) :
    h.IsComposite f g := by
  obtain ⟨θ, hθ, he', hs, hf⟩ := hf
  obtain ⟨U', V, φ, χ, hU', hUe, hφ, hV, hbV, hχ, he, hc, hfr⟩ := BallCobordism.isComposite_iff.1 hc
  rw [he'] at hUe he
  refine BallCobordism.isComposite_iff.2 ⟨U' ∩ U, V, fun t => (θ t).trans (φ t), χ, hU'.inter hU,
    subset_inter hUe hfU, isIsotopyFixing_comp hφ hθ, hV, hbV, hχ, he, ?_, ?_⟩
  · rw [hc, ← hs]
    exact congrArg (_ ∪ ·) (image_image _ _ _)
  · rw [hfr, ← hf]
    exact congrArg (_ ∪ ·) (image_frames_comp
      (g.contMDiff_embedding'.comp (φ 1).contMDiff) (θ 1).contMDiff _)

end AdditionalLemmas.LinkedBalls

end
