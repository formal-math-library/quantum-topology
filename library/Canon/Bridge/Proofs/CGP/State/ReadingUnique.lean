/-
Two readings of one decorated cobordism are diffeomorphic.
-/
import Canon.Bridge.Proofs.CGP.State.Followed
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback

/-!
# Readings of one decorated cobordism

Graphs that follow one graph and agree at their free ends are carried onto each other by the
identity, so any two decorated cobordisms of the other part of the library that read one decorated cobordism
of this library are diffeomorphic.

## Main results

* `CGP.CobordismGraph.IsFollowedBy.map`: following is kept by diffeomorphisms.
* `CGP.DecoratedCobordism.IsReading.isDiffeomorphic`: two readings are diffeomorphic.
-/

open scoped Manifold ContDiff
open BordismB QuantumGroup UnrolledSl2 Set Function

noncomputable section

namespace CGP

/-- The model vector space of a cobordism. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' : DecoratedSurface r}

namespace CobordismGraph

variable {W : BordismB S.surface S'.surface} {T : CobordismGraph (S := S) (S' := S') W}
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y]
  [IsManifold (Canon.collarModel 2) ∞ Y]
  {G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) Y}
  {J : W.carrier → Y}

variable {Y' : Type} [TopologicalSpace Y']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y']
  [IsManifold (Canon.collarModel 2) ∞ Y']

/-- **Following is kept by diffeomorphisms.** -/
theorem IsFollowedBy.map (hG : T.IsFollowedBy G J)
    (hJ : MDifferentiable (𝓡∂ (2 + 1)) (Canon.collarModel 2) J)
    (φ : Y ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ Y') :
    T.IsFollowedBy (G.map φ.contMDiff φ.injective
      fun x => (φ.mfderivToContinuousLinearEquiv (by simp) x).injective) (φ ∘ J) where
  strand e t ht := by
    have ht' : t ∈ G.domain e := by rcases e with i | i <;> exact ht
    rcases hG.strand e t ht' with h | ⟨z, hz, w, a, ha, h1, h2, h3, h4, h5⟩
    · exact Or.inl h
    refine Or.inr ⟨z, hz, w, a, ha, ?_, ?_, ?_, ?_, h5⟩
    · exact (G.curve_map φ.contMDiff φ.injective _ e t).trans (congrArg φ h1)
    · rcases e with i | i <;> exact h2
    · refine (G.velocity_map φ.contMDiff φ.injective _ e ht').trans ?_
      rw [mfderiv_comp z.1 (φ.mdifferentiable (by simp) _) (hJ z.1), h1, h3]
      exact map_smul _ _ _
    · refine (congrArg (fun v : TangentBundle (Canon.collarModel 2) Y' => (v.2 : E₂))
        (G.band_map φ.contMDiff φ.injective _ e t)).trans ?_
      show mfderiv (Canon.collarModel 2) (Canon.collarModel 2) φ (G.curve e t) (G.band e t).2 = _
      rw [mfderiv_comp z.1 (φ.mdifferentiable (by simp) _) (hJ z.1), h1]
      exact congrArg _ h4
  strand_surj z hz := by
    obtain ⟨e, t, ht, h⟩ := hG.strand_surj z hz
    refine ⟨e, t, ?_, ?_⟩
    · rcases e with i | i <;> exact ht
    · exact (G.curve_map φ.contMDiff φ.injective _ e t).trans (congrArg φ h)
  coupon c := by
    obtain ⟨w, hw, ⟨ρ, hρ, hc⟩, hl⟩ := hG.coupon c
    exact ⟨w, hw, ⟨ρ, hρ, fun q hq hq' => congrArg φ (hc q hq hq')⟩, hl⟩
  coupon_surj w hw := by
    obtain ⟨c, hc⟩ := hG.coupon_surj w hw
    refine ⟨c, ?_⟩
    show (φ ∘ G.coupon c) '' Icc (0 : ℝ × ℝ) 1 = _
    rw [image_comp, hc, image_comp]

end CobordismGraph

namespace DecoratedCobordism

variable {M : DecoratedCobordism S S'} {W₁ W₂ : Canon.DecoratedCobordism S.toOther S'.toOther}
  {J₁ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W₁.Carrier}
  {J₂ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W₂.Carrier}

/-- **Two readings of one decorated cobordism are diffeomorphic.** -/
theorem IsReading.isDiffeomorphic (h₁ : M.IsReading W₁ J₁) (h₂ : M.IsReading W₂ J₂) :
    W₁.IsDiffeomorphic W₂ := by
  let φ : W₁.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ W₂.Carrier := J₁.symm.trans J₂
  have hφJ : ⇑φ ∘ J₁ = J₂ := funext fun x => congrArg J₂ (J₁.symm_apply_apply x)
  have hin : ∀ x, φ (W₁.bordism.inFace x) = W₂.bordism.inFace x := fun x => by
    rw [← h₁.inFace x, ← h₂.inFace x]
    exact congrFun hφJ _
  have hout : ∀ y, φ (W₁.bordism.outFace y) = W₂.bordism.outFace y := fun y => by
    rw [← h₁.outFace y, ← h₂.outFace y]
    exact congrFun hφJ _
  have hi : ∀ x, Injective (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) φ x) :=
    fun x => (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  let G := W₁.graph.map φ.contMDiff φ.injective hi
  have hmap : Canon.EmbeddedRibbonGraph.IsCarriedBy φ W₁.graph G :=
    .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  have hfollow : M.graph.IsFollowedBy G J₂ := hφJ ▸
    h₁.toIsFollowedBy.map (J₁.mdifferentiable (by simp)) φ
  obtain ⟨hf, hf'⟩ := freeEndsLie_map W₁ W₂ φ hin hout hi
  have hid : Canon.EmbeddedRibbonGraph.IsCarriedBy id G W₂.graph :=
    hfollow.isCarriedBy h₂.toIsFollowedBy hf hf'
  refine ⟨h₁.weight.trans h₂.weight.symm, φ, ?_, hin, hout,
    Canon.EmbeddedRibbonGraph.IsCarriedBy.trans (g := id) φ.contMDiff contMDiff_id
      (fun x => by
        rw [Canon.differential, mfderiv_id]
        exact fun a b hab => hab) hmap hid, ?_⟩
  · exact h₁.toIsPlainReading.isOrientationPreserving_of_comp_eq h₂.toIsPlainReading
      mdifferentiable_id (fun x => Manifold.Orientation.preservesAt_id _ x)
      fun x => congrFun hφJ x
  -- the classes
  have hmem : ∀ p : W₁.Complement, φ p.1 ∉ W₂.graph.image := fun p hp => p.2 <| by
    obtain ⟨x, hx, e⟩ := h₂.image.subset hp
    exact h₁.image.superset ⟨x, hx,
      (congrArg J₁ (J₂.injective e)).trans (J₁.apply_symm_apply p.1)⟩
  let f : C(W₁.Complement, W₂.Complement) := ⟨fun p => ⟨φ p.1, hmem p⟩,
    (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' W₁.basePoints) (Subtype.val ⁻¹' W₂.basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨x, hx, (hin x).symm.trans (congrArg φ e)⟩
    · exact Or.inr ⟨y, hy, (hout y).symm.trans (congrArg φ e)⟩
  refine ⟨f, hf, fun _ => rfl, ?_⟩
  obtain ⟨j, hj, hjv, hω⟩ := h₂.toIsPlainReading.exists_complementMap
  rw [hω, map_neg, Canon.RelativeCohomologyOne.map_map,
    h₁.omega (j.comp f) (hj.comp hf) fun p => by
      show J₁ (j (f p)).1 = p.1
      exact φ.injective ((congrFun hφJ _).trans (hjv (f p)))]

end DecoratedCobordism

end CGP

end
