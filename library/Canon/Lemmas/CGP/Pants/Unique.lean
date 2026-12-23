/-
Two pants of the same degrees are diffeomorphic decorated cobordisms.
-/
import Canon.Lemmas.CGP.Pants.ClassUnique
import Canon.Lemmas.CGP.SpaceModel

/-!
# Uniqueness of the pants

The maps to space of two pants of the same degrees have the same image, are radial near the ends
and carry the graphs to one figure, so the diffeomorphism which commutes with them carries the
graph to the graph.  It carries the class to a class with the same values on the paths of
negative height and on the circles around the segments of the axis, hence to the class.

## Main results

* `CGP.DecoratedCobordism.IsPants.isDiffeomorphic`: two pants are diffeomorphic.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set Filter

noncomputable section

namespace CGP.DecoratedCobordism

open Pants

variable {r : ℕ} [NeZero r] {k l j : ℤ} {h : j = k + l}
  {M M' : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)}

/-- **Uniqueness of the pants.**  Two pants of the same degrees are diffeomorphic decorated
cobordisms. -/
theorem IsPants.isDiffeomorphic (hM : M.IsPants k l j h) (hM' : M'.IsPants k l j h) :
    M.IsDiffeomorphic M' := by
  obtain ⟨ι, hι, ⟨ε, hε, hcol⟩, hfig, hlow, hw⟩ := hM
  obtain ⟨ι', hι', ⟨ε', hε', hcol'⟩, hfig', hlow', hw'⟩ := hM'
  obtain ⟨ψ, hψ, hψι⟩ := exists_isBordismEquiv_of_isSpaceModel hι hι' (lt_min hε hε')
    (fun p hp => by
      obtain ⟨u, x | x⟩ := p
      · exact (hcol u (hp.trans_le (min_le_left _ _)) x).1.trans
          (hcol' u (hp.trans_le (min_le_right _ _)) x).1.symm
      · exact (hcol u (hp.trans_le (min_le_left _ _)) x).2.1.trans
          (hcol' u (hp.trans_le (min_le_right _ _)) x).2.1.symm)
    (fun p hp => (hcol p.1 (hp.trans_le (min_le_left _ _)) p.2).2.2.trans
      (hcol' p.1 (hp.trans_le (min_le_right _ _)) p.2).2.2.symm)
  have hsame : (M.graph.figure.map ψ).IsSame M'.graph.figure :=
    .of_eq (ManifoldFigure.map_eq_of_image_eq hι' (ψ.mdifferentiable (by simp)) hψι
      (hfig.trans hfig'.symm))
  have hsupp := mem_support_iff_of_pants hι hε hcol hfig
  have hsupp' := mem_support_iff_of_pants hι' hε' hcol' hfig'
  let Q : C(↥(M.graph.support)ᶜ, ↥(M'.graph.support)ᶜ) :=
    ⟨fun q => ⟨ψ q, fun hq => q.2 ((hsupp _).2 (hψι q ▸ (hsupp' _).1 hq))⟩,
      (ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hQ : MapsTo Q M.graph.basePoints M'.graph.basePoints := by
    rintro q (⟨y, hy, hyq⟩ | ⟨y, hy, hyq⟩)
    · exact Or.inl ⟨y, hy, (hψ.apply_inEnd y).symm.trans (congrArg ψ hyq)⟩
    · exact Or.inr ⟨y, hy, (hψ.apply_outEnd y).symm.trans (congrArg ψ hyq)⟩
  refine ⟨ψ, hψ, hsame, ⟨Q, hQ, fun _ => rfl, ?_⟩, hw.trans hw'.symm⟩
  refine cohomologyClass_eq_of_pants_of_circles hι hε hcol hfig hlow _
    (fun y₀ y₁ h₀ h₁ γ hγ => ?_) fun x₀ hx₀ f hf z δ hδ => ?_
  · rw [relativeCohomology.evalPath_map]
    refine hlow' _ _ _ _ _ fun t => ?_
    show (ι' (ψ (γ t).1)).2.2 < 0
    rw [hψι]
    exact hγ t
  -- both classes have the degree of `V_0` on the circle
  obtain ⟨g, hg, ρ, hcolρ, hdisc⟩ := exists_circle_of_pants hι hε hcol hfig hx₀
  obtain ⟨g', hg', ρ', hcolρ', hdisc'⟩ := exists_circle_of_pants hι' hε' hcol' hfig' hx₀
  obtain rfl : f = g :=
    ContinuousMap.ext fun w => Subtype.ext (hι.2.1 ((hf w).trans (hg w).symm))
  obtain rfl : g' = Q.comp f := ContinuousMap.ext fun w => Subtype.ext <| hι'.2.1 <|
    (hg' w).trans ((hf w).symm.trans (hψι _).symm)
  obtain ⟨hn, p, u, v, y, γ, h1, h2, h3, hdeg⟩ := M.compatible ρ
  obtain ⟨hn', p', u', v', y', γ', h1', h2', h3', hdeg'⟩ := M'.compatible ρ'
  obtain ⟨w, δ₁, hδ₁, heval⟩ := hdisc hn p u v y γ h1 h2 h3
  obtain ⟨w', δ₂, hδ₂, heval'⟩ := hdisc' hn' p' u' v' y' γ' h1' h2' h3'
  rw [hcolρ, hasDegree_typicalModule_iff, heval] at hdeg
  rw [hcolρ', hasDegree_typicalModule_iff, heval'] at hdeg'
  rw [relativeCohomology.evalLoop_map Q hQ,
    puncturedDisc.evalLoop_map_circle_eq_of_winding_eq _ f δ δ₁ (hδ.trans hδ₁.symm)]
  refine Eq.trans ?_ (neg_injective (hdeg'.trans hdeg.symm))
  exact puncturedDisc.evalLoop_map_circle_eq_of_winding_eq _ (Q.comp f) δ δ₂
    (hδ.trans hδ₂.symm) _

end CGP.DecoratedCobordism
