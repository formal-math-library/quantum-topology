/-
Composites of cobordisms of linked balls are unions along the middle sphere.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Proofs.Composites
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.RegionDiffeomorph
import Canon.Lemmas.FurtherNotions.RadialUnits

/-!
# Composites are unions

A composite of two cobordisms of linked balls straightens both of them at the middle sphere.  Up to
isotopy this is nothing but gluing: a cobordism is isotopic to a composite exactly if cobordisms
isotopic to the three fit together, the third being the union of the first two.

## Main results

* `AdditionalLemmas.LinkedBalls.exists_isComposite_equivalent_iff`: composites are unions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold FoamCat FloerLinks.LinkedBall FurtherNotions.LinkedBalls
open FurtherNotions.RadialUnits (isComposite_of_frames_eq)

noncomputable section

namespace AdditionalLemmas.LinkedBalls

variable {X Y Z : BallLink} {framed : Bool}

/-- **Composites are unions along the middle sphere.**  A cobordism `h` is isotopic to a composite
of `f` and `g` exactly if there are cobordisms `f'`, `g'` and `h'` isotopic to `f`, `g` and `h` such
that `h'` is glued from `f'` and `g'`: its inner ball is that of `f'` inside that of `g'`, and its
oriented surface, with its framing if there is one, is the union of the surface of `g'` and that of
`f'`, carried in by the embedding of `g'`. -/
theorem exists_isComposite_equivalent_iff {f : BallCobordism X Y framed}
    {g : BallCobordism Y Z framed} {h : BallCobordism X Z framed} :
    (∃ k : BallCobordism X Z framed, BallCobordism.IsComposite k f g ∧ k.Equivalent h) ↔
      ∃ (f' : BallCobordism X Y framed) (g' : BallCobordism Y Z framed)
        (h' : BallCobordism X Z framed), f'.Equivalent f ∧ g'.Equivalent g ∧ h'.Equivalent h ∧
        (∀ x, h'.embedding x = g'.embedding (f'.embedding x)) ∧
        h'.surface.carrier = g'.surface.carrier ∪ g'.embedding '' f'.surface.carrier ∧
        h'.surface.frames = g'.surface.frames ∪
          Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) g'.embedding)
            (tangentMap (𝓡∂ 4) (𝓡∂ 4) g'.embedding) '' f'.surface.frames ∧
        h'.framing = g'.framing ∪ tangentMap (𝓡∂ 4) (𝓡∂ 4) g'.embedding '' f'.framing := by
  constructor
  · rintro ⟨k, ⟨U, V, φ, χ, hU, hfU, hφ, hV, hbV, hχ, he, hc, hfr, hn⟩, hk⟩
    have hφf : ∀ x, φ 1 (f.embedding x) = f.embedding x := fun x =>
      hφ.2.2 1 _ (Or.inl (hfU (mem_range_self x)))
    have hχg : ∀ y ∈ (𝓡∂ 4).boundary Y.space, χ 1 (g.embedding y) = g.embedding y := fun y hy =>
      hχ.2.2 1 _ (Or.inr (mem_image_of_mem _ hy))
    obtain ⟨f', hf, fe, fc, ff, fn⟩ := exists_equivalent_carry f f hφ subset_union_right
      (fun x _ => hφf x) ((image_image _ _ _).trans (image_congr fun x _ => hφf x))
    obtain ⟨g', hg, ge, gc, gf, gn⟩ := exists_equivalent_carry g g hχ (hbV.trans subset_union_left)
      hχg (image_interior_eq (χ 1) (fun z hz => hχ.2.2 1 z (Or.inl (hbV hz))) hχg)
    have hgs := g.contMDiff_embedding'
    refine ⟨f', g', k, Equivalent.symm hf, Equivalent.symm hg, hk, fun x => ?_, ?_, ?_, ?_⟩
    · rw [he, ge, fe]
    · rw [hc, gc, ge, fc, image_image]
    · rw [hfr, gf, ge, ff, image_frames_comp hgs (φ 1).contMDiff]
      rfl
    · rw [hn, gn, ge, fn, image_framing_comp hgs (φ 1).contMDiff]
      rfl
  · rintro ⟨f', g', h', hf, hg, hh, he, -, hfr, hn⟩
    have hc : BallCobordism.IsComposite h' f' g' := isComposite_of_frames_eq he hfr hn
    obtain ⟨k, hk⟩ := exists_isComposite_of_outer_eq (f := f) (g := g)
      (hf.framings_eq.2.symm.trans (hc.framings_eq.2.1.trans hg.framings_eq.1))
    exact ⟨k, hk, Equivalent.trans
      (equivalent_of_isComposite (Equivalent.symm hf) (Equivalent.symm hg) hk hc) hh⟩

end AdditionalLemmas.LinkedBalls

end
