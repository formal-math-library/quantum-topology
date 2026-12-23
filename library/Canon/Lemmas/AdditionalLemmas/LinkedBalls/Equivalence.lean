/-
Equivalence of cobordisms of linked balls is an equivalence relation.
-/
import Canon.FoamCategories.Ball.Cobordism

/-!
# Equivalence of cobordisms of linked balls

Isotopies of the outer ball that fix its sphere are run backwards and one after the other, so
equivalence of cobordisms of linked balls is an equivalence relation, with the inner sphere movable
or fixed.

## Main results

* `AdditionalLemmas.LinkedBalls.exists_isotopy_symm`: isotopies run backwards.
* `AdditionalLemmas.LinkedBalls.Equivalent.refl`, `AdditionalLemmas.LinkedBalls.Equivalent.symm`,
  `AdditionalLemmas.LinkedBalls.Equivalent.trans`: the three laws.
* `AdditionalLemmas.LinkedBalls.Equivalent.of_rel`: an isotopy relative to both spheres is one that may
  move the inner ball.
-/

open FoamCat Set
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.LinkedBalls

variable {X Y : BallLink} {framed rel : Bool} {f g h : BallCobordism X Y framed}

/-- A cobordism is equivalent to itself. -/
theorem Equivalent.refl (f : BallCobordism X Y framed) (rel : Bool) : f.Equivalent f rel :=
  ⟨fun _ => Diffeomorph.refl _ _ _, ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ _ _ => rfl, fun _ _ => rfl, by simp, by simp, by simp⟩

/-- An isotopy relative to both spheres leaves the inner sphere where it is. -/
theorem Equivalent.embedding_eq (h : f.Equivalent g true) {x : X.space}
    (hx : x ∈ (𝓡∂ 4).boundary X.space) : f.embedding x = g.embedding x :=
  let ⟨_, _, hi, he, _⟩ := h
  (hi rfl 1 x hx).symm.trans (he x hx)

/-- An isotopy relative to both spheres is one that may move the inner ball. -/
theorem Equivalent.of_rel (h : f.Equivalent g true) : f.Equivalent g :=
  let ⟨ψ, hψ, _, h⟩ := h
  ⟨ψ, hψ, fun e => absurd e Bool.false_ne_true, h⟩

/-- The last stage of an isotopy is undone by an isotopy that fixes the same points: run it
backwards. -/
theorem exists_isotopy_symm {S : Set Y.space} {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space}
    (h : IsIsotopyFixing S ψ) : ∃ χ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space,
      IsIsotopyFixing S χ ∧ ∀ y, χ 1 (ψ 1 y) = y := by
  obtain ⟨hs, h0, hfix⟩ := h
  refine ⟨fun t => (ψ 1).symm.trans (ψ (1 - t)), ⟨?_, fun y => ?_, fun t y hy => ?_⟩, fun y => ?_⟩
  · exact hs.comp (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      ((ψ 1).symm.contMDiff.comp contMDiff_snd))
  · show ψ (1 - 0) ((ψ 1).symm y) = y
    rw [sub_zero, Diffeomorph.apply_symm_apply]
  · show ψ (1 - t) ((ψ 1).symm y) = y
    rw [(congrArg (ψ 1).symm (hfix 1 y hy)).symm.trans ((ψ 1).symm_apply_apply y), hfix _ y hy]
  · show ψ (1 - 1) ((ψ 1).symm (ψ 1 y)) = y
    rw [sub_self, h0, Diffeomorph.symm_apply_apply]

/-- Equivalence is symmetric: run the isotopy backwards. -/
theorem Equivalent.symm (h : f.Equivalent g rel) : g.Equivalent f rel := by
  have hemb : rel = true → ∀ x ∈ (𝓡∂ 4).boundary X.space, f.embedding x = g.embedding x :=
    fun hr x hx => Equivalent.embedding_eq (hr ▸ h) hx
  obtain ⟨ψ, ⟨hs, h0, hfix⟩, hi, he, hc, hf, hn⟩ := h
  obtain ⟨χ, ⟨hs', h0', hfix'⟩, hinv⟩ :=
    exists_isotopy_symm (S := {y | ∀ t, ψ t y = y}) ⟨hs, h0, fun t y hy => hy t⟩
  have hcomp : ⇑(χ 1) ∘ ⇑(ψ 1) = id := funext hinv
  have hT : tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) = id := by
    rw [← tangentMap_comp ((χ 1).mdifferentiable (by simp)) ((ψ 1).mdifferentiable (by simp)),
      hcomp, tangentMap_id]
  refine ⟨χ, ⟨hs', h0', fun t x hx => hfix' t x fun t => hfix t x hx⟩, fun hr t x hx => ?_,
    fun x hx => ?_, ?_, ?_, ?_⟩
  · rw [← hemb hr x hx]
    exact hfix' t _ fun t => hi hr t x hx
  · rw [← he x hx, hinv]
  · rw [← hc, ← image_comp, hcomp, image_id]
  · rw [← hf, ← image_comp, Prod.map_comp_map, hT, Prod.map_id, image_id]
  · rw [← hn, ← image_comp, hT, image_id]

/-- Equivalence is transitive: run the two isotopies together. -/
theorem Equivalent.trans (hfg : f.Equivalent g rel) (hgh : g.Equivalent h rel) :
    f.Equivalent h rel := by
  have hemb : rel = true → ∀ x ∈ (𝓡∂ 4).boundary X.space, f.embedding x = g.embedding x :=
    fun hr x hx => Equivalent.embedding_eq (hr ▸ hfg) hx
  obtain ⟨ψ, ⟨hs, h0, hfix⟩, hi, he, hc, hf, hn⟩ := hfg
  obtain ⟨ψ', ⟨hs', h0', hfix'⟩, hi', he', hc', hf', hn'⟩ := hgh
  have hT : tangentMap (𝓡∂ 4) (𝓡∂ 4) ((ψ 1).trans (ψ' 1)) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ' 1) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) := by
    rw [Diffeomorph.coe_trans, tangentMap_comp ((ψ' 1).mdifferentiable (by simp))
      ((ψ 1).mdifferentiable (by simp))]
  refine ⟨fun t => (ψ t).trans (ψ' t), ⟨hs'.comp (contMDiff_fst.prodMk hs),
    fun x => ?_, fun t x hx => ?_⟩, fun hr t x hx => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · show ψ' 0 (ψ 0 x) = x
    rw [h0, h0']
  · show ψ' t (ψ t x) = x
    rw [hfix t x hx, hfix' t x hx]
  · show ψ' t (ψ t (f.embedding x)) = f.embedding x
    rw [hi hr t x hx, hemb hr x hx, hi' hr t x hx]
  · show ψ' 1 (ψ 1 (f.embedding x)) = h.embedding x
    rw [he x hx, he' x hx]
  · rw [Diffeomorph.coe_trans, image_comp, hc, hc']
  · rw [hT, ← Prod.map_comp_map, image_comp, hf, hf']
  · rw [hT, image_comp, hn, hn']

end AdditionalLemmas.LinkedBalls

end
