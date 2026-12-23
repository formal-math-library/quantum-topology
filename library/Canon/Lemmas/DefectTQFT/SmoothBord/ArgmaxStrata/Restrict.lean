/-
The strata of the largest functions carried back along isomorphisms.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Operations
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Basic

/-!
# Strata of the largest functions in an open part

Functions whose largest ones are transverse stay so when they are composed with an isomorphism onto
an open part, and this map respects the strata.

## Main results

* `OrientedStratified.IsTransverseAt.comp`: transversality.
* `OrientedStratified.isOrientedIsoAt_ofLargest_comp`: the strata.
* `OrientedStratified.Stratification.IsOrientedIsoAt.exists_lift`: isomorphisms onto an open part.
-/

open Set Filter Topology SignedModel
open scoped ContDiff Manifold

noncomputable section

universe u v

namespace OrientedStratified

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {V : Type v} [Fintype V]
  {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M}
  {b : MaximalAtlas (smoothGroupoid (fullSpace n)) N} {l : N → V → ℝ} {f : M → N} {x : M}

theorem IsTransverseAt.comp (h : IsTransverseAt b l (f x)) (hf : a.IsIsoAt b f x) :
    IsTransverseAt a (l ∘ f) x := by
  obtain ⟨e, he, e', he', hx, hm, heq⟩ := hf
  obtain ⟨hV, c, hc, hxc, g, hg, hlg, hi⟩ := h
  have hinv : ∀ y ∈ e.source, e'.symm (e y) = f y := fun y hy => by
    rw [show e y = e' (f y) from (heq hy).symm, e'.left_inv (hm hy)]
  have hcx : ∀ y ∈ e.source, (e ≫ₕ (e'.symm ≫ₕ c)) y = c (f y) := fun y hy =>
    congrArg c (hinv y hy)
  refine ⟨hV, e ≫ₕ (e'.symm ≫ₕ c), a.trans_mem he (b.compatible e' he' c hc), ⟨hx, ?_, ?_⟩, g, ?_,
    ?_, ?_⟩
  · change e x ∈ e'.target
    rw [show e x = e' (f x) from (heq hx).symm]
    exact e'.map_source (hm hx)
  · change e'.symm (e x) ∈ c.source
    rwa [hinv x hx]
  · rwa [hcx x hx]
  · have hfx : ContinuousAt f x := MaximalAtlas.IsIsoAt.continuousAt ⟨e, he, e', he', hx, hm, heq⟩
    filter_upwards [hfx.eventually hlg, e.open_source.mem_nhds hx] with y hy hye
    rw [hcx y hye]
    exact hy
  · rwa [hcx x hx]

variable [LinearOrder V] [T2Space M] [SecondCountableTopology M] [T2Space N]
  [SecondCountableTopology N] {s : ℤˣ}

theorem isOrientedIsoAt_ofLargest_comp (h' : ∀ x, IsTransverseAt a (l ∘ f) x)
    (h : ∀ x, IsTransverseAt b l x) (hf : a.IsIsoAt b f x) :
    (Stratification.ofLargest s a (l ∘ f) h').IsOrientedIsoAt (.ofLargest s b l h) f x :=
  isOrientedIsoAt_ofLargest h' h hf (strictMono_id.strictMonoOn _) Finset.image_id.symm
    (.of_forall fun _ => ⟨continuousAt_const, one_pos, fun _ _ _ _ => (one_mul _).symm⟩)

end OrientedStratified

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y Z : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] {S : Stratification C n X} {T : Stratification C n Y}
  {R : Stratification C n Z} {f : X → Z} {g : Y → Z} {x : X} {y : Y}

/-- An isomorphism is one onto an open part that contains the image of the point. -/
theorem IsOrientedIsoAt.exists_lift (hf : S.IsOrientedIsoAt R f x) (hg : T.IsOrientedIsoAt R g y)
    (h : g y = f x) : ∃ φ : X → Y, S.IsOrientedIsoAt T φ x ∧ g ∘ φ =ᶠ[𝓝 x] f := by
  obtain ⟨ψ, hψ, -, hr, -⟩ := hg.exists_inverse
  rw [h] at hψ hr
  exact ⟨ψ ∘ f, hf.comp hψ, hf.1.continuousAt.eventually hr⟩

end OrientedStratified.Stratification

end
