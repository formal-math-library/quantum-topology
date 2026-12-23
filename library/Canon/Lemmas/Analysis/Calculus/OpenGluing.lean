import Canon.Lemmas.Manifold.ProperFunction

/-!
# Smooth functions on open sets and on subsets of a vector space

Local smooth solutions of convex conditions on an open set of a finite-dimensional vector space are
glued to a global one.  So a function on a set that is near every point the restriction of a smooth
one is so on an open neighbourhood of the set, and an open set carries a smooth function all of
whose sublevel sets are compact.

## Main results

* `exists_contDiffOn_forall_mem_convex`: smooth gluing on an open set.
* `exists_contDiffOn_eqOn`: extension to an open set.
* `exists_contDiffOn_isCompact_sublevel`: a proper smooth function on an open set.
-/

open Set Topology TopologicalSpace
open scoped ContDiff Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A smooth function on an open set, as a function on the whole space. -/
theorem exists_contDiffOn_of_contMDiff {O : Opens E} {g : O → F}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g) :
    ∃ f : E → F, ContDiffOn ℝ ∞ f O ∧ ∀ x : O, f x = g x := by
  classical
  let f : E → F := fun x => if h : x ∈ O then g ⟨x, h⟩ else 0
  have hf : ∀ x : O, f x = g x := fun x => dif_pos x.2
  refine ⟨f, fun x hx => ContDiffAt.contDiffWithinAt ?_, hf⟩
  refine contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_subtype_iff (x := ⟨x, hx⟩)).1 ?_)
  exact (hg ⟨x, hx⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall hf)

variable [FiniteDimensional ℝ E]

/-- **Smooth gluing on an open set.**  If near every point of an open set there is a smooth function
with values in the convex sets `t x`, then there is one on the whole open set. -/
theorem exists_contDiffOn_forall_mem_convex {O : Set E} (hO : IsOpen O) {t : E → Set F}
    (ht : ∀ x ∈ O, Convex ℝ (t x))
    (h : ∀ x ∈ O, ∃ U ∈ 𝓝 x, ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, g y ∈ t y) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g O ∧ ∀ x ∈ O, g x ∈ t x := by
  let O' : Opens E := ⟨O, hO⟩
  have : SigmaCompactSpace O' := by
    have := hO.locallyCompactSpace
    infer_instance
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (M := O') (n := ⊤) 𝓘(ℝ, E)
    (t := fun x => t x) (fun x => ht x x.2) fun x => by
      obtain ⟨U, hU, g, hg, hgt⟩ := h x x.2
      refine ⟨Subtype.val ⁻¹' interior U, continuous_subtype_val.continuousAt
        (interior_mem_nhds.2 hU), fun y => g y, fun y hy => ?_,
          fun y hy => hgt y (interior_subset hy)⟩
      refine ContMDiffAt.contMDiffWithinAt ((contMDiffAt_subtype_iff (x := y)).2 ?_)
      exact (hg.contDiffAt (mem_interior_iff_mem_nhds.1 hy)).contMDiffAt
  obtain ⟨f, hf, hfg⟩ := exists_contDiffOn_of_contMDiff g.contMDiff
  exact ⟨f, hf, fun x hx => (hfg ⟨x, hx⟩).symm ▸ hg ⟨x, hx⟩⟩

/-- **Extension to an open set.**  A function that near every point of a set agrees on the set with
a smooth function does so on an open neighbourhood of the set. -/
theorem exists_contDiffOn_eqOn {W : Set E} {f : E → F}
    (h : ∀ x ∈ W, ∃ U ∈ 𝓝 x, ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ EqOn g f (U ∩ W)) :
    ∃ O, IsOpen O ∧ W ⊆ O ∧ ∃ g : E → F, ContDiffOn ℝ ∞ g O ∧ EqOn g f W := by
  classical
  choose! U hU g hg hgf using h
  have hO : IsOpen (⋃ x ∈ W, interior (U x)) := isOpen_biUnion fun _ _ => isOpen_interior
  have hW : W ⊆ ⋃ x ∈ W, interior (U x) := fun x hx =>
    mem_biUnion hx (mem_interior_iff_mem_nhds.2 (hU x hx))
  obtain ⟨f', hf', hf'f⟩ := exists_contDiffOn_forall_mem_convex hO
    (t := fun x => {a | x ∈ W → a = f x}) (fun x _ a ha b hb s s' hs hs' hss hx => by
      rw [ha hx, hb hx, ← add_smul, hss, one_smul]) fun x hx => by
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hx
      exact ⟨interior (U z), isOpen_interior.mem_nhds hxz, g z, (hg z hz).mono interior_subset,
        fun y hy hyW => hgf z hz ⟨interior_subset hy, hyW⟩⟩
  exact ⟨_, hO, hW, f', hf', fun x hx => hf'f x (hW hx) hx⟩

/-- **A proper smooth function on an open set.** -/
theorem exists_contDiffOn_isCompact_sublevel {O : Set E} (hO : IsOpen O) :
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f O ∧ (∀ x, 0 ≤ f x) ∧ ∀ c, IsCompact {x ∈ O | f x ≤ c} := by
  let O' : Opens E := ⟨O, hO⟩
  have : SigmaCompactSpace O' := by
    have := hO.locallyCompactSpace
    infer_instance
  obtain ⟨g, hg, hc⟩ := Manifold.exists_contMDiff_isCompact_preimage_Iic 𝓘(ℝ, E) O'
  obtain ⟨f, hf, hfg⟩ := exists_contDiffOn_of_contMDiff hg
  refine ⟨fun x => f x ^ 2, hf.pow 2, fun x => sq_nonneg _, fun c => ?_⟩
  have h := (hc (√c)).inter_right ((isClosed_Iic (a := c)).preimage (hg.continuous.pow 2))
  refine (congrArg IsCompact (Set.ext fun x => ⟨?_, fun hx => ?_⟩)).mp
    (h.image continuous_subtype_val)
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, (congrArg (· ^ 2) (hfg y)).trans_le hy.2⟩
  · have hx' := (congrArg (· ^ 2) (hfg ⟨x, hx.1⟩)).symm.trans_le hx.2
    exact ⟨⟨x, hx.1⟩, ⟨(le_abs_self _).trans (Real.abs_le_sqrt hx'), hx'⟩, rfl⟩
