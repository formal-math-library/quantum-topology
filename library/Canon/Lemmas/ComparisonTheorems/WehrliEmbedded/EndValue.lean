/-
The value of an endomorphism of the empty curve.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ClosedValue
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Presentation

/-!
# The value of an endomorphism of the empty curve

A decorated cobordism from the empty curve to itself is a closed surface with dots.  Its value in
the polynomials over `𝔽₂` respects the relations of Wehrli's category, so it gives a linear function
on the endomorphisms of the empty curve.  In particular the identity of the empty curve is not zero.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_endValue`: the linear function.
* `ComparisonTheorems.WehrliEmbedded.id_of_empty_ne_zero`: the identity of the empty curve is not zero.
-/

open Set CategoryTheory BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff Polynomial

namespace ComparisonTheorems.WehrliEmbedded

/-- A decorated cobordism from the empty curve to itself lies in the inside of the cylinder. -/
theorem surface_subset_interior (X : DecoratedCobordism ∅ ∅ ∅) :
    X.surface ⊆ interior solidCylinder := fun q hq => by
  obtain ⟨h0, h1, h2⟩ := mem_solidCylinder'.1 (X.surface_subset hq)
  rw [interior_solidCylinder]
  refine ⟨mem_ball_zero_iff.2 (h0.lt_of_ne fun h => ?_), h1.lt_of_ne fun h => ?_,
    h2.lt_of_ne fun h => ?_⟩
  · exact ((X.isCobordism.2.2.2.2.2.2.2 q.1 q.2 h).1 hq).1
  · exact ((X.isCobordism.2.2.2.2.2.1 q.1).1 (h ▸ hq))
  · exact ((X.isCobordism.2.2.2.2.2.2.1 q.1).1 (h ▸ hq))

/-- A decorated cobordism from the empty curve to itself is a closed surface. -/
theorem isHypersurface_surface (X : DecoratedCobordism ∅ ∅ ∅) : IsHypersurface X.surface := by
  intro p hp
  obtain ⟨U, g, hU, hpU, hg, hd, heq⟩ := X.isCobordism.2.2.2.2.1 p hp
  refine ⟨U ∩ interior solidCylinder, g, hU.inter isOpen_interior,
    ⟨hpU, surface_subset_interior X hp⟩, hg.contDiffOn, fun x hx => ?_, fun h => ?_⟩
  · have h1 : x ∈ X.surface ∩ U ↔ x ∈ U ∧ x ∈ solidCylinder ∧ g x = 0 := by rw [heq]; rfl
    exact ⟨fun h => (h1.1 ⟨h, hx.1⟩).2.2, fun h => (h1.2 ⟨hx.1, interior_subset hx.2, h⟩).1⟩
  · obtain ⟨v, -, hv⟩ := hd p hpU
    exact hv (by rw [h]; rfl)

/-- **The value of a closed dotted surface**: there is a linear function on the endomorphisms of the
empty curve, with values in the polynomials over `𝔽₂`, which carries a surface to the product over
its components of `t ^ m` for a sphere with `2 m + 1` dots and of `0` for the others. -/
theorem exists_endValue (h0 : IsSmoothing ∅ ∅) :
    ∃ ε : (EmbeddedCobEll.of ∅ h0 ⟶ .of ∅ h0) →ₗ[ZMod 2] (ZMod 2)[X],
      ∀ X : DecoratedCobordism ∅ ∅ ∅,
        ε (EmbeddedCobEll.homMk (O := .of ∅ h0) (O' := .of ∅ h0) X) =
          closedValue X.surface X.dots := by
  have hc : ∀ X : DecoratedCobordism ∅ ∅ ∅, IsCompact X.surface := fun X => X.isCobordism.2.2.1
  have hs : ∀ X : DecoratedCobordism ∅ ∅ ∅, IsHypersurface X.surface := isHypersurface_surface
  have emb : ∀ {e}, IsBall e → Topology.IsOpenEmbedding e := fun he =>
    IsWindow.isOpenEmbedding ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩
  refine (EmbeddedCobEll.existsUnique_linearMap (O := .of ∅ h0) (O' := .of ∅ h0)
    (fun X => closedValue X.surface X.dots) ?_ ?_ ?_ ?_).exists
  · rintro X Y ⟨H, hH, hb, -, h1, h2⟩
    have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hH1 : ContinuousOn (H 1) solidCylinder :=
      hH.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p)) (by fun_prop) fun p hp => ⟨one, hp⟩
    rw [← h1, ← h2, closedValue_image (hc X) (hH1.mono X.surface_subset)
      ((hb 1 one).1.injOn.mono X.surface_subset) X.dots_subset_surface]
  · intro e X he h
    have h1 : X.dots ∩ e '' AnnularCobordism.sphere = ∅ := by
      rw [← image_preimage_inter, h.2, empty_inter, image_empty]
    rw [closedValue_of_sphere (hs X) (hc X) (emb he) h.1, h1, ncard_empty, closedFactor,
      if_neg (by simp), zero_mul]
  · intro e X Y p he hX hY h
    have hp : p ∈ AnnularCobordism.sphere :=
      hX.1.subset (X.dots_subset_surface (hX.2.symm.subset rfl))
    have h1 : X.dots ∩ e '' AnnularCobordism.sphere = {e p} := by
      rw [← image_preimage_inter, hX.2, inter_eq_left.2 (singleton_subset_iff.2 hp),
        image_singleton]
    have h2 : X.surface \ range e = Y.surface := by
      rw [h.1, sdiff_eq_left, disjoint_right]
      rintro _ ⟨q, rfl⟩ hq
      exact hY.1.subset hq
    rw [closedValue_of_sphere (hs X) (hc X) (emb he) hX.1, h1, ncard_singleton, closedFactor,
      if_pos (by simp), pow_zero, one_mul, h2]
    refine closedValue_congr fun x hx => ?_
    have h3 : x ∉ range e := (h2.symm.subset hx).2
    simpa [h3] using Set.ext_iff.1 h.2 x
  · intro e X Y Z p q he hp hq hX hY hZ hXY hXZ
    have hd : Disjoint X.dots (range e) := by
      rw [disjoint_right]
      rintro _ ⟨r, rfl⟩ hr
      exact hX.2.subset hr
    have key : ∀ {W : DecoratedCobordism ∅ ∅ ∅} {r : ℂ × ℝ},
        W.LooksLike e caps {r} → X.AgreeOff W e → r ∈ caps ∧ W.dots = insert (e r) X.dots := by
      intro W r hW hXW
      refine ⟨hW.1.subset (W.dots_subset_surface (hW.2.symm.subset rfl)), ?_⟩
      rw [← inter_union_sdiff W.dots (range e), ← hXW.2, hd.sdiff_eq_left,
        ← image_preimage_eq_inter_range, hW.2, image_singleton, singleton_union]
    obtain ⟨hpc, hYd⟩ := key hY hXY
    obtain ⟨hqc, hZd⟩ := key hZ hXZ
    have hYZ : Z.surface = Y.surface := by
      rw [← inter_union_sdiff Z.surface (range e), ← inter_union_sdiff Y.surface (range e), ← hXY.1,
        ← hXZ.1, ← image_preimage_eq_inter_range, ← image_preimage_eq_inter_range, hY.1, hZ.1]
    rw [hYd, hZd, hYZ]
    exact closedValue_of_neck (hs X) (hc X) (hs Y) (hc Y) (emb he) hX.1 hY.1 hXY.1 X.finite_dots hd
      hpc hp hqc hq

/-- The identity of the empty curve is not zero. -/
theorem id_of_empty_ne_zero (h0 : IsSmoothing ∅ ∅) : 𝟙 (EmbeddedCobEll.of ∅ h0) ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_endValue h0
  intro h
  have h1 : ε (𝟙 _) = closedValue (curtain ∅) ∅ :=
    (congrArg ε (EmbeddedCobEll.homMk_id (.of ∅ h0))).symm.trans (hε (.id h0))
  rw [h, map_zero, show curtain (∅ : Set ℂ) = ∅ from empty_prod, closedValue_empty] at h1
  exact zero_ne_one h1

end ComparisonTheorems.WehrliEmbedded
