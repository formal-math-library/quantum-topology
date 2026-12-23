/-
Orientable compact three-manifolds in the two parts of the library.
-/
import Canon.Bridge.Proofs.KneserMilnor.SideModel
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold

/-!
# Orientable compact three-manifolds

An orientation in local homology of a compact topological 3-manifold, possibly with boundary,
gives charts of the interior whose changes have local degree one: the interior is homeomorphic to
the open side of a smooth side model, and there the two notions of orientability agree.

## Main results

* `Export.nonempty_rOrientation_manifoldInterior`: the orientation as a `ℤ`-orientation of the
  interior.
* `Export.isOrientableManifold_three_of_orientation`: the oriented atlas.
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- An orientation of a manifold is a `ℤ`-orientation of its interior. -/
theorem nonempty_rOrientation_manifoldInterior {n : ℕ} {M : Type*} [TopologicalSpace M]
    (o : TopManifold.Orientation n M) :
    Nonempty (TopManifold.ROrientation ℤ n ↥(TopManifold.manifoldInterior n M)) := by
  refine ⟨⟨o.toFun, fun x => ?_⟩⟩
  obtain ⟨e, hx, het, r, hr, μB, -, hμB⟩ := o.locally_consistent x
  exact ⟨e.symm '' Metric.ball (e x) r,
    e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (het ▸ subset_univ _),
    ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩, μB,
    fun y hy => (hμB y hy).symm ▸ (o.toFun y).span_eq_top, hμB⟩

/-- A manifold whose interior is orientable is orientable: the charts of the interior are charts
of the manifold. -/
theorem isOrientableManifold_of_manifoldInterior {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] (hM : Canon.IsTopologicalManifoldWithBoundary n M)
    [Nonempty ↥(Canon.manifoldInterior n M)]
    (h : Canon.IsOrientableManifold n ↥(Canon.manifoldInterior n M)) :
    Canon.IsOrientableManifold n M := by
  obtain ⟨-, A, hcov, hA⟩ := h
  let U : Opens M := ⟨Canon.manifoldInterior n M, Canon.isOpen_manifoldInterior⟩
  let g : OpenPartialHomeomorph U M := U.openPartialHomeomorphSubtypeCoe ‹_›
  refine ⟨hM, {d | ∃ e ∈ A, g.symm.trans e = d}, fun x hx => ?_, ?_⟩
  · obtain ⟨e, he, hxe⟩ := hcov ⟨x, hx⟩
      ((Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff g
        (x := (⟨x, hx⟩ : U)) trivial).2 hx)
    refine ⟨_, ⟨e, he, rfl⟩, ?_, ?_⟩
    · exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
    · show g.symm x ∈ e.source
      rwa [show g.symm x = ⟨x, hx⟩ from g.left_inv (x := ⟨x, hx⟩) trivial]
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x ⟨hx, hx'⟩
    refine Canon.HasLocalClass.congr (hA e he e' he' (g.symm x) ⟨hx.2, hx'.2⟩) ?_
    filter_upwards [e.open_target.mem_nhds (e.map_source hx.2)] with z hz
    show e' (e.symm z) = e' (g.symm (g (e.symm z)))
    rw [g.left_inv trivial]

/-- A compact 3-manifold with an orientation in local homology has an atlas of its interior with
changes of charts of local degree one. -/
theorem isOrientableManifold_three_of_orientation {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M)
    (ho : Nonempty (TopManifold.Orientation 3 M)) : Canon.IsOrientableManifold 3 M := by
  have hM' := hM.toOther
  rcases isEmpty_or_nonempty ↥(Canon.manifoldInterior 3 M) with hU | hU
  · exact ⟨hM', ∅, fun x hx => hU.elim ⟨x, hx⟩, by simp⟩
  obtain ⟨o⟩ := ho
  obtain ⟨ρ⟩ := nonempty_rOrientation_manifoldInterior o
  obtain ⟨P, _, _, _, _, _, h, hh, -, e, he⟩ := KneserMilnor.exists_compactSideModel hM'
  let O : Opens P := ⟨{x | 0 < h x}, isOpen_lt continuous_const hh.contMDiff.continuous⟩
  have hint : TopManifold.manifoldInterior 3 M = (TopManifold.boundary 3 M)ᶜ :=
    Set.ext fun x => ⟨fun hx => hx, fun hx => hx⟩
  have hmem : ∀ x, x ∈ TopManifold.manifoldInterior 3 M ↔ 0 < h (e x) := fun x => by
    rw [hint, mem_compl_iff, hM.boundary_eq_other, ← he]
    exact ⟨fun hne => lt_of_le_of_ne (e x).2 (Ne.symm hne), fun h => h.ne'⟩
  let φ : ↥(TopManifold.manifoldInterior 3 M) ≃ₜ O :=
    { toFun := fun x => ⟨(e x.1).1, (hmem x.1).1 x.2⟩
      invFun := fun y => ⟨e.symm ⟨y.1, le_of_lt (α := ℝ) y.2⟩,
        (hmem _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := (continuous_subtype_val.comp
        (e.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  have hρ : Nonempty (TopManifold.ROrientation ℤ 3 O) :=
    TopManifold.ROrientation.nonempty_of_homeomorph φ ρ
  have : SecondCountableTopology P :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) P
  have : IsManifold (𝓡 3) 1 O := IsManifold.of_le (n := ∞) (by simp)
  have hO : Canon.IsOrientableManifold 3 O := Bridge.isOrientableManifold_of_isOrientableB
    ((Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 3)).2
      (by rwa [finrank_euclideanSpace_fin]))
  exact isOrientableManifold_of_manifoldInterior hM' (hO.of_homeomorph
    (φ.symm.trans (Homeomorph.setCongr (hint.trans hM.compl_boundary_eq_other))))

end Export
