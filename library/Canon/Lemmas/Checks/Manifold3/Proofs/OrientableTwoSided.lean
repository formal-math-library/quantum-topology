/-
A proper surface in a compact orientable 3-manifold is two-sided exactly when it is orientable.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.Manifold3.OrientableTwoSided
import Canon.Bridge.Proofs.Manifold3.Sides.PushedOff
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.TopManifold.DoubleOrientationExists
import Canon.Lemmas.TopManifold.EulerBoundary
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Manifold3.TopologicalHaken

/-!
# Two-sided and orientable surfaces

Let `S` be a proper surface in a compact orientable 3-manifold `M` with boundary.  A bicollar of
`S` gives an orientation of `S`.  Conversely let `S` be orientable.  The double of `S` is a closed
orientable surface in the double of `M`, a closed orientable 3-manifold, so it has a bicollar
there.  The bicollar pushes the double of `S` off itself, and the fold of the double onto `M` takes
this to a homotopy that pushes `S` off itself in `M`; so `S` is two-sided.

## Main results

* `Checks.OrientableTwoSided.isTwoSided_iff`: two-sided is the same as orientable.
* `Checks.OrientableTwoSided.isTopologicalHaken_iff`, `Checks.OrientableTwoSided.isPi1Haken_iff`:
  Haken manifolds by orientable surfaces.
-/

open AlgebraicTopology Set Topology TopManifold

noncomputable section

namespace Checks.OrientableTwoSided

section Double

variable {X N : Type} [TopologicalSpace X] [TopologicalSpace N] {j₁ j₂ : X → N}

/-- The double of a compact orientable manifold along its boundary is orientable. -/
theorem isOrientableManifold_of_glued {n : ℕ} [NeZero n] (hn : 2 ≤ n) [CompactSpace X]
    (hX : IsTopologicalManifold n X) (o : Orientation n X) (h₁ : IsClosedEmbedding j₁)
    (h₂ : IsClosedEmbedding j₂) (hc : range j₁ ∪ range j₂ = univ)
    (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ boundary n X) : Canon.IsOrientableManifold n N := by
  have := hX.t2Space
  obtain ⟨μ⟩ := o.nonempty_rOrientation
  obtain ⟨ν, -, -⟩ := ROrientation.exists_of_glued hX.exists_halfSpace_chart h₁ h₂ hc hj
    (h₁.continuous.comp continuous_subtype_val) (h₁.injective.comp Subtype.val_injective)
    (h₂.continuous.comp continuous_subtype_val) (h₂.injective.comp Subtype.val_injective) μ
  have hNc := isClosedManifold_of_glued hX h₁ h₂ hc hj
  have hN := (isClosedManifold_iff_isTopologicalManifold.1 hNc).1
  have := hNc.compactSpace
  have := hNc.t2Space
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq (Subtype.val : manifoldInterior n N → N)
    hN.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal ν
  refine Export.isOrientableManifold_of_orientation hn hN ⟨ρ.toFun, fun x => ?_⟩
  obtain ⟨Φ₀, hΦ₀⟩ := hN.exists_chart_manifoldInterior x
  obtain ⟨Φ, hx, het⟩ := exists_chart_target_eq_univ Φ₀ hΦ₀
  obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    ρ.isLocallyConsistent (fun x => (ρ.toFun x).span_eq_top) Φ hx
  exact ⟨Φ, hx, het, r, hr, μB, hB, hμB⟩

/-- The two copies of a subset in a double form a double of the subset. -/
theorem exists_glued_restrict (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂)
    (hj : ∀ x y, j₁ x = j₂ y → x = y) (A : Set X) :
    ∃ k₁ k₂ : A → ↥(j₁ '' A ∪ j₂ '' A), IsClosedEmbedding k₁ ∧ IsClosedEmbedding k₂ ∧
      range k₁ ∪ range k₂ = univ ∧ (∀ y, (k₁ y : N) = j₁ y) ∧ ∀ y, (k₂ y : N) = j₂ y := by
  have e₁ : A = j₁ ⁻¹' (j₁ '' A ∪ j₂ '' A) := by
    ext x
    refine ⟨fun hx => Or.inl ⟨x, hx, rfl⟩, ?_⟩
    rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    exacts [h₁.injective h ▸ hy, hj x y h.symm ▸ hy]
  have e₂ : A = j₂ ⁻¹' (j₁ '' A ∪ j₂ '' A) := by
    ext x
    refine ⟨fun hx => Or.inr ⟨x, hx, rfl⟩, ?_⟩
    rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    exacts [hj y x h ▸ hy, h₂.injective h ▸ hy]
  refine ⟨_, _, (h₁.restrictPreimage _).comp (Homeomorph.setCongr e₁).isClosedEmbedding,
    (h₂.restrictPreimage _).comp (Homeomorph.setCongr e₂).isClosedEmbedding,
    eq_univ_of_forall ?_, fun _ => rfl, fun _ => rfl⟩
  rintro ⟨_, ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩⟩
  exacts [Or.inl ⟨⟨y, hy⟩, rfl⟩, Or.inr ⟨⟨y, hy⟩, rfl⟩]

end Double

section Surface

variable {M : Type} [TopologicalSpace M] {S : Set M}

/-- About each of its points a proper surface is the plane `v₂ = 0` of a chart in the half-space. -/
theorem exists_halfSpace_chart (hS : IsProperSubmanifold 3 2 S) {x : M} (hx : x ∈ S) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, y ∈ S ↔ (Φ y).1 2 = 0 := by
  rcases hS.2.2 x hx with ⟨Φ, hxΦ, hΦ⟩ | ⟨-, Φ, hxΦ, -, hΦ⟩
  · refine ⟨Φ.trans Canon.euclideanToHalfSpace, by simpa using hxΦ, fun y hy => ?_⟩
    rw [mem_iff_of_image_source_inter_eq Φ hΦ hy.1, mem_coordPlane_three_two_iff]
    simp [Canon.euclideanToHalfSpace]
  · exact ⟨Φ, hxΦ, fun y hy => (mem_iff_of_image_source_inter_eq Φ hΦ hy).trans
      (mem_coordPlane_three_two_iff _)⟩

variable {N : Type} [TopologicalSpace N] {j₁ j₂ : M → N}

/-- The double of a proper surface is flat in the double of the manifold. -/
theorem exists_chart_double (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂)
    (hc : range j₁ ∪ range j₂ = univ) (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ boundary 3 M)
    (hS : IsProperSubmanifold 3 2 S) {z : N} (hz : z ∈ j₁ '' S ∪ j₂ '' S) :
    ∃ Ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), z ∈ Ψ.source ∧
      ∀ w ∈ Ψ.source, w ∈ j₁ '' S ∪ j₂ '' S ↔ Ψ w 2 = 0 := by
  obtain ⟨x, hx, hzx⟩ : ∃ x ∈ S, z = j₁ x ∨ z = j₂ x := by
    rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    exacts [⟨x, hx, Or.inl rfl⟩, ⟨x, hx, Or.inr rfl⟩]
  obtain ⟨Φ, hxΦ, hΦ⟩ := exists_halfSpace_chart hS hx
  have hj' : ∀ x y, j₁ x = j₂ y → x = y := fun x y h => ((hj x y).1 h).1
  obtain ⟨k₁, k₂, hk₁, hk₂, hcov, e₁, e₂⟩ := exists_glued_restrict h₁ h₂ hj' Φ.source
  have hO := GluedCopies.isOpen_image_union_image h₁ h₂ hc hj' Φ.open_source
  have hb : ∀ y : Φ.source, y ∈ boundary 3 Φ.source ↔ (y : M) ∈ boundary 3 M := fun y => by
    rw [boundary_subtype_of_isOpen Φ.open_source]
    rfl
  obtain ⟨D, hD, hD₁, hD₂⟩ := exists_isOpenEmbedding_of_glued _ Φ.isOpenEmbedding_restrict hk₁ hk₂
    hcov fun a b => by rw [Subtype.ext_iff, e₁, e₂, hj, hb, Subtype.ext_iff]
  have hzO : z ∈ j₁ '' Φ.source ∪ j₂ '' Φ.source := by
    rcases hzx with rfl | rfl
    exacts [Or.inl ⟨x, hxΦ, rfl⟩, Or.inr ⟨x, hxΦ, rfl⟩]
  have : Nonempty ↥(j₁ '' Φ.source ∪ j₂ '' Φ.source) := ⟨⟨z, hzO⟩⟩
  refine ⟨(hD.toOpenPartialHomeomorph D).lift_openEmbedding hO.isOpenEmbedding_subtypeVal,
    ⟨⟨z, hzO⟩, mem_univ _, rfl⟩, ?_⟩
  rintro _ ⟨w, -, rfl⟩
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  have hw : w ∈ range k₁ ∪ range k₂ := hcov ▸ mem_univ w
  rcases hw with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [e₁]
    refine Iff.trans ⟨?_, fun h => Or.inl ⟨y, h, rfl⟩⟩ ((hΦ y y.2).trans ?_)
    · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
      exacts [h₁.injective h ▸ hs, hj' _ _ h.symm ▸ hs]
    · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2 = 0) (hD₁ y)).symm.to_iff
  · rw [e₂]
    refine Iff.trans ⟨?_, fun h => Or.inr ⟨y, h, rfl⟩⟩ ((hΦ y y.2).trans ?_)
    · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
      exacts [hj' _ _ h ▸ hs, h₂.injective h ▸ hs]
    · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hD₂ y)
      rw [DoubleModels.reflect_apply_of_ne 3 _ (by decide)] at h2
      exact (congrArg (· = 0) h2).symm.to_iff

/-- **A proper orientable surface in a compact orientable 3-manifold is two-sided.** -/
theorem isTwoSided_of_orientation [CompactSpace M] (hM : IsTopologicalManifold 3 M)
    (o : Orientation 3 M) (hS : IsProperSubmanifold 3 2 S) (oS : Orientation 2 S) :
    Manifold3.IsTwoSided S := by
  obtain ⟨h₁, h₂, hc, hj⟩ := GluedCopies.isGlued_quotient
    (isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart)
  set N := Quotient (GluedCopies.setoid (boundary 3 M))
  set j₁ : M → N := fun x => Quotient.mk (GluedCopies.setoid (boundary 3 M)) (Sum.inl x)
  set j₂ : M → N := fun x => Quotient.mk (GluedCopies.setoid (boundary 3 M)) (Sum.inr x)
  have hNo := isOrientableManifold_of_glued le_add_self hM o h₁ h₂ hc hj
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.2.1.isCompact
  obtain ⟨k₁, k₂, hk₁, hk₂, hcov, e₁, e₂⟩ :=
    exists_glued_restrict h₁ h₂ (fun x y h => ((hj x y).1 h).1) S
  have hTo : Canon.IsOrientableManifold 2 ↥(j₁ '' S ∪ j₂ '' S) :=
    isOrientableManifold_of_glued le_rfl (hS.isTopologicalManifold hM) oS hk₁ hk₂ hcov fun a b => by
      rw [Subtype.ext_iff, e₁, e₂, hj, hS.mem_boundary_subtype_iff, Subtype.ext_iff]
  obtain ⟨c, hcc, hc₀⟩ := Canon.isTwoSided_of_isOrientableManifold hNo
    (eq_univ_of_forall fun z => exists_chart_of_glued hM.exists_halfSpace_chart h₁ h₂ hc hj z)
    ((hS.2.1.isCompact.image h₁.continuous).union (hS.2.1.isCompact.image h₂.continuous))
    (fun z hz => exists_chart_double h₁ h₂ hc hj hS hz) hTo
  let fold : N → M := Quotient.lift (Sum.elim id id) fun a b h => h.elim (fun h => h ▸ rfl) And.left
  have hfold : Continuous fold :=
    Continuous.quotient_lift (continuous_sumElim.2 ⟨continuous_id, continuous_id⟩) _
  have hfT : ∀ z, fold z ∈ S → z ∈ j₁ '' S ∪ j₂ '' S := by
    rintro ⟨x | x⟩ hx
    exacts [Or.inl ⟨x, hx, rfl⟩, Or.inr ⟨x, hx, rfl⟩]
  let u : unitInterval → Ioo (-1 : ℝ) 1 := fun t =>
    ⟨(1 - t) / 2, by linarith [t.2.2], by linarith [t.2.1]⟩
  refine (Canon.SurfaceSide.isTwoSided_of_pushOff (h := fun p => fold (c (k₁ p.1, u p.2)))
    hM.toOther hS.2.1.isCompact hS (hfold.comp (hcc.continuous.comp
      ((hk₁.continuous.comp continuous_fst).prodMk (by fun_prop)))) (fun x => ?_)
    fun x t ht hx => ht ?_).toManifold3
  · have h0 : u 1 = ⟨0, by simp⟩ := Subtype.ext (by simp [u])
    show fold (c (k₁ x, u 1)) = x
    rw [h0, hc₀, e₁]
    rfl
  · have h := hcc.injective (hc₀ ⟨_, hfT _ hx⟩)
    have h0 := congrArg Subtype.val (Prod.ext_iff.1 h).2
    refine Subtype.ext ?_
    simp only [u] at h0
    rw [Set.Icc.coe_one]
    linarith

/-- **A proper surface in a compact orientable 3-manifold is two-sided exactly when it is
orientable.** -/
theorem isTwoSided_iff [CompactSpace M] (hM : IsTopologicalManifold 3 M)
    (o : Nonempty (Orientation 3 M)) (hS : IsProperSubmanifold 3 2 S) :
    Manifold3.IsTwoSided S ↔ Nonempty (Orientation 2 S) := by
  obtain ⟨o⟩ := o
  refine ⟨fun h => ?_, fun ⟨oS⟩ => isTwoSided_of_orientation hM o hS oS⟩
  have hS2 := hS.isTopologicalManifold hM
  obtain ⟨c, hc, -⟩ := h.toOther hM hS2
  rcases isEmpty_or_nonempty S with hE | hE
  · exact ⟨⟨fun x => hE.elim x, fun x => hE.elim x⟩⟩
  · exact Export.nonempty_orientation_of_isOrientableManifold
      (Canon.isOrientableManifold_two_of_prod_real hS2.toOther
        ((Export.isOrientableManifold_of_orientation (by norm_num) hM o).of_isOpenEmbedding
          (hc.comp ((Homeomorph.refl S).prodCongr
            (orderIsoIooNegOneOne ℝ).toHomeomorph).isOpenEmbedding)))

/-- **Haken manifolds by orientable surfaces**, in the form by compressing discs. -/
theorem isTopologicalHaken_iff : Manifold3.IsTopologicalHaken M ↔
    CompactSpace M ∧ ConnectedSpace M ∧ IsTopologicalManifold 3 M ∧ Nonempty (Orientation 3 M) ∧
      Manifold3.IsIrreducible M ∧ ∃ S : Set M, IsProperSubmanifold 3 2 S ∧
        Nonempty (Orientation 2 S) ∧ Manifold3.IsIncompressible S := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hM =>
    and_congr_right fun o => and_congr_right fun _ => exists_congr fun S =>
      and_congr_right fun hS => and_congr_left fun _ => isTwoSided_iff hM o hS

/-- **Haken manifolds by orientable surfaces**, in the form by fundamental groups. -/
theorem isPi1Haken_iff : Manifold3.IsPi1Haken M ↔
    CompactSpace M ∧ ConnectedSpace M ∧ IsTopologicalManifold 3 M ∧ Nonempty (Orientation 3 M) ∧
      Manifold3.IsIrreducible M ∧ ∃ S : Set M, IsConnected S ∧ IsProperSubmanifold 3 2 S ∧
        Nonempty (Orientation 2 S) ∧
        ¬ Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        Manifold3.IsPi1Injective S ∧
        ¬ (Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ Manifold3.IsBoundaryParallel S) := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hM =>
    and_congr_right fun o => and_congr_right fun _ => exists_congr fun S =>
      and_congr_right fun _ => and_congr_right fun hS => and_congr_left fun _ =>
        isTwoSided_iff hM o hS

end Surface

end Checks.OrientableTwoSided
