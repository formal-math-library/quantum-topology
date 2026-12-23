/-
Gluing the sides of the seams of a pattern.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Pattern
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.SelfGluing.Map
import Canon.Lemmas.Manifold.SelfGluing.Proofs.Disorientation
import Canon.Lemmas.OpenClosedTFT.Marked.Proofs.FreeCollars
import Canon.Lemmas.OpenClosedTFT.Marked.Proofs.TwoSides
import Canon.Lemmas.OpenClosedTFT.Smoothing.SelfGluing

/-!
# Gluing patterns

The two sides of the seams of a pattern are two ends of its surface which contain all corners, so
they can be glued, and the surface glued is disoriented.

## Main result

* `ClarkMorrisonWalker.Pattern.nonempty_gluing`: the sides of the seams of a pattern can be glued.
-/

open Set Function Topology Module Manifold Sum Manifold.SelfGluing
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.Pattern

open OpenClosedTFT

variable {S T : DisorientedSmoothing}

/-- **Gluing.**  The sides of the seams of every pattern can be glued. -/
theorem nonempty_gluing (P : Pattern S T) : Nonempty P.Gluing := by
  obtain ⟨X, Q, c, hcd, hci, hco, hdis, hcc, hca⟩ := P.surface.exists_sideCollars
  have hcirc (l b z) : P.surface.circleEnd (inl (l, b)) z = c b (halfLineMk 0, Q.circle l z) :=
    (hcc b _ l z).symm
  have harc (a b s) : P.surface.intervalEnd (a, b) s = c b (halfLineMk 0, Q.interval a s) :=
    (hca b _ a s).symm
  have hcorner : ∀ w : P.surface.carrier, IsCornerPoint w →
      ∃ b y, c b (halfLineMk 0, y) = w := fun w hw => by
    obtain ⟨⟨a, b⟩, s, -, rfl⟩ := MarkedSurface.exists_intervalEnd_eq_of_isCornerPoint hw
    exact ⟨b, _, (harc a b s).symm⟩
  obtain ⟨M, i₁, i₂, i₃, hT2, hcpt, j, k, hj, hk, hji, hki, hcov, hjk⟩ :=
    exists_selfGluing hcd hci hdis hcorner
  obtain ⟨g, hgk, hgj⟩ := exists_glue hci hdis hjk
  obtain ⟨d, hdj, hdk, hdo, hdf⟩ := exists_disorientation hcd hco hj hk hji hki hcov hjk
  have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have h0' : halfLineCoord (halfLineMk 0) < 1 := by
    rw [h0]
    exact one_pos
  have hmem (b y) : g (c b (halfLineMk 0, y)) ∈ d.seam := by
    rw [hgj b _ h0', hdj]
    show halfLineCoord (shift b (halfLineMk 0, y)).1 = 1
    rw [halfLineCoord_shift h0', h0]
    simp
  have hoff {w} (hw : g w ∉ d.seam) : w ∈ offEnds fun b => (hcd b).contMDiff.continuous := by
    by_contra h
    obtain ⟨b, y, rfl⟩ := exists_eq_of_notMem_offEnds h
    exact hw (hmem b y)
  have hcont : Continuous fun p : EuclideanHalfSpace 1 × X.carrier => halfLineCoord p.1 :=
    continuous_halfLineCoord.comp continuous_fst
  have hheight (b y) : ∃ φ, IsDefiningFunction d φ (g (c b (halfLineMk 0, y))) ∧
      ∀ᶠ p in 𝓝 (halfLineMk 0, y),
        φ (g (c b p)) = if b then halfLineCoord p.1 else -halfLineCoord p.1 := by
    let q : band X.carrier := ⟨shift b (halfLineMk 0, y), shift_mem_band h0'⟩
    have hq : g (c b (halfLineMk 0, y)) = j q := hgj b _ h0'
    have hqs : j q ∈ d.seam := hq ▸ hmem b y
    obtain ⟨φ, -, hφf, hφ⟩ := hdf q hqs
    refine ⟨φ, ?_, ?_⟩
    · rw [hq]
      refine ⟨hqs, ?_, ?_, hφf⟩
      · refine (hj q).contMDiffAt_comp_iff.1 (ContMDiffAt.congr_of_eventuallyEq ?_ hφ)
        have h : ContMDiff quarterPlane 𝓘(ℝ, ℝ) ∞ fun q : band X.carrier => halfLineCoord q.1.1 :=
          contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_subtype_val)
        exact ((contDiff_id.sub contDiff_const).contMDiff.comp h).contMDiffAt
      · rw [← (hj q).map_nhds_eq', Filter.eventually_map]
        filter_upwards [hφ] with q' hq'
        rw [hq', sub_eq_zero, hdj]
    · have h1 : ∀ᶠ q' in 𝓝 (shift b (halfLineMk 0, y)), ∀ h : q' ∈ band X.carrier,
          φ (j ⟨q', h⟩) = halfLineCoord q'.1 - 1 := by
        rw [← (band X.carrier).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq q,
          Filter.eventually_map]
        exact hφ.mono fun q' hq' _ => hq'
      filter_upwards [(contMDiffAt_shift (J := 𝓡∂ 1) h0').continuousAt.eventually h1,
        (isOpen_lt hcont continuous_const).mem_nhds h0'] with p hp hp1
      rw [hgj b p hp1, hp (shift_mem_band hp1), halfLineCoord_shift hp1]
      split_ifs <;> ring
  have horient {x} {hx : x ∈ offEnds fun b => (hcd b).contMDiff.continuous} (m)
      (hm : m = k ⟨x, hx⟩) (h : m ∉ d.seam) :
      ∃ A : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
        (∀ v, A v = mfderiv quarterPlane (𝓡∂ 2) g x v) ∧
          _root_.Orientation.congr A (P.surface.orientation.toFun x) = d.orient m h := by
    subst hm
    refine ⟨(FurtherTheory.Disorientation.diffEquiv hk ⟨x, hx⟩).toLinearEquiv, fun v => ?_,
      (hdo _ h).symm⟩
    have hgd : MDifferentiableAt quarterPlane (𝓡∂ 2) g x :=
      (isLocalDiffeomorphAt_glue hgk hk hx).mdifferentiableAt (by simp)
    have h1 : k = g ∘ Subtype.val := funext fun w => (hgk w).symm
    have h2 := mfderiv_comp (⟨x, hx⟩ : offEnds fun b => (hcd b).contMDiff.continuous) hgd
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    rw [mfderiv_opens_subtype_val, ← h1] at h2
    exact DFunLike.congr_fun h2 v
  exact ⟨{
    carrier := M
    disorientation := d
    glue := g
    surjective_glue := surjective_glue hgk hgj hcov
    contMDiff_glue := contMDiff_glue hgk hgj hcd hj hk
    glue_arc := fun a b s => by
      rw [harc, harc]
      exact glue_end_eq hgj b _
    glue_loop := fun l b z => by
      rw [hcirc, hcirc]
      exact glue_end_eq hgj b _
    eq_or_of_glue_eq := fun x x' h => by
      rcases eq_or_of_glue_eq hgk hgj hji hki hjk h with h | ⟨b, y, rfl, rfl⟩
      · exact .inl h
      rcases Q.cover y with ⟨l, z, rfl⟩ | ⟨a, s, rfl⟩
      · exact .inr (.inr ⟨l, b, z, (hcirc l b z).symm, (hcirc l (!b) z).symm⟩)
      · exact .inr (.inl ⟨a, b, s, (harc a b s).symm, (harc a (!b) s).symm⟩)
    glue_mem_seam_iff := fun x => by
      constructor
      · intro hx
        by_cases hw : x ∈ offEnds fun b => (hcd b).contMDiff.continuous
        · rw [hgk ⟨x, hw⟩] at hx
          exact absurd hx (hdk _)
        · obtain ⟨b, y, rfl⟩ := exists_eq_of_notMem_offEnds hw
          rcases Q.cover y with ⟨l, z, rfl⟩ | ⟨a, s, rfl⟩
          · exact .inr ⟨l, b, z, (hcirc l b z).symm⟩
          · exact .inl ⟨a, b, s, (harc a b s).symm⟩
      · rintro (⟨a, b, s, rfl⟩ | ⟨l, b, z, rfl⟩)
        · rw [harc]
          exact hmem b _
        · rw [hcirc]
          exact hmem b _
    isLocalDiffeomorphAt_glue := fun x hx => isLocalDiffeomorphAt_glue hgk hk (hoff hx)
    orient_glue := fun x hx => horient _ (hgk ⟨x, hoff hx⟩) hx
    exists_height_arc := fun a b s => by
      obtain ⟨φ, h1, h2⟩ := hheight b (Q.interval a s)
      rw [← harc] at h1
      refine ⟨φ, h1, ?_⟩
      have h3 : Continuous fun p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 =>
          (p.1, Q.interval a p.2) := continuous_fst.prodMk
            ((Q.isLocalDiffeomorph_interval a).contMDiff.continuous.comp continuous_snd)
      filter_upwards [h3.continuousAt.eventually h2] with p hp
      rw [← hp, hca]
    exists_height_loop := fun l b z => by
      obtain ⟨φ, h1, h2⟩ := hheight b (Q.circle l z)
      rw [← hcirc] at h1
      refine ⟨φ, h1, ?_⟩
      have h3 : Continuous fun p : EuclideanHalfSpace 1 × OverHalfSpace 1 Circle =>
          (p.1, Q.circle l p.2) := continuous_fst.prodMk
            ((Q.isLocalDiffeomorph_circle l).contMDiff.continuous.comp continuous_snd)
      filter_upwards [h3.continuousAt.eventually h2] with p hp
      rw [← hp, hcc]
    isBoundaryPoint_glue_arc := fun a s => by
      rw [show P.surface.intervalEnd a s = _ from harc a.1 a.2 s, isBoundaryPoint_glue_iff hgj hj,
        ← (Q.isLocalDiffeomorph_interval a.1 s).isBoundaryPoint_iff (by simp)]
      show s ∈ (𝓡∂ 1).boundary _ ↔ _
      rw [boundary_Icc]
      rfl
    isInteriorPoint_glue_loop := fun l z => by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
        show P.surface.circleEnd (inl l) z = _ from hcirc l.1 l.2 z,
        isBoundaryPoint_glue_iff hgj hj,
        ← (Q.isLocalDiffeomorph_circle l.1 z).isBoundaryPoint_iff (by simp)]
      intro h
      have h' : z ∈ (𝓡∂ 1).boundary (OverHalfSpace 1 Circle) := h
      rwa [ModelWithCorners.Boundaryless.boundary_eq_empty] at h' }⟩

end ClarkMorrisonWalker.Pattern
