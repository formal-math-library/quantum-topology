/-
Networks on all sheets of a wall model which are straight at the ends.
-/
import Canon.DefectTQFT.Proofs.FRS.DoubleExists
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.RimNetwork

/-!
# Straight networks

Every wall model carries networks of the prescription, one on each sheet, whose figure in the
bordism is straight below a depth of both ends.

## Main results

* `FieldTheoryResults.RTDefect.exists_straightNetworks`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}

/-- **Straight networks exist.**  Every wall model has carried networks of the prescription on
its sheets whose figure is straight below a depth of the ends. -/
theorem exists_straightNetworks (M : WallModel k P P' V) :
    ∃ (D : ∀ a, Double (M.sheet a)) (N : ∀ a, Network (M.sheet a)) (c₀ : ℝ),
      (∀ a, (N a).IsFRS (D a) ∧ ∃ F, FRS.IsCarried (D a) (N a) F) ∧
      IsPictureBy M (⨆ a, placedFigure (M.band a) (D a).height (N a)) D N ∧
      IsStraightAtEnds M (⨆ a, placedFigure (M.band a) (D a).height (N a)) c₀ := by
  classical
  let D : ∀ a, Double (M.sheet a) := fun a => (Double.nonempty (M.sheet a)).some
  choose N hN hF hline using fun a => exists_rimNetwork M a (D a)
  obtain ⟨δ, hδ, hprod⟩ := M.exists_product
  choose K hKc hKi hKp τ₁ hτ₁ hsub hsup using fun a => exists_rimFigure M a (hN a) (hline a) hδ
  have hband : ∀ b (u : EuclideanHalfSpace 1), halfLineCoord u < δ → ∀ z t,
      M.band (M.owner b) (M.rim b (u, z), t) = endCollar P P' V b u (z, t) := fun b u hu z t => by
    cases b
    exacts [(hprod u hu z t).1 _, (hprod u hu z t).2 _]
  -- the lines alone are straight
  set J : Fin P.count ⊕ Fin P'.count → Set _ := fun b =>
    curveFigure (𝓡∂ (2 + 1)) (endLine P P' V b) (endFrame P P' V b)
      (M.algebra (M.owner b)).obj (Ioo 0 δ)
  have hG₀ : IsStraightAtEnds M ((⋃ b, J b, ∅) : BordismFigure C V.carrier) δ := by
    refine ⟨hδ, hband, Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩, fun w hw => hw.elim⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 h
    obtain ⟨v, hv, e⟩ := fst_mem_of_mem_curveFigure hb
    have hv' : halfLineCoord (halfLineMk v) < δ := by
      rw [halfLineCoord_mk_of_nonneg hv.1.le]; exact hv.2
    rcases b with i | i
    exacts [Or.inl ⟨_, hv', e.symm⟩, Or.inr ⟨_, hv', e.symm⟩]
  have hline_zone : ∀ b {v c : ℝ}, 0 ≤ v → c ≤ δ →
      (endLine P P' V b v ∈ endZone V (Iio c) ↔ v < c) := fun b v c hv _ => by
    rcases b with i | i
    · refine ⟨fun h => ?_, fun h => Or.inl ⟨_, by
        show halfLineCoord (halfLineMk v) < c
        rwa [halfLineCoord_mk_of_nonneg hv], rfl⟩⟩
      rcases h with ⟨q, hq, e⟩ | ⟨q, -, e⟩
      · cases V.injective_inCollar e
        rwa [mem_ofPred_eq, halfLineCoord_mk_of_nonneg hv] at hq
      · exact absurd e.symm (V.inCollar_ne_outCollar _ _)
    · refine ⟨fun h => ?_, fun h => Or.inr ⟨_, by
        show halfLineCoord (halfLineMk v) < c
        rwa [halfLineCoord_mk_of_nonneg hv], rfl⟩⟩
      rcases h with ⟨q, -, e⟩ | ⟨q, hq, e⟩
      · exact absurd e (V.inCollar_ne_outCollar _ _)
      · cases V.injective_outCollar e
        rwa [mem_ofPred_eq, halfLineCoord_mk_of_nonneg hv] at hq
  -- a depth avoiding the compact parts
  set Z : Set V.carrier := ⋃ a, M.band a '' (K a ×ˢ {(0 : ℝ)})
  have hZc : IsClosed Z := isClosed_iUnion_of_finite fun a => ((hKc a).prod
    isCompact_singleton).image (M.isLocalDiffeomorph_band a).contMDiff.continuous |>.isClosed
  have hZ : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, x ∉ Z := fun x hx hxZ => by
    obtain ⟨a, ⟨y, t⟩, ⟨hy, -⟩, rfl⟩ := mem_iUnion.1 hxZ
    rw [← ModelWithCorners.compl_interior] at hx
    refine hx ((M.isLocalDiffeomorph_band a (y, t)).isInteriorPoint_iff (by simp) |>.1 ?_)
    show (y, t) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior _
    rw [ModelWithCorners.interior_prod]
    exact ⟨hKi a hy, BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨e₁, he₁, hin⟩ := exists_forall_halfLineCoord_lt_mem
    (hZc.isOpen_compl.preimage V.isLocalDiffeomorph_inCollar.contMDiff.continuous)
    (fun y => hZ _ (by
      rw [V.boundary_eq]
      exact Or.inl ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩))
  obtain ⟨e₂, he₂, hout⟩ := exists_forall_halfLineCoord_lt_mem
    (hZc.isOpen_compl.preimage V.isLocalDiffeomorph_outCollar.contMDiff.continuous)
    (fun y => hZ _ (by
      rw [V.boundary_eq]
      exact Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩))
  obtain ⟨τm, hτm, hτle⟩ : ∃ τm > (0 : ℝ), ∀ a, τm ≤ τ₁ a := by
    rcases isEmpty_or_nonempty (Fin M.count) with h | h
    · exact ⟨1, one_pos, fun a => isEmptyElim a⟩
    · obtain ⟨a, ha⟩ := Finite.exists_min τ₁
      exact ⟨τ₁ a, hτ₁ a, ha⟩
  set c : ℝ := min (min δ τm) (min e₁ e₂)
  have hc : 0 < c := lt_min (lt_min hδ hτm) (lt_min he₁ he₂)
  have hcδ : c ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hzone : ∀ x ∈ endZone V (Iio c), x ∉ Z := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact hin q (LT.lt.trans_le hq ((min_le_right _ _).trans (min_le_left _ _)))
    · exact hout q (LT.lt.trans_le hq ((min_le_right _ _).trans (min_le_right _ _)))
  have : ∀ a, IsEmpty (M.sheet a).Bulk := fun a => (M.isWallSheet a).isEmpty_bulk
  refine ⟨D, N, c, fun a => ⟨hN a, hF a⟩,
    ⟨fun a => isNearlyFRS_of_isFRS (hN a) (M.isWallSheet a).positive, rfl⟩,
    hc, fun b u hu => hband b u (hu.trans_le hcδ), ?_, ?_⟩
  · rw [Prod.fst_iSup]
    ext z
    constructor
    · rintro ⟨hz, hzc⟩
      obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hz
      have := (M.isWallSheet a).isEmpty_bulk
      have hp0 : p.1.2 = 0 := by
        obtain ⟨r, s, hs, -, -, -, -, -, -, rfl⟩ := hp
        exact strand_snd_eq_zero (hN a) r hs
      have hpK : p.1.1 ∉ K a := fun h => hzone _ hzc (mem_iUnion.2 ⟨a, p.1, ⟨h, hp0⟩, rfl⟩)
      obtain ⟨b, v, hv, hpv⟩ := hsup a p hp hpK
      have hz' := (pushFigure_band_rimLine hG₀ a b (M.algebra a).obj (J := {v})
        (singleton_subset_iff.2 hv)).subset (mem_image_of_mem _ hpv)
      obtain ⟨w, (rfl : w = v), he⟩ := fst_mem_of_mem_curveFigure hz'
      refine mem_iUnion.2 ⟨b.1, ?_⟩
      rw [b.2]
      obtain ⟨w', (rfl : w' = w), hw'⟩ := hz'
      exact ⟨w', ⟨hv.1, (hline_zone b.1 hv.1.le hcδ).1 (he ▸ hzc)⟩, hw'⟩
    · intro hz
      obtain ⟨b, hb⟩ := mem_iUnion.1 hz
      obtain ⟨v, hv, e⟩ := fst_mem_of_mem_curveFigure hb
      refine ⟨?_, e ▸ (hline_zone b hv.1.le hcδ).2 hv.2⟩
      obtain ⟨p, hp, rfl⟩ := (pushFigure_band_rimLine hG₀ (M.owner b) ⟨b, rfl⟩
        (M.algebra (M.owner b)).obj (J := Ioo 0 c) (Ioo_subset_Ioo_right hcδ)).symm.subset hb
      refine mem_iUnion.2 ⟨M.owner b, p, hsub _ (mem_iUnion.2 ⟨⟨b, rfl⟩, ?_⟩), rfl⟩
      obtain ⟨w, hw, hp'⟩ := hp
      exact ⟨w, ⟨hw.1, hw.2.trans_le ((min_le_left _ _).trans
        ((min_le_right _ _).trans (hτle _)))⟩, hp'⟩
  · intro w hw
    rw [Prod.snd_iSup] at hw
    obtain ⟨a, w', ⟨cp, -, φ, hφ, -⟩, rfl⟩ := mem_iUnion.1 hw
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ hq
    refine hzone _ hq (mem_iUnion.2 ⟨a, w'.1 q, ?_, rfl⟩)
    rw [hφ q]
    exact ⟨hKp a cp (mem_image_of_mem _ (φ q).2), rfl⟩

end FieldTheoryResults.RTDefect

end
