/-
Pairs of curves of a summand moved to the splitting.
-/
import Canon.Bridge.Proofs.Waldhausen.BandMoves
import Canon.Bridge.Proofs.Waldhausen.ParallelSplit

/-!
# Pairs of curves of a summand

A move shrinking the cap takes the curves of a diagonal system of a summand off the cap.  There
they are curves of the splitting, null in the same sides: the disc in the other side is pushed
off the disc of the parallel into the piece inside `h ≤ 0`.

## Main results

* `WaldhausenSphere.ReducingCut.exists_pairs`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- The core of a band has empty interior in the surface. -/
theorem Band.interior_core {h : N → ℝ} (hh : IsCompactSide h) (a : Band h) :
    interior (Subtype.val ⁻¹' a.core : Set {x // h x = 0}) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  have he := a.isOpenEmbedding_restrict hh.contMDiff hh.regular hh.isCompact_zeros
  set A : Set ℂ := {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2}
  set φ : A → {x // h x = 0} := fun z => ⟨a.toFun z, a.map_eq_zero z z.2⟩
  obtain ⟨z, hz, hzx⟩ := interior_subset hx
  have hzA : z ∈ A := Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)
  set U := φ ⁻¹' interior (Subtype.val ⁻¹' a.core : Set {x // h x = 0})
  have hU : IsOpen (Subtype.val '' U : Set ℂ) :=
    (isOpen_Ioo.preimage continuous_norm : IsOpen A).isOpenMap_subtype_val _
      (isOpen_interior.preimage he.continuous)
  have hsub : Subtype.val '' U ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨⟨v, hv⟩, hvU, rfl⟩
    obtain ⟨w, hw, hwv⟩ := interior_subset hvU
    exact a.injOn (Band.norm_mem (mem_sphere_zero_iff_norm.1 hw)) hv hwv ▸ hw
  have hzU : z ∈ Subtype.val '' U :=
    ⟨⟨z, hzA⟩, by rwa [show U = φ ⁻¹' _ from rfl, mem_preimage,
      show φ ⟨z, hzA⟩ = x from Subtype.ext hzx], rfl⟩
  simpa [interior_sphere (0 : ℂ) one_ne_zero] using interior_maximal hsub hU hzU

/-- Finitely many cores have empty interior in the surface. -/
theorem interior_cores {h : N → ℝ} (hh : IsCompactSide h) {ι : Type*} (s : Finset ι)
    (a : ι → Band h) :
    interior (Subtype.val ⁻¹' ⋃ i ∈ s, (a i).core : Set {x // h x = 0}) = ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, preimage_union,
      interior_union_isClosed_of_interior_empty
        ((a i).isCompact_core.isClosed.preimage continuous_subtype_val) ih]
    exact (a i).interior_core hh

namespace ReducingCut

variable {h : N → ℝ} {R : ReducingCut h} {f : N → ℝ}

/-- A move of the surface of the summand that pushes the far part of the cap off given curves. -/
theorem exists_move (hs : R.IsSummand f) {g : ℕ} (c : Fin g → Band f) :
    ∃ G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x, f (G x) = 0 ↔ f x = 0) ∧ (∀ x, 0 ≤ f (G x) ↔ 0 ≤ f x) ∧
      ∀ x ∈ R.cap R.far, ∀ i, G x ∉ (c i).core := by
  have hfar : R.τ < R.far := R.τ_lt_mid.trans R.mid_lt_far
  obtain ⟨ρ, hρ, hmove⟩ := exists_capMove R.τ_pos hfar.le R.far_lt
  obtain ⟨σ, hσ, hσ0, -⟩ := R.exists_centre
  set Γ : Set N := ⋃ i ∈ (Finset.univ : Finset (Fin g)), (c i).core
  have hΓ : IsClosed Γ := (isClosed_biUnion_finset fun i _ => (c i).isCompact_core.isClosed)
  have hboxsrc : ball (0 : ℂ) (1 + R.T) ×ˢ Ioo 0 R.T ⊆ R.chart.source := fun p hp =>
    R.mem_source (mem_ball_zero_iff.1 hp.1).le (by rw [abs_of_pos hp.2.1]; exact hp.2.2.le)
  set O := R.chart '' ((ball (0 : ℂ) (1 + R.T) ∩ ball 0 ρ) ×ˢ Ioo 0 R.T)
  have hOsub : (ball (0 : ℂ) (1 + R.T) ∩ ball 0 ρ) ×ˢ Ioo 0 R.T ⊆ R.chart.source :=
    (prod_mono inter_subset_left Subset.rfl).trans hboxsrc
  have hO : IsOpen O := R.chart.isOpen_image_of_subset_source
    ((isOpen_ball.inter isOpen_ball).prod isOpen_Ioo) hOsub
  -- a point of the cap near the centre, off the curves
  obtain ⟨⟨x, hxf⟩, hxO, hxΓ⟩ : ∃ y : {x // f x = 0}, (y : N) ∈ O ∧ (y : N) ∉ Γ := by
    by_contra hno
    push Not at hno
    have hint := interior_maximal (s := (Subtype.val ⁻¹' Γ : Set {x // f x = 0}))
      (fun y hy => hno y hy) (hO.preimage continuous_subtype_val)
    rw [interior_cores hs.isCompactSide] at hint
    exact hint (a := ⟨R.chart ((0 : ℂ), σ),
      R.cap_subset hs le_rfl ⟨(0, σ), ⟨hσ.1, hσ.2.trans R.lt, hσ0⟩, rfl⟩⟩)
      ⟨(0, σ), ⟨⟨mem_ball_self (by linarith [R.T_pos]), mem_ball_self hρ⟩, hσ.1,
        hσ.2.trans R.lt⟩, rfl⟩
  obtain ⟨p, ⟨⟨hp1, hpρ⟩, hp2⟩, rfl⟩ := hxO
  have hps : p ∈ R.chart.source := hboxsrc ⟨hp1, hp2⟩
  have hm : handleModel R.τ p = 0 :=
    (R.isHandleCut.eq_zero_iff_chart p hps).1 (hs.zeros_eq.le hxf).2
  obtain ⟨g', C, hC, hCsub, hCid, hsign, hcap⟩ := hmove p hp2.1 hp2.2 hm
    (mem_ball_zero_iff.1 hpρ) (R.chart.source ∩ R.chart ⁻¹' Γᶜ)
    (R.chart.isOpen_inter_preimage hΓ.isOpen_compl) ⟨hps, hxΓ⟩
  obtain ⟨G, hG, hGout⟩ := exists_diffeomorph_supported R.chart R.isMeridianChart.contMDiffOn
    R.isMeridianChart.contMDiffOn_symm g' hC (hCsub.trans hboxsrc) hCid
  have hkeep : ∀ q ∈ C, g' q ∈ C := fun q hq => by
    by_contra hn
    exact hn ((g'.injective (hCid _ hn)).symm ▸ hq)
  have hcut : ∀ y, (0 ≤ R.cut (G y) ↔ 0 ≤ R.cut y) ∧ (R.cut (G y) = 0 ↔ R.cut y = 0) := fun y => by
    by_cases hy : y ∈ R.chart '' C
    · obtain ⟨q, hq, rfl⟩ := hy
      have h1 := hboxsrc (hCsub hq)
      have h2 := hboxsrc (hCsub (hkeep q hq))
      rw [hG q h1, R.nonneg_iff h2, R.nonneg_iff h1, R.isHandleCut.eq_zero_iff_chart _ h2,
        R.isHandleCut.eq_zero_iff_chart _ h1, le_iff_lt_or_eq, le_iff_lt_or_eq, (hsign q).1,
        eq_comm, (hsign q).2, eq_comm (a := (0 : ℝ))]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · rw [hGout y hy]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have htop : G (R.chart (0, R.T)) = R.chart (0, R.T) := hGout _ fun ⟨q, hq, hqe⟩ => by
    have := congrArg Prod.snd (R.chart.injOn (hboxsrc (hCsub hq))
      (R.mem_source (by simp; linarith [R.T_pos]) (abs_of_pos R.T_pos).le) hqe)
    exact (hCsub hq).2.2.ne this
  -- the move keeps the component
  have hside : ∀ y, G y ∈ R.side ↔ y ∈ R.side := fun y => by
    have key : ∀ F : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, F (R.chart (0, R.T)) = R.chart (0, R.T) →
        (∀ z, 0 ≤ R.cut (F z) ↔ 0 ≤ R.cut z) → MapsTo F R.side R.side := fun F h0 hF z hz =>
      (isPreconnected_connectedComponentIn.image F F.continuous.continuousOn
        ).subset_connectedComponentIn ⟨_, mem_connectedComponentIn R.top_pos.le, h0⟩
        (by rintro _ ⟨w, hw, rfl⟩; exact (hF w).2 (R.side_subset hw)) (mem_image_of_mem F hz)
    refine ⟨fun hy => ?_, fun hy => key G htop (fun z => (hcut z).1) hy⟩
    have h1 := key G.symm (by
      conv_lhs => rw [← htop]
      exact G.symm_apply_apply _) (fun z => by
      conv_rhs => rw [← G.apply_symm_apply z, (hcut _).1]) hy
    rwa [G.symm_apply_apply] at h1
  refine ⟨G, fun y => ?_, fun y => ?_, ?_⟩
  · refine (Set.ext_iff.1 hs.zeros_eq (G y)).trans ((and_congr (hside y) (hcut y).2).trans
      (Set.ext_iff.1 hs.zeros_eq y).symm)
  · exact (Set.ext_iff.1 hs.nonneg_eq (G y)).trans
      ((hside y).trans (Set.ext_iff.1 hs.nonneg_eq y).symm)
  · rintro _ ⟨q, ⟨h0, h1, h2⟩, rfl⟩ i hmem
    have hqs := R.mem_source_of_eq_zero (by rw [abs_of_pos h0]; exact (h1.trans R.far_lt).le) h2
    rw [hG q hqs] at hmem
    exact (hcap q h0 h1.le h2).2 (mem_biUnion (Finset.mem_univ i) hmem)

omit [IsManifold (𝓡 3) ∞ N] in
/-- A band of the summand off the far part of the cap is, after narrowing, a band of the
splitting. -/
theorem exists_band (hs : R.IsSummand f) (hdisj : Disjoint R.side R.flip.side) (c : Band f)
    (hc : Disjoint c.core (R.cap R.far)) :
    ∃ b : Band h, EqOn b.toFun c.toFun (sphere 0 1) := by
  have hoff : c.core ⊆ (R.chart '' slab R.τ)ᶜ := by
    intro x hx
    rintro ⟨w, hw, rfl⟩
    have hz := hs.zeros_eq.le (c.core_subset hx)
    have hws := R.isHandleCut.slab_subset hw
    have hm := (R.isHandleCut.eq_zero_iff_chart w hws).1 hz.2
    rcases lt_trichotomy w.2 0 with h0 | h0 | h0
    · refine disjoint_left.1 hdisj hz.1 ?_
      have h1 := R.flip.mem_side (p := (w.1, -w.2)) (neg_pos.2 h0)
        (show -w.2 ≤ R.T by linarith [hw.2.1, R.lt]) ((handleModel_neg_snd R.τ w).trans hm).ge
      rwa [flip_chart, show ((w.1, -w.2).1, -(w.1, -w.2).2) = w by simp] at h1
    · refine (handleModel_neg (τ := R.τ) w.1).ne ?_
      rwa [show (w.1, (0 : ℝ)) = w from Prod.ext rfl h0.symm]
    · exact disjoint_left.1 hc hx
        ⟨w, ⟨h0, hw.2.2.trans_lt (R.τ_lt_mid.trans R.mid_lt_far), hm⟩, rfl⟩
  obtain ⟨b, hb, -⟩ := c.exists_of_isOpen (h' := h)
    (((isCompact_slab R.τ).image_of_continuousOn
      (R.chart.continuousOn.mono R.isHandleCut.slab_subset)).isClosed.isOpen_compl)
    hoff fun x hx hfx => (R.isHandleCut.eq_zero_iff x hx).1 (hs.zeros_eq.le hfx).2
  exact ⟨b, hb⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A curve of the summand off the far part of the cap that is null in the other side of the
summand is null in that of the splitting. -/
theorem ParallelDisc.isNullIn_nonpos (D : R.ParallelDisc f) (S : ParallelSplit D) (c : Band f)
    (hc : Disjoint c.core (R.cap R.far)) (hn : c.IsNullIn {x | f x ≤ 0}) :
    c.IsNullIn {x | h x ≤ 0} := by
  obtain ⟨F, hF, hFm, hFc⟩ := hn
  have hrim : ∀ z : ℂ, ‖z‖ = 1 → f (F z) = 0 ∧ F z ∉ R.cap R.far := fun z hz => by
    rw [hFc (mem_sphere_zero_iff_norm.2 hz)]
    exact ⟨c.map_eq_zero z (Band.norm_mem hz),
      disjoint_left.1 hc (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz))⟩
  obtain ⟨F', hF', hF'0, hF'1⟩ := D.isHandleCut.exists_disc D.isMeridianChart hF
    (fun z hz => neg_nonneg.2 (hFm hz)) fun z hz => ⟨neg_eq_zero.2 (hrim z hz).1,
      fun ⟨p, hp, hpe⟩ => (hrim z hz).2 (D.subset_cap
        ⟨hpe ▸ D.chart.map_source (D.isHandleCut.slab_subset hp), (hrim z hz).1⟩)⟩
  refine ⟨F', hF', fun z hz => S.nonpos_of_rest _ ?_,
    fun z hz => (hF'1 z (mem_sphere_zero_iff_norm.1 hz)).trans (hFc hz)⟩
  have hK : IsPreconnected (F' '' closedBall 0 1) :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hF'
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _
    S.isCompactSide_ball.isCompact.isClosed S.isCompactSide_rest.isCompact.isClosed ?_ ?_
      ).resolve_left fun hsub => ?_) (mem_image_of_mem _ hz)
  · rintro _ ⟨w, hw, rfl⟩
    exact (S.nonneg_iff _).1 (hF'0 w hw)
  · exact eq_empty_of_forall_notMem fun x hx => (S.disjoint x hx.2.1).not_ge hx.2.2
  · have h0 : S.rest (F 1) = 0 := S.rest_eq_zero _ (hrim 1 norm_one).1 (hrim 1 norm_one).2
    have h2 := S.disjoint _ (hsub (mem_image_of_mem F' h1))
    rw [hF'1 1 norm_one, h0] at h2
    exact lt_irrefl 0 h2

variable [CompactSpace N] [SimplyConnectedSpace N]

/-- The pairs of a diagonal system of a summand give as many pairs of the splitting in its side. -/
theorem exists_pairs (hf : IsFreeSplitting h) (hs : R.IsSummand f) (D : R.ParallelDisc f) {g : ℕ}
    (S : DiagonalSystem f g) :
    ∃ a b : Fin g → Band h, (∀ i, (a i).IsNullIn {x | 0 ≤ h x}) ∧
      (∀ i, (b i).IsNullIn {x | h x ≤ 0}) ∧
      (Pairwise fun i j => Disjoint (a i).core (a j).core) ∧
      (Pairwise fun i j => Disjoint (b i).core (b j).core) ∧
      (∀ i j, i ≠ j → Disjoint (a i).core (b j).core) ∧ (∀ i, (a i).CrossesOnce (b i)) ∧
      ∀ i, (a i).core ⊆ R.side ∧ (b i).core ⊆ R.side := by
  obtain ⟨hdisj, ⟨P⟩⟩ := D.exists_parallelSplit hf hs
  obtain ⟨G, hG0, hG1, hGcap⟩ := exists_move hs (Fin.append S.a S.b)
  have hG0' : ∀ x, f x = 0 → f (G.symm x) = 0 := fun x hx =>
    (hG0 _).1 (by rwa [G.apply_symm_apply])
  have hoff : ∀ (c : Band f), (∀ x ∈ R.cap R.far, G x ∉ c.core) →
      Disjoint (c.map G.symm hG0').core (R.cap R.far) := fun c hc => by
    rw [Band.core_map]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ hy'
    exact hc _ hy' ((G.apply_symm_apply y).symm ▸ hy)
  have hoffa : ∀ i, Disjoint ((S.a i).map G.symm hG0').core (R.cap R.far) := fun i =>
    hoff _ fun x hx => Fin.append_left S.a S.b i ▸ hGcap x hx (Fin.castAdd g i)
  have hoffb : ∀ i, Disjoint ((S.b i).map G.symm hG0').core (R.cap R.far) := fun i =>
    hoff _ fun x hx => Fin.append_right S.a S.b i ▸ hGcap x hx (Fin.natAdd g i)
  choose a ha using fun i => exists_band hs hdisj _ (hoffa i)
  choose b hb using fun i => exists_band hs hdisj _ (hoffb i)
  have hca : ∀ i, (a i).core = G.symm '' (S.a i).core := fun i =>
    (Band.core_congr _ _ (ha i)).trans (Band.core_map _ _ _)
  have hcb : ∀ i, (b i).core = G.symm '' (S.b i).core := fun i =>
    (Band.core_congr _ _ (hb i)).trans (Band.core_map _ _ _)
  refine ⟨a, b, fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_,
    fun i => ((S.crossesOnce i).map G.symm hG0').congr (ha i).symm (hb i).symm, fun i => ?_⟩
  · refine (((S.isNullIn_a i).map G.symm hG0' (B := {x | 0 ≤ f x}) fun x hx =>
      (hG1 _).1 (show 0 ≤ f (G (G.symm x)) by rw [G.apply_symm_apply]; exact hx)).congr
        (ha i).symm).mono fun x hx => (hs.nonneg_subset hx).2
  · refine (D.isNullIn_nonpos P _ (hoffb i) ((S.isNullIn_b i).map G.symm hG0'
      (B := {x | f x ≤ 0}) fun x hx => ?_)).congr (hb i).symm
    by_contra hlt
    rw [mem_ofPred_eq, not_le] at hlt
    have h1 : 0 ≤ f x := G.apply_symm_apply x ▸ (hG1 _).2 hlt.le
    have h2 := hG0' x (le_antisymm hx h1)
    exact hlt.ne' h2
  · show Disjoint (a i).core (a j).core
    rw [hca, hca]
    exact (disjoint_image_iff G.symm.injective).2 (S.disjoint_a hij)
  · show Disjoint (b i).core (b j).core
    rw [hcb, hcb]
    exact (disjoint_image_iff G.symm.injective).2 (S.disjoint_b hij)
  · rw [hca, hcb]
    exact (disjoint_image_iff G.symm.injective).2 (S.disjoint_ab i j hij)
  · rw [hca, hcb]
    constructor <;> rintro _ ⟨x, hx, rfl⟩
    · exact (hs.zeros_eq.le (hG0' x ((S.a i).core_subset hx))).1
    · exact (hs.zeros_eq.le (hG0' x ((S.b i).core_subset hx))).1

end ReducingCut

end WaldhausenSphere
