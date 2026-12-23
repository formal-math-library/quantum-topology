/-
Cobordisms between smooth curves are smooth up to isotopy.
-/
import Canon.Lemmas.BarNatan.DiskCob3.LongSurface
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap
import Canon.Lemmas.Manifold3.Proofs.SurfaceSmoothing.Space

/-!
# Locally flat cobordisms are smooth up to isotopy

A cobordism of the category `DiskCob3 B` is a locally flat surface.  If the two curves that it joins
are smooth, an isotopy of the cylinder that fixes a neighbourhood of its boundary makes it smooth.

## Main results

* `BarNatan.DiskCob3.IsCobordism.exists_isotopic_isHypersurface`
* `BarNatan.DiskCob3.IsCobordism.exists_isHypersurface_longSurface`: the same for the continued
  cobordism.
-/

open Set Metric Topology Filter
open FurtherNotions (IsHypersurface)
open scoped ContDiff

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)}

private theorem isHypersurface_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (h : ∀ p ∈ S, ∃ W T : Set E, IsOpen W ∧ p ∈ W ∧ IsHypersurface T ∧
      ∀ x ∈ W, x ∈ S ↔ x ∈ T) : IsHypersurface S := by
  intro p hp
  obtain ⟨W, T, hW, hpW, hT, hST⟩ := h p hp
  obtain ⟨U, f, hU, hpU, hf, hz, hd⟩ := hT p ((hST p hpW).1 hp)
  exact ⟨U ∩ W, f, hU.inter hW, ⟨hpU, hpW⟩, hf.mono inter_subset_left,
    fun x hx => (hST x hx.2).trans (hz x hx.1), hd⟩

/-- The rays through finitely many points of the circle are smooth off the origin. -/
theorem isHypersurface_rays (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1) :
    IsHypersurface (rays B \ {0}) := by
  rintro z ⟨hz, hz0⟩
  obtain ⟨L, hL, h⟩ := exists_linear_rays hB hB1 hz hz0
  obtain ⟨U, hU, hUo, hzU⟩ :=
    _root_.eventually_nhds_iff.1 (h.and (isOpen_compl_singleton.mem_nhds hz0))
  exact ⟨U, L, hUo, hzU, L.contDiff.contDiffOn, fun w hw => by
    rw [← (hU w hw).1]
    exact and_iff_left (hU w hw).2, by rwa [L.fderiv]⟩

/-- If a smoothing is smooth inside of the disc, it is smooth when continued along the rays. -/
theorem isHypersurface_continued (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1)
    (hS : IsHypersurface (S.curve ∩ ball 0 1)) : IsHypersurface S.continued := by
  obtain ⟨r, hr, hr0, h⟩ := exists_continued_iff_rays S
  refine isHypersurface_of_local fun z hz => ?_
  rcases lt_or_ge ‖z‖ 1 with hz1 | hz1
  · exact ⟨_, _, isOpen_ball, mem_ball_zero_iff.2 hz1, hS, fun w hw => by
      rw [mem_continued_of_le (mem_ball_zero_iff.1 hw).le]
      exact (and_iff_left hw).symm⟩
  · refine ⟨{w | r < ‖w‖}, _, isOpen_lt continuous_const continuous_norm, hr.trans_le hz1,
      isHypersurface_rays hB hB1, fun w hw => ?_⟩
    rw [h w hw]
    exact (and_iff_left (norm_pos_iff.1 (hr0.trans_lt hw))).symm

private theorem isHypersurface_preimage_fst {T : Set ℂ} (hT : IsHypersurface T) :
    IsHypersurface (Prod.fst ⁻¹' T : Set (ℂ × ℝ)) :=
  hT.preimage contDiff_fst fun x => by
    rw [fderiv_fst]
    exact Prod.fst_surjective

/-- Cobordisms between smooth curves are smooth up to isotopy, also when they are continued beyond
the cylinder. -/
theorem IsCobordism.exists_isHypersurface_longSurface (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1)
    (hS : IsHypersurface (S.curve ∩ ball 0 1)) (hS' : IsHypersurface (S'.curve ∩ ball 0 1))
    (hC : IsCobordism S S' C) : ∃ C', IsCobordism S S' C' ∧ Isotopic C C' ∧
      IsHypersurface (longSurface S S' C') := by
  obtain ⟨r, hr, hr0, ε, hε, hw, ht, hb⟩ := hC.exists_longSurface
  let K : Set (ℂ × ℝ) := C ∩ (closedBall 0 r ×ˢ Icc ε (1 - ε))
  have hK : IsCompact K := hC.isCompact.inter_right (isClosed_closedBall.prod isClosed_Icc)
  have hKo : K ⊆ openCylinder := fun p hp => mem_openCylinder.2
    ⟨(mem_closedBall_zero_iff.1 hp.2.1).trans_lt hr, hε.trans_le hp.2.2.1,
      hp.2.2.2.trans_lt (sub_lt_self _ hε)⟩
  have hsm : IsHypersurface (longSurface S S' C \ K) := by
    refine isHypersurface_of_local ?_
    rintro ⟨z, t⟩ ⟨hp, hpK⟩
    by_cases hz : r < ‖z‖
    · refine ⟨{q | r < ‖q.1‖}, _, isOpen_lt continuous_const continuous_fst.norm, hz,
        isHypersurface_preimage_fst (isHypersurface_rays hB hB1), fun q hq => ?_⟩
      have hq : r < ‖q.1‖ := hq
      have hqK : q ∉ K := fun h => hq.not_ge (mem_closedBall_zero_iff.1 h.2.1)
      exact (and_iff_left hqK).trans ((hw q.1 q.2 hq).trans
        (and_iff_left (norm_pos_iff.1 (hr0.trans_lt hq))).symm)
    by_cases ht' : 1 - ε < t
    · refine ⟨{q | 1 - ε < q.2}, _, isOpen_lt continuous_const continuous_snd, ht',
        isHypersurface_preimage_fst (isHypersurface_continued hB hB1 hS), fun q hq => ?_⟩
      have hqK : q ∉ K := fun h => h.2.2.2.not_gt hq
      exact (and_iff_left hqK).trans (ht q.1 q.2 hq)
    by_cases hb' : t < ε
    · refine ⟨{q | q.2 < ε}, _, isOpen_lt continuous_snd continuous_const, hb',
        isHypersurface_preimage_fst (isHypersurface_continued hB hB1 hS'), fun q hq => ?_⟩
      have hqK : q ∉ K := fun h => h.2.2.1.not_gt hq
      exact (and_iff_left hqK).trans (hb q.1 q.2 hq)
    have hp' : (z, t) ∈ openCylinder :=
      mem_openCylinder.2 ⟨(not_lt.1 hz).trans_lt hr, by linarith, by linarith⟩
    exact absurd ⟨(mem_longSurface_of_mem hp').1 hp, mem_closedBall_zero_iff.2 (not_lt.1 hz),
      not_lt.1 hb', not_lt.1 ht'⟩ hpK
  obtain ⟨g, D, hD, hDo, hg, hgS⟩ := SurfaceSmoothing.exists_homeomorph_isHypersurface
    (by simp [Complex.finrank_real_complex]) (isClosed_longSurface hB S S' hC.isCompact.isClosed)
    (fun p hp => hC.hasFlatChartAt_longSurface hB hB1 hp) hK isOpen_openCylinder hKo hsm
  have hfix : ∀ p ∉ openCylinder, g p = p := fun p hp => hg p fun h => hp (hDo h)
  have htrack : IsTrack (Homeomorph.refl ℂ) (Homeomorph.refl ℂ) g := by
    obtain ⟨a, ha, hDa⟩ := hD.exists_forall_le' (f := fun p => 1 - ‖p.1‖) (by fun_prop) (a := 0)
      fun p hp => sub_pos.2 (mem_openCylinder.1 (hDo hp)).1
    obtain ⟨b, hb, hDb⟩ := hD.exists_forall_le' (f := fun p => 1 - p.2) (by fun_prop) (a := 0)
      fun p hp => sub_pos.2 (mem_openCylinder.1 (hDo hp)).2.2
    obtain ⟨c, hc, hDc⟩ := hD.exists_forall_le' (f := fun p => p.2) (by fun_prop) (a := 0)
      fun p hp => (mem_openCylinder.1 (hDo hp)).2.1
    exact ⟨⟨b, hb, fun z t h => hg _ fun h' => (hDb _ h').not_gt (by linarith)⟩,
      ⟨c, hc, fun z t h => hg _ fun h' => (hDc _ h').not_gt h⟩,
      1 - a, by linarith, fun z t h => hg _ fun h' => (hDa _ h').not_gt (by linarith)⟩
  refine ⟨g '' C, htrack.isCobordism (.refl S) (.refl S') hC, isotopic_iff.2 ⟨g, hfix, rfl⟩, ?_⟩
  convert hgS using 1
  ext p
  obtain ⟨q, rfl⟩ := g.surjective p
  rw [g.injective.mem_set_image]
  by_cases hq : q ∈ openCylinder
  · rw [mem_longSurface_of_mem ((htrack.mem_openCylinder_iff _).2 hq), mem_longSurface_of_mem hq,
      g.injective.mem_set_image]
  · have : q ∈ g '' C ↔ q ∈ C := by
      conv_lhs => rw [← hfix q hq]
      exact g.injective.mem_set_image
    rw [hfix q hq]
    simp only [longSurface, mem_ofPred_eq, this]

/-- **Cobordisms between smooth curves are smooth up to isotopy.** -/
theorem IsCobordism.exists_isotopic_isHypersurface (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1)
    (hS : IsHypersurface (S.curve ∩ ball 0 1)) (hS' : IsHypersurface (S'.curve ∩ ball 0 1))
    (hC : IsCobordism S S' C) : ∃ C', IsCobordism S S' C' ∧ Isotopic C C' ∧
      IsHypersurface (C' ∩ openCylinder) := by
  obtain ⟨C', h, h', hC'⟩ := hC.exists_isHypersurface_longSurface hB hB1 hS hS'
  exact ⟨C', h, h', isHypersurface_of_local fun p hp => ⟨_, _, isOpen_openCylinder, hp.2, hC',
    fun q hq => (and_iff_left hq).trans (mem_longSurface_of_mem hq).symm⟩⟩

end BarNatan.DiskCob3
