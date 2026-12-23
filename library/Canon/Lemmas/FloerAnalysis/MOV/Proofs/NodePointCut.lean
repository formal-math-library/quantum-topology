/-
A planar cut of a middle surface off one point and a second one near it, which kills the circles
that bound discs below and avoid that neighbourhood.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeLevelCut
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SlabWalls

/-!
# The cut of a point

For a point of the middle surface over the source a second one is chosen so near it that the
sector between them lies in a given neighbourhood.  The slabs below the middle surface, without
a ribbon, then compute the crossing cocycle of the planar cut on circles off that neighbourhood,
so such circles are killed when they bound discs in the closed low side.

## Main results

* `FloerAnalysis.MOV.dense_comingFrom`, `FloerAnalysis.MOV.exists_pointCut`.
-/

noncomputable section

open Set Function Filter Real Canon Canon.HeegaardFlow.MiddleSurface
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M}

/-- The part of the middle surface over the source is dense. -/
theorem dense_comingFrom (m : H.MiddleSurface) : Dense (m.comingFrom H.source) := by
  intro y
  obtain ⟨B⟩ := m.nonempty_saddleBands
  have hp : H.source ∈ H.zeros 0 := H.mem_zeros_zero_iff.2 rfl
  by_cases hy : y ∈ m.comingFrom H.source
  · exact subset_closure hy
  rw [← B.compl_iUnion_core hp, mem_compl_iff, not_not, mem_iUnion] at hy
  obtain ⟨q, t, rfl⟩ := hy
  refine mem_closure_of_tendsto (f := fun s : ℝ => B.band q (t, s)) (b := 𝓝[≠] (0 : ℝ)) ?_ ?_
  · exact (((B.isAnnularBand q).contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← B.compl_iUnion_core hp, mem_compl_iff, mem_iUnion]
    rintro ⟨q', t', h⟩
    rcases eq_or_ne q q' with rfl | hq
    · exact hs ((B.isAnnularBand q).injective_mod _ _ h).1.symm
    · exact disjoint_left.1 (B.disjoint hq) ⟨_, rfl⟩ ⟨_, h⟩

/-- **The cut of a point.**  A point over the source has a near partner and a planar cut off the
two, which kills the circles off the neighbourhood that bound discs below. -/
theorem exists_pointCut (m : H.MiddleSurface) {a : m.surface.carrier}
    (ha : a ∈ m.comingFrom H.source) {O : Set m.surface.carrier} (hO : O ∈ 𝓝 a) :
    ∃ b : m.surface.carrier, a ≠ b ∧ b ∈ O ∧
      ∃ (x : CutVertex (H.zeros 1).card (twoPointsFree m a b))
      (Q : PlanarCut (twoPointsFree m a b) (Fin (H.zeros 1).card)),
      IsCutBy x (ReachesPoints m a b) Q ∧
        ∀ c : Circle → twoPointsFree m a b, Topology.IsEmbedding c →
          (∀ u, (c u : m.surface.carrier) ∉ O) →
          (∃ D : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range D ⊆ closure m.lowSide ∧
            ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
              D ζ = m.collar (((c u : twoPointsFree m a b) : m.surface.carrier), 0)) →
          Killed Q.walls.cocycle (range c) := by
  classical
  have := m.connectedSpace
  obtain ⟨B⟩ := m.nonempty_saddleBands
  obtain ⟨c, hc⟩ := B.exists_isAboveTubes
  set n := (H.zeros 1).card
  let e : Fin n ≃ H.zeros 1 := (H.zeros 1).equivFin.symm
  have hp : H.source ∈ H.zeros 0 := H.mem_zeros_zero_iff.2 rfl
  set A := m.comingFrom H.source
  have hAeq : (⋃ i, (B.core (e i)).range)ᶜ = A :=
    (congrArg compl (iUnion_congr_of_surjective e e.surjective fun _ => rfl)).trans
      (B.compl_iUnion_core hp)
  have hnotA : ∀ i t, B.band (e i) (t, 0) ∉ A := fun i t hA =>
    hAeq.symm.subset hA (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hAo : IsOpen A := hAeq ▸ (isClosed_iUnion_of_finite fun i => by
    obtain ⟨f, hf, -, hfr⟩ := (B.core (e i)).exists_circleMap
    exact hfr ▸ (isCompact_range hf).isClosed).isOpen_compl
  obtain ⟨g, hg, hgfin⟩ := m.exists_isEmbedding_sphere hp
  obtain ⟨b, hbA, hab, hbO, f, P, η, hη, hP, hf, himg, hPη, hcomp, hball, hends, hnear⟩ :=
    exists_planeCoordinate_near hg hgfin ha hO
  set A₀ := A \ {a, b}
  have hfc : ContinuousOn f A₀ := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  set Sect := A₀ ∩ f ⁻¹' {ζ | |ζ.im| < η * ζ.re}
  have hSecto : IsOpen Sect := hfc.isOpen_inter_preimage (hAo.sdiff (toFinite _).isClosed)
    (isOpen_lt Complex.continuous_im.abs (continuous_const.mul Complex.continuous_re))
  have hSectO : Sect ⊆ O := fun y hy =>
    hnear ⟨hy.1, le_of_lt (show |(f y).im| < η * (f y).re from hy.2)⟩
  -- thin bands
  have hTc := hcomp {ζ | |ζ.im| ≤ η * ζ.re}
    (isClosed_le Complex.continuous_im.abs (continuous_const.mul Complex.continuous_re))
    (disjoint_left.2 fun ζ hζ hζP => hPη ζ hζP hζ)
  obtain ⟨r, hr, hr4, hrT⟩ := exists_thin_bands B e hTc fun i t ht => hnotA i t (by
    rcases ht with (ht | ht) | ht
    exacts [ht ▸ ha, ht ▸ hbA, ht.1.1])
  have hband2 : ∀ i, ∀ q : ℝ × ℝ, q.2 ∈ Ioo (-(2 * r)) (2 * r) →
      B.band (e i) q ≠ a ∧ B.band (e i) q ≠ b ∧ B.band (e i) q ∉ Sect := fun i q hq => by
    have hn : B.band (e i) q ∉ ({a, b} : Set _) ∪ A₀ ∩ f ⁻¹' {ζ | |ζ.im| ≤ η * ζ.re} := fun hm =>
      disjoint_left.1 (hrT i) hm ⟨q, ⟨trivial, hq⟩, rfl⟩
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hn
    exact ⟨hn.1.1, hn.1.2, fun hs => hn.2 ⟨hs.1, le_of_lt (show |(f _).im| < _ from hs.2)⟩⟩
  -- the slabs alone
  obtain ⟨W, hW⟩ := exists_slabWalls B hc e hr hr4 isOpen_empty (g := fun _ => (0 : ℝ))
    (continuousOn_empty _) (fun i => empty_disjoint _) (Subset.refl (m.sideBelow c))
    (by simp)
  have hjmem : ∀ y : m.surface.carrier, m.collar (y, c) ∈ m.sideBelow c := fun y =>
    m.collar_mem_sideBelow_iff.2 le_rfl
  let j : twoPointsFree m a b → m.sideBelow c := fun x => ⟨_, hjmem (x : m.surface.carrier)⟩
  have hj : Continuous j := (m.isLocalDiffeomorph.contMDiff.continuous.comp
    (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  -- with the sector added
  let nb : Option (Fin n) → Set (twoPointsFree m a b) := fun o =>
    o.elim (Subtype.val ⁻¹' Sect) fun i => j ⁻¹' W.nbhd (some i)
  let co : Option (Fin n) → twoPointsFree m a b → ℝ := fun o x =>
    o.elim (f x).im fun i => W.coord (some i) (j x)
  have hsome : ∀ i x, x ∈ nb (some i) ↔
      (x : m.surface.carrier) ∈ B.band (e i) '' (univ ×ˢ Ioo (-r) r) := fun i x =>
    ((hW _ (hjmem _)).2.2 i).1
  have hdS : ∀ i, Disjoint (nb none) (nb (some i)) := fun i => disjoint_left.2 fun x hx hx' => by
    obtain ⟨q, ⟨-, hq⟩, hqx⟩ := (hsome i x).1 hx'
    exact (hband2 i q ⟨by linarith [hq.1], by linarith [hq.2]⟩).2.2 (hqx ▸ hx)
  have hS₀ := hcomp {ζ | ζ.im = 0 ∧ 0 ≤ ζ.re}
    ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re))
    (disjoint_left.2 fun ζ hζ hζP => hPη ζ hζP (by
      rw [hζ.1, abs_zero]; exact mul_nonneg hη.le hζ.2))
  have hnonewall : {x | x ∈ nb none ∧ co none x = 0} =
      (Subtype.val ⁻¹' (({a, b} : Set m.surface.carrier) ∪ A₀ ∩ f ⁻¹' {ζ | ζ.im = 0 ∧ 0 ≤ ζ.re}) :
        Set (twoPointsFree m a b)) := by
    ext x
    constructor
    · rintro ⟨⟨hxA, hxs⟩, h0⟩
      refine Or.inr ⟨hxA, h0, ?_⟩
      have h2 : |(f x).im| < η * (f x).re := hxs
      rw [show (f x).im = 0 from h0, abs_zero] at h2
      exact ((pos_iff_pos_of_mul_pos h2).1 hη).le
    · rintro (hx | ⟨hxA, h0, hre⟩)
      · exact absurd hx x.2
      · refine ⟨⟨hxA, ?_⟩, h0⟩
        show |(f x).im| < η * (f x).re
        rw [h0, abs_zero]
        refine mul_pos hη (lt_of_le_of_ne hre fun e0 => ?_)
        exact himg.subset (mem_image_of_mem f hxA) (Or.inl (Complex.ext e0.symm h0))
  let W' : Walls (twoPointsFree m a b) (Option (Fin n)) :=
    { nbhd := nb
      coord := co
      isOpen_nbhd := Option.forall.2 ⟨hSecto.preimage continuous_subtype_val,
        fun i => (W.isOpen_nbhd _).preimage hj⟩
      pairwise_disjoint := by
        rintro (_ | i) (_ | k) hik
        · exact absurd rfl hik
        · exact hdS k
        · exact (hdS i).symm
        · exact (W.pairwise_disjoint hik).preimage j
      continuousOn_coord := Option.forall.2
        ⟨(Complex.continuous_im.comp_continuousOn (hfc.mono inter_subset_left)).comp
          continuous_subtype_val.continuousOn fun _ hx => hx,
          fun i => (W.continuousOn_coord _).comp hj.continuousOn fun _ hx => hx⟩
      isClosed_wall := by
        have hW0 : ∀ x, ¬(j x ∈ W.nbhd none) := fun x hx => ((hW _ (hjmem _)).1.1 hx).elim
        have : {x | ∃ o, x ∈ nb o ∧ co o x = 0} =
            {x | x ∈ nb none ∧ co none x = 0} ∪
              j ⁻¹' {y | ∃ o, y ∈ W.nbhd o ∧ W.coord o y = 0} := by
          ext x
          simp only [mem_ofPred_eq, Option.exists, mem_union, mem_preimage]
          exact or_congr Iff.rfl ⟨fun h => Or.inr h, fun h => h.resolve_left fun h' => hW0 x h'.1⟩
        rw [this, hnonewall]
        exact (hS₀.isClosed.preimage continuous_subtype_val).union (W.isClosed_wall.preimage hj) }
  obtain ⟨x₀, Q, hQ, hQW⟩ := exists_levelCut B e hη hP hf himg hPη hball hends hr
    (fun i q hq => ⟨(hband2 i q hq).1, (hband2 i q hq).2.1⟩) W' fun x =>
      ⟨Iff.rfl, rfl, fun i => ⟨hsome i x, ((hW _ (hjmem _)).2.2 i).2⟩⟩
  refine ⟨b, hab, hbO, x₀, Q, hQ, fun c' hc' hout hD => ?_⟩
  rw [hQW]
  -- the disc moved up to the time
  obtain ⟨D, hDr, hDb⟩ := hD
  let D' : Metric.closedBall (0 : ℂ) 1 → m.sideBelow c := fun ζ => ⟨H.flow c (D ζ), by
    rw [m.sideBelow_eq, mem_preimage, H.isFlow.neg_apply]
    exact hDr (mem_range_self ζ)⟩
  have hD' : Continuous D' :=
    (H.isFlow.continuous.comp (continuous_const.prodMk D.continuous)).subtype_mk _
  obtain ⟨ν, hν⟩ := exists_follows_starConvex W.isLocalCocycle
    ((convex_closedBall (0 : ℂ) 1).starConvex (Metric.mem_closedBall_self zero_le_one)) hD'
  let ι : Circle → Metric.closedBall (0 : ℂ) 1 := fun u =>
    ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hfol := hν.comp (f := ι) (continuous_subtype_val.subtype_mk _)
  have hrim : D' ∘ ι = j ∘ c' := funext fun u => Subtype.ext (by
    show H.flow c (D (ι u)) = m.collar (((c' u : twoPointsFree m a b) : m.surface.carrier), c)
    rw [hDb (ι u) u rfl, m.flow_collar, add_zero])
  rw [hrim] at hfol
  -- off the sector the two cocycles agree
  have heq : ∀ u v : Circle, W'.cocycle (c' u) (c' v) = W.cocycle (j (c' u)) (j (c' v)) :=
    fun u v => by
    by_cases h : ∃ i, j (c' u) ∈ W.nbhd (some i) ∧ j (c' v) ∈ W.nbhd (some i)
    · obtain ⟨i, hu, hv⟩ := h
      rw [W.cocycle_eq hu hv, W'.cocycle_eq (i := some i) hu hv]
      rfl
    · have h1 : ¬∃ o, c' u ∈ W'.nbhd o ∧ c' v ∈ W'.nbhd o := by
        rintro ⟨_ | i, hu, hv⟩
        exacts [hout u (hSectO hu), h ⟨i, hu, hv⟩]
      have h2 : ¬∃ o, j (c' u) ∈ W.nbhd o ∧ j (c' v) ∈ W.nbhd o := by
        rintro ⟨_ | i, hu, hv⟩
        exacts [((hW _ (hjmem _)).1.1 hu).elim, h ⟨i, hu, hv⟩]
      simp only [Walls.cocycle, dif_neg h1, dif_neg h2]
  refine killed_range hc' (ν := ν ∘ ι) fun u => ?_
  filter_upwards [hfol u] with v hv
  rw [heq]
  exact hv

end FloerAnalysis.MOV

end
