/-
The scheme of a hyperbolic crossing.
-/
import Canon.Geometry.SkeinCount.Witnesses.CylinderSchemes
import Canon.Geometry.SkeinCount.Witnesses.HyperbolicCrossing
import Canon.Geometry.SkeinCount.Witnesses.HyperbolicTypes
import Canon.Lemmas.SkeinCount.Hyperbolic.Crossed
import Canon.Lemmas.SkeinCount.OpenCrossing

/-!
# The scheme of a hyperbolic crossing

## Main results

* `SkeinsOnBranes.Hyperbolic.isAdequate_crossing`: a pair of discs which pass through each other,
  with the disc into which it is smoothed, is an adequate scheme.
* `SkeinsOnBranes.Hyperbolic.not_isAdequate_unglued`: without the latter it is not.
-/

open Set Filter Topology
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Hyperbolic

open SkeinsOnBranes.Torus Wall PerturbationScheme
open SkeinsOnBranes.Cylinder (affinePath eq_of_affinePath_eq_zero)

theorem topologicalType_branches (t : ℝ) :
    (branches t).topologicalType = (branches 0).topologicalType :=
  rfl

open Classical in
theorem topologicalType_snd {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} (h : ∀ q ∈ u.nodes, ¬ q.IsDiag) :
    u.topologicalType.2 = Nat.card (Quot u.IsBoundaryStep) := by
  show _ + (u.nodes.filter Sym2.IsDiag).card = _
  rw [Finset.filter_false_of_mem h, Finset.card_empty, add_zero]

theorem topologicalType_smoothed (g : Ici (0 : ℝ)) : (smoothed g).topologicalType = (1, 1) := by
  refine Prod.ext (smoothedEuler_smoothed g) ?_
  rcases (mem_Ici.1 g.2).eq_or_lt with hg | hg
  · rw [smoothed_of_eq hg.symm]
    refine (topologicalType_snd fun q hq h => ?_).trans card_quot_nodal
    rw [Finset.mem_singleton.1 hq] at h
    exact Sum.inl_ne_inr (Sym2.mk_isDiag_iff.1 h)
  · rw [smoothed_of_pos hg]
    exact congrArg₂ (· + ·) (card_quot_smoothing _) rfl

/-- Near a curve without nodes the curves over a path are a section. -/
theorem isWeightedArc_crossing {g : ℝ → ℝ} (hg : Continuous g) (q : crossing.scheme.over g)
    (h : (crossing.map q.1.2).nodes = ∅) :
    crossing.scheme.IsWeightedArc (fun _ _ => 1) g q ∧
      IsLocalHomeomorphOn (fun q : crossing.scheme.over g => q.1.1) {q} := by
  have hpt := crossing.isOpenEmbedding_point
  obtain ⟨⟨t₀, c⟩, hc⟩ := q
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ moduli 1 (g t₀), crossing.point q = c := hc
  have h' : (curve q).nodes = ∅ :=
    (congrArg (fun u : NodalMap _ _ => u.nodes = ∅) (crossing.map_point q)).mp h
  rcases eq_or_eq hq with rfl | ⟨rfl, h0⟩
  · have hO := hpt.isOpenMap _ isOpen_range_inl
    have ha : ContinuousOn (fun t => crossing.point (Sum.inl (g t))) univ :=
      (hpt.continuous.comp (continuous_inl.comp hg)).continuousOn
    have h (t : ℝ) (_ : t ∈ univ) := section_inl (g t)
    exact ⟨.of_section (S := crossing.scheme) isOpen_univ ha hO h trivial rfl fun _ _ _ => rfl,
      isLocalHomeomorphOn_of_section (m := fun t => crossing.scheme.moduli (g t)) isOpen_univ ha hO
        h trivial rfl⟩
  · have hpos : 0 < g t₀ := by
      refine lt_of_le_of_ne h0 fun h1 => nodes_curve_eq_empty_iff.1 h' ?_
      rw [← show (0 : ℝ) = g t₀ from h1]
    have hT : IsOpen {t | 0 < g t} := isOpen_lt continuous_const hg
    have hO := hpt.isOpenMap _ isOpen_range_inr
    have ha : ContinuousOn (fun t => crossing.point (half (g t))) {t | 0 < g t} :=
      (hpt.continuous.comp (continuous_half.comp hg)).continuousOn
    have h (t : ℝ) (ht : 0 < g t) := section_inr ht.le
    exact ⟨.of_section (S := crossing.scheme) hT ha hO h hpos rfl fun _ _ _ => rfl,
      isLocalHomeomorphOn_of_section (m := fun t => crossing.scheme.moduli (g t)) hT ha hO h hpos
        rfl⟩

theorem criticalPoints_crossing {g : ℝ → ℝ} (hg : Continuous g) :
    crossing.scheme.criticalPoints g = ∅ :=
  eq_empty_of_forall_notMem fun q hq => hq.2 (isWeightedArc_crossing hg q hq.1).2

/-- The only crossing is the pair of discs that meets. -/
theorem eq_of_mem_crossings {g : ℝ → ℝ} {q : crossing.scheme.over g}
    (hq : q ∈ crossing.scheme.crossings g) :
    g q.1.1 = 0 ∧ q.1.2 = crossing.point (Sum.inl 0) := by
  obtain ⟨⟨t₀, c⟩, hc⟩ := q
  obtain ⟨q, hq', rfl⟩ : ∃ q ∈ moduli 1 (g t₀), crossing.point q = c := hc
  obtain ⟨h1, h2⟩ := hq
  have h1' : (curve q).nodes = ∅ :=
    (congrArg (fun u : NodalMap _ _ => u.nodes = ∅) (crossing.map_point q)).mp h1
  have h2' : ¬ ((curve q).IsEmbedded ∧ (curve q).IsTransverse brane.toBraneFamily 0) :=
    (congrArg (fun u : NodalMap _ _ => ¬ (u.IsEmbedded ∧ u.IsTransverse brane.toBraneFamily 0))
      (crossing.map_point q)).mp h2
  obtain rfl : q = Sum.inl 0 := by
    by_contra h
    exact h2' (isEmbedded_curve h h1')
  exact ⟨hq'.symm, rfl⟩

theorem isCompactByType_crossing {a b : ℝ} (γ : Path a b) :
    IsCompactByType (crossing.scheme.over γ) fun q => crossing.map q.2 := by
  have hpt := crossing.isOpenEmbedding_point.continuous
  let Z₁ : Set (unitInterval × crossing.Point) := range fun t => (t, crossing.point (Sum.inl (γ t)))
  let Z₂ : Set (unitInterval × crossing.Point) :=
    (fun t => (t, crossing.point (half (γ t)))) '' {t | 0 ≤ γ t}
  have h1 : IsCompactByType Z₁ fun q => crossing.map q.2 := by
    refine isCompactByType_of_const (p₀ := (branches 0).topologicalType) ?_
      (isCompact_range (continuous_id.prodMk (hpt.comp (continuous_inl.comp γ.continuous))))
    rintro _ ⟨t, rfl⟩
    exact (congrArg NodalMap.topologicalType (crossing.map_point _)).trans rfl
  have h2 : IsCompactByType Z₂ fun q => crossing.map q.2 := by
    refine isCompactByType_of_const (p₀ := (1, 1)) ?_
      ((isClosed_le continuous_const γ.continuous).isCompact.image
        (continuous_id.prodMk (hpt.comp (continuous_half.comp γ.continuous))))
    rintro _ ⟨t, -, rfl⟩
    exact (congrArg NodalMap.topologicalType (crossing.map_point _)).trans
      (topologicalType_smoothed _)
  have h : crossing.scheme.over γ = Z₁ ∪ Z₂ := by
    refine Set.ext fun q => ⟨?_, ?_⟩
    · obtain ⟨t, c⟩ := q
      intro hc
      obtain ⟨q, hq, rfl⟩ : ∃ q ∈ moduli 1 (γ t), crossing.point q = c := hc
      rcases eq_or_eq hq with rfl | ⟨rfl, h0⟩
      exacts [.inl ⟨t, rfl⟩, .inr ⟨t, h0, rfl⟩]
    · rintro (⟨t, rfl⟩ | ⟨t, h0, rfl⟩)
      · exact mem_image_of_mem _ ((moduli_eq _).symm.subset (.inl rfl))
      · exact mem_image_of_mem _ ((moduli_eq _).symm.subset (.inr ⟨rfl, h0⟩))
  exact fun p => h ▸ (sep_union ▸ (h1 p).union (h2 p))

/-- **The path through a hyperbolic crossing is generic.** -/
theorem isGenericPath_crossing {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    crossing.scheme.IsGenericPath (fun _ _ => 1) (affinePath a b) := by
  have hg : Continuous (affinePath a b).extend := (affinePath a b).continuous_extend
  have hcrit := criticalPoints_crossing hg
  refine ⟨isCompactByType_crossing _, fun q h => (isWeightedArc_crossing hg q h).1, ?_, ?_,
    fun p => ?_, fun q hq => .inl ?_⟩
  · rw [hcrit, empty_union]
    exact fun q hq q' hq' h => Subtype.ext (Prod.ext h
      ((eq_of_mem_crossings hq).2.trans (eq_of_mem_crossings hq').2.symm))
  · rw [hcrit]
    exact disjoint_bot_left
  · rw [hcrit, empty_union]
    refine (finite_singleton (-a / (b - a))).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact (eq_of_affinePath_eq_zero ha hb (eq_of_mem_crossings hq.1).1).2.2
  · obtain ⟨h0, h1⟩ := eq_of_mem_crossings hq
    have e : crossing.map ∘ crossing.point = curve := funext crossing.map_point
    rw [h1]
    refine IsHyperbolicCrossing.of_isOpenEmbedding crossing.isOpenEmbedding_point ?_
    rw [e]
    exact isHyperbolicCrossing 0 (isTimeChange_affinePath ha hb h0)

/-- **A hyperbolic crossing is adequate**: a pair of discs whose boundaries pass through each other
at the parameter zero, and the disc into which it is then smoothed, all of weight one. -/
theorem isAdequate_crossing : crossing.scheme.IsAdequate ({0}ᶜ : Set ℝ) fun _ _ => 1 := by
  refine ⟨coherence_crossed fun l => ?_, fun l _ p => ?_,
    fun l _ => (finite_moduli_crossing l).isDiscrete, ?_,
    fun a b γ hγ => ⟨isCoveringMap_crossing γ.continuous hγ, .const _⟩,
    fun a ha b hb => ⟨affinePath a b, isGenericPath_crossing ha hb⟩⟩
  · show 1 * max (0 : ℝ) 0 = l ↔ 0 = l
    simp
  · exact ((finite_moduli_crossing l).subset (sep_subset _ _)).isCompact
  · rintro (l : ℝ) (hl : l ≠ 0) _ ⟨q, hq, rfl⟩
    have h1 : q ≠ Sum.inl 0 := by
      rintro rfl
      exact hl hq.symm
    have h2 : q ≠ half 0 := by
      rintro rfl
      exact hl (hq.symm.trans (show 1 * max (0 : ℝ) 0 = 0 by simp))
    exact (congrArg (fun u : NodalMap _ _ => u.IsEmbedded ∧ u.IsTransverse brane.toBraneFamily 0)
      (crossing.map_point q)).mpr (isEmbedded_curve h1 (nodes_curve_eq_empty_iff.2 h2))

/-- **Without the smoothings the crossing is not adequate**: gluing fails. -/
theorem not_isAdequate_unglued {P : Set ℝ} (ha : (-1 : ℝ) ∈ P) (hb : (1 : ℝ) ∈ P)
    (w : ℝ → unglued.Point → ℤ) : ¬ unglued.scheme.IsAdequate P w := by
  intro h
  obtain ⟨γ, hγ⟩ := h.exists_path _ ha _ hb
  let g : ℝ → ℝ := γ.extend
  have hg : Continuous g := γ.continuous_extend
  obtain ⟨t₀, ht₀⟩ : ∃ t, g t = 0 := by
    refine mem_range_of_exists_le_of_exists_ge hg ⟨0, ?_⟩ ⟨1, ?_⟩
    · rw [show g 0 = -1 from γ.extend_zero]
      norm_num
    · rw [show g 1 = 1 from γ.extend_one]
      norm_num
  -- at each zero the pair that meets is a crossing
  let q (t : ℝ) (ht : g t = 0) : unglued.scheme.over g :=
    ⟨(t, unglued.point (Sum.inl 0)), mem_image_of_mem _ (.inl (congrArg Sum.inl ht.symm))⟩
  have hmap : unglued.map (unglued.point (Sum.inl 0)) = branches 0 := unglued.map_point _
  have hinj : ¬ (branches 0).IsEmbedded := fun h' =>
    Sum.inl_ne_inr (h'.2.1 (branches_eq_iff.2 (.inr ⟨rfl, rfl⟩) :
      (branches 0).toFun (Sum.inl pole) = (branches 0).toFun (Sum.inr pole)))
  have hcross (t : ℝ) (ht : g t = 0) : q t ht ∈ unglued.scheme.crossings g :=
    ⟨(congrArg (fun u : NodalMap _ _ => u.nodes = ∅) hmap).mpr rfl, fun h' =>
      hinj ((congrArg (fun u : NodalMap _ _ => u.IsEmbedded) hmap).mp h'.1)⟩
  have hfin := hγ.finite (branches 0).topologicalType
  rcases hγ.crossing _ (hcross t₀ ht₀) with h' | h' | h'
  · obtain ⟨-, -, -, p, p', -, -, -, -, -, a, b, Ωa, Ωb, T, W, ε, k, U, Φ, -, hb0, -, hbc, -, -, hk,
      -, -, hT⟩ := h'
    have hk0 : k t₀ = 0 := hk.2.2.2.2.1
    have hpos : ∃ᶠ t in 𝓝 t₀, 0 < ε • k t := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simpa using hk.frequently_pos
      · have hk' : IsTimeChange (fun t => -k t) T t₀ := by
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ : IsTimeChange k T t₀ := hk
          exact ⟨h1, h2, h3.neg,
            h4.symm.imp (fun h x hx y hy hxy => neg_lt_neg (h hx hy hxy))
              (fun h x hx y hy hxy => neg_lt_neg (h hx hy hxy)),
            by simp [hk0], by simpa using h6⟩
        simpa [Units.smul_def] using hk'.frequently_pos
    have hbt (t : ℝ) (ht : t ∈ T) (h0 : 0 ≤ ε • k t) : b t ∈ unglued.scheme.moduli (g t) :=
      ((hT t ht).2.1.symm.subset ⟨rfl, h0⟩).2
    have hsmooth (t : ℝ) (q : ℝ ⊕ Ici (0 : ℝ)) (hq : q = Sum.inl t ∨ q = half 0 ∧ t = 0)
        (hq' : q ∈ range Sum.inr) : t = 0 := by
      rcases hq with rfl | ⟨-, h⟩
      exacts [absurd hq' (by simp), h]
    -- the nodal curve is a smoothing, and so are the curves near it
    have h0 : b t₀ ∈ unglued.point '' range Sum.inr := by
      obtain ⟨c, hc, hbc⟩ := hbt t₀ hk.2.1 (by simp [hk0])
      refine ⟨c, ?_, hbc⟩
      rcases hc with rfl | ⟨rfl, -⟩
      · obtain ⟨e, -, -, he⟩ := hb0
        obtain ⟨x, hx, -⟩ := he.symm.subset (Finset.mem_coe.2 (Finset.mem_singleton_self _))
        have hx' : (unglued.map (b t₀)).nodes.Nonempty := ⟨x, hx⟩
        rw [← hbc, show unglued.map (unglued.point (Sum.inl (g t₀))) = branches (g t₀) from
          unglued.map_point _] at hx'
        exact absurd hx' Finset.not_nonempty_empty
      · exact mem_range_self _
    have hev : ∀ᶠ t in 𝓝[{t | 0 ≤ ε • k t}] t₀, b t ∈ unglued.point '' range Sum.inr :=
      hbc.eventually_mem ((unglued.isOpenEmbedding_point.isOpenMap _ isOpen_range_inr).mem_nhds h0)
    -- so the pair meets at infinitely many times
    let F : Set ℝ := (fun q => q.1.1) '' {q ∈ unglued.scheme.criticalPoints g ∪
      unglued.scheme.crossings g | (unglued.map q.1.2).topologicalType =
        (branches 0).topologicalType}
    have hF : (F \ {t₀})ᶜ ∈ 𝓝 t₀ :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨t, ht, hkt⟩ : ∃ t, (t ∈ T ∧ t ∉ F \ {t₀} ∧
        (t ∈ {t | 0 ≤ ε • k t} → b t ∈ unglued.point '' range Sum.inr)) ∧ 0 < ε • k t := by
      refine (hpos.and_eventually ?_).exists.imp fun t ht => ht.symm
      filter_upwards [hk.1.mem_nhds hk.2.1, hF, eventually_nhdsWithin_iff.1 hev]
        with t h1 h2 h3 using ⟨h1, h2, h3⟩
    obtain ⟨hT', hn, hr⟩ := ht
    obtain ⟨c, hc, hcb⟩ := hbt t hT' hkt.le
    have hgt : g t = 0 := hsmooth _ c hc (by
      obtain ⟨c', hc', h⟩ := hr hkt.le
      rwa [← unglued.point_injective (h.trans hcb.symm)])
    refine hn ⟨⟨q t hgt, ⟨.inr (hcross t hgt), congrArg NodalMap.topologicalType hmap⟩, rfl⟩, ?_⟩
    rintro rfl
    exact hkt.ne' (by simp [hk0])
  · exact hinj ((congrArg (fun u : NodalMap _ _ => u.IsEmbedded) hmap).mp h'.1)
  · exact hinj ((congrArg (fun u : NodalMap _ _ => u.IsEmbedded) hmap).mp
      (h'.elim (fun h => h.1) fun h => h.1))

end SkeinsOnBranes.Hyperbolic
