/-
Disjoint rooms round storeys with witnesses on the sockets of first stages.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.RoomStep
import Canon.Lemmas.DiscEmbedding.Grope.StoreyBody
import Canon.Lemmas.DiscEmbedding.Grope.StoreyBase
import Canon.Lemmas.DiscEmbedding.Grope.StoreySet
import Mathlib.Topology.Separation.Regular

/-!
# Rooms of the children of first stages

Let each socket of first stages carry a storey meeting the rest in its circle alone, and a compact
witness off the bodies in every neighbourhood of which the double point loops of the caps die,
the storeys and witnesses of different sockets being disjoint off the circles.  Then for small
`ε`, whatever compact image the models have below the levels `ε` of the sockets, the storeys less
their collars, the witnesses and thin boxes just above the levels lie in disjoint open sets off
the image, and each of these carries a node state on its shifted circle.

## Main results

* `DiscEmbedding.exists_pairwise_disjoint_opens`: separating compact sets inside an open set.
* `DiscEmbedding.exists_rootRooms`: the rooms and their states.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- In a charted space finitely many compact sets which are disjoint inside an open set lie, inside
it, in disjoint open sets. -/
theorem exists_pairwise_disjoint_opens {H : Type*} [TopologicalSpace H]
    [SecondCountableTopology H] {M : Type*} [TopologicalSpace M] [T2Space M]
    [WeaklyLocallyCompactSpace M] [ChartedSpace H M] {κ : Type*} [Finite κ] {Ω : Set M}
    (hΩ : IsOpen Ω) {K : κ → Set M} (hK : ∀ c, IsCompact (K c))
    (hd : ∀ c d, c ≠ d → Disjoint (K c ∩ Ω) (K d ∩ Ω)) :
    ∃ Y : κ → Set M, (∀ c, IsOpen (Y c) ∧ Y c ⊆ Ω ∧ K c ∩ Ω ⊆ Y c) ∧
      Pairwise (Disjoint on Y) := by
  classical
  obtain ⟨t, -, ht⟩ := (isCompact_iUnion hK).elim_nhds_subcover (fun x => (chartAt H x).source)
    fun x _ => (chartAt H x).open_source.mem_nhds (mem_chart_source H x)
  set U := Ω ∩ ⋃ x ∈ t, (chartAt H x).source
  have hU : IsOpen U := hΩ.inter (isOpen_biUnion fun x _ => (chartAt H x).open_source)
  have : SecondCountableTopology ↥U := by
    have : ∀ x : ↥t, SecondCountableTopology
        ↥(Subtype.val ⁻¹' (chartAt H (x : M)).source : Set ↥U) := fun x =>
      have := (chartAt H (x : M)).toHomeomorphSourceTarget.secondCountableTopology
      ((Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal).codRestrict
        (s := (chartAt H (x : M)).source)
        fun y : ↥(Subtype.val ⁻¹' (chartAt H (x : M)).source : Set ↥U) =>
          y.2).secondCountableTopology
    refine TopologicalSpace.secondCountableTopology_of_countable_cover
      (fun x : ↥t => (chartAt H (x : M)).open_source.preimage continuous_subtype_val)
      (eq_univ_of_forall fun y => ?_)
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 y.2.2
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hy⟩
  have hA : ∀ c, IsClosed ((↑) ⁻¹' K c : Set ↥U) := fun c =>
    (hK c).isClosed.preimage continuous_subtype_val
  have hsep : ∀ c d, c ≠ d → ∃ u v : Set ↥U, IsOpen u ∧ IsOpen v ∧ (↑) ⁻¹' K c ⊆ u ∧
      (↑) ⁻¹' K d ⊆ v ∧ Disjoint u v := fun c d hcd =>
    normal_separation (hA c) (hA d) (disjoint_left.2 fun y hy hy' =>
      disjoint_left.1 (hd c d hcd) ⟨hy, y.2.1⟩ ⟨hy', y.2.1⟩)
  choose u v hu hv hcu hdv huv using hsep
  let O : κ → Set ↥U := fun c => ⋂ d, if h : c = d then univ else u c d h ∩ v d c (Ne.symm h)
  refine ⟨fun c => (↑) '' O c, fun c => ⟨?_, ?_, ?_⟩, fun c d hcd => ?_⟩
  · refine hU.isOpenMap_subtype_val _ (isOpen_iInter_of_finite fun d => ?_)
    split_ifs
    exacts [isOpen_univ, (hu c d _).inter (hv d c _)]
  · rintro _ ⟨y, -, rfl⟩
    exact y.2.1
  · rintro y ⟨hy, hyΩ⟩
    have hyU : y ∈ U := ⟨hyΩ, ht (mem_iUnion.2 ⟨c, hy⟩)⟩
    refine ⟨⟨y, hyU⟩, mem_iInter.2 fun d => ?_, rfl⟩
    split_ifs
    exacts [mem_univ _, ⟨hcu c d _ hy, hdv d c _ hy⟩]
  · refine disjoint_image_of_injective Subtype.val_injective ?_
    refine Disjoint.mono ((iInter_subset _ d).trans ?_) ((iInter_subset _ c).trans ?_) (huv c d hcd)
    · rw [dif_neg hcd]
      exact inter_subset_left
    · rw [dif_neg (Ne.symm hcd)]
      exact inter_subset_right

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [T2Space M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- A point of a tube has a representative over the unit interval. -/
theorem IsTube.exists_re_mem_Icc {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} {N : Type*}
    [TopologicalSpace N] [ChartedSpace HM N] {C : ℂ × ℂ → N} (h : IsTube J circlePeriods C)
    (z w : ℂ) : ∃ z' : ℂ, z'.re ∈ Icc (0 : ℝ) 1 ∧ z'.im = z.im ∧ C (z', w) = C (z, w) := by
  refine ⟨⟨Int.fract z.re, z.im⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl, ?_⟩
  rw [h.eq_iff]
  exact ⟨rfl, mem_circlePeriods.2 ⟨⌊z.re⌋,
    Complex.ext (by simp [Int.self_sub_fract]) (by simp)⟩⟩

/-- **Rooms of the children.** -/
theorem exists_rootRooms {κ : Type} [Finite κ] {X : Set M} (hX : IsClosed X)
    {C : κ → ℂ × ℂ → M} (hC : ∀ c, IsTube (𝓡∂ 4) circlePeriods (C c)) {n : κ → ℕ}
    {P : κ → Set (Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)} {S E : κ → Set M} (hn : ∀ c, 6 ≤ n c)
    (hS : ∀ c, IsStorey (𝓡∂ 4) (⋃ _ : Unit, range fun s : ℝ => C c ((s : ℂ), 0))
      (fun _ : Unit => C c) (n c) (P c) (S c))
    (hSX : ∀ c, S c ∩ X = range fun s : ℝ => C c ((s : ℂ), 0))
    (hE : ∀ c, IsCompact (E c) ∧ E c ⊆ (𝓡∂ 4).interior M ∧
      Disjoint (E c) (X ∪ storeyBody (P c) (S c)))
    (hloop : ∀ c W, IsOpen W → E c ⊆ W → W ⊆ (𝓡∂ 4).interior M →
      ∀ d ∈ P c, d.2.HasNullDoubleLoops W)
    (hsep : ∀ c d, c ≠ d → S c ∩ S d ⊆ X ∧ Disjoint (E c) (S d ∪ E d))
    (hside : ∃ r > (0 : ℝ), ∀ c z w, |z.im| < r → ‖w‖ < r →
      (C c (z, w) ∈ X → w.re ≤ 0) ∧ ∀ d, d ≠ c → (C c (z, w) ∈ S d → w.re ≤ 0) ∧
        ∀ z' w', |z'.im| < r → ‖w'‖ < r → C c (z, w) = C d (z', w') → 0 < w.re → w'.re ≤ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ I : Set M, IsCompact I → (∀ c, Disjoint I (E c)) →
      (∀ c, I ∩ S c ⊆ rimCollar (C c) ε) →
      (∀ c z w, |z.im| ≤ ε → ‖w‖ ≤ 3 * ε → C c (z, w) ∈ I → w.re ≤ ε) →
      ∀ (t : ℝ) (β : κ → ℂ × ℂ → M) (ζ ν : κ → ℝ),
        (∀ c, 0 < ζ c ∧ ζ c * t ≤ ε ∧ |ν c| = 1) →
        (∀ c s w, ‖w‖ ≤ t → β c (edgePoint s w) =
            stateCollar (shiftCircle (C c) ε) (ζ c) s 0 (StageEmbedding.stageFibre (ν c) w) ∧
          β c (edgePoint s w) ∈ I) →
        ∃ Y : κ → Set M, (∀ c, IsOpen (Y c) ∧ Y c ⊆ (𝓡∂ 4).interior M \ (X ∪ I)) ∧
          Pairwise (Disjoint on Y) ∧ ∀ c, IsNodeState t (β c) (Y c) := by
  classical
  have : LocallyPathConnectedSpace (EuclideanHalfSpace 4) :=
    EuclideanHalfSpace.convex.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M
  have hemb : Topology.IsClosedEmbedding
      (Subtype.val : EuclideanHalfSpace 4 → EuclideanSpace ℝ (Fin 4)) :=
    (isClosed_le continuous_const
      (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous)
      |>.isClosedEmbedding_subtypeVal
  have : LocallyCompactSpace (EuclideanHalfSpace 4) := hemb.locallyCompactSpace
  have : SecondCountableTopology (EuclideanHalfSpace 4) := hemb.isEmbedding.secondCountableTopology
  have := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 4) M
  obtain ⟨r, hr, hside⟩ := hside
  -- thin boxes miss the witnesses
  choose a ha hfar using fun c => (hC c).exists_circle_mem
    (isClosed_iUnion_of_finite fun d => (hE d).1.isClosed).isOpen_compl fun s hs => by
      obtain ⟨d, hd⟩ := mem_iUnion.1 hs
      exact disjoint_left.1 (hE d).2.2 hd (Or.inl ((hSX c).superset ⟨s, rfl⟩).2)
  choose b hb htrim using fun c => (hS c).exists_trim
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1
    (((Filter.eventually_all.2 fun c => (eventually_lt_nhds (ha c)).and
      (eventually_lt_nhds (hb c))).and (eventually_lt_nhds hr)) :
      ∀ᶠ x in 𝓝 (0 : ℝ), (∀ c, x < a c ∧ x < b c) ∧ x < r)
  refine ⟨r₀ / 4, by positivity, fun ε hε I hIc hIE hIS hIlevel t β ζ ν hζ hβ => ?_⟩
  obtain ⟨hsmall, h4r⟩ := hball (show dist (4 * ε) 0 < r₀ by
    rw [dist_zero_right, Real.norm_of_nonneg (by linarith [hε.1])]; linarith [hε.2])
  choose P' S' hS' hSS' hbody using fun c => htrim c ε ⟨hε.1, by linarith [(hsmall c).2, hε.1]⟩
  let Q : Set (ℂ × ℂ) := (fun q : (ℝ × ℝ) × ℝ × ℝ => (⟨q.1.1, q.1.2⟩, ⟨q.2.1, q.2.2⟩)) ''
    ((Icc 0 1 ×ˢ Icc (-ε) ε) ×ˢ Icc ε (2 * ε) ×ˢ Icc (-ε) ε)
  have hQ : IsCompact Q := by
    refine ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)).image ?_
    exact (Complex.equivRealProdCLM.symm.continuous.comp continuous_fst).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp continuous_snd)
  have hQsmall : ∀ q ∈ Q, |q.1.im| < 4 * ε ∧ ‖q.2‖ < 4 * ε ∧ |q.1.im| < r ∧ ‖q.2‖ < r ∧
      0 < q.2.re := by
    rintro _ ⟨q, ⟨⟨-, h1⟩, h2, h3⟩, rfl⟩
    have a1 : |q.1.2| ≤ ε := abs_le.2 h1
    have a3 : |q.2.2| ≤ ε := abs_le.2 h3
    have a2 : |q.2.1| = q.2.1 := abs_of_nonneg (hε.1.le.trans h2.1)
    have a4 : ‖(⟨q.2.1, q.2.2⟩ : ℂ)‖ ≤ 3 * ε :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by show |q.2.1| + |q.2.2| ≤ _; linarith [h2.2])
    exact ⟨by show |q.1.2| < _; linarith [hε.1], by linarith [hε.1],
      by show |q.1.2| < _; linarith [hε.1], by linarith [hε.1], hε.1.trans_le h2.1⟩
  set Ω := (𝓡∂ 4).interior M \ ((X ∪ I) ∪ ⋃ c, rimCollar (C c) ε) with hΩdef
  have hrim : ∀ c, IsCompact (rimCollar (C c) ε) := fun c => by
    have he : rimCollar (C c) ε = (fun q : ℝ × ℝ => C c ((q.1 : ℂ), (q.2 : ℂ))) ''
        (Icc 0 1 ×ˢ Icc 0 ε) := by
      refine Subset.antisymm ?_ fun y ⟨q, hq, hy⟩ => ⟨q.1, q.2, hq.2, hy⟩
      rintro _ ⟨s, x, hx, rfl⟩
      obtain ⟨z', hre, him, hz'⟩ := (hC c).exists_re_mem_Icc (s : ℂ) (x : ℂ)
      refine ⟨(z'.re, x), ⟨hre, hx⟩, ?_⟩
      rw [← hz']
      exact congrArg (fun u => C c (u, (x : ℂ))) (Complex.ext (by simp) (by simp [him]))
    exact he ▸ (isCompact_Icc.prod isCompact_Icc).image
      ((hC c).contMDiff.continuous.comp (by fun_prop))
  have hΩ : IsOpen Ω := ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)).sdiff
    ((hX.union hIc.isClosed).union (isClosed_iUnion_of_finite fun c => (hrim c).isClosed))
  have hrimS : ∀ c, rimCollar (C c) ε ⊆ S c := fun c y hy =>
    (hSS' c).superset (Or.inr (mem_iUnion.2 ⟨(), hy⟩))
  let G : κ → Set M := fun c => S c ∪ E c ∪ C c '' Q
  obtain ⟨Y, hY, hYd⟩ := exists_pairwise_disjoint_opens (H := EuclideanHalfSpace 4) hΩ (K := G)
    (fun c => ((hS c).isCompact.union (hE c).1).union (hQ.image (hC c).contMDiff.continuous))
    fun c d hcd => disjoint_left.2 fun y ⟨hy, hyΩ⟩ ⟨hy', _⟩ => by
      have hyX : y ∉ X := fun h => hyΩ.2 (Or.inl (Or.inl h))
      have hbox : ∀ {c d}, d ≠ c → y ∈ C c '' Q → y ∈ G d → False := by
        rintro c d hdc ⟨q, hq, rfl⟩ hy'
        obtain ⟨h1, h2, h3, h4, h5⟩ := hQsmall q hq
        rcases hy' with (hy' | hy') | ⟨q', hq', he⟩
        · exact h5.not_ge (((hside c q.1 q.2 h3 h4).2 d hdc).1 hy')
        · exact hfar c q.1 q.2 (h1.trans (hsmall c).1) (h2.trans (hsmall c).1)
            (mem_iUnion.2 ⟨d, hy'⟩)
        · obtain ⟨-, -, h3', h4', h5'⟩ := hQsmall q' hq'
          exact h5'.not_ge (((hside c q.1 q.2 h3 h4).2 d hdc).2 q'.1 q'.2 h3' h4' he.symm h5)
      rcases hy with (hy | hy) | hy
      · rcases hy' with (hy' | hy') | hy'
        · exact hyX ((hsep c d hcd).1 ⟨hy, hy'⟩)
        · exact disjoint_left.1 (hsep d c hcd.symm).2 hy' (Or.inl hy)
        · exact hbox hcd hy' (Or.inl (Or.inl hy))
      · rcases hy' with (hy' | hy') | hy'
        · exact disjoint_left.1 (hsep c d hcd).2 hy (Or.inl hy')
        · exact disjoint_left.1 (hsep c d hcd).2 hy (Or.inr hy')
        · exact hbox hcd hy' (Or.inl (Or.inr hy))
      · exact hbox hcd.symm hy hy'
  have hYi : ∀ c, Y c ⊆ (𝓡∂ 4).interior M \ (X ∪ I) := fun c y hy =>
    ⟨((hY c).2.1 hy).1, fun h => ((hY c).2.1 hy).2 (Or.inl h)⟩
  refine ⟨Y, fun c => ⟨(hY c).1, hYi c⟩, hYd, fun c => ?_⟩
  obtain ⟨hP', hbody'⟩ := hbody c (by have := hn c; omega)
  have hcol : ∀ y ∈ S c, y ∈ Ω → y ∈ Y c := fun y hy hyΩ =>
    (hY c).2.2 ⟨Or.inl (Or.inl hy), hyΩ⟩
  have hcore : (⋃ _ : Unit, range fun s : ℝ => shiftCircle (C c) ε ((s : ℂ), 0)) ⊆
      ⋃ _ : Unit, rimCollar (C c) ε := iUnion_mono fun _ => range_subset_iff.2 fun s =>
    ⟨s, ε, ⟨hε.1.le, le_rfl⟩, by simp [shiftCircle]⟩
  have hS'S : S' c ⊆ S c := fun y hy => (hSS' c).superset (Or.inl hy)
  have hEY : E c ⊆ Y c := fun y hy => (hY c).2.2 ⟨Or.inl (Or.inr hy), (hE c).2.1 hy, by
    rintro ((h | h) | h)
    · exact disjoint_left.1 (hE c).2.2 hy (Or.inl h)
    · exact disjoint_left.1 (hIE c) h hy
    · obtain ⟨d, hd⟩ := mem_iUnion.1 h
      by_cases hdc : d = c
      · subst hdc
        exact disjoint_left.1 (hE d).2.2 hy
          (Or.inr (hbody'.superset (Or.inr (mem_iUnion.2 ⟨(), hd⟩))))
      · exact disjoint_left.1 (hsep c d (Ne.symm hdc)).2 hy (Or.inl (hrimS d hd))⟩
  refine ⟨fun _ => shiftCircle (C c) ε, ζ c, ν c, (hζ c).1, (hζ c).2.2, (hC c).shiftCircle ε,
    fun s w hw => ⟨(hβ c s w hw).1, fun h => (hYi c h).2 (Or.inr ?_)⟩,
    ⟨ε, hε.1, fun s ρ w hρ hw => ?_⟩, n c, P' c, S' c, hn c, ?_, fun d hd => ?_⟩
  · rw [← (hβ c s w hw).1]
    exact (hβ c s w hw).2
  · -- the box above the level
    set v := StageEmbedding.stageFibre (ν c) w with hv
    have hνw : |v.re| ≤ t ∧ |v.im| ≤ t := by
      constructor
      · exact (Complex.abs_im_le_norm w).trans hw
      · show |ν c * w.re| ≤ t
        rw [abs_mul, (hζ c).2.2, one_mul]
        exact (Complex.abs_re_le_norm w).trans hw
    have hle : ∀ x : ℝ, |x| ≤ t → |ζ c * x| ≤ ε := fun x hx => by
      rw [abs_mul, abs_of_pos (hζ c).1]
      exact (mul_le_mul_of_nonneg_left hx (hζ c).1.le).trans (hζ c).2.1
    set z : ℂ := ⟨s, ζ c * v.re⟩
    set u : ℂ := ⟨ε + ρ, ζ c * v.im⟩
    have he : stateCollar (shiftCircle (C c) ε) (ζ c) s ρ v = C c (z, u) :=
      congrArg (C c) (Prod.ext rfl (Complex.ext (by simp [u, add_comm]) (by simp [u])))
    rw [he]
    obtain ⟨z', hre, him, hz'⟩ := (hC c).exists_re_mem_Icc z u
    have hmem : (z', u) ∈ Q := ⟨((z'.re, z'.im), (u.re, u.im)),
      ⟨⟨hre, abs_le.1 (him ▸ hle _ hνw.1)⟩, ⟨by simp [u]; linarith [hρ.1], by
        simp [u]; linarith [hρ.2]⟩, abs_le.1 (hle _ hνw.2)⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hQsmall _ hmem
    rw [← hz']
    refine (hY c).2.2 ⟨Or.inr (mem_image_of_mem _ hmem), (hC c).mem_interior _, ?_⟩
    rintro ((h | h) | h)
    · exact h5.not_ge ((hside c z' u h3 h4).1 h)
    · have h6 : |z'.im| ≤ ε := him ▸ hle _ hνw.1
      have h7 : ‖u‖ ≤ 3 * ε := (Complex.norm_le_abs_re_add_abs_im u).trans (by
        have := hle _ hνw.2
        show |ε + ρ| + |ζ c * v.im| ≤ _
        rw [abs_of_pos (by linarith [hρ.1, hε.1])]
        linarith [hρ.2])
      have := hIlevel c z' u h6 h7 h
      simp [u] at this
      linarith [hρ.1]
    · obtain ⟨d, hd⟩ := mem_iUnion.1 h
      by_cases hdc : d = c
      · subst hdc
        obtain ⟨s', x, hx, he'⟩ := hd
        have := congrArg Complex.re (((hC d).eq_iff _ _).1 he').1
        simp [u] at this
        linarith [hx.2, hρ.1]
      · exact h5.not_ge (((hside c z' u h3 h4).2 d hdc).1 (hrimS d hd))
  · have hin : (⋃ _ : Unit, range fun s : ℝ => shiftCircle (C c) ε ((s : ℂ), 0)) ⊆ (Y c)ᶜ :=
      fun y hy h => ((hY c).2.1 h).2 (Or.inr (mem_iUnion.2 ⟨c, by simpa using hcore hy⟩))
    rw [← union_sdiff_cancel hin]
    refine ((hS' c).of_base (hcore.trans subset_union_right)
      fun _ s => mem_iUnion.2 ⟨(), s, rfl⟩).union_base
        (disjoint_left.2 fun y hy ⟨hyY, hn'⟩ => hn' ((hS' c).inter_eq_cores.subset ⟨hy, Or.inr ?_⟩))
    have hyX : y ∈ X → y ∈ rimCollar (C c) ε := fun h => by
      obtain ⟨s, hs⟩ := (hSX c).subset ⟨hS'S hy, h⟩
      exact ⟨s, 0, ⟨le_rfl, hε.1.le⟩, by simpa using hs⟩
    refine mem_iUnion.2 ⟨(), ?_⟩
    by_contra hne
    refine hyY (hcol y (hS'S hy) ⟨(hS c).subset_interior (hS'S hy), ?_⟩)
    rintro ((h | h) | h)
    · exact hne (hyX h)
    · exact hne (hIS c ⟨h, hS'S hy⟩)
    · obtain ⟨d, hd⟩ := mem_iUnion.1 h
      by_cases hdc : d = c
      · exact hne (hdc ▸ hd)
      · exact hne (hyX ((hsep c d (Ne.symm hdc)).1 ⟨hS'S hy, hrimS d hd⟩))
  · have hcl : IsClosed (storeyBody (P' c) (S' c)) :=
      ((hS' c).storeyBody_spec fun _ => (hC c).shiftCircle ε).1
    have hi : ((𝓡∂ 4).interior M \ (Y c)ᶜ) \ storeyBody (P' c) (S' c) =
        Y c \ storeyBody (P' c) (S' c) := by
      rw [Set.sdiff_compl, inter_eq_right.2 ((hYi c).trans sdiff_subset)]
    rw [hi]
    exact hloop c _ ((hY c).1.sdiff hcl) (fun y hy => ⟨hEY hy, fun h =>
      disjoint_left.1 (hE c).2.2 hy (Or.inr (hbody'.superset (Or.inl (hP' ▸ h))))⟩)
      (sdiff_subset.trans ((hYi c).trans sdiff_subset)) d (hP' ▸ hd)

end DiscEmbedding
