/-
The sides of an open piece of a surface end one at each of its punctures.
-/
import Canon.Lemmas.Surface.PeripheralAroundChart
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Jordan.CurveIsotopy

/-!
# Ends of the sides of a piece

In a compact surface finitely many disjoint half-open annuli avoiding a finite set `P`, which
leave every compact set off `P` and whose tails cover all but a compact part of the complement of
`P`, tend each to one point of `P`, a different one for each annulus and all of them.  With its
limit an annulus is an open plane.

## Main results

* `BordismPresentation.Markings.exists_endDiscs`
-/

open Set Metric Topology Filter

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] {ι : Type*}

/-- The height in the annulus of a point of the plane other than the centre. -/
def height (v : ℂ) : ℝ := ‖v‖ / (1 + ‖v‖)

/-- The height lies between `0` and `1`. -/
theorem height_mem {v : ℂ} (hv : v ≠ 0) : height v ∈ Ioo (0 : ℝ) 1 := by
  have h := norm_pos_iff.2 hv
  exact ⟨div_pos h (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- The height is continuous. -/
theorem continuous_height : Continuous height :=
  continuous_norm.div (by fun_prop) fun v => by positivity

/-- Points with one direction and one height are equal. -/
theorem eq_of_dir_eq_of_height_eq {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hd : Jordan.dir v = Jordan.dir w) (hh : height v = height w) : v = w := by
  have hn : ‖v‖ = ‖w‖ := by
    rw [height, height, div_eq_div_iff (by positivity) (by positivity)] at hh
    linarith
  rw [← Jordan.norm_mul_dir hv, ← Jordan.norm_mul_dir hw, hd, hn]

/-- **The ends of the sides.** -/
theorem exists_endDiscs (hM : ∀ x : M, IsPlanarAt x) {P : Finset M} [Finite ι]
    {c : ι → Circle × ℝ → M} (hc : ∀ j, ContinuousOn (c j) (univ ×ˢ Ioo 0 1))
    (hi : ∀ j, InjOn (c j) (univ ×ˢ Ioo 0 1)) (hP : ∀ j, ∀ q ∈ univ ×ˢ Ioo 0 1, c j q ∉ P)
    (hd : Pairwise fun i j => Disjoint (c i '' (univ ×ˢ Ioo 0 1)) (c j '' (univ ×ˢ Ioo 0 1)))
    (hleave : ∀ j, ∀ L : Set M, IsCompact L → Disjoint L (P : Set M) →
      ∃ δ > 0, ∀ z : Circle, ∀ t ∈ Ioo 0 δ, t < 1 → c j (z, t) ∉ L)
    (hcore : ∀ δ ∈ Ioc (0 : ℝ) 1,
      IsCompact ((P : Set M)ᶜ \ ⋃ j, c j '' (univ ×ˢ Ioo 0 δ))) :
    ∃ E : ι → ℂ → M, (∀ j, IsOpenEmbedding (E j)) ∧ (Function.Injective fun j => E j 0) ∧
      (range fun j => E j 0) = (P : Set M) ∧
      ∀ j v, v ≠ 0 → E j v = c j (Jordan.dir v, height v) := by
  classical
  obtain ⟨O, hO, hOd⟩ := P.finite_toSet.t2_separation
  -- each side tends to one point of the set
  have hend : ∀ j, ∃ p ∈ P, ∀ U : Set M, IsOpen U → p ∈ U →
      ∃ δ > 0, ∀ z : Circle, ∀ t ∈ Ioo 0 δ, t < 1 → c j (z, t) ∈ U := by
    intro j
    obtain ⟨δ, hδ, hδO⟩ := hleave j (⋃ p ∈ (P : Set M), O p)ᶜ
      (isOpen_biUnion fun p _ => (hO p).2).isClosed_compl.isCompact
      (disjoint_left.2 fun x hx hxP => hx (mem_iUnion₂.2 ⟨x, hxP, (hO x).1⟩))
    set T : Set M := c j '' (univ ×ˢ Ioo 0 (min δ 1))
    have hT : IsPreconnected T :=
      (isPreconnected_univ.prod isPreconnected_Ioo).image _ ((hc j).mono (prod_mono_right
        (Ioo_subset_Ioo_right (min_le_right _ _))))
    have hTsub : T ⊆ ⋃ p ∈ (P : Set M), O p := by
      rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      exact not_not.1 (hδO z t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
        (ht.2.trans_le (min_le_right _ _)))
    have hmem : c j (1, min δ 1 / 2) ∈ T := mem_image_of_mem _
      ⟨mem_univ _, by have := lt_min hδ one_pos; constructor <;> linarith⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hTsub hmem)
    have hTp : T ⊆ O p := by
      refine hT.subset_left_of_subset_union (hO p).2
        (isOpen_biUnion (s := (P : Set M) \ {p}) fun q _ => (hO q).2)
        (disjoint_left.2 fun x hx hx' => ?_) (fun x hx => ?_) ⟨_, hmem, hxp⟩
      · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx'
        exact disjoint_left.1 (hOd hp hq.1 (Ne.symm hq.2)) hx hxq
      · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hTsub hx)
        by_cases h : q = p
        · exact Or.inl (h ▸ hxq)
        · exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨hq, h⟩, hxq⟩)
    refine ⟨p, hp, fun U hU hpU => ?_⟩
    obtain ⟨ε, hε, hεU⟩ := hleave j ((U ∩ O p) ∪ ⋃ q ∈ (P : Set M) \ {p}, O q)ᶜ
      ((hU.inter (hO p).2).union (isOpen_biUnion fun q _ => (hO q).2)).isClosed_compl.isCompact
      (disjoint_left.2 fun x hx hxP => hx <| by
        by_cases h : x = p
        · exact Or.inl ⟨h.symm ▸ hpU, h.symm ▸ (hO p).1⟩
        · exact Or.inr (mem_iUnion₂.2 ⟨x, ⟨hxP, h⟩, (hO x).1⟩))
    refine ⟨min ε (min δ 1), by positivity, fun z t ht ht1 => ?_⟩
    rcases not_not.1 (hεU z t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ ht1) with h | h
    · exact h.1
    · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 h
      exact (disjoint_left.1 (hOd hp hq.1 (Ne.symm hq.2)) (hTp (mem_image_of_mem _
        ⟨mem_univ _, ht.1, ht.2.trans_le (min_le_right _ _)⟩)) hxq).elim
  choose π hπ hπU using hend
  set E : ι → ℂ → M := fun j v => if v = 0 then π j else c j (Jordan.dir v, height v)
  have hE0 : ∀ j, E j 0 = π j := fun j => if_pos rfl
  have hE1 : ∀ j v, v ≠ 0 → E j v = c j (Jordan.dir v, height v) := fun j v hv => if_neg hv
  have hmemS : ∀ {v : ℂ}, v ≠ 0 → (Jordan.dir v, height v) ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
    fun hv => ⟨mem_univ _, height_mem hv⟩
  have hcont : ∀ j, Continuous (E j) := fun j => continuous_iff_continuousAt.2 fun v => by
    by_cases hv : v = 0
    · subst hv
      unfold ContinuousAt
      rw [hE0, _root_.tendsto_nhds]
      intro U hU hpU
      obtain ⟨δ, hδ, hδU⟩ := hπU j U hU hpU
      have h0 : height 0 = 0 := by simp [height]
      filter_upwards [continuous_height.continuousAt.preimage_mem_nhds
        (show Iio δ ∈ 𝓝 (height 0) from Iio_mem_nhds (h0.symm ▸ hδ))] with w hw
      by_cases hw0 : w = 0
      · simpa [hw0, hE0] using hpU
      · rw [mem_preimage, hE1 j w hw0]
        exact hδU _ _ ⟨(height_mem hw0).1, hw⟩ (height_mem hw0).2
    · have : ContinuousOn (E j) {0}ᶜ :=
        ((hc j).comp (Jordan.continuousOn_dir.prodMk continuous_height.continuousOn)
          fun w hw => hmemS hw).congr fun w hw => hE1 j w hw
      exact this.continuousAt (isOpen_compl_singleton.mem_nhds hv)
  have hinj : ∀ j, Function.Injective (E j) := by
    intro j v w h
    by_cases hv : v = 0 <;> by_cases hw : w = 0
    · rw [hv, hw]
    · rw [hv, hE0, hE1 j w hw] at h
      exact absurd (h ▸ hπ j) (hP j _ (hmemS hw))
    · rw [hw, hE0, hE1 j v hv] at h
      exact absurd (h.symm ▸ hπ j) (hP j _ (hmemS hv))
    · rw [hE1 j v hv, hE1 j w hw] at h
      have e := Prod.ext_iff.1 (hi j (hmemS hv) (hmemS hw) h)
      exact eq_of_dir_eq_of_height_eq hv hw e.1 e.2
  have hopen : ∀ j, IsOpenEmbedding (E j) := fun j =>
    isOpenEmbedding_of_injective_of_isPlanarAt hM (hcont j) (hinj j)
  -- no point of the surface is isolated
  have hiso : ∀ p : M, ∀ N ∈ 𝓝 p, ∃ x ∈ N, x ≠ p := by
    intro p N hN
    obtain ⟨e, he, he0⟩ := (hM p).exists_isOpenEmbedding
    have h0 : e ⁻¹' N ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) :=
      he.continuous.continuousAt.preimage_mem_nhds (he0.symm ▸ hN)
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 h0
    obtain ⟨w, hw⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) (c := r / 2) (by linarith)
    refine ⟨e w, hrN (by rw [mem_ball_zero_iff, hw]; linarith), fun h => ?_⟩
    rw [he.injective (h.trans he0.symm), norm_zero] at hw
    linarith
  refine ⟨E, hopen, fun i j h => ?_, ?_, hE1⟩
  · simp only [hE0] at h
    by_contra hij
    obtain ⟨x, ⟨⟨v, rfl⟩, w, hw⟩, hne⟩ := hiso (π i) (range (E i) ∩ range (E j))
      (inter_mem ((hopen i).isOpen_range.mem_nhds ⟨0, hE0 i⟩)
        ((hopen j).isOpen_range.mem_nhds ⟨0, (hE0 j).trans h.symm⟩))
    have hv : v ≠ 0 := fun e => hne (by rw [e, hE0])
    have hw0 : w ≠ 0 := fun e => hne (by rw [← hw, e, hE0, h])
    rw [hE1 i v hv, hE1 j w hw0] at hw
    exact disjoint_left.1 (hd hij) (mem_image_of_mem _ (hmemS hv))
      (hw ▸ mem_image_of_mem _ (hmemS hw0))
  simp only [hE0]
  refine Subset.antisymm (range_subset_iff.2 hπ) fun p hp => ?_
  by_contra hno
  -- a compact set off the set holds all but tails of the sides which avoid a neighbourhood of `p`
  have hfar : ∀ j, ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ z : Circle, ∀ t ∈ Ioo 0 δ, c j (z, t) ∈ O (π j) := by
    intro j
    obtain ⟨δ, hδ, h⟩ := hπU j (O (π j)) (hO _).2 (hO _).1
    exact ⟨min δ 1, ⟨lt_min hδ one_pos, min_le_right _ _⟩, fun z t ht =>
      h z t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ (ht.2.trans_le (min_le_right _ _))⟩
  choose δ hδ hδO using hfar
  obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ j, ε ≤ δ j := by
    cases nonempty_fintype ι
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, le_rfl, isEmptyElim⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
      exact ⟨δ i, (hδ i).1, (hδ i).2, fun j => hi j (Finset.mem_univ j)⟩
  have hK := hcore ε ⟨hε, hε1⟩
  obtain ⟨x, ⟨⟨hxO, hxK⟩, hxP⟩, hne⟩ := hiso p
    ((O p ∩ ((P : Set M)ᶜ \ ⋃ j, c j '' (univ ×ˢ Ioo 0 ε))ᶜ) ∩ ((P : Set M) \ {p})ᶜ)
    (inter_mem (inter_mem ((hO p).2.mem_nhds (hO p).1) (hK.isClosed.isOpen_compl.mem_nhds
      fun h => h.1 hp)) ((P.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 rfl))
  have hxP' : x ∉ (P : Set M) := fun h => hxP ⟨h, hne⟩
  obtain ⟨j, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ : ∃ j, x ∈ c j '' (univ ×ˢ Ioo 0 ε) := by
    by_contra h
    exact hxK ⟨hxP', fun h' => h (mem_iUnion.1 h')⟩
  exact disjoint_left.1 (hOd hp (hπ j) fun e => hno ⟨j, e.symm⟩) hxO
    (hδO j z t ⟨ht.1, ht.2.trans_le (hεδ j)⟩)

end BordismPresentation.Markings
