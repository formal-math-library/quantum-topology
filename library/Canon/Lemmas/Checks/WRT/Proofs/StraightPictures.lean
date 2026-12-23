/-
Flat pictures of diagrams whose bands run straight at their ends.
-/
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Checks.WRT.Proofs.FlatDiagrams
import Canon.Lemmas.Skein.Relative.GivenEnds
import Canon.Lemmas.WRT.PointStateSpace.CableStrands

/-!
# Straight ends of flat pictures of diagrams

A flat picture of a diagram is a set of bands in the square.  It is parametrised by rectangles only,
and the parameters can be chosen such that every rectangle runs straight at its ends, at the speed
of the collars of a cylinder.

## Main definitions

* `WRT.straightEnd n i`: the band which runs straight away from the end `i`.

## Main results

* `WRT.IsFlatDiagram.exists_straightEnds`: the parametrisation with straight ends.
-/

noncomputable section

open BordismB Function Set Skein
open TemperleyLiebB (Diagram)
open FurtherTheorems.GraphLikeBasis (connectedComponentIn_iUnion_eq
  mem_regionBoundary_univ_prod_Icc_iff)
open scoped Manifold ContDiff Topology

namespace WRT

variable {n : ℕ}

/-- The level at the distance `u` from the edge of the end `i`. -/
def edgeLevel (i : Fin n ⊕ Fin n) (u : ℝ) : ℝ := i.elim (fun _ => 1 - u) fun _ => u

/-- The band which runs straight away from the end `i`, at the speed of the collars of a
cylinder. -/
def straightEnd (n : ℕ) (i : Fin n ⊕ Fin n) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((stripEnd n i p.2).1, edgeLevel i (collarProfile p.1))

/-- The level is a reflection or the identity. -/
theorem edgeLevel_edgeLevel (i : Fin n ⊕ Fin n) (u : ℝ) : edgeLevel i (edgeLevel i u) = u := by
  rcases i with k | k
  exacts [sub_sub_cancel 1 u, rfl]

/-- The ends lie at distance zero from the edges. -/
theorem straightEnd_zero (i : Fin n ⊕ Fin n) (t : ℝ) : straightEnd n i (0, t) = stripEnd n i t := by
  rcases i with k | k <;> simp [straightEnd, edgeLevel, stripEnd, collarProfile_zero]

/-- Different ends have different middle points. -/
theorem eq_of_stripEnd_eq {i i' : Fin n ⊕ Fin n} (h : stripEnd n i 0 = stripEnd n i' 0) :
    i = i' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  rcases i with k | k <;> rcases i' with k' | k'
  · exact congrArg _ (cableStrand_eq_cableStrand (by norm_num) (by norm_num) h1).1
  · exact absurd h2 one_ne_zero
  · exact absurd h2 zero_ne_one
  · exact congrArg _ (cableStrand_eq_cableStrand (by norm_num) (by norm_num) h1).1

/-- The places of an end are those of a strand of the cable. -/
theorem image_stripEnd (i : Fin n ⊕ Fin n) :
    (fun t => (stripEnd n i t).1) '' Icc (-1) 1 = cableStrand n (i.elim id id) '' Icc (-1) 1 := by
  rcases i with k | k
  · rfl
  · refine (image_comp (cableStrand n k) Neg.neg _).trans ?_
    rw [image_neg_eq_neg, neg_Icc, neg_neg]
    rfl

/-- The points of the straight band. -/
theorem mem_image_straightEnd_iff (i : Fin n ⊕ Fin n) (q : ℝ × ℝ) :
    q ∈ straightEnd n i '' bandRect ↔
      q.1 ∈ cableStrand n (i.elim id id) '' Icc (-1) 1 ∧ edgeLevel i q.2 ∈ Icc (0 : ℝ) (1 / 3) := by
  rw [← image_stripEnd]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p.2, hp.2, rfl⟩, ?_⟩
    rw [straightEnd, edgeLevel_edgeLevel]
    refine ⟨collarProfile_nonneg hp.1.1, ?_⟩
    rw [collarProfile, div_le_div_iff₀ (by linarith [hp.1.1]) (by norm_num)]
    linarith [hp.1.2]
  · rintro ⟨⟨t, ht, e⟩, h0, h1⟩
    refine ⟨(collarProfileInv (edgeLevel i q.2), t),
      ⟨⟨collarProfileInv_nonneg h0 (by linarith), ?_⟩, ht⟩, Prod.ext e ?_⟩
    · rw [collarProfileInv, div_le_one (by linarith)]
      linarith
    · change edgeLevel i (collarProfile (collarProfileInv _)) = q.2
      rw [collarProfile_collarProfileInv (by linarith), edgeLevel_edgeLevel]

variable {D : Diagram n n} {B : Set (ℝ × ℝ)} {N M : ℕ} {b : Fin N → ℝ × ℝ → ℝ × ℝ}
  {a : Fin M → ℝ × ℝ → ℝ × ℝ}

/-- The straight bands run along the ends of the rectangles of a flat picture. -/
theorem IsFlatDiagram.isEndOf_straightEnd (hB : IsFlatDiagram D (bandSet b ∪ arcSet a))
    (h : IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (0 : ℝ) 1)
      (fun j => stripEnd n (finSumFinEquiv.symm j)) b a) {j : Fin M} {e : Bool} {i : Fin n ⊕ Fin n}
    (hi : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = stripEnd n i t) :
    IsEndOf 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (0 : ℝ) 1) (a j) e (straightEnd n i) := by
  -- the places and the levels
  have hx : ∀ t, ∃ c ≠ 0, HasDerivAt (fun t => (stripEnd n i t).1) c t := fun t => by
    have hn : (1 / (2 * n) : ℝ) ≠ 0 := by
      have : n ≠ 0 := fun e => by subst e; exact (i.elim id id).elim0
      positivity
    rcases i with k | k
    · exact ⟨_, hn, hasDerivAt_cableStrand k t⟩
    · exact ⟨_, by simpa using hn,
        (hasDerivAt_cableStrand k (-t)).comp t (hasDerivAt_neg t)⟩
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, ∃ c ≠ 0,
      HasDerivAt (fun s => edgeLevel i (collarProfile s)) c s := fun s hs => by
    have h1 : 1 + 2 * s ≠ 0 := by linarith [hs.1]
    have h2 : HasDerivAt collarProfile ((1 * (1 + 2 * s) - s * (2 * 1)) / (1 + 2 * s) ^ 2) s :=
      (hasDerivAt_id s).div (((hasDerivAt_id s).const_mul 2).const_add 1) h1
    have h3 : (1 * (1 + 2 * s) - s * (2 * 1)) / (1 + 2 * s) ^ 2 ≠ 0 :=
      div_ne_zero (by ring_nf; norm_num) (pow_ne_zero 2 h1)
    rcases i with k | k
    · exact ⟨_, neg_ne_zero.2 h3, h2.const_sub 1⟩
    · exact ⟨_, h3, h2⟩
  refine ⟨?_, fun p hp q hq hpq => ?_, fun p hp => ?_, fun p hp h0 _ => ?_,
    fun t ht => (hi t ht).trans (straightEnd_zero i t).symm, ?_⟩
  · refine contMDiffOn_iff_contDiffOn.2 (ContDiffOn.prodMk ?_ ?_)
    · rcases i with k | k <;> simp only [stripEnd, cableStrand, Sum.elim_inl, Sum.elim_inr] <;>
        fun_prop
    · have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => collarProfile p.1) bandRect :=
        contDiffOn_collarProfile.comp contDiff_fst.contDiffOn fun p hp =>
          (by norm_num : -(1 / 2 : ℝ) < 0).trans_le hp.1.1
      rcases i with k | k
      exacts [contDiffOn_const.sub h1, h1]
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hpq
    have e3 := congrArg (edgeLevel i) e2
    simp only [straightEnd, edgeLevel_edgeLevel] at e3
    have e4 := congrArg collarProfileInv e3
    rw [collarProfileInv_collarProfile (by linarith [hp.1.1]),
      collarProfileInv_collarProfile (by linarith [hq.1.1])] at e4
    refine Prod.ext e4 ?_
    rcases i with k | k
    · exact (cableStrand_eq_cableStrand hp.2 hq.2 e1).2
    · exact neg_injective (cableStrand_eq_cableStrand ⟨neg_le_neg hp.2.2, neg_le.1 hp.2.1⟩
        ⟨neg_le_neg hq.2.2, neg_le.1 hq.2.1⟩ e1).2
  · obtain ⟨c, hc, hc'⟩ := hx p.2
    obtain ⟨d, hd, hd'⟩ := hy p.1 hp.1
    have h1 : HasFDerivAt (straightEnd n i) ((c • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (d • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      (hc'.comp_hasFDerivAt p hasFDerivAt_snd).prodMk (hd'.comp_hasFDerivAt p hasFDerivAt_fst)
    rw [mfderivWithin_eq_fderivWithin,
      h1.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_bandRect p hp)]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
    exact Prod.ext ((mul_eq_zero.1 hv2).resolve_left hd) ((mul_eq_zero.1 hv1).resolve_left hc)
  · rw [mem_regionBoundary_univ_prod_Icc_iff]
    have h1 : 0 < collarProfile p.1 := (collarProfile_nonneg h0.le).lt_of_ne fun e =>
      h0.ne' ((collarProfile_eq_zero_iff h0.le).1 e.symm)
    have h2 := collarProfile_lt_half h0.le
    rcases i with k | k <;> simp only [straightEnd, edgeLevel, Sum.elim_inl, Sum.elim_inr] <;>
      rintro (e | e) <;> linarith
  · obtain ⟨ε, hε, hstr⟩ := hB.straight
    have hc : Continuous (edgeLevel i) := by
      rcases i with k | k
      exacts [continuous_const.sub continuous_id, continuous_id]
    have hs : ∀ k, Continuous (cableStrand n k) := fun k =>
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_cableStrand k t).continuousAt
    -- the straight piece at the end belongs to the rectangle
    have hsub : (fun q : ℝ × ℝ => (cableStrand n (i.elim id id) q.2, edgeLevel i q.1)) ''
        Ico 0 ε ×ˢ Icc (-1) 1 ⊆ a j '' bandRect := by
      refine h.subset_of_isPreconnected ((isPreconnected_Ico.prod isPreconnected_Icc).image _
        (by fun_prop)) ?_ (x := stripEnd n i 0) ⟨(0, 0), ⟨⟨le_rfl, hε⟩, by norm_num⟩, ?_⟩
        ⟨endFlip e (0, 0), endFlip_mem (by norm_num), ?_⟩
      · rintro _ ⟨q, hq, rfl⟩
        refine (hstr _ ?_).2 ⟨_, q.2, hq.2, rfl⟩
        rcases i with k | k
        exacts [.inr ⟨sub_le_sub_left hq.1.2.le 1, sub_le_self 1 hq.1.1⟩, .inl ⟨hq.1.1, hq.1.2.le⟩]
      · rcases i with k | k <;> simp [stripEnd, edgeLevel]
      · rw [← hi 0 (by norm_num), endGerm_apply]
    have hoth : ∀ x ∈ cableStrand n (i.elim id id) '' Icc (-1) 1,
        x ∉ ⋃ k ∈ {k | k ≠ i.elim id id}, cableStrand n k '' Icc (-1) 1 := by
      rintro _ ⟨t, ht, rfl⟩ hm
      obtain ⟨k, hk, t', ht', e⟩ := mem_iUnion₂.1 hm
      exact hk (cableStrand_eq_cableStrand ht' ht e).1
    refine ⟨{x | edgeLevel i x.2 < min ε (1 / 3)} ∩
      {x | x.1 ∉ ⋃ k ∈ {k | k ≠ i.elim id id}, cableStrand n k '' Icc (-1) 1},
      (isOpen_lt (hc.comp continuous_snd) continuous_const).inter
        (((toFinite _).isClosed_biUnion fun k _ =>
          (isCompact_Icc.image (hs k)).isClosed).isOpen_compl.preimage continuous_fst),
      fun t ht => ⟨?_, hoth _ (image_stripEnd i ▸ ⟨t, ht, rfl⟩)⟩,
      Set.ext fun x => and_congr_left fun ⟨hx1, hx2⟩ => ?_⟩
    · change edgeLevel i (edgeLevel i (collarProfile 0)) < _
      rw [edgeLevel_edgeLevel, collarProfile_zero]
      positivity
    · rw [mem_image_straightEnd_iff]
      constructor
      · intro hx
        obtain ⟨p, hp, rfl⟩ := id hx
        have hx' : (a j p).2 ∈ Icc (0 : ℝ) 1 := (h.2.2.2.2.2.2.1 j p hp).1.2
        have hx0 : 0 ≤ edgeLevel i (a j p).2 := by
          rcases i with k | k
          exacts [sub_nonneg.2 hx'.2, hx'.1]
        have hx3 : edgeLevel i (a j p).2 < ε := lt_of_lt_of_le hx1 (min_le_left _ _)
        obtain ⟨k, t, ht, e⟩ := (hstr (a j p) (by
          rcases i with k | k
          exacts [.inr ⟨(sub_lt_comm.1 hx3).le, hx'.2⟩, .inl ⟨hx'.1, hx3.le⟩])).1
            (.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩)
        obtain rfl : k = i.elim id id := by
          by_contra hk
          exact hx2 (mem_iUnion₂.2 ⟨k, hk, t, ht, e.symm⟩)
        exact ⟨⟨t, ht, e.symm⟩, hx0, (le_of_lt hx1).trans (min_le_right _ _)⟩
      · rintro ⟨⟨t, ht, e⟩, h0, h1⟩
        exact hsub ⟨(edgeLevel i x.2, t), ⟨⟨h0, hx1.trans_le (min_le_left _ _)⟩, ht⟩,
          Prod.ext e (edgeLevel_edgeLevel i _)⟩

/-- **Flat pictures with straight ends.**  A flat picture of a diagram is parametrised by rectangles
which run straight at their ends, at the speed of the collars of a cylinder. -/
theorem IsFlatDiagram.exists_straightEnds (hB : IsFlatDiagram D B) :
    ∃ (m : ℕ) (a : Fin m → ℝ × ℝ → ℝ × ℝ) (δ : ℝ), 0 < δ ∧
      IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc 0 1) (fun j => stripEnd n (finSumFinEquiv.symm j))
        (fun i : Fin 0 => i.elim0) a ∧
      arcSet a = B ∧
      ∀ j e i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = stripEnd n i t) →
        ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (s, t) = ((stripEnd n i t).1,
          Sum.elim (fun _ => 1 - collarProfile s) (fun _ => collarProfile s) i) := by
  obtain ⟨N, m, b, a, h, rfl⟩ := hB.isDirectedRelLink.2
  -- there are no annuli
  obtain rfl : N = 0 := by
    by_contra hN
    obtain ⟨i₀⟩ : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    have hx : b i₀ (0, 0) ∈ bandSet b ∪ arcSet a := .inl ⟨i₀, 0, 0, by norm_num, rfl⟩
    obtain ⟨z, hz⟩ := hB.paired _ hx
    obtain ⟨j, hj⟩ := h.2.2.2.2.2.2.2.2 (finSumFinEquiv z)
    obtain ⟨q, hq, e⟩ := h.subset_of_isPreconnected isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) ((hz z).2 (.inl rfl)) (j := j) (by
        simp only [Equiv.symm_apply_apply] at hj
        rcases hj with e | e
        exacts [⟨_, by norm_num [bandRect], e⟩, ⟨_, by norm_num [bandRect], e⟩])
      (mem_connectedComponentIn hx)
    exact h.2.2.2.2.2.1 i₀ j 0 0 (by norm_num) q hq e.symm
  obtain rfl : b = fun i : Fin 0 => i.elim0 := Subsingleton.elim _ _
  choose i hi using fun j e => h.exists_endGerm_zero_eq j e
  obtain ⟨a', δ, hδ, h', himg, hend⟩ :=
    h.exists_givenEnds fun j e => hB.isEndOf_straightEnd h (hi j e)
  refine ⟨m, a', δ, hδ, h', ?_, fun j e i' hi' s hs t ht => ?_⟩
  · rw [← arcBandSet_eq_arcSet, ← arcBandSet_eq_arcSet, bandSet_eq_iUnion, iUnion_of_empty,
      empty_union]
    exact iUnion_congr himg
  · rw [hend j e s hs t ht, ← eq_of_stripEnd_eq ((hi' 0 (by norm_num)).symm.trans
      ((hend j e 0 ⟨le_rfl, hδ.le⟩ 0 (by norm_num)).trans (straightEnd_zero _ 0)))]
    rfl

end WRT
