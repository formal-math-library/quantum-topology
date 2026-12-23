/-
Single points of the curves near a given curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.SymmetricProduct.IsolatedEntry

/-!
# One point over a point of the disc near a value

The values of a curve over a point of the closed disc, `±i` included, are the entries of its
tautological map there.  The value at a simple point that no other point of its fibre shares is an
entry of multiplicity one; so every curve with nearby tautological map has over every nearby point
exactly one point with a nearby value.

## Main definitions

* `BorderedFloer.Strips.fibreValues`: the tuple over a point of the disc.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.mem_fibreValues_iff`: its entries.
* `BorderedFloer.Strips.exists_nhds_existsUnique_mem`: the isolated entry.
* `BorderedFloer.Strips.existsUnique_preimage`: the single point of a nearby curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis DiscBranchedCover

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

variable (H) in
/-- The tuple of a tautological map over the point `ζ` of the disc onto which the completed
projection maps. -/
def fibreValues (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) (ζ : ℂ) :
    SymmetricProductSpace H.Surface H.genus :=
  diskExtension w (-(Complex.I * ζ))

/-- The tuples depend continuously on the point. -/
theorem continuousOn_fibreValues :
    ContinuousOn (fibreValues H w) (closedBall (0 : ℂ) 1) :=
  StripDisc.continuousOn_diskExtension.comp
    (continuous_const.mul continuous_id).neg.continuousOn fun ζ hζ => by simpa using hζ

/-- The point of the disc of a point of the strip. -/
theorem neg_I_mul_toDisc (c : ℂ) : -(Complex.I * StripCover.toDisc c) = stripMap c := by
  have harg : (Real.pi : ℂ) * Complex.I = Complex.I * Real.pi := mul_comm _ _
  rw [stripMap, StripCover.toDisc, harg, mul_div_assoc', ← neg_div, neg_mul]

/-- **The entries.** They are the values of the surface projection on the fibre of the completed
projection. -/
theorem IsSimpleCurve.mem_fibreValues_iff (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (a : H.Surface) :
    a ∈ SymmetricProductSpace.points (fibreValues H w ζ) ↔
      ∃ q, StripCover.completion v Pm Pp q = ζ ∧ u q = a := by
  obtain ⟨w', hw', hpts, -, ⟨-, hbot⟩, -, htop⟩ := h.exists_isTautological
  rw [hw.unique hw', fibreValues]
  set z := -(Complex.I * ζ) with hzdef
  have hζz : ζ = Complex.I * z := by
    rw [hzdef, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  rcases eq_or_ne z Complex.I with hI | hI
  · rw [hI, htop, ← h.asymptotic.2.2, hζz, hI, Complex.I_mul_I]
    simp [mem_image, h.isStripMap.completion_eq_neg_one_iff]
  rcases eq_or_ne z (-Complex.I) with hI' | hI'
  · rw [hI', hbot, ← h.asymptotic.1.2, hζz, hI', mul_neg, Complex.I_mul_I, neg_neg]
    simp [mem_image, h.isStripMap.completion_eq_one_iff]
  have hz : z ∈ closedBall (0 : ℂ) 1 := by simpa [hzdef] using hζ
  have hre := StripDisc.re_stripInv_mem hz
  set c := stripInv z
  have hc : stripMap c = z := StripDisc.stripMap_stripInv hI hI'
  have hcζ : StripCover.toDisc c = ζ := by
    rw [hζz, ← hc, ← neg_I_mul_toDisc, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  have h1 := hpts (c.re, c.im) hre a
  rw [stripForm, Complex.re_add_im, hc] at h1
  rw [h1]
  have h2 := Set.ext_iff.1 (h.isStripMap.completion_fibre hre)
  constructor
  · rintro ⟨q, hq, hv, ha⟩
    exact ⟨q, ((h2 q).2 ⟨hq, hv⟩).trans hcζ, ha⟩
  · rintro ⟨q, hq, ha⟩
    obtain ⟨h3, h4⟩ := (h2 q).1 (hq.trans hcζ.symm)
    exact ⟨q, h3, h4, ha⟩

/-- Off finitely many points of the open disc the tuple lists the values on the fibre. -/
theorem IsTautological.exists_fibreValues_eq (hw : IsTautological H Pm Pp u v w)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ ζ : ℂ, ‖ζ‖ < 1 → ζ ∉ B → ∃ s : Finset X,
      (∀ q, q ∈ s ↔ StripCover.completion v Pm Pp q = ζ) ∧
        SymmetricProductSpace.points (fibreValues H w ζ) = s.val.map u := by
  obtain ⟨B, hB, hBw⟩ := hw
  refine ⟨(fun p : ℝ × ℝ => Complex.I * stripMap (p.1 + p.2 * Complex.I)) '' B, hB.image _,
    fun ζ hζ hζB => ?_⟩
  set z := -(Complex.I * ζ) with hzdef
  have hz : ‖z‖ < 1 := by simpa [hzdef] using hζ
  have hζz : ζ = Complex.I * z := by
    rw [hzdef, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  set c := stripInv z
  have hre : c.re ∈ Ioo (0 : ℝ) 1 := ⟨re_stripInv_pos hz, re_stripInv_lt_one hz⟩
  have hc : stripMap c = z := HeegaardFloer.stripMap_stripInv hz
  obtain ⟨s, hs, hsw⟩ := hBw (c.re, c.im)
    (fun hh => hζB ⟨_, hh, by simp only [Complex.re_add_im, hc, hζz]⟩) hre
  have hcζ : StripCover.toDisc c = ζ := by
    rw [hζz, ← hc, ← neg_I_mul_toDisc, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  refine ⟨s, fun q => ?_, by rwa [stripForm, Complex.re_add_im, hc] at hsw⟩
  rw [hs, Complex.re_add_im, ← hcζ]
  exact (Set.ext_iff.1 (h.isStripMap.completion_fibre (Ioo_subset_Icc_self hre)) q).symm

/-- For an embedded curve two points of a fibre with one value are equal, unless they are
punctures at east infinity. -/
theorem eq_of_completion_eq (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q q' : X}
    (hu : u q = u q') (hf : StripCover.completion v Pm Pp q = StripCover.completion v Pm Pp q')
    (hE : q ∉ E) :
    q = q' := by
  have hm := (isSimpleCurve_of_isCurve h).isStripMap
  by_cases hm0 : q ∈ Pm
  · rw [StripCover.IsStripMap.completion_of_mem_bot hm0] at hf
    exact h.asymptotic.1.1 hm0 (hm.completion_eq_one_iff.1 hf.symm) hu
  by_cases hp0 : q ∈ Pp
  · rw [hm.completion_eq_neg_one_iff.2 hp0] at hf
    exact h.asymptotic.2.1 hp0 (hm.completion_eq_neg_one_iff.1 hf.symm) hu
  have hq : q ∉ Pm ∪ Pp := fun h' => h'.elim hm0 hp0
  have hre := h.strip q hq
  have hq' : q' ∉ Pm ∪ Pp ∧ v q' = v q := (Set.ext_iff.1 (hm.completion_fibre hre) q').1 (by
    show StripCover.completion v Pm Pp q' = _
    rw [← hf, StripCover.IsStripMap.completion_of_notMem hq])
  refine h.embedded (fun h' => h'.elim hq hE) (fun h' => h'.elim hq'.1 fun h'' => hE ?_)
    (Prod.ext hu hq'.2.symm)
  exact (h.eq_puncture_iff q).1 (hu.trans ((h.eq_puncture_iff q').2 h''))

/-- **The isolated entry.** The value at a simple point that no other point of its fibre shares is
an entry of multiplicity one, so near the tuple there exactly one entry is near it. -/
theorem exists_nhds_existsUnique_mem (hs : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) {q : X}
    (hq : IsSimplePoint (StripCover.completion v Pm Pp) q)
    (hsep : ∀ r, StripCover.completion v Pm Pp r = StripCover.completion v Pm Pp q →
      u r = u q → r = q) {N : Set H.Surface} (hN : N ∈ 𝓝 (u q)) :
    ∃ N' ⊆ N, IsOpen N' ∧ u q ∈ N' ∧ ∀ᶠ s in 𝓝 (fibreValues H w (StripCover.completion v Pm Pp q)),
      ∃ (Q : Fin H.genus → H.Surface) (i : Fin H.genus),
        SymmetricProductSpace.mk Q = s ∧ ∀ j, Q j ∈ N' ↔ j = i := by
  classical
  have := hs.source.1
  have := hs.source.2
  set f := StripCover.completion v Pm Pp
  have hfc : Continuous f := hs.isStripMap.continuous_completion
  have hle : ‖f q‖ ≤ 1 := hs.isStripMap.isDiscMap.norm_le q
  obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (fibreValues H w (f q))
  obtain ⟨i, hi⟩ : ∃ i, P i = u q := SymmetricProductSpace.mem_points_mk.1 <| by
    rw [hP]
    exact (hs.mem_fibreValues_iff hw hle _).2 ⟨q, rfl, rfl⟩
  suffices hall : ∀ j, j ≠ i → P j ≠ P i by
    obtain ⟨N', hN', ho, hm, hev⟩ := SymmetricProductSpace.eventually_existsUnique_mem hall
      (N := N) (by rwa [hi])
    rw [hi] at hm
    rw [hP] at hev
    exact ⟨N', hN', ho, hm, hev.mono fun s ⟨Q, hQ⟩ => ⟨Q, i, hQ⟩⟩
  intro j hj hji
  obtain ⟨U, hU, hinj⟩ := hq
  obtain ⟨U₀, hU₀, hU₀o, hqU⟩ := _root_.mem_nhds_iff.1 hU
  have hK : IsClosed ((fun r => (f r, u r)) '' U₀ᶜ) :=
    ((hU₀o.isClosed_compl.isCompact).image (hfc.prodMk hs.continuous.1)).isClosed
  have hmiss : (f q, u q) ∉ (fun r => (f r, u r)) '' U₀ᶜ := by
    rintro ⟨r, hr, hrq⟩
    simp only [Prod.mk.injEq] at hrq
    exact hr ((hsep r hrq.1 hrq.2).symm ▸ hqU)
  obtain ⟨O, N₀, hO, hN₀, hqO, huN, hON⟩ :=
    isOpen_prod_iff.1 hK.isOpen_compl (f q) (u q) hmiss
  have hPj : P j ∈ N₀ := by rwa [hji, hi]
  have hev := SymmetricProductSpace.eventually_exists_two_mem (i := i) (j := j) hN₀
    (by rwa [hi]) hPj
  rw [hP] at hev
  obtain ⟨B, hB, hBs⟩ := hw.exists_fibreValues_eq hs
  have hev' : ∀ᶠ ζ in 𝓝[closedBall (0 : ℂ) 1] f q, (∃ Q, SymmetricProductSpace.mk Q =
      fibreValues H w ζ ∧ Q i ∈ N₀ ∧ Q j ∈ N₀) ∧ ζ ∈ O :=
    ((continuousOn_fibreValues (H := H) (w := w) (f q) (by simpa using hle)).tendsto.eventually
      hev).and (eventually_nhdsWithin_of_eventually_nhds (hO.mem_nhds hqO))
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev'
  obtain ⟨ζ, hζ, hζB⟩ : ((interior V ∩ ball (0 : ℂ) 1) \ B).Nonempty := by
    have hne' : (interior V ∩ ball (0 : ℂ) 1).Nonempty := by
      refine mem_closure_iff.1 ?_ (interior V) isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
      rw [closure_ball (0 : ℂ) one_ne_zero]
      simpa using hle
    obtain ⟨ζ, hζ, hζd⟩ := (Set.Countable.dense_compl ℂ hB.countable).inter_open_nonempty _
      (isOpen_interior.inter isOpen_ball) hne'
    exact ⟨ζ, hζ, hζd⟩
  obtain ⟨⟨Q, hQ, hQi, hQj⟩, hζO⟩ := hVsub ⟨interior_subset hζ.1, ball_subset_closedBall hζ.2⟩
  obtain ⟨s, hss, hsv⟩ := hBs ζ (by simpa using hζ.2) hζB
  rw [← hQ, SymmetricProductSpace.points_mk] at hsv
  -- at most one point of the fibre has its value near `u q`
  have hone : (s.filter fun r => u r ∈ N₀).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [Finset.mem_filter] at ha hb
    have hmem : ∀ r, r ∈ s → u r ∈ N₀ → r ∈ U₀ := fun r hr hN => by
      by_contra hrU
      exact hON (mk_mem_prod (show f r ∈ O by rw [show f r = ζ from (hss r).1 hr]; exact hζO) hN)
        ⟨r, hrU, rfl⟩
    exact hinj (hU₀ (hmem a ha.1 ha.2)) (hU₀ (hmem b hb.1 hb.2))
      (((hss a).1 ha.1).trans ((hss b).1 hb.1).symm)
  have hcount : ((List.ofFn Q : Multiset H.Surface).filter (· ∈ N₀)).card ≤ 1 := by
    rw [hsv, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
    exact hone
  have htwo : ({i, j} : Finset (Fin H.genus)).card ≤
      (Finset.univ.filter fun l => Q l ∈ N₀).card := Finset.card_le_card fun l hl => by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · simp [hQi]
    · simp [Finset.mem_singleton.1 hl, hQj]
  rw [Finset.card_pair hj.symm] at htwo
  have heq : ((List.ofFn Q : Multiset H.Surface).filter (· ∈ N₀)).card =
      (Finset.univ.filter fun l => Q l ∈ N₀).card := by
    rw [← Fin.univ_val_map, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
    rfl
  omega

/-- **The single point of a curve.** If exactly one entry over a point of the disc, counted with
multiplicity, is in an open set, exactly one point of the curve over it has its value there. -/
theorem existsUnique_preimage (hs : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {N : Set H.Surface}
    {Q : Fin H.genus → H.Surface} {i : Fin H.genus}
    (hQ : SymmetricProductSpace.mk Q = fibreValues H w ζ) (hi : ∀ j, Q j ∈ N ↔ j = i) :
    ∃! q, StripCover.completion v Pm Pp q = ζ ∧ u q ∈ N := by
  classical
  have := hs.source.1
  have := hs.source.2
  set f := StripCover.completion v Pm Pp
  have hfib : ∀ q, f q = ζ → u q ∈ N → u q = Q i := fun q hq hN => by
    obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1
      (hQ ▸ (hs.mem_fibreValues_iff hw hζ (u q)).2 ⟨q, hq, rfl⟩)
    rw [← hj, (hi j).1 (hj ▸ hN)]
  obtain ⟨q, hq, hqu⟩ := (hs.mem_fibreValues_iff hw hζ (Q i)).1
    (hQ ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩)
  refine ⟨q, ⟨hq, hqu.symm ▸ (hi i).2 rfl⟩, fun r ⟨hr, hrN⟩ => ?_⟩
  by_contra hrq
  have hru : u r = Q i := hfib r hr hrN
  -- two points with one value need two entries
  obtain ⟨N', -, hN'o, hiN', hev⟩ := SymmetricProductSpace.eventually_existsUnique_mem (i := i)
    (P := Q) (N := univ) (fun j hj e => hj ((hi j).1 (e ▸ (hi i).2 rfl))) univ_mem
  rw [hQ] at hev
  obtain ⟨hf, hnc, -, -⟩ := hs.exists_fibre_count
  have hpair : ({r, q} : Set X).Finite := toFinite _
  obtain ⟨O, hO, hOd⟩ := hpair.t2_separation
  have hnear : ∀ p ∈ ({r, q} : Set X), ∀ᶠ ζ' in 𝓝 ζ, ‖ζ'‖ ≤ 1 → ζ' ≠ ζ →
      ∃ p' ∈ O p, u p' ∈ N' ∧ f p' = ζ' := by
    intro p hp
    obtain ⟨hpf, hpu⟩ : f p = ζ ∧ u p = Q i := by
      rcases hp with rfl | rfl
      · exact ⟨hr, hru⟩
      · exact ⟨hq, hqu⟩
    obtain ⟨m, hm, hspec⟩ := hf.exists_local_fibres hnc p
    obtain ⟨U, hU, -, -, -, -, hev'⟩ := hspec (O p ∩ u ⁻¹' N')
      (inter_mem ((hO p).2.mem_nhds (hO p).1)
        (hs.continuous.1.continuousAt.preimage_mem_nhds (hN'o.mem_nhds (hpu ▸ hiN'))))
    rw [show StripCover.completion v Pm Pp p = ζ from hpf] at hev'
    filter_upwards [hev'] with ζ' hζ' h1 h2
    obtain ⟨p', hp', hpe⟩ := nonempty_of_ncard_ne_zero ((hζ' h1 h2).1.trans_ne hm.ne')
    exact ⟨p', (hU hp').1, (hU hp').2, hpe⟩
  obtain ⟨B, hB, hBs⟩ := hw.exists_fibreValues_eq hs
  have hev₂ : ∀ᶠ ζ' in 𝓝[closedBall (0 : ℂ) 1] ζ, (∃ Q', SymmetricProductSpace.mk Q' =
      fibreValues H w ζ' ∧ ∀ j, Q' j ∈ N' ↔ j = i) ∧
        ∀ p ∈ ({r, q} : Set X), ‖ζ'‖ ≤ 1 → ζ' ≠ ζ → ∃ p' ∈ O p, u p' ∈ N' ∧ f p' = ζ' :=
    ((continuousOn_fibreValues (H := H) (w := w) ζ (by simpa using hζ)).tendsto.eventually
      hev).and (eventually_nhdsWithin_of_eventually_nhds ((eventually_all_finite hpair).2 hnear))
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev₂
  obtain ⟨ζ', hζ', hζB⟩ : ((interior V ∩ ball (0 : ℂ) 1) \ insert ζ B).Nonempty := by
    have hne' : (interior V ∩ ball (0 : ℂ) 1).Nonempty := by
      refine mem_closure_iff.1 ?_ (interior V) isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
      rw [closure_ball (0 : ℂ) one_ne_zero]
      simpa using hζ
    obtain ⟨ζ', h1, h2⟩ := (Set.Countable.dense_compl ℂ (hB.insert ζ).countable).inter_open_nonempty
      _ (isOpen_interior.inter isOpen_ball) hne'
    exact ⟨ζ', h1, h2⟩
  obtain ⟨⟨Q', hQ', hQi⟩, hpts⟩ :=
    hVsub ⟨interior_subset hζ'.1, ball_subset_closedBall hζ'.2⟩
  have hle : ‖ζ'‖ ≤ 1 := (mem_ball_zero_iff.1 hζ'.2).le
  have hne : ζ' ≠ ζ := fun e => hζB (.inl e)
  obtain ⟨r', hrO, hrN', hrf⟩ := hpts r (.inl rfl) hle hne
  obtain ⟨q', hqO, hqN', hqf⟩ := hpts q (.inr rfl) hle hne
  obtain ⟨s, hss, hsv⟩ := hBs ζ' (by simpa using hζ'.2) fun hb => hζB (.inr hb)
  rw [← hQ', SymmetricProductSpace.points_mk] at hsv
  have htwo : 1 < (s.filter fun p => u p ∈ N').card := by
    refine Finset.one_lt_card.2 ⟨r', Finset.mem_filter.2 ⟨(hss r').2 hrf, hrN'⟩, q',
      Finset.mem_filter.2 ⟨(hss q').2 hqf, hqN'⟩, fun e => ?_⟩
    exact disjoint_left.1 (hOd (.inl rfl) (.inr rfl) hrq) hrO (e ▸ hqO)
  have hone : ((List.ofFn Q' : Multiset H.Surface).filter (· ∈ N')).card = 1 := by
    rw [← Fin.univ_val_map, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val]
    exact Finset.card_eq_one.2 ⟨i, Finset.ext fun j => by simp [hQi j]⟩
  rw [hsv, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val] at hone
  exact htwo.ne' hone

end BorderedFloer.Strips
