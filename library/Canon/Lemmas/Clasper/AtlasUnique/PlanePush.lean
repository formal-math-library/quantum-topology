/-
Making two atlases agree in the plane of the surface under the tubes.
-/
import Canon.Lemmas.Clasper.AtlasUnique.ChordPush

/-!
# Straightening in the plane of the surface

Two aligned atlases which agree in the plane of the surface near the middle parts of the chords
are carried, by a push inside the set covered by the first, to agree in that plane near the parts
over which the standard tubes lie.  The push is made of one straightening on every piece and one
on every band.

## Main results

* `Clasper.IsAtlas.exists_push_planes`: the straightening.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Clasper

/-- The inverse of the band coordinates at height `0`. -/
def bandUnline (k : Fin 3) (z : ℂ) : ℂ := conj (slotDir k) * z - 13 / 5

/-- Band coordinates of a point of the plane give the point back. -/
theorem bandLine_bandUnline (k : Fin 3) (z : ℂ) : bandLine k (bandUnline k z) = z := by
  simp [bandLine, bandUnline, ← mul_assoc, Complex.mul_conj', norm_slotDir]

/-- The band coordinates of a point given in band coordinates. -/
theorem bandUnline_bandLine (k : Fin 3) (z : ℂ) : bandUnline k (bandLine k z) = z :=
  bandLine_injective k (bandLine_bandUnline k _)

/-- Band coordinates depend continuously on the point. -/
theorem continuous_bandUnline (k : Fin 3) : Continuous (bandUnline k) :=
  (continuous_const.mul continuous_id).sub continuous_const

/-- A point depends continuously on its band coordinates. -/
theorem continuous_bandLine (k : Fin 3) : Continuous (bandLine k) :=
  continuous_const.mul (continuous_id.add continuous_const)

/-- A symmetry of the band keeps height `0`. -/
theorem bandSwap_zero (t : Bool) (w : ℂ) : bandSwap t (0, w) = (0, (bandSwap t (0, w)).2) := by
  cases t <;> simp [bandSwap]

/-- The symmetries of the band keep the part of the rings over it. -/
theorem bandSwap_mem_bandRings (t : Bool) {w : ℂ} (hw : w ∈ bandRings) :
    (bandSwap t (0, w)).2 ∈ bandRings := by
  obtain ⟨hb, hr⟩ := hw
  refine ⟨by cases t <;> simpa [bandSwap, bandPlane] using hb, ?_⟩
  have hconj : ∀ z ∈ ringPlane, conj z ∈ ringPlane := fun z hz => by
    have e : conj z - 1 = conj (z - 1) := by simp
    simpa only [ringPlane, mem_ofPred_eq, e, Complex.norm_conj] using hz
  have h135 : conj (13 / 5 : ℂ) = 13 / 5 := by rw [map_div₀, Complex.conj_ofNat, Complex.conj_ofNat]
  cases t
  · rcases hr with h | h
    · exact Or.inr (by simpa [bandSwap] using h)
    · exact Or.inl (by simpa [bandSwap] using h)
  · rcases hr with h | h
    · exact Or.inr (by simpa [bandSwap, h135] using hconj _ h)
    · exact Or.inl (by simpa [bandSwap, h135] using hconj _ h)

variable {nl nd nn : ℕ}

/-- The points of the plane under the tubes at a constituent. -/
theorem tubePlane_cases {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {ζ : ℂ} (hζ : ζ ∈ tubePlane c) :
    (ζ ∈ interior discPlane ∧ 95 / 100 ≤ ‖ζ‖) ∨
      ∃ x, endConstituent x = c ∧ ∃ w ∈ bandRings, ζ = bandLine (endSlot x) w := by
  obtain ⟨⟨x, hx⟩, hζ⟩ := mem_iUnion.1 hζ
  rcases hζ with ⟨z, ⟨hz, hz2⟩, rfl⟩ | ⟨w, hw, rfl⟩
  · obtain ⟨n1, n2, c1, c2, c3⟩ := ring_inner_coords hz hz2 (endSlot x)
    rcases lt_or_eq_of_le (show z.re ≤ 2 from hz2) with hlt | heq
    · refine Or.inl ⟨?_, n2⟩
      rw [interior_discPlane]
      refine ⟨n1.trans_lt (by norm_num), fun j => ?_⟩
      rcases eq_or_ne j (endSlot x) with rfl | hj
      · rw [c1]; exact hlt
      · exact (c2 j hj).trans_lt (by norm_num)
    · refine Or.inr ⟨x, hx, z - 13 / 5, ⟨⟨?_, ?_⟩, Or.inl (by simpa using hz)⟩, by simp [bandLine]⟩
      · simp [heq]; norm_num
      · simpa using (c3 heq).trans (by norm_num)
  · exact Or.inr ⟨x, hx, w, hw, rfl⟩

/-- The points of the plane under the tubes in the disc, band side. -/
theorem tubePlane_chord {k : Fin 3} {w : ℂ} (hw : w ∈ bandRings)
    (hd : bandLine k w ∈ discPlane) : w ∈ chordSegment := by
  have h := hd.2 k
  rw [slotCoord_bandLine] at h
  have h1 := (abs_le.1 hw.1.1).1
  have hre : w.re = -(3 / 5) := by linarith
  have hfr : w ∈ frontier bandPlane := by
    rw [isCompact_bandPlane.isClosed.frontier_eq, interior_bandPlane]
    exact ⟨hw.1, fun hi => by
      have := hi.1
      rw [hre] at this
      norm_num at this⟩
  exact ⟨hre, (bandRings_frontier hw hfr).2⟩

/-- The points under the tubes in the disc stay away from the hole. -/
theorem le_norm_of_mem_tubePlane {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {ζ : ℂ} (hζ : ζ ∈ tubePlane c)
    (hd : ζ ∈ discPlane) : 95 / 100 ≤ ‖ζ‖ := by
  rcases tubePlane_cases hζ with ⟨-, h⟩ | ⟨x, -, w, hw, rfl⟩
  · exact h
  · refine le_trans ?_ ((le_abs_self _).trans (abs_slotCoord_le (endSlot x) _))
    rw [slotCoord_bandLine, (tubePlane_chord hw hd).1]
    norm_num

/-- A product of a short interval with the open piece lies in the core. -/
theorem mk_mem_coreDomain_of_mem_interior {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {a : ℝ}
    (ha : a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) {z : ℂ} (hz : z ∈ interior discPlane \ holePlane c) :
    ((a, z) : ℝ × ℂ) ∈ coreDomain c := by
  have hd : z ∈ discPlane := interior_subset hz.1
  have hn : |a| < 1 ∧ ‖z‖ < 3 :=
    ⟨abs_lt.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩, hd.1.trans_lt (by norm_num)⟩
  refine ⟨?_, fun k => (hd.2 k).trans_lt (by norm_num)⟩
  rcases c with l | d | v
  · refine ⟨Or.inl hn, ?_⟩
    have h2 : ¬‖z‖ ≤ 1 / 2 := fun h => hz.2 (mem_closedBall_zero_iff.2 h)
    show 2 / 5 < ‖z‖
    linarith [not_le.1 h2]
  all_goals exact Or.inl hn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {γ γ' : Set M}
  {ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

omit [TopologicalSpace M] in
/-- The straightening on one piece. -/
theorem exists_discFamily (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (hal : Aligned χ χ' c)
    (hmid : ∀ x, ∀ᶠ z in 𝓝ˢ chordSegment, bandChart χ x (0, z) = bandChart χ' x (0, z)) :
    ∃ X : ℝ → ℂ → ℂ, IsSupportedFamily (interior discPlane \ holePlane c) X ∧
      ∀ᶠ z in 𝓝ˢ (tubePlane c ∩ discPlane),
        z ∈ piecePlane c → χ c (0, X 1 z) = χ' c (0, z) := by
  obtain ⟨U, φ, hU, hAU, hφ, hinj, hdet, -, hint, hfr, heq, huniq, hfix⟩ := hal
  have hPZ : tubePlane c ∩ discPlane ∩ frontier discShape.carrier ⊆ interior {z | φ z = z} := by
    rintro ζ ⟨⟨hζ, hd⟩, hfrζ⟩
    obtain ⟨x, hx, w, hw, rfl⟩ : ∃ x, endConstituent x = c ∧ ∃ w ∈ bandRings,
        ζ = bandLine (endSlot x) w :=
      (tubePlane_cases hζ).resolve_left fun h' => hfrζ.2 h'.1
    have hseg := tubePlane_chord hw hd
    have hA : bandLine (endSlot x) w ∈ piecePlane c :=
      frontier_discPlane_subset_piecePlane c hfrζ
    have hcore : ∀ᶠ z in 𝓝 (bandLine (endSlot x) w), ((0 : ℝ), z) ∈ coreDomain c :=
      ((isOpen_coreDomain c).preimage (by fun_prop)).mem_nhds (mk_zero_mem_coreDomain hA)
    have hev : ∀ᶠ z in 𝓝 (bandLine (endSlot x) w),
        bandChart χ x (0, bandUnline (endSlot x) z) =
          bandChart χ' x (0, bandUnline (endSlot x) z) := by
      refine ((continuous_bandUnline _).tendsto _).eventually
        (p := fun v => bandChart χ x (0, v) = bandChart χ' x (0, v)) ?_
      rw [bandUnline_bandLine]
      exact nhds_le_nhdsSet hseg (hmid x)
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hev, hcore, hU.mem_nhds (hAU hA)] with z he hz hzU
    refine huniq z hzU (0, z) hz ?_
    simp only [bandChart, slotRot_bandShift_zero, bandLine_bandUnline, hx] at he
    exact he
  have hheight : ∀ i, ∀ t ∈ Icc (discShape.lo i) (discShape.hi i), 1 / 2 <
      discShape.height i t := by
    intro i t ht
    change 1 / 2 < discHeight i t
    unfold discHeight
    cases hi : discIsArc i
    · norm_num
    · have : |t| ≤ arcEnd := abs_le.2 (by simpa [discShape, discEnd, hi] using ht)
      simp only [if_true]
      linarith [arcHeight_lb this]
  have hcarrier : ∀ y ∈ discShape.carrier \ holePlane c, y ∈ piecePlane c := by
    intro y hy
    rcases c with l | d | v
    · exact ⟨hy.1, fun hb => hy.2 (ball_subset_closedBall hb)⟩
    all_goals exact hy.1
  obtain ⟨X, hX, hev⟩ := discShape.exists_supportedFamily_straighten hU (isClosed_holePlane c)
    (holePlane_subset c) hheight hφ hinj hdet (fun y hy => hAU (hcarrier y hy)) hfr hint
    (hfix 0).1 (hfix 0).2 isOpen_interior (fun y hy => interior_subset (s := {z | φ z = z}) hy)
    ((isCompact_tubePlane c).inter_right isCompact_discPlane.isClosed) inter_subset_right hPZ
    (b := 1 / 4) (c := 19 / 58) (by norm_num) (by norm_num) (by norm_num)
    (fun y hy => (gauge_discPlane_le y).trans
      (by linarith [mem_closedBall_zero_iff.1 (holePlane_subset c hy)]))
    (fun y hy => le_trans
      (by linarith [le_norm_of_mem_tubePlane hy.1 hy.2]) (le_gauge_discPlane y))
  refine ⟨X, hX, hev.mono fun z hz hzA => ?_⟩
  rw [hz]
  exact heq z hzA

/-- The straightening on one band. -/
theorem IsAtlas.exists_bandFamily (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends twist χ')
    {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hne : x ≠ y) (hxy : (ends x).1 = (ends y).1)
    (hal : Aligned χ χ' (endConstituent x))
    (hmid : ∀ x, ∀ᶠ z in 𝓝ˢ chordSegment, bandChart χ x (0, z) = bandChart χ' x (0, z)) :
    ∃ X : ℝ → ℂ → ℂ, IsSupportedFamily (interior bandPlane) X ∧
      ∀ᶠ z in 𝓝ˢ bandRings,
        z ∈ bandPlane → bandChart χ x (0, X 1 z) = bandChart χ' x (0, z) := by
  obtain ⟨U, φ, hU, hBU, hφ, hinj, hdet, hB, hBi, hBf, heq, huniq⟩ :=
    h.exists_bandTransition_of_aligned h' x hal
  -- the transition is the identity near the middles of both ends
  have hnear : ∀ w ∈ bandPlane, |w.im| ≤ 19 / 10 → |w.re| = 3 / 5 →
      w ∈ interior {z | φ z = z} := by
    intro w hw him hre
    have hbox : ∀ᶠ z in 𝓝 w, ((0 : ℝ), z) ∈ bandBox :=
      (isOpen_bandBox.preimage (by fun_prop)).mem_nhds (mem_bandBox_of_mem_bandPlane hw)
    refine mem_interior_iff_mem_nhds.2 ?_
    rcases abs_choice w.re with e | e <;> rw [e] at hre
    · -- the far end is the near one seen from the other place
      have hseg : (bandSwap (twist (ends x).1) (0, w)).2 ∈ chordSegment :=
        ⟨by rw [bandSwap_re]; simp only; linarith,
          by cases twist (ends x).1 <;> simpa [bandSwap] using him⟩
      have hc : Continuous fun z : ℂ => (bandSwap (twist (ends x).1) (0, z)).2 := by
        cases twist (ends x).1
        · simpa [bandSwap] using continuous_neg
        · exact (Complex.continuous_conj.neg : Continuous fun z : ℂ => -conj z)
      filter_upwards [(hc.tendsto w).eventually (nhds_le_nhdsSet hseg (hmid y)), hbox,
        hU.mem_nhds (hBU hw)] with z he hz hzU
      refine huniq z hzU (0, z) hz ?_
      rw [h.bandChart_bandSwap hne hxy hz, h'.bandChart_bandSwap hne hxy hz, bandSwap_zero]
      exact he
    · have hseg : w ∈ chordSegment := ⟨by linarith, him⟩
      filter_upwards [nhds_le_nhdsSet hseg (hmid x), hbox, hU.mem_nhds (hBU hw)] with z he hz hzU
      exact huniq z hzU (0, z) hz he
  have hfrU : frontier bandShape.carrier ⊆ U :=
    isCompact_bandPlane.isClosed.frontier_subset.trans hBU
  have hfr : MapsTo φ (frontier bandShape.carrier) (frontier bandShape.carrier) :=
    fun z hz => hBf.le (mem_image_of_mem φ hz)
  -- the near end goes to itself
  have hpt : bandShape.pt 2 0 = ⟨-(3 / 5), 0⟩ := by
    apply Complex.ext <;> simp [CapDomain.pt, bandShape, bandDir, bandHeight]
  have h0 : (0 : ℝ) ∈ Ioo (bandShape.lo 2) (bandShape.hi 2) := by
    simp [bandShape, bandEnd]
  have hcap : ∀ t ∈ Icc (bandShape.lo 2) (bandShape.hi 2),
      φ (bandShape.pt 2 t) ∈ bandShape.cap 2 := by
    obtain ⟨j, hj⟩ := bandShape.exists_map_cap hU hfrU hφ hinj hdet hfr 2
    have h2 := hj 0 (Ioo_subset_Icc_self h0)
    have hid : φ (bandShape.pt 2 0) = bandShape.pt 2 0 := interior_subset (s := {z | φ z = z})
      (hnear (bandShape.pt 2 0) (isCompact_bandPlane.isClosed.frontier_subset
        (bandShape.pt_mem_frontier 2 (Ioo_subset_Icc_self h0))) (by rw [hpt]; norm_num)
        (by rw [hpt]; norm_num))
    rw [hid] at h2
    by_cases hj2 : j = 2
    · exact hj2 ▸ hj
    · exact absurd h2 (bandShape.disjoint 2 j hj2 0 h0)
  have hcorner := bandShape.fix_flat hU hfrU hφ hdet hfr (i := 2) (g := 3 / 5) (by norm_num)
    (fun t _ => by simp [bandShape, bandHeight]) hcap fun t ht => by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
      have hp : s • bandShape.pt 2 t ∈ bandPlane :=
        bandShape.convex.smul_mem_of_zero_mem (interior_subset bandShape.zero_mem)
          (isCompact_bandPlane.isClosed.frontier_subset
            (bandShape.pt_mem_frontier 2 (Ioo_subset_Icc_self ht))) ⟨hs.1.le, hs.2.le⟩
      have h3 := (abs_le.1 (hB.le (mem_image_of_mem φ hp)).1).1
      simp [CapDomain.across, bandShape, bandDir] at h3 ⊢
      linarith
  have hheight : ∀ i, ∀ t ∈ Icc (bandShape.lo i) (bandShape.hi i), 0 < bandShape.height i t := by
    intro i t _
    fin_cases i <;> norm_num [bandShape, bandHeight]
  have hgauge : ∀ z ∈ bandRings, 35 / 300 ≤ gauge bandShape.carrier z := by
    intro z hz
    have hn : 35 / 100 ≤ ‖z‖ := by
      rcases hz.2 with hr | hr
      · have h1 := hr.1
        rw [show z + 13 / 5 - 1 = z + 8 / 5 by ring] at h1
        have := norm_add_le z ((8 : ℂ) / 5)
        norm_num at this
        linarith
      · have h1 := hr.1
        rw [show -z + 13 / 5 - 1 = -z + 8 / 5 by ring] at h1
        have := norm_add_le (-z) ((8 : ℂ) / 5)
        norm_num at this
        linarith
    have hg : ‖z‖ / 3 ≤ gauge bandPlane z := le_gauge_of_subset_closedBall
      (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 bandShape.zero_mem)) (by norm_num)
      fun w hw => by
        rw [mem_closedBall_zero_iff]
        linarith [Complex.norm_le_abs_re_add_abs_im w, hw.1, hw.2]
    exact le_trans (by linarith) hg
  obtain ⟨X, hX, hev⟩ := bandShape.exists_supportedFamily_straighten hU isClosed_empty
    (r₀ := 0) (empty_subset _) hheight hφ hinj hdet (sdiff_subset.trans hBU) hfr
    (by simpa [bandShape] using hBi) hcorner.1 hcorner.2 isOpen_interior
    (fun z hz => interior_subset (s := {z | φ z = z}) hz)
    isCompact_bandRings inter_subset_left
    (fun z hz => hnear z hz.1.1 (bandRings_frontier hz.1 hz.2).2 (bandRings_frontier hz.1 hz.2).1)
    (b := 0) (c := 35 / 300) le_rfl (by norm_num) (by norm_num) (fun z hz => hz.elim) hgauge
  refine ⟨X, by simpa [bandShape] using hX, hev.mono fun z hz hzB => ?_⟩
  rw [hz]
  exact heq z hzB

variable [T2Space M]

/-- **Straightening in the plane of the surface.** -/
theorem IsAtlas.exists_push_planes (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends twist χ') (hal : ∀ c, Aligned χ χ' c)
    (hmid : ∀ x, ∀ᶠ z in 𝓝ˢ chordSegment, bandChart χ x (0, z) = bandChart χ' x (0, z)) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, Manifold.IsPush o (⋃ c, χ c '' chartDomain c) Φ ∧
      ∀ c, ∀ᶠ z in 𝓝ˢ (tubePlane c), Φ (χ c (0, z)) = χ' c (0, z) := by
  let J : Set ℝ := Ioo (-(1 / 2)) (1 / 2)
  have hJ0 : (0 : ℝ) ∈ J := ⟨by norm_num, by norm_num⟩
  let xe : Fin ne → Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 := fun e => ends.symm (e, false)
  have hxe : ∀ e, (ends (xe e)).1 = e := fun e => by simp [xe]
  have hye : ∀ e, (ends (ends.symm (e, true))).1 = e := fun e => by simp
  have hxy : ∀ e, xe e ≠ ends.symm (e, true) := fun e hh =>
    Bool.false_ne_true (congrArg Prod.snd (ends.symm.injective hh))
  choose X hX hXev using fun c => exists_discFamily c (hal c) hmid
  choose Y hY hYev using fun e =>
    h.exists_bandFamily h' (hxy e) ((hxe e).trans (hye e).symm) (hal _) hmid
  choose Ξ hΞ hΞ1 hΞ0 _hΞr using fun c => (hX c).exists_lift (isOpen_Ioo : IsOpen J) hJ0
  choose Υ hΥ hΥ1 hΥ0 _hΥr using fun e => (hY e).exists_lift (isOpen_Ioo : IsOpen J) hJ0
  let Wc : Fin nl ⊕ Fin nd ⊕ Fin nn → Set (ℝ × ℂ) := fun c =>
    J ×ˢ (interior discPlane \ holePlane c)
  have hWc : ∀ c, Wc c ⊆ coreDomain c := fun c p hp =>
    mk_mem_coreDomain_of_mem_interior (a := p.1) hp.1 hp.2
  have hWe : J ×ˢ interior bandPlane ⊆ bandBox := fun b hb => by
    obtain ⟨b1, b2⟩ := mem_bandBox_of_mem_bandPlane (interior_subset hb.2) |>.2
    exact ⟨abs_lt.2 ⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩, b1, b2⟩
  choose Φ hΦ hΦq using fun c => (hΞ c).exists_isPush Manifold3.stdOrientationRealComplex
    (isOpen_Ioo.prod (isOpen_interior.sdiff (isClosed_holePlane c)))
    ((h.1 c).mono ((hWc c).trans (coreDomain_subset c)))
    (fun p hp => (h.2.1 c p (coreDomain_subset c (hWc c hp))).2)
    ((h.injOn_coreDomain c).mono (hWc c))
  choose Λ hΛ hΛq using fun e => (hΥ e).exists_isPush Manifold3.stdOrientationRealComplex
    (isOpen_Ioo.prod isOpen_interior) ((h.contMDiffOn_bandChart (xe e)).mono hWe)
    (fun b hb => h.preservesAt_bandChart (xe e) (hWe hb)) ((h.injOn_bandChart (xe e)).mono hWe)
  let S : (Fin nl ⊕ Fin nd ⊕ Fin nn) ⊕ Fin ne → Set M :=
    Sum.elim (fun c => χ c '' Wc c) fun e => bandChart χ (xe e) '' (J ×ˢ interior bandPlane)
  have hΦΛ : ∀ i, Manifold.IsPush o (S i) (Sum.elim Φ Λ i) := by
    rintro (c | e)
    exacts [hΦ c, hΛ e]
  -- a point of a band is not inside a piece, and conversely
  have hsep : ∀ c p, p ∈ Wc c → ∀ x b, b ∈ bandBox → -(3 / 5) ≤ b.2.re → b.2.re ≤ 3 / 5 →
      χ c p ≠ bandChart χ x b := by
    intro c p hp x b hb h1 h2 he
    have hlt : ∀ k, slotCoord k p.2 < 2 := fun k => by
      have := hp.2.1
      rw [interior_discPlane] at this
      exact this.2 k
    rcases h.chart_eq_bandChart x hb (coreDomain_subset c (hWc c hp)) he with
      ⟨-, e⟩ | ⟨y, -, -, -, e⟩
    · have := hlt (endSlot x)
      rw [e, slotCoord_slotRot_bandShift] at this
      linarith
    · have := hlt (endSlot y)
      rw [e, slotCoord_slotRot_bandShift, bandSwap_re] at this
      linarith
  have hint : ∀ b : ℝ × ℂ, b.2 ∈ interior bandPlane → |b.2.re| < 3 / 5 := fun b hb => by
    rw [interior_bandPlane] at hb
    exact hb.1
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rcases i with c | e <;> rcases j with c' | e' <;> rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    · exact hij (congrArg Sum.inl (h.core_eq (hWc c' hp') (hWc c hp) he).1.symm)
    · obtain ⟨a1, a2⟩ := abs_lt.1 (hint p' hp'.2)
      exact hsep c p hp _ p' (hWe hp') a1.le a2.le he.symm
    · obtain ⟨a1, a2⟩ := abs_lt.1 (hint p hp.2)
      exact hsep c' p' hp' _ p (hWe hp) a1.le a2.le he
    · rcases h.bandChart_eq_bandChart (hWe hp) (hWe hp') he with ⟨e1, -⟩ | ⟨-, e1, -⟩
      · exact hij (congrArg Sum.inr (by rw [← hxe e, ← hxe e', e1]))
      · rw [hxe, hxe] at e1
        exact hij (congrArg Sum.inr e1.symm)
  obtain ⟨Ψ, hΨ, hΨS, hΨid⟩ := Manifold.exists_isPush_pieces hΦΛ hdisj
  refine ⟨Ψ, hΨ.mono (iUnion_subset ?_), ?_⟩
  · rintro (c | e) _ ⟨p, hp, rfl⟩
    · exact mem_iUnion.2 ⟨c, mem_image_of_mem _ (coreDomain_subset c (hWc c hp))⟩
    · exact mem_iUnion.2
        ⟨_, mem_image_of_mem _ (slotRot_bandShift_mem_chartDomain _ (hWe hp))⟩
  have hΨc : ∀ c, ∀ z ∈ interior discPlane \ holePlane c, Ψ (χ c (0, z)) = χ c (0, X c 1 z) :=
    fun c z hz => by
      rw [hΨS (Sum.inl c) _ (mem_image_of_mem _ ⟨hJ0, hz⟩)]
      exact (hΦq c (0, z) ⟨hJ0, hz⟩).trans (by rw [hΞ0])
  have hΨe : ∀ e, ∀ z ∈ interior bandPlane,
      Ψ (bandChart χ (xe e) (0, z)) = bandChart χ (xe e) (0, Y e 1 z) := fun e z hz => by
    rw [hΨS (Sum.inr e) _ (mem_image_of_mem _ ⟨hJ0, hz⟩)]
    exact (hΛq e (0, z) ⟨hJ0, hz⟩).trans (by rw [hΥ0])
  -- the symmetries of the bands
  have hswapc : ∀ t : Bool, Continuous fun z : ℂ => (bandSwap t (0, z)).2 := fun t => by
    cases t
    · simpa [bandSwap] using continuous_neg
    · exact (Complex.continuous_conj.neg : Continuous fun z : ℂ => -conj z)
  have hbox : ∀ w ∈ bandPlane, ∀ᶠ z in 𝓝 w, ((0 : ℝ), z) ∈ bandBox := fun w hw =>
    (isOpen_bandBox.preimage (by fun_prop)).mem_nhds (mem_bandBox_of_mem_bandPlane hw)
  -- inside the bands
  have hE : ∀ x, ∀ w ∈ bandRings, ∀ᶠ v in 𝓝 w, v ∈ interior bandPlane →
      Ψ (bandChart χ x (0, v)) = bandChart χ' x (0, v) := by
    intro x w hw
    obtain ⟨e, b, hx⟩ : ∃ e b, ends x = (e, b) := ⟨_, _, rfl⟩
    have hxs : x = ends.symm (e, b) := by rw [← hx, Equiv.symm_apply_apply]
    cases b with
    | false =>
      filter_upwards [nhds_le_nhdsSet hw (hYev e)] with v hv hvi
      rw [show x = xe e from hxs, hΨe e v hvi]
      exact hv (interior_subset hvi)
    | true =>
      have hne : x ≠ xe e := fun hh => hxy e (hh.symm.trans hxs)
      have he : (ends x).1 = (ends (xe e)).1 := by rw [hxe, hx]
      filter_upwards [((hswapc (twist e)).tendsto w).eventually
        (nhds_le_nhdsSet (bandSwap_mem_bandRings (twist e) hw) (hYev e))] with v hv hvi
      have hvb := mem_bandBox_of_mem_bandPlane (interior_subset hvi)
      have hi : (bandSwap (twist e) (0, v)).2 ∈ interior bandPlane := by
        rw [interior_bandPlane] at hvi ⊢
        cases twist e <;> simpa [bandSwap] using hvi
      rw [h.bandChart_bandSwap hne he hvb, h'.bandChart_bandSwap hne he hvb,
        show (ends x).1 = e by rw [hx], bandSwap_zero, hΨe e _ hi]
      exact hv (interior_subset hi)
  -- around the chords
  have hC : ∀ x, ∀ w ∈ bandRings, w.re = -(3 / 5) →
      ∀ᶠ v in 𝓝 w, Ψ (bandChart χ x (0, v)) = bandChart χ' x (0, v) := by
    intro x w hw hre
    obtain ⟨c, hc⟩ : ∃ c, endConstituent x = c := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, endSlot x = k := ⟨_, rfl⟩
    have hfr : w ∈ frontier bandPlane := by
      rw [isCompact_bandPlane.isClosed.frontier_eq, interior_bandPlane]
      exact ⟨hw.1, fun hi => by
        have := hi.1
        rw [hre] at this
        norm_num at this⟩
    have him := (bandRings_frontier hw hfr).2
    have hseg : w ∈ chordSegment := ⟨hre, him⟩
    have hw' : w = (⟨-(3 / 5), w.im⟩ : ℂ) := Complex.ext hre rfl
    obtain ⟨l0, l1, l2⟩ := bandLine_chord k (t := w.im) (him.trans_lt (by norm_num))
    rw [← hw'] at l0 l1 l2
    have hP : bandLine k w ∈ tubePlane c ∩ discPlane :=
      ⟨mem_iUnion.2 ⟨⟨x, hc⟩, Or.inr ⟨w, hw, by rw [← hk]; rfl⟩⟩,
        piecePlane_subset c (bandLine_mem_piecePlane l0 l1 l2 hre.le)⟩
    have hLc := continuous_bandLine k
    filter_upwards [nhds_le_nhdsSet hseg (hmid x), hE x w hw,
      (hLc.tendsto w).eventually (nhds_le_nhdsSet hP (hXev c)),
      (hLc.norm.tendsto w).eventually (eventually_lt_nhds l0),
      (hLc.norm.tendsto w).eventually (eventually_gt_nhds l1),
      eventually_all.2 fun j : Fin 3 => show ∀ᶠ v in 𝓝 w,
          j ≠ k → slotCoord j (bandLine k v) < 2 from
        if hj : j = k then Eventually.of_forall fun _ hne => absurd hj hne
        else (((slotCoord j).continuous.comp hLc).tendsto w).eventually
          (eventually_lt_nhds (l2 j hj)) |>.mono fun v hv _ => hv,
      (Complex.continuous_im.abs.tendsto w).eventually
        (eventually_lt_nhds (show |w.im| < 21 / 10 from him.trans_lt (by norm_num))),
      (Complex.continuous_re.tendsto w).eventually
        (eventually_lt_nhds (show w.re < 3 / 5 by rw [hre]; norm_num))]
      with v hv hvE hvX h0 h1 h2 hvim hvre
    rcases lt_trichotomy v.re (-(3 / 5)) with hlt | heq | hgt
    · have hi : bandLine k v ∈ interior discPlane \ holePlane c := by
        rw [interior_discPlane]
        refine ⟨⟨h0, fun j => ?_⟩, fun hb => ?_⟩
        · rcases eq_or_ne j k with rfl | hj
          · rw [slotCoord_bandLine]; linarith
          · exact h2 j hj
        · exact (mem_closedBall_zero_iff.1 (holePlane_subset c hb)).not_gt h1
      have e : ∀ χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M,
          bandChart χ x (0, v) = χ c (0, bandLine k v) := fun χ => by rw [← hc, ← hk]; rfl
      rw [e, e, hΨc c _ hi]
      exact hvX (interior_subset (by rw [interior_piecePlane]; exact hi))
    · have hvb : ((0 : ℝ), v) ∈ bandBox :=
        mem_bandBox_of_mem_bandPlane ⟨by rw [heq]; norm_num, hvim.le⟩
      rw [hΨid, hv]
      rintro (c' | e) ⟨p, hp, he⟩
      · exact hsep c' p hp x _ hvb (le_of_eq heq.symm) (by rw [heq]; norm_num) he
      · have hi := hint p hp.2
        rcases h.bandChart_eq_bandChart hvb (hWe hp) he with ⟨-, e1⟩ | ⟨-, -, e1⟩
        · rw [e1] at hi
          simp only [heq] at hi
          norm_num at hi
        · rw [e1, bandSwap_re] at hi
          simp only [heq] at hi
          norm_num at hi
    · refine hvE ?_
      rw [interior_bandPlane]
      exact ⟨abs_lt.2 ⟨hgt, hvre⟩, hvim⟩
  -- all of the band
  have hB : ∀ x, ∀ w ∈ bandRings,
      ∀ᶠ v in 𝓝 w, Ψ (bandChart χ x (0, v)) = bandChart χ' x (0, v) := by
    intro x w hw
    by_cases hi : w ∈ interior bandPlane
    · filter_upwards [hE x w hw, isOpen_interior.mem_nhds hi] with v hv hvi using hv hvi
    have hfr : w ∈ frontier bandPlane := ⟨subset_closure hw.1, hi⟩
    obtain ⟨hre, -⟩ := bandRings_frontier hw hfr
    rcases abs_choice w.re with e | e <;> rw [e] at hre
    · obtain ⟨e', b, hx⟩ : ∃ e b, ends x = (e, b) := ⟨_, _, rfl⟩
      let y := ends.symm (e', !b)
      have hne : x ≠ y := fun hh => by
        have := congrArg (fun z => (ends z).2) hh
        simp [y, hx] at this
      have hxy' : (ends x).1 = (ends y).1 := by simp [y, hx]
      filter_upwards [((hswapc (twist (ends x).1)).tendsto w).eventually
        (hC y _ (bandSwap_mem_bandRings _ hw) (by rw [bandSwap_re]; simp only; linarith)),
        hbox w hw.1] with v hv hvb
      rw [h.bandChart_bandSwap hne hxy' hvb, h'.bandChart_bandSwap hne hxy' hvb, bandSwap_zero]
      exact hv
    · exact hC x w hw (by linarith)
  intro c
  rw [eventually_nhdsSet_iff_forall]
  intro ζ hζ
  rcases tubePlane_cases hζ with ⟨hi, hn⟩ | ⟨x, hx, w, hw, rfl⟩
  · have hh : ζ ∈ interior discPlane \ holePlane c := ⟨hi, fun hb => by
      linarith [mem_closedBall_zero_iff.1 (holePlane_subset c hb)]⟩
    have hP : ζ ∈ tubePlane c ∩ discPlane := ⟨hζ, interior_subset hi⟩
    filter_upwards [nhds_le_nhdsSet hP (hXev c),
      (isOpen_interior.sdiff (isClosed_holePlane c)).mem_nhds hh] with z hz hzi
    rw [hΨc c z hzi]
    exact hz (interior_subset (by rw [interior_piecePlane]; exact hzi))
  · have := ((continuous_bandUnline (endSlot x)).tendsto (bandLine (endSlot x) w)).eventually
      (show ∀ᶠ v in 𝓝 (bandUnline (endSlot x) (bandLine (endSlot x) w)),
          Ψ (bandChart χ x (0, v)) = bandChart χ' x (0, v) by
        rw [bandUnline_bandLine]; exact hB x w hw)
    filter_upwards [this] with z hz
    simpa only [bandChart, slotRot_bandShift_zero, bandLine_bandUnline, hx] using hz

/-- **Straightening in the plane, from aligned atlases.** -/
theorem IsAtlas.exists_push_straight (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends twist χ') (hal : ∀ c, Aligned χ χ' c) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, Manifold.IsPush o (⋃ c, χ c '' chartDomain c) Φ ∧
      ∀ c, ∀ᶠ z in 𝓝ˢ (tubePlane c), Φ (χ c (0, z)) = χ' c (0, z) := by
  obtain ⟨Ψ, hΨ, h₁, hal₁, hmid⟩ := h.exists_push_chords h' hal
  obtain ⟨Φ, hΦ, hev⟩ := h₁.exists_push_planes h' hal₁ hmid
  exact ⟨Ψ.trans Φ, hΨ.trans ((h.map_push hΨ).2 ▸ hΦ), hev⟩

end Clasper
