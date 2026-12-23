/-
The crossings on the boundaries of the two squares at a crossing of a layout.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripEdges
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripGerms
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripRegionSide
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripRegionSquare

/-!
# The corners of the squares are the named crossings

A common point of the two families in the closure of the square at a crossing, or of the square
across its side, lies over the under strand or over the next lower arc on the over strand, so it is
one of the named crossings.

## Main results

* `FloerAnalysis.BDC.StripLayout.exists_sitePoint_of_mem_closure_squareSet`;
* `FloerAnalysis.BDC.StripLayout.exists_sitePoint_of_mem_closure_sideSet`.
-/

open Set Metric Topology Manifold Manifold3 BranchedCover BranchedCover.BridgeModel

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X}
  {s : Fin 2 → C(L.data.upperOff, Y)} {α β : Fin g → Circle → Y} {x : X} {y : Y} {z : ℂ}
  (hc : L.IsStripCircles π root s α β)

include hc

/-- Near the squares the points of the lower circles lie over two lower arcs. -/
theorem lowerArc_of_mem_alpha (hz : z.re ∈ Icc (-(3 / 4)) (23 / 10) ∧
      z.im ∈ Icc (-(9 / 20)) (12 / 25)) (hy : π y = L.stripPoint x z)
    (ha : y ∈ ⋃ a, range (α a)) : z.re = 0 ∨ z.im = 0 ∧ 2 ≤ z.re := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hz
  have hsmall : |z.re| + |z.im| < 5 := by
    rcases abs_cases z.re with h | h <;> rcases abs_cases z.im with h' | h' <;> linarith
  obtain ⟨x', z', e, h'⟩ := hc.alpha_over y ha
  have hz' : z' ∈ strip (L.turn x') (L.num x') := by
    rcases h' with h' | ⟨r, -, -, h'⟩
    exacts [gapDisc_subset_strip h'.1, lowerArc_subset_strip r h']
  obtain ⟨rfl, rfl⟩ :=
    L.place_inj (mem_strip_of_lt hsmall) hz' (equatorPoint_injective (hy.symm.trans e))
  rcases h' with h' | ⟨r, hr, -, h'⟩
  · exact absurd h' (notMem_gapRim ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  cases r with
  | gap => exact absurd rfl hr
  | cross => exact Or.inl (mem_lowerArc_cross.1 h').1
  | hit j side => exact absurd h' (lowerArc_hit_far hsmall)
  | leg k =>
    have h := mem_lowerArc_leg.1 h'
    fin_cases k <;> simp at h <;> first
      | exact Or.inl h.1
      | exact Or.inr ⟨h.1, h.2.1⟩
      | linarith [h.1, h.2.1, h.2.2]

/-- Over the under strand near the squares the crossings are five named ones. -/
theorem exists_sitePoint_axis (hre : z.re = 0) (hv : z.im ∈ Icc (-(9 / 20)) (12 / 25))
    (hy : π y = L.stripPoint x z) (hb : y ∈ ⋃ b, range (β b)) :
    ∃ i : Fin 8, (i < 4 ∨ i = 7) ∧ z = sitePlace i ∧ y = L.sitePoint π s x i := by
  obtain ⟨u, v⟩ := z
  obtain rfl : u = 0 := hre
  replace hv : v ∈ Icc (-(9 / 20)) (12 / 25) := hv
  obtain ⟨v1, v2⟩ := hv
  have hsite : ∀ (i : Fin 8) (r : Fin 2), i ≠ 6 → siteSheet (L.num x) i = r →
      sitePlace i = ⟨0, v⟩ → y = L.onSheet s r x ⟨0, v⟩ → y = L.sitePoint π s x i :=
    fun i r hi hr hp e => by rw [L.sitePoint_of_ne π s hi, hr, hp, e]
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  refine L.notMem_beta_near hc ?_ hy ?_ (fun hr e => ?_) (fun hr e => ?_) hb
  · rw [abs_zero, zero_add]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · intro h
    linarith [(mem_upperArc_south.1 h).2.2]
  · rcases axisPoint_mem_eastRim hr with rfl | rfl
    · exact hcon 0 (by decide) (by simp [sitePlace]) (hsite 0 _ (by decide) rfl rfl e)
    · exact hcon 2 (by decide) (by simp [sitePlace]) (hsite 2 _ (by decide) rfl rfl e)
  · rcases axisPoint_mem_northRim (by linarith) hr with rfl | rfl | rfl
    · exact hcon 3 (by decide) (by simp [sitePlace]) (hsite 3 _ (by decide) rfl rfl e)
    · exact hcon 1 (by decide) (by simp [sitePlace]) (hsite 1 _ (by decide) rfl rfl e)
    · exact hcon 7 (by decide) (by simp [sitePlace]) (hsite 7 _ (by decide) rfl rfl e)

/-- Over the next lower arc on the over strand near the square across the side there are two. -/
theorem exists_sitePoint_leg (him : z.im = 0) (hre : z.re ∈ Icc 2 (23 / 10))
    (hy : π y = L.stripPoint x z) (hb : y ∈ ⋃ b, range (β b)) :
    ∃ i : Fin 8, (i = 4 ∨ i = 5) ∧ z = sitePlace i ∧ y = L.sitePoint π s x i := by
  obtain ⟨u1, u2⟩ := hre
  have hsmall : |z.re| + |z.im| < 5 := by
    rw [him, abs_zero, add_zero]
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  rcases hc.beta_over y hb with ⟨i, -, hi, hyi⟩ | ⟨x', r, z', hr, hz', hπz⟩
  · rw [hy] at hyi
    rcases L.upper_cases (mem_strip_of_lt hsmall) (equatorPoint_injective.mem_set_image.1 hyi) with
      ⟨r, rfl, hr⟩ | ⟨r, -, hr⟩
    · by_cases hs' : r = .south
      · subst hs'
        linarith [(mem_upperArc_south.1 hr).1]
      · exact absurd rfl (hi x r hs')
    · cases r with
      | hit j side =>
        have := le_level (j : ℕ)
        have h0 := (mem_stem_hit.1 hr).1
        rcases across_along_cases (L.turn x) z with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;>
          linarith
      | leg q =>
        have h := mem_stem_leg.1 hr
        fin_cases q <;> simp at h <;> linarith [h.1, h.2.1, h.2.2]
  · obtain ⟨rfl, rfl⟩ := L.place_inj (mem_strip_of_lt hsmall) (upperDisc_subset_strip _ hz'.1)
      (equatorPoint_injective (hy.symm.trans hπz))
    have hzo := L.mem_offSet_of_upperRim hz'
    have he := (hc.beta_rim x r hr z hz' hzo y hy).1 hb
    rw [← L.onSheet_eq s (upperSheet r) hzo] at he
    have hsite : ∀ i : Fin 8, i ≠ 6 → siteSheet (L.num x) i = upperSheet r →
        z = sitePlace i → y = L.sitePoint π s x i := fun i hi hr' hp => by
      rw [L.sitePoint_of_ne π s hi, hr', ← hp, he]
    cases r with
    | south => exact absurd rfl hr
    | west =>
      exact absurd (mem_upperInside_west.2 ⟨⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩) hz'.2
    | mid j => exact (false_of_mem_midRim hz' hsmall).elim
    | east =>
      have hp : z = sitePlace 4 := Complex.ext (by
        show z.re = 11 / 5
        by_contra hne
        obtain ⟨⟨-, h2⟩, -⟩ := mem_upperDisc_east.1 hz'.1
        exact hz'.2 (mem_upperInside_east.2 ⟨⟨by linarith, lt_of_le_of_ne h2 hne⟩,
          by linarith, by linarith⟩)) him
      exact ⟨4, Or.inl rfl, hp, hsite 4 (by decide) rfl hp⟩
    | north =>
      obtain ⟨e1, e2⟩ := bend_of_le (y := z.im) (by linarith)
      have hp : z = sitePlace 5 := Complex.ext (by
        show z.re = 23 / 10
        by_contra hne
        exact hz'.2 (mem_upperInside_north.2 ⟨⟨by rw [e1]; linarith, by
          rw [e2]; exact lt_of_le_of_ne u2 hne⟩, by linarith, by linarith⟩)) him
      exact ⟨5, Or.inr rfl, hp, hsite 5 (by decide) rfl hp⟩

variable (hπ : IsDoubleBranchedCover π L.data.carrier)
  (hs : ∀ i y, π (s i y) = (y : sphere _ _))
include hπ hs

/-- **The crossings on the boundary of the square.** -/
theorem exists_sitePoint_of_mem_closure_squareSet (hy : y ∈ closure (L.squareSet π s x))
    (ha : y ∈ ⋃ a, range (α a)) (hb : y ∈ ⋃ b, range (β b)) :
    ∃ i : Fin 8, i < 4 ∧ y = L.sitePoint π s x i := by
  obtain ⟨z, hz, hπz⟩ := L.exists_mem_closure_of_mem_closure
    (continuous_of_isDoubleBranchedCover hπ) (isBounded_coreBox.subset squareQuad_subset_coreBox)
    (P := L.squareSet π s x) (fun p hp => by
      obtain ⟨a, ha, e, -⟩ := L.exists_mem_of_mem_squareSet hs hp
      exact ⟨a, ha, e⟩) hy
  obtain ⟨h1, h2, h3, h4⟩ : -(3 / 4) ≤ z.re ∧ z.re ≤ 0 ∧ -(9 / 20) ≤ z.im ∧
      40 * (z.im - 2 / 5) ≤ z.re + 3 / 4 := by
    refine closure_minimal (fun w hw => ?_)
      ((isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le (f := fun z : ℂ => 40 * (z.im - 2 / 5)) (g := fun z => z.re + 3 / 4)
              (by fun_prop) (by fun_prop))))) hz
    exact ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
  rcases L.lowerArc_of_mem_alpha hc ⟨⟨h1, by linarith⟩, h3, by linarith⟩ hπz ha with h | ⟨-, h⟩
  · obtain ⟨i, hi, rfl, he⟩ :=
      L.exists_sitePoint_axis hc h ⟨h3, by linarith⟩ hπz hb
    rcases hi with hi | rfl
    · exact ⟨i, hi, he⟩
    · norm_num [sitePlace_values] at h4
  · linarith

variable [T2Space Y] (hne : ∀ y, s 0 y ≠ s 1 y)
  (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y)
include hne hall

/-- **The crossings on the boundary of the square across the side.** -/
theorem exists_sitePoint_of_mem_closure_sideSet (hy : y ∈ closure (L.sideSet π s x))
    (ha : y ∈ ⋃ a, range (α a)) (hb : y ∈ ⋃ b, range (β b)) :
    ∃ i : Fin 8, 2 ≤ i ∧ i < 6 ∧ y = L.sitePoint π s x i := by
  have hcont := continuous_of_isDoubleBranchedCover hπ
  have hsub : L.sideSet π s x ⊆ closure (L.liftSet s (parity (L.num x)) x eastHigh) ∪
      closure (L.liftSet s (parity (L.num x + 1)) x (eastLow (L.turn x) (L.num x))) :=
    union_subset (union_subset_union subset_closure subset_closure) fun w hw => Or.inl hw.2
  rcases closure_minimal hsub (isClosed_closure.union isClosed_closure) hy with h | h
  · obtain ⟨z, hz, hπz⟩ := L.exists_mem_closure_of_mem_closure hcont
      (isBounded_coreBox.subset eastHigh_subset_coreBox)
      (P := L.liftSet s (parity (L.num x)) x eastHigh) (fun p hp => by
        obtain ⟨a, ha', -, e, -⟩ := L.exists_mem_of_mem_liftSet hs eastHigh_subset_coreBox hp
        exact ⟨a, ha', e⟩) h
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ : z ∈ Icc (0 : ℝ) (11 / 5) ×ℂ Icc (0 : ℝ) (7 / 20) :=
      closure_minimal (fun w hw => (mem_eastHigh.1 hw).imp (fun h => Ioo_subset_Icc_self h)
        fun h => Ioo_subset_Icc_self h) (isClosed_Icc.reProdIm isClosed_Icc) hz
    rcases L.lowerArc_of_mem_alpha hc ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      hπz ha with h0 | ⟨h0, h2⟩
    · obtain ⟨i, hi, rfl, he⟩ :=
        L.exists_sitePoint_axis hc h0 ⟨by linarith, by linarith⟩ hπz hb
      refine ⟨i, ?_, ?_, he⟩ <;> revert c3 c4 hi <;> fin_cases i <;>
        norm_num [sitePlace, Fin.lt_def, Fin.le_def, Fin.ext_iff]
    · obtain ⟨i, hi, rfl, he⟩ :=
        L.exists_sitePoint_leg hc h0 ⟨h2, by linarith⟩ hπz hb
      rcases hi with rfl | rfl
      · exact ⟨4, by decide, by decide, he⟩
      · norm_num [sitePlace_values] at c2
  · obtain ⟨z, hz, hπz⟩ := L.exists_mem_closure_of_mem_closure hcont
      (isBounded_coreBox.subset eastLow_subset_coreBox)
      (P := L.liftSet s (parity (L.num x + 1)) x (eastLow (L.turn x) (L.num x))) (fun p hp => by
        obtain ⟨a, ha', -, e, -⟩ := L.exists_mem_of_mem_liftSet hs eastLow_subset_coreBox hp
        exact ⟨a, ha', e⟩) h
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ : z ∈ Icc (0 : ℝ) (23 / 10) ×ℂ Icc (-(9 / 20) : ℝ) 0 :=
      closure_minimal (fun w hw => (mem_eastLow.1 hw).imp (fun h => Ioo_subset_Icc_self h)
        fun h => Ioo_subset_Icc_self h) (isClosed_Icc.reProdIm isClosed_Icc) hz
    have hsheet : ∀ i, i ≠ 6 → y = L.sitePoint π s x i → z = sitePlace i →
        siteSheet (L.num x) i ≠ parity (L.num x) := fun i hi he hp hsh => by
      obtain ⟨r, -, -, hr⟩ :=
        sitePlace_mem_upperRim (e := L.turn x) (n := L.num x) hi
      have hzo : z ∈ L.offSet x := hp ▸ L.mem_offSet_of_upperRim hr
      rw [L.sitePoint_of_ne π s hi, hsh, ← hp] at he
      exact L.onSheet_ne hne hzo (L.num x)
        (he.symm.trans (L.eq_onSheet_of_mem_closure hs hne hall hcont eastLow_subset_coreBox h
          hπz hzo))
    rcases L.lowerArc_of_mem_alpha hc ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      hπz ha with h0 | ⟨h0, h2⟩
    · obtain ⟨i, hi, hp, he⟩ :=
        L.exists_sitePoint_axis hc h0 ⟨by linarith, by linarith⟩ hπz hb
      rcases hi with hi | rfl
      swap
      · rw [hp] at c4
        norm_num [sitePlace_values] at c4
      have hsh := hsheet i (fun e => by subst e; exact absurd hi (by decide)) he hp
      refine ⟨i, ?_, lt_trans hi (by decide), he⟩
      subst hp
      revert hi hsh c4
      fin_cases i <;> norm_num [sitePlace, siteSheet, Fin.lt_def, Fin.le_def, Fin.ext_iff]
    · obtain ⟨i, hi, hp, he⟩ :=
        L.exists_sitePoint_leg hc h0 ⟨h2, by linarith⟩ hπz hb
      rcases hi with rfl | rfl
      · exact absurd rfl (hsheet 4 (by decide) he hp)
      · exact ⟨5, by decide, by decide, he⟩

end FloerAnalysis.BDC.StripLayout

end
