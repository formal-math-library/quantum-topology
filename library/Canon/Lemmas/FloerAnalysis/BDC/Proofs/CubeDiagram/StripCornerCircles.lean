/-
The circles near the corners of the squares of a layout, in coordinates.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripClear
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripGerms
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripRegionModel
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSites

/-!
# The circles near the corners

Near the corners of the square at a crossing and of the square across its side the lower circles
lie over the under strand, or over the next lower arc on the over strand, and the upper circles on
one sheet over one straight piece of the boundary of a disc.  So two real functions of the
coordinates of the strip cut out the two families.

## Main definitions

* `FloerAnalysis.BDC.StripModel.cornerMap`: these coordinates at the six corners.

## Main results

* `FloerAnalysis.BDC.StripLayout.eventually_mem_circles_corner`.
-/

open Set Filter Topology Manifold BranchedCover.BridgeModel

noncomputable section

namespace FloerAnalysis.BDC

namespace StripModel

/-- The coordinates `k * (im - b) - c * (re - a)` and `re - a`. -/
def shearMap (a b k c : ℝ) (hk : k ≠ 0) : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun w := !₂[k * (w.im - b) - c * (w.re - a), w.re - a]
  invFun v := ⟨v 1 + a, (v 0 + c * v 1) / k + b⟩
  left_inv w := Complex.ext (by simp) (by simp; field_simp; ring)
  right_inv v := by
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := Complex.equivRealProdCLM.toHomeomorph.comp_continuous_iff.1
    (Continuous.prodMk (by fun_prop) (by fun_prop))

/-- The coordinates `re - a` and `im`. -/
def legMap (a : ℝ) : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun w := !₂[w.re - a, w.im]
  invFun v := ⟨v 0 + a, v 1⟩
  left_inv w := Complex.ext (by simp) (by simp)
  right_inv v := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := Complex.equivRealProdCLM.toHomeomorph.comp_continuous_iff.1
    (Continuous.prodMk (by fun_prop) (by fun_prop))

/-- The coordinates at the corners in which the lower circle is the first axis and the upper
circle the second. -/
def cornerMap : Fin 6 → (ℂ ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  ![shearMap 0 (-(2 / 5)) 1 0 one_ne_zero, shearMap 0 (67 / 160) 40 1 (by norm_num),
    shearMap 0 (7 / 20) 1 0 one_ne_zero, shearMap 0 (-(9 / 20)) 1 0 one_ne_zero,
    legMap (11 / 5), legMap (23 / 10)]

theorem cornerMap_sitePlace (k : Fin 6) :
    cornerMap k (sitePlace (k.castLE (by norm_num))) = 0 := by
  fin_cases k <;> ext i <;> fin_cases i <;>
    simp [cornerMap, sitePlace, shearMap, legMap]

theorem sitePlace_small (k : Fin 6) : |(sitePlace (k.castLE (by norm_num))).re| +
    |(sitePlace (k.castLE (by norm_num))).im| < 5 := by
  fin_cases k <;> norm_num [sitePlace, abs_of_pos, abs_of_nonneg, Fin.castLE]

/-- A convex window about a corner in which the circles are straight. -/
def cornerWindow : Fin 6 → Set ℂ :=
  ![Ioo (-(1 / 10)) (1 / 10) ×ℂ Ioo (-(17 / 40)) (-(1 / 3)),
    Ioo (-(1 / 40)) (1 / 40) ×ℂ Ioo (331 / 800) (339 / 800) ∩ {w | w.im < 21 / 50},
    Ioo (-(1 / 10)) (1 / 10) ×ℂ Ioo (1 / 3) (2 / 5),
    Ioo (-(1 / 10)) (1 / 10) ×ℂ Ioo (-(1 / 2)) (-(17 / 40)),
    Ioo (43 / 20) (9 / 4) ×ℂ Ioo (-(1 / 4)) (1 / 4),
    Ioo (9 / 4) (47 / 20) ×ℂ Ioo (-(1 / 4)) (1 / 4)]

theorem cornerWindow_mem_nhds (k : Fin 6) :
    cornerWindow k ∈ 𝓝 (sitePlace (k.castLE (by norm_num))) := by
  fin_cases k
  on_goal 2 =>
    refine ((isOpen_Ioo.reProdIm isOpen_Ioo).inter
      (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds ⟨?_, ?_⟩ <;>
      simp [sitePlace, Complex.mem_reProdIm] <;> norm_num
  all_goals
    refine (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ?_
    simp [sitePlace, Complex.mem_reProdIm]; norm_num

variable {e : ℤˣ} {n : ℕ} {w : ℂ}

theorem cornerWindow_bounds {k : Fin 6} (hw : w ∈ cornerWindow k) :
    |w.re| < 12 / 5 ∧ |w.im| ≤ 1 / 2 ∧ w.re ∈ Ioo (-(6 / 5)) (83 / 10) ∧
      (w.re ≤ 1 / 10 ∧ -(1 / 2) < w.im ∧ w.im < 1 / 2 ∧
          w.im ≠ 0 ∨ 43 / 20 < w.re) := by
  fin_cases k <;> simp [cornerWindow, Complex.mem_reProdIm] at hw <;>
    refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> try linarith
  all_goals first
    | exact Or.inr (by linarith)
    | exact Or.inl ⟨by linarith, by linarith, by linarith, fun h => by linarith⟩

/-- Near a corner there are no upper arcs and no loop of a gap. -/
theorem notMem_of_cornerWindow {k : Fin 6} (hw : w ∈ cornerWindow k) :
    w ∈ strip e n ∧ w ∉ upperSet e n ∧ w ∉ gapRim := by
  obtain ⟨hr, hi, hg, hcase⟩ := cornerWindow_bounds hw
  obtain ⟨a1, a2⟩ := abs_lt.1 hr
  obtain ⟨b1, b2⟩ := abs_le.1 hi
  refine ⟨mem_strip_of_small (by linarith), fun h => ?_,
    notMem_gapRim hg ⟨by linarith, by linarith⟩⟩
  rcases mem_upperSet.1 h with ⟨r, hr⟩ | ⟨r, hr⟩
  · cases r with
    | mid j =>
      have h0 := (mem_upperArc_mid.1 hr).1
      have := le_level (j : ℕ)
      rcases across_along_cases e w with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;> linarith
    | west =>
      obtain ⟨h0, h1, h2⟩ := mem_upperArc_west.1 hr
      rcases hcase with ⟨-, -, -, h3⟩ | h3
      exacts [h3 h0, by linarith]
    | east =>
      obtain ⟨h0, h1, h2⟩ := mem_upperArc_east.1 hr
      rcases hcase with ⟨-, -, -, h3⟩ | h3
      exacts [h3 h0, by linarith]
    | south => obtain ⟨h0, h1, h2⟩ := mem_upperArc_south.1 hr; linarith
    | north =>
      obtain ⟨h0, h1, h2⟩ := mem_upperArc_north.1 hr
      rcases hcase with ⟨-, -, h3, -⟩ | h3 <;> linarith
  · cases r with
    | hit j side =>
      have h0 := (mem_stem_hit.1 hr).1
      have := le_level (j : ℕ)
      rcases across_along_cases e w with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;> linarith
    | leg i =>
      have h := mem_stem_leg.1 hr
      fin_cases i <;> simp at h <;> linarith [h.2.1, h.2.2]

/-- Near a corner the lower arcs are the first axis. -/
theorem exists_lowerArc_iff {k : Fin 6} (hw : w ∈ cornerWindow k) :
    (∃ r, r ≠ LowerRole.gap ∧ w ∈ lowerArc e (n := n) r) ↔ cornerMap k w 1 = 0 := by
  obtain ⟨hr, hi, -, -⟩ := cornerWindow_bounds hw
  obtain ⟨a1, a2⟩ := abs_lt.1 hr
  obtain ⟨b1, b2⟩ := abs_le.1 hi
  constructor
  · rintro ⟨r, hgap, h⟩
    cases r with
    | gap => exact absurd rfl hgap
    | hit j side =>
      have h0 := (mem_lowerArc_hit.1 h).1
      have := le_level (j : ℕ)
      rcases across_along_cases e w with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;> linarith
    | cross =>
      obtain ⟨h0, -⟩ := mem_lowerArc_cross.1 h
      fin_cases k <;> simp [cornerWindow, Complex.mem_reProdIm] at hw <;>
        simp [cornerMap, shearMap, legMap, h0] <;> linarith
    | leg i =>
      have h := mem_lowerArc_leg.1 h
      fin_cases k <;> simp [cornerWindow, Complex.mem_reProdIm] at hw <;> fin_cases i <;>
        simp at h <;> first | (simp [cornerMap, shearMap, legMap, h.1]; done) | linarith [h.2.1, h.2.2]
  · intro h
    fin_cases k <;> simp [cornerWindow, Complex.mem_reProdIm] at hw <;>
      simp [cornerMap, shearMap, legMap] at h <;> first
      | exact ⟨.cross, by simp, mem_lowerArc_cross.2 ⟨h, by linarith, by linarith⟩⟩
      | exact ⟨.leg 0, by simp, mem_lowerArc_leg.2 (show _ ∧ _ ∧ _ from
          ⟨h, by linarith, by linarith⟩)⟩

/-- Near a corner the upper rims on its sheet are the second axis. -/
theorem cornerMap_eq_zero_of_upperRim {k : Fin 6} (hw : w ∈ cornerWindow k) :
    (∃ r, r ≠ UpperRole.south ∧ w ∈ upperRim e (n := n) r ∧
      StripLayout.siteSheet n (k.castLE (by norm_num)) = StripLayout.upperSheet r) →
        cornerMap k w 0 = 0 := by
  obtain ⟨hr, hi, -, -⟩ := cornerWindow_bounds hw
  obtain ⟨a1, a2⟩ := abs_lt.1 hr
  obtain ⟨b1, b2⟩ := abs_le.1 hi
  have hne := parity_succ_ne n
  have hb := bend_of_le (y := w.im)
  have hb' := bend_of_mid (y := w.im)
  rintro ⟨r, hs, h, he⟩
  obtain ⟨-, h'⟩ := mem_upperRim.1 h
  cases r with
  | south => exact absurd rfl hs
  | west =>
    simp only [discMap, discSides, Homeomorph.refl_apply, id_eq] at h'
    rcases h' with h' | h' | h' | h' <;> linarith
  | mid j => exact (false_of_mem_midRim h (by
      rcases abs_cases w.re with h1 | h1 <;> rcases abs_cases w.im with h2 | h2 <;> linarith)).elim
  | east =>
    simp only [discMap, discSides, Homeomorph.refl_apply, id_eq] at h'
    fin_cases k <;> simp [cornerWindow, Complex.mem_reProdIm] at hw <;>
      simp [StripLayout.siteSheet, StripLayout.upperSheet, hne, Fin.castLE] at he <;>
      simp [cornerMap, shearMap, legMap] <;> rcases h' with h' | h' | h' | h' <;> linarith
  | north =>
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := mem_upperDisc_north.1 h.1
    have hnot : ¬ (w.re ∈ Ioo (bendLeft w.im) (bendRight w.im) ∧
        w.im ∈ Ioo (-(9 / 20)) (11 / 5)) :=
      fun hh => h.2 (mem_upperInside_north.2 hh)
    simp only [mem_Ioo, not_and_or, not_lt] at hnot
    fin_cases k <;> simp [cornerWindow, Complex.mem_reProdIm] at hw <;>
      simp [StripLayout.siteSheet, StripLayout.upperSheet, hne.symm, Fin.castLE] at he <;>
      simp [cornerMap, shearMap, legMap] <;>
        (rcases le_or_gt w.im (2 / 5) with h5 | h5
         · obtain ⟨e1, e2⟩ := hb h5
           rcases hnot with (h0 | h0) | h0 | h0 <;> linarith
         · obtain ⟨e1, e2⟩ := hb' h5.le (by linarith)
           rcases hnot with (h0 | h0) | h0 | h0 <;> linarith)


/-- The second axis at a corner is an upper rim on its sheet. -/
theorem exists_upperRim_of_cornerMap {k : Fin 6} (hw : w ∈ cornerWindow k)
    (h : cornerMap k w 0 = 0) : ∃ r, r ≠ UpperRole.south ∧ w ∈ upperRim e (n := n) r ∧
      StripLayout.siteSheet n (k.castLE (by norm_num)) = StripLayout.upperSheet r := by
  have hb := bend_of_le (y := w.im)
  have hb' := bend_of_mid (y := w.im)
  fin_cases k <;> simp [cornerWindow, Complex.mem_reProdIm] at hw <;>
    simp [cornerMap, shearMap, legMap] at h
  next =>
    refine ⟨.east, by simp, mem_upperRim.2 ⟨mem_upperDisc_east.2 ?_, ?_⟩, rfl⟩
    · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · simp [discMap, discSides]; right; right; left; linarith
  next =>
    obtain ⟨e1, e2⟩ := hb' (by linarith) (by linarith)
    refine ⟨.north, by simp, ⟨mem_upperDisc_north.2 ?_, fun hh => ?_⟩, rfl⟩
    · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · linarith [(mem_upperInside_north.1 hh).1.1]
  next =>
    refine ⟨.east, by simp, mem_upperRim.2 ⟨mem_upperDisc_east.2 ?_, ?_⟩, rfl⟩
    · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · simp [discMap, discSides]; right; right; right; linarith
  next =>
    obtain ⟨e1, e2⟩ := hb (by linarith)
    refine ⟨.north, by simp, ⟨mem_upperDisc_north.2 ?_, fun hh => ?_⟩, rfl⟩
    · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · linarith [(mem_upperInside_north.1 hh).2.1]
  next =>
    refine ⟨.east, by simp, mem_upperRim.2 ⟨mem_upperDisc_east.2 ?_, ?_⟩, rfl⟩
    · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · simp [discMap, discSides]; right; left; linarith
  next =>
    obtain ⟨e1, e2⟩ := hb (by linarith)
    refine ⟨.north, by simp, ⟨mem_upperDisc_north.2 ?_, fun hh => ?_⟩, rfl⟩
    · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · linarith [(mem_upperInside_north.1 hh).1.2]


end StripModel

namespace StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  {π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X}
  {s : Fin 2 → C(L.data.upperOff, Y)} {α β : Fin g → Circle → Y}

/-- **The circles near a corner.** -/
theorem eventually_mem_circles_corner (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _))
    (hne : ∀ y, s 0 y ≠ s 1 y) (hc : L.IsStripCircles π root s α β) (x : X) (k : Fin 6) :
    ∀ᶠ w in 𝓝 (sitePlace (k.castLE (by norm_num))),
      (L.onSheet s (siteSheet (L.num x) (k.castLE (by norm_num))) x w ∈ (⋃ a, range (α a)) ↔
          cornerMap k w 1 = 0) ∧
        (L.onSheet s (siteSheet (L.num x) (k.castLE (by norm_num))) x w ∈ (⋃ b, range (β b)) ↔
          cornerMap k w 0 = 0) := by
  filter_upwards [cornerWindow_mem_nhds k] with w hw
  obtain ⟨hz, hu, hg⟩ := notMem_of_cornerWindow (e := L.turn x) (n := L.num x) hw
  rw [L.mem_alpha_onSheet_iff hs hc hz hu, L.mem_beta_onSheet_iff hs hne hc hz hu,
    ← exists_lowerArc_iff (e := L.turn x) (n := L.num x) hw]
  refine ⟨⟨?_, ?_⟩, cornerMap_eq_zero_of_upperRim hw, exists_upperRim_of_cornerMap hw⟩
  · rintro (⟨r, hr, -, h⟩ | ⟨h, -⟩)
    exacts [⟨r, hr, h⟩, absurd h hg]
  · rintro ⟨r, hr, h⟩
    refine Or.inl ⟨r, hr, fun he => ?_, h⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective he)
    obtain rfl := eq_of_heq h'
    obtain ⟨h1, h2, -⟩ := cornerWindow_bounds hw
    have := mem_lowerArc_leg.1 h
    simp at this
    linarith [(abs_le.1 h2).1, this.2.1]

end StripLayout

end FloerAnalysis.BDC

end
