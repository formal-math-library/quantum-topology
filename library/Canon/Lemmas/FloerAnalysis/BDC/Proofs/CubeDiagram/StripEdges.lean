/-
The pieces of the circles between the named crossings at a site.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripMarked
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripRegionSheets
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSites

/-!
# The edges at a site

The named crossings at a site are common points of an alpha and a beta circle.  The alpha circle
over the lower arc through the crossing runs on each sheet between the heights at which the loops
of the two stubs lifted to that sheet cross the arc; it changes the sheet on the stub after the
gap and branches at the ends of the arc.  The beta circles run along the boundaries of the two
discs, each on one sheet.  This gives pieces of either family, disjoint from the other, with the
named crossings at their ends.

## Main results

* `FloerAnalysis.BDC.StripLayout.sitePoint_mem`,
  `FloerAnalysis.BDC.StripLayout.sitePoint_injective`: the named crossings.
* `FloerAnalysis.BDC.StripLayout.exists_alphaPiece`,
  `FloerAnalysis.BDC.StripLayout.exists_betaPiece`: the pieces between them.
-/

open Set Metric Topology BranchedCover BranchedCover.BridgeModel Manifold3 Function

noncomputable section

namespace FloerAnalysis.BDC

namespace StripModel

open StripLayout (parity upperSheet siteSheet)

variable {e : ℤˣ} {n : ℕ} {v : ℝ} {i : Fin 2}

theorem continuous_axisPoint : Continuous fun v : ℝ => (⟨0, v⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)

/-- A height of the under strand at which the circle of the loop on the sheet `i` does not cross
it. -/
def IsOffRims (n : ℕ) (i : Fin 2) (v : ℝ) : Prop :=
  (i = parity n → v ≠ -(2 / 5) ∧ v ≠ 7 / 20) ∧
    (i = parity (n + 1) → v ≠ -(9 / 20) ∧ v ≠ 67 / 160 ∧ v ≠ 9 / 20)

theorem isOffRims_parity (h1 : v ≠ -(2 / 5)) (h2 : v ≠ 7 / 20) :
    IsOffRims n (parity n) v :=
  ⟨fun _ => ⟨h1, h2⟩, fun h => absurd h (parity_succ_ne n).symm⟩

theorem isOffRims_parity_succ (h1 : v ≠ -(9 / 20)) (h2 : v ≠ 67 / 160) (h3 : v ≠ 9 / 20) :
    IsOffRims n (parity (n + 1)) v :=
  ⟨fun h => absurd h (parity_succ_ne n), fun _ => ⟨h1, h2, h3⟩⟩

/-- The heights at which the under strand meets the boundary of the disc of the stub after the
gap. -/
theorem axisPoint_mem_eastRim (h : (⟨0, v⟩ : ℂ) ∈ upperRim e (.east : UpperRole n)) :
    v = -(2 / 5) ∨ v = 7 / 20 := by
  obtain ⟨-, h3, h4⟩ := mem_upperDisc_east.1 h.1
  by_contra hc
  rw [not_or] at hc
  exact h.2 (mem_upperInside_east.2 ⟨⟨by norm_num, by norm_num⟩,
    lt_of_le_of_ne h3 (Ne.symm hc.1), lt_of_le_of_ne h4 hc.2⟩)

/-- The heights at which the under strand, up to the stub after the crossing, meets the boundary
of the disc of that stub. -/
theorem axisPoint_mem_northRim (hv : v ≤ 1 / 2)
    (h : (⟨0, v⟩ : ℂ) ∈ upperRim e (.north : UpperRole n)) :
    v = -(9 / 20) ∨ v = 67 / 160 ∨ v = 9 / 20 := by
  obtain ⟨⟨h1, -⟩, h3, -⟩ := mem_upperDisc_north.1 h.1
  change bendLeft v ≤ 0 at h1
  by_contra hc
  simp only [not_or] at hc
  refine h.2 (mem_upperInside_north.2
    ⟨⟨lt_of_le_of_ne h1 fun h0 => ?_, ?_⟩, lt_of_le_of_ne h3 (Ne.symm hc.1),
      show v < 11 / 5 by linarith⟩)
  · change bendLeft v = 0 at h0
    rcases le_or_gt v (2 / 5) with h5 | h5
    · linarith [(bend_of_le h5).1]
    rcases le_or_gt v (21 / 50) with h6 | h6
    · exact hc.2.1 (by linarith [(bend_of_mid h5.le h6).1])
    rcases le_or_gt v (11 / 25) with h7 | h7
    · linarith [(bend_of_mem_Icc h6.le h7).1]
    rcases le_or_gt v (12 / 25) with h8 | h8
    · exact hc.2.2 (by linarith [(bend_of_down h7.le h8).1])
    · linarith [(bend_of_ge h8.le).1]
  · show 0 < bendRight v
    linarith [(bend_column v).2]

/-- Below its bend the disc of the stub after the crossing reaches across the under strand. -/
theorem bendLeft_neg (h : v < 67 / 160) : -(3 / 4) ≤ bendLeft v ∧ bendLeft v < 0 := by
  rcases le_or_gt v (2 / 5) with h5 | h5
  · rw [(bend_of_le h5).1]
    norm_num
  · rw [(bend_of_mid h5.le (by linarith)).1]
    constructor <;> linarith

/-- In the bend the disc of the stub after the crossing stays beyond the under strand. -/
theorem bendLeft_pos (h1 : 67 / 160 < v) (h2 : v < 9 / 20) :
    0 < bendLeft v ∧ bendLeft v ≤ 1 / 20 := by
  rcases le_or_gt v (21 / 50) with h5 | h5
  · rw [(bend_of_mid (by linarith) h5).1]
    constructor <;> linarith
  rcases le_or_gt v (11 / 25) with h7 | h7
  · rw [(bend_of_mem_Icc h5.le h7).1]
    norm_num
  · rw [(bend_of_down h7.le (by linarith)).1]
    constructor <;> linarith

theorem mem_eastRim_of_side {z : ℂ} (h1 : z.re ∈ Icc (-(7 / 10)) (11 / 5))
    (h2 : z.im ∈ Icc (-(2 / 5)) (7 / 20))
    (h3 : z.re = -(7 / 10) ∨ z.re = 11 / 5 ∨ z.im = -(2 / 5) ∨ z.im = 7 / 20) :
    z ∈ upperRim e (.east : UpperRole n) := by
  refine ⟨mem_upperDisc_east.2 ⟨h1, h2⟩, fun h => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := mem_upperInside_east.1 h
  rcases h3 with h3 | h3 | h3 | h3 <;> linarith

theorem mem_northRim_of_side {z : ℂ} (h1 : z.re ∈ Icc (bendLeft z.im) (bendRight z.im))
    (h2 : z.im ∈ Icc (-(9 / 20)) (11 / 5))
    (h3 : z.re = bendLeft z.im ∨ z.re = bendRight z.im ∨ z.im = -(9 / 20)) :
    z ∈ upperRim e (.north : UpperRole n) := by
  refine ⟨mem_upperDisc_north.2 ⟨h1, h2⟩, fun h => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3, -⟩ := mem_upperInside_north.1 h
  rcases h3 with h3 | h3 | h3 <;> linarith

theorem bendLeftPoint_mem_northRim (h : v ∈ Icc (-(9 / 20)) (9 / 20)) :
    (⟨bendLeft v, v⟩ : ℂ) ∈ upperRim e (.north : UpperRole n) :=
  mem_northRim_of_side ⟨le_rfl, (bendLeft_lt_bendRight v).le⟩
    ⟨h.1, show v ≤ 11 / 5 by linarith [h.2]⟩ (Or.inl rfl)

theorem sitePlace_values : sitePlace 2 = ⟨0, 7 / 20⟩ ∧ sitePlace 3 = ⟨0, -(9 / 20)⟩ ∧
    sitePlace 4 = ⟨11 / 5, 0⟩ ∧ sitePlace 5 = ⟨23 / 10, 0⟩ ∧ sitePlace 6 = ⟨0, -1⟩ ∧
    sitePlace 7 = ⟨0, 9 / 20⟩ ∧ sitePlace 0 = ⟨0, -(2 / 5)⟩ ∧ sitePlace 1 = ⟨0, 67 / 160⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sitePlace_near (k : Fin 8) : |(sitePlace k).re| + |(sitePlace k).im| < 5 := by
  fin_cases k <;> norm_num [sitePlace]

theorem sitePlace_injective : Injective sitePlace := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; norm_num [sitePlace, Complex.ext_iff] at h)

theorem sitePlace_mem_lowerArc (k : Fin 8) : ∃ r : LowerRole n,
    (r = .cross ∨ r = .leg 0) ∧ sitePlace k ∈ lowerArc e r := by
  by_cases h : k = 4 ∨ k = 5
  · refine ⟨.leg 0, Or.inr rfl, mem_lowerArc_leg.2 ?_⟩
    rcases h with rfl | rfl <;> norm_num [sitePlace_values]
  · refine ⟨.cross, Or.inl rfl, mem_lowerArc_cross.2 ?_⟩
    rw [not_or, Fin.ext_iff, Fin.ext_iff] at h
    revert h
    fin_cases k <;> norm_num [sitePlace]

/-- Each named crossing but the branch point lies on the loop lifted to its sheet. -/
theorem sitePlace_mem_upperRim {k : Fin 8} (hk : k ≠ 6) : ∃ r : UpperRole n,
    r ≠ .south ∧ upperSheet r = siteSheet n k ∧ sitePlace k ∈ upperRim e r := by
  obtain ⟨hl0, hr0⟩ := bend_of_le (y := (0 : ℝ)) (by norm_num)
  obtain ⟨hl3, hr3⟩ := bend_of_le (y := -(9 / 20 : ℝ)) (by norm_num)
  fin_cases k
  · exact ⟨.east, by simp, rfl, mem_eastRim_of_side (by norm_num [sitePlace])
      (by norm_num [sitePlace]) (by norm_num [sitePlace])⟩
  · refine ⟨.north, by simp, rfl, ?_⟩
    change sitePlace 1 ∈ _
    rw [show sitePlace 1 = ⟨bendLeft (67 / 160), 67 / 160⟩ from Complex.ext (by
      rw [(bend_of_mid (by norm_num) (by norm_num)).1]
      norm_num [sitePlace_values]) rfl]
    exact bendLeftPoint_mem_northRim ⟨by norm_num, by norm_num⟩
  · exact ⟨.east, by simp, rfl, mem_eastRim_of_side (by norm_num [sitePlace])
      (by norm_num [sitePlace]) (by norm_num [sitePlace])⟩
  · refine ⟨.north, by simp, rfl, mem_northRim_of_side ?_ (by norm_num [sitePlace])
      (by norm_num [sitePlace])⟩
    show (0 : ℝ) ∈ Icc (bendLeft (-(9 / 20))) (bendRight (-(9 / 20)))
    rw [hl3, hr3]
    norm_num
  · exact ⟨.east, by simp, rfl, mem_eastRim_of_side (by norm_num [sitePlace])
      (by norm_num [sitePlace]) (by norm_num [sitePlace])⟩
  · refine ⟨.north, by simp, rfl, mem_northRim_of_side ?_ (by norm_num [sitePlace]) ?_⟩
    · show (23 / 10 : ℝ) ∈ Icc (bendLeft 0) (bendRight 0)
      rw [hl0, hr0]
      norm_num
    · exact Or.inr (Or.inl (show (23 / 10 : ℝ) = bendRight 0 from hr0.symm))
  · exact absurd rfl hk
  · refine ⟨.north, by simp, rfl, ?_⟩
    change sitePlace 7 ∈ _
    rw [show sitePlace 7 = ⟨bendLeft (9 / 20), 9 / 20⟩ from Complex.ext (by
      rw [(bend_of_down (by norm_num) (by norm_num)).1]
      norm_num [sitePlace_values]) rfl]
    exact bendLeftPoint_mem_northRim ⟨by norm_num, le_rfl⟩

end StripModel

namespace StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X}
  {s : Fin 2 → C(L.data.upperOff, Y)} {α β : Fin g → Circle → Y} {x : X}

/-- An end of a lower arc is a branch point. -/
theorem stripPoint_lowerEnd_mem_carrier (x : X) (r : LowerRole (L.num x)) (b : Bool) :
    L.stripPoint x (lowerEnd (L.turn x) r b) ∈ L.data.carrier :=
  (L.data.equatorPoint_mem_carrier_iff g.succ_pos _).2 (L.dir_place_lowerEnd_mem_points x r b)

theorem axisPoint_mem_offSet (x : X) {v : ℝ} (hv : v ∈ Ioo (-1) (1 / 2)) (h0 : v ≠ 0) :
    (⟨0, v⟩ : ℂ) ∈ L.offSet x := by
  refine (L.stripPoint_mem_upperOff_iff (mem_strip_of_small ?_)).2 fun hu => ?_
  · rw [abs_zero]
    linarith [abs_lt.2 (⟨hv.1, hv.2.trans (by norm_num)⟩ : -1 < v ∧ v < 1)]
  · rcases (mem_upperSet_iff_stubs (by norm_num)
      (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)).1 hu with ⟨h, -⟩ | ⟨-, h | h⟩
    · exact h0 h
    · exact absurd h.2 (not_le.2 hv.1)
    · exact absurd h.1 (not_le.2 hv.2)

section Membership

variable (hc : L.IsStripCircles π root s α β)
include hc

/-- All points over the under strand and over the next lower arc on the over strand are on the
alpha circles. -/
theorem mem_alpha_of_lowerArc {r : LowerRole (L.num x)} (hr : r = .cross ∨ r = .leg 0) {y : Y}
    {z : ℂ} (hy : π y = L.stripPoint x z) (hz : z ∈ lowerArc (L.turn x) r) :
    y ∈ ⋃ a, range (α a) := by
  refine hc.alpha_arc (L.lowerIdx ⟨x, r⟩) (fun h => ?_) (fun x' h => ?_) y ?_
  · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
    rcases hr with rfl | rfl <;> simp at h'
  · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
    rcases hr with rfl | rfl <;> simp at h'
  · rw [hy, L.lower_eq]
    exact mem_image_of_mem _ (mem_image_of_mem _ hz)

/-- A point near the crossing off the two loops there is off the beta circles. -/
theorem notMem_beta_near {y : Y} {z : ℂ} (hz : |z.re| + |z.im| < 2)
    (hy : π y = L.stripPoint x z) (hsouth : z ∉ upperArc (L.turn x) (.south : UpperRole (L.num x)))
    (heast : z ∈ upperRim (L.turn x) (.east : UpperRole (L.num x)) →
      y ≠ L.onSheet s (parity (L.num x)) x z)
    (hnorth : z ∈ upperRim (L.turn x) (.north : UpperRole (L.num x)) →
      y ≠ L.onSheet s (parity (L.num x + 1)) x z) :
    y ∉ ⋃ b, range (β b) := by
  obtain ⟨a1, a2⟩ := abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg z.im)) hz)
  obtain ⟨b1, b2⟩ := abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg z.re)) hz)
  have hzs : z ∈ strip (L.turn x) (L.num x) := mem_strip_of_small (by linarith)
  intro h
  rcases hc.beta_over y h with ⟨i, -, hi, hyi⟩ | ⟨x', r, z', hr, hz', hπz⟩
  · rw [hy] at hyi
    rcases L.upper_cases hzs (equatorPoint_injective.mem_set_image.1 hyi) with
      ⟨r, rfl, hr⟩ | ⟨r, -, hr⟩
    · by_cases hs' : r = .south
      · exact hsouth (hs' ▸ hr)
      · exact hi x r hs' rfl
    · cases r with
      | hit j side =>
        exact along_ne_level (abs_le.2 ⟨a1.le, a2.le⟩) (abs_le.2 ⟨b1.le, b2.le⟩) j
          (mem_stem_hit.1 hr).1
      | leg q =>
        have h := mem_stem_leg.1 hr
        fin_cases q <;> simp at h <;> linarith [h.1, h.2.1, h.2.2]
  · obtain ⟨rfl, rfl⟩ := L.place_inj hzs (upperDisc_subset_strip _ hz'.1)
      (equatorPoint_injective (hy.symm.trans hπz))
    have hoff := L.mem_offSet_of_upperRim hz'
    have hys := (hc.beta_rim x r hr z hz' hoff y hy).1 h
    rw [← L.onSheet_eq s (upperSheet r) hoff] at hys
    cases r with
    | south => exact hr rfl
    | east => exact heast hz' hys
    | north => exact hnorth hz' hys
    | west => exact hz'.2 (mem_upperInside_west.2
        ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    | mid j => exact false_of_mem_midRim hz' (by linarith)

end Membership

variable (hπ : IsDoubleBranchedCover π L.data.carrier)
  (hs : ∀ i y, π (s i y) = (y : sphere _ _))

include hπ hs in
theorem proj_sitePoint (x : X) (i : Fin 8) :
    π (L.sitePoint π s x i) = L.stripPoint x (sitePlace i) := by
  by_cases hi : i = 6
  · subst hi
    obtain ⟨y, hy, -⟩ := existsUnique_of_mem hπ
      (L.stripPoint_lowerEnd_mem_carrier x .cross false)
    have : Nonempty Y := ⟨y⟩
    rw [sitePoint, if_pos rfl]
    exact invFun_eq ⟨y, hy.trans rfl⟩
  · rw [L.sitePoint_of_ne π s hi]
    obtain ⟨r, -, -, hr⟩ := sitePlace_mem_upperRim (e := L.turn x) (n := L.num x) hi
    exact L.pi_onSheet hs _ (L.mem_offSet_of_upperRim hr)

include hπ hs in
/-- **The named crossings lie on circles of both families.** -/
theorem sitePoint_mem (hc : L.IsStripCircles π root s α β) (x : X) (i : Fin 8) :
    L.sitePoint π s x i ∈ (⋃ a, range (α a)) ∩ ⋃ b, range (β b) := by
  have hp := L.proj_sitePoint hπ hs x i
  obtain ⟨r, hr, hz⟩ := sitePlace_mem_lowerArc (e := L.turn x) (n := L.num x) i
  refine ⟨L.mem_alpha_of_lowerArc hc hr hp hz, ?_⟩
  by_cases hi : i = 6
  · subst hi
    refine hc.beta_arc (L.upperIdx ⟨x, .south⟩)
      (fun h => L.rootUpper_notMem root ⟨_, h⟩) (fun x' r' hr' h => ?_) _ ?_
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.upperIdx.injective h)
      exact hr' (eq_of_heq h').symm
    · rw [hp, L.upper_eq]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_upperArc_south.2
        (by norm_num [sitePlace_values])))
  · obtain ⟨r, hr, hsheet, hrim⟩ := sitePlace_mem_upperRim (e := L.turn x) (n := L.num x) hi
    have hoff := L.mem_offSet_of_upperRim hrim
    refine (hc.beta_rim x r hr _ hrim hoff _ hp).2 ?_
    rw [L.sitePoint_of_ne π s hi, ← hsheet, L.onSheet_eq s _ hoff]

include hπ hs in
theorem sitePoint_injective : Injective fun a : X × Fin 8 => L.sitePoint π s a.1 a.2 := by
  rintro ⟨x, i⟩ ⟨x', j⟩ h
  have h' : L.stripPoint x (sitePlace i) = L.stripPoint x' (sitePlace j) :=
    (L.proj_sitePoint hπ hs x i).symm.trans ((congrArg π h).trans (L.proj_sitePoint hπ hs x' j))
  obtain ⟨rfl, h''⟩ := L.place_inj (mem_strip_of_small (by linarith [sitePlace_near i]))
    (mem_strip_of_small (by linarith [sitePlace_near j])) (equatorPoint_injective h')
  rw [sitePlace_injective h'']

/-! ### The closures of the lifts -/

/-- A branch point is in the closure of each lift of a set about it. -/
theorem mem_closure_lift_of_branch (hπ : IsDoubleBranchedCover π L.data.carrier) {S : Set ℂ}
    {f : ℂ → Y} (hf : ∀ z ∈ S, π (f z) = L.stripPoint x z) {y : Y} {z : ℂ} (hz : z ∈ closure S)
    (hy : π y = L.stripPoint x z) (hbr : L.stripPoint x z ∈ L.data.carrier) :
    y ∈ closure (f '' S) := by
  refine mem_closure_iff_nhds.2 fun V hV => ?_
  obtain ⟨W, hW, hWV⟩ := exists_nhds_preimage_subset hπ (hy ▸ hbr) hV
  rw [hy] at hW
  obtain ⟨w, hwW, hwS⟩ := mem_closure_iff_nhds.1 hz _
    ((L.isEmbedding_stripPoint x).continuous.continuousAt.preimage_mem_nhds hW)
  exact ⟨f w, hWV (show π (f w) ∈ W by rw [hf w hwS]; exact hwW), mem_image_of_mem f hwS⟩

/-- A point on a sheet is in the closure of the lift of a set about it to that sheet. -/
theorem onSheet_mem_closure {i : Fin 2} {S : Set ℂ} {z : ℂ} (hS : S ⊆ L.offSet x)
    (hzoff : z ∈ L.offSet x) (hz : z ∈ closure S) :
    L.onSheet s i x z ∈ closure (L.onSheet s i x '' S) :=
  ((L.continuousOn_onSheet_offSet i z hzoff).mono hS).mem_closure_image hz

/-! ### The pieces of the alpha circles -/

variable (hne : ∀ y, s 0 y ≠ s 1 y)
  (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y)

include hs hne in
/-- **A piece of the circle over the under strand on one sheet.** -/
theorem exists_sheetPiece (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hc : L.IsStripCircles π root s α β) (x : X) (i : Fin 2) {a b : ℝ} (hab : a < b)
    (ha : -1 ≤ a) (hb : b ≤ 1 / 2)
    (h : ∀ v ∈ Ioo a b, v ≠ 0 ∧ IsOffRims (L.num x) i v) :
    ∃ P : Set Y, IsPreconnected P ∧ P.Nonempty ∧
      P ⊆ (⋃ a, range (α a)) \ ⋃ b, range (β b) ∧
      (∀ v ∈ Ioo a b, L.onSheet s i x ⟨0, v⟩ ∈ P) ∧
      ∀ c ∈ Icc a b, ∀ y : Y, π y = L.stripPoint x ⟨0, c⟩ →
        (L.stripPoint x ⟨0, c⟩ ∈ L.data.carrier ∨
          (c ∈ Ioo (-1) (1 / 2) ∧ c ≠ 0 ∧ y = L.onSheet s i x ⟨0, c⟩)) → y ∈ closure P := by
  set S := (fun v : ℝ => (⟨0, v⟩ : ℂ)) '' Ioo a b
  have hIoo : ∀ v ∈ Ioo a b, v ∈ Ioo (-1 : ℝ) (1 / 2) := fun v hv =>
    ⟨ha.trans_lt hv.1, hv.2.trans_le hb⟩
  have hS : S ⊆ L.offSet x := by
    rintro _ ⟨v, hv, rfl⟩
    exact L.axisPoint_mem_offSet x (hIoo v hv) (h v hv).1
  refine ⟨L.onSheet s i x '' S,
    (isPreconnected_Ioo.image _ continuous_axisPoint.continuousOn).image _
      ((L.continuousOn_onSheet_offSet i).mono hS),
    ((nonempty_Ioo.2 hab).image _).image _, ?_, fun v hv => ⟨_, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hoff := hS ⟨v, hv, rfl⟩
    have hp := L.pi_onSheet hs i hoff
    obtain ⟨h1, h2⟩ := hIoo v hv
    refine ⟨L.mem_alpha_of_lowerArc hc (Or.inl rfl) hp
      (mem_lowerArc_cross.2 ⟨rfl, h1.le, h2.le⟩),
      L.notMem_beta_near hc ?_ hp (fun hh => ?_) (fun hr he => ?_) fun hr he => ?_⟩
    · dsimp only
      rw [abs_zero]
      linarith [abs_lt.2 (⟨h1, h2.trans (by norm_num)⟩ : -1 < v ∧ v < 1)]
    · exact absurd (mem_upperArc_south.1 hh).2.2 (not_le.2 h1)
    · obtain ⟨e1, e2⟩ := (h v hv).2.1 (L.onSheet_injective hne hoff he)
      exact (axisPoint_mem_eastRim hr).elim e1 e2
    · obtain ⟨e1, e2, e3⟩ := (h v hv).2.2 (L.onSheet_injective hne hoff he)
      rcases axisPoint_mem_northRim h2.le hr with h' | h' | h'
      exacts [e1 h', e2 h', e3 h']
  · intro c hc' y hy hcase
    have hcl : (⟨0, c⟩ : ℂ) ∈ closure S := by
      refine image_closure_subset_closure_image continuous_axisPoint ⟨c, ?_, rfl⟩
      rwa [closure_Ioo hab.ne]
    rcases hcase with hbr | ⟨hc1, hc0, rfl⟩
    · exact L.mem_closure_lift_of_branch hπ (fun z hz => L.pi_onSheet hs i (hS hz)) hcl hy hbr
    · exact L.onSheet_mem_closure hS (L.axisPoint_mem_offSet x hc1 hc0) hcl

variable [T2Space Y]

include hπ hs hne hall in
/-- The circle over the under strand changes its sheet on the stub after the gap. -/
theorem exists_axisFlip (x : X) (i : Fin 2) : ∃ C : Set Y, IsPreconnected C ∧
    (∀ y ∈ C, ∃ v ∈ Ioo (-(1 / 5) : ℝ) (1 / 5), π y = L.stripPoint x ⟨0, v⟩) ∧
    L.onSheet s i x ⟨0, -(1 / 10)⟩ ∈ C ∧ L.onSheet s (1 - i) x ⟨0, 1 / 10⟩ ∈ C := by
  obtain ⟨σ, τ, hσ, hτ, hσp, hτp, hστ, -, hup, hdown⟩ := L.exists_eastLift hs hne hall hπ x
  have hmem : ∀ v ∈ Ioo (-(1 / 5) : ℝ) (1 / 5), (⟨0, v⟩ : ℂ) ∈ stubBox := fun v hv =>
    ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
  have hlo : (⟨0, -(1 / 10)⟩ : ℂ) ∈ stubBox := hmem _ ⟨by norm_num, by norm_num⟩
  have hhi : (⟨0, 1 / 10⟩ : ℂ) ∈ stubBox := hmem _ ⟨by norm_num, by norm_num⟩
  have hloσ := hdown _ hlo (by norm_num)
  have hhiσ := hup _ hhi (by norm_num)
  have key : ∀ f : ℂ → Y, ContinuousOn f stubBox →
      (∀ z ∈ stubBox, π (f z) = L.stripPoint x z) →
      f ⟨0, -(1 / 10)⟩ = L.onSheet s i x ⟨0, -(1 / 10)⟩ →
      f ⟨0, 1 / 10⟩ = L.onSheet s (1 - i) x ⟨0, 1 / 10⟩ → ∃ C : Set Y, IsPreconnected C ∧
      (∀ y ∈ C, ∃ v ∈ Ioo (-(1 / 5) : ℝ) (1 / 5), π y = L.stripPoint x ⟨0, v⟩) ∧
      L.onSheet s i x ⟨0, -(1 / 10)⟩ ∈ C ∧ L.onSheet s (1 - i) x ⟨0, 1 / 10⟩ ∈ C := by
    intro f hf hfp h1 h2
    refine ⟨(fun v : ℝ => f ⟨0, v⟩) '' Ioo (-(1 / 5)) (1 / 5),
      isPreconnected_Ioo.image _ (hf.comp continuous_axisPoint.continuousOn hmem), ?_,
      ⟨_, ⟨by norm_num, by norm_num⟩, h1⟩, ⟨_, ⟨by norm_num, by norm_num⟩, h2⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, hfp _ (hmem v hv)⟩
  by_cases hi : i = parity (L.num x + 1)
  · refine key σ hσ hσp (hi ▸ hloσ) ?_
    rw [hhiσ, hi, parity_flip, sub_sub_cancel]
  · have hi' : i = parity (L.num x) := by
      rw [eq_one_sub hi, parity_flip, sub_sub_cancel]
    subst hi'
    refine key τ hτ hτp ?_ ?_
    · refine (L.eq_onSheet_or hall (hτp _ hlo)
        (L.axisPoint_mem_offSet x ⟨by norm_num, by norm_num⟩ (by norm_num)) _).resolve_right
          fun h => hστ _ hlo (hloσ.trans h.symm)
    · rw [← parity_flip]
      refine (L.eq_onSheet_or hall (hτp _ hhi)
        (L.axisPoint_mem_offSet x ⟨by norm_num, by norm_num⟩ (by norm_num)) _).resolve_left
          fun h => hστ _ hhi (hhiσ.trans h.symm)

include hπ hs hne hall in
/-- **A piece of the circle over the under strand across the stub after the gap.** -/
theorem exists_axisPiece (hc : L.IsStripCircles π root s α β) (x : X) (k : ℕ) {a b : ℝ}
    (ha : a ∈ Ioo (-1) (-(1 / 5))) (hb : b ∈ Ioo (1 / 5) (1 / 2))
    (hlo : ∀ v ∈ Ioo a 0, IsOffRims (L.num x) (parity k) v)
    (hhi : ∀ v ∈ Ioo 0 b, IsOffRims (L.num x) (parity (k + 1)) v) :
    ∃ P : Set Y, IsPreconnected P ∧ P.Nonempty ∧
      P ⊆ (⋃ a, range (α a)) \ ⋃ b, range (β b) ∧
      L.onSheet s (parity k) x ⟨0, a⟩ ∈ closure P ∧
      L.onSheet s (parity (k + 1)) x ⟨0, b⟩ ∈ closure P ∧
      ∀ v ∈ Ioo a 0, L.onSheet s (parity k) x ⟨0, v⟩ ∈ P := by
  obtain ⟨P₁, hP₁, hP₁ne, hP₁s, hP₁m, hP₁c⟩ := L.exists_sheetPiece hs hne hπ hc x (parity k)
    (ha.2.trans (by norm_num : (-(1 / 5) : ℝ) < 0)) ha.1.le (by norm_num)
    fun v hv => ⟨hv.2.ne, hlo v hv⟩
  obtain ⟨P₂, hP₂, -, hP₂s, hP₂m, hP₂c⟩ := L.exists_sheetPiece hs hne hπ hc x (parity (k + 1))
    ((by norm_num : (0 : ℝ) < 1 / 5).trans hb.1) (by norm_num) hb.2.le
    fun v hv => ⟨hv.1.ne', hhi v hv⟩
  obtain ⟨C, hC, hCp, hC₁, hC₂⟩ := L.exists_axisFlip hπ hs hne hall x (parity k)
  rw [← parity_flip] at hC₂
  have hCs : C ⊆ (⋃ a, range (α a)) \ ⋃ b, range (β b) := fun y hy => by
    obtain ⟨v, ⟨v1, v2⟩, hv⟩ := hCp y hy
    refine ⟨L.mem_alpha_of_lowerArc hc (Or.inl rfl) hv
      (mem_lowerArc_cross.2 ⟨rfl, by constructor <;> linarith⟩),
      L.notMem_beta_near hc ?_ hv (fun h => ?_) (fun h => ?_) fun h => ?_⟩
    · dsimp only
      rw [abs_zero]
      linarith [abs_lt.2 (⟨v1, v2⟩ : -(1 / 5) < v ∧ v < 1 / 5)]
    · linarith [(mem_upperArc_south.1 h).2.2]
    · rcases axisPoint_mem_eastRim h with h' | h' <;> linarith
    · rcases axisPoint_mem_northRim (by linarith) h with h' | h' | h' <;> linarith
  refine ⟨P₁ ∪ C ∪ P₂, ?_, hP₁ne.mono (subset_union_left.trans subset_union_left),
    union_subset (union_subset hP₁s hCs) hP₂s, ?_, ?_, fun v hv => Or.inl (Or.inl (hP₁m v hv))⟩
  · exact IsPreconnected.union' ⟨_, Or.inr hC₂,
      hP₂m _ ⟨by norm_num, by linarith [hb.1]⟩⟩
      (IsPreconnected.union' ⟨_, hP₁m _ ⟨by linarith [ha.2], by norm_num⟩, hC₁⟩ hP₁ hC) hP₂
  · refine closure_mono (subset_union_left.trans subset_union_left)
      (hP₁c a ⟨le_rfl, by linarith [ha.2]⟩ _ ?_
        (Or.inr ⟨⟨ha.1, by linarith [ha.2]⟩, by linarith [ha.2], rfl⟩))
    exact L.pi_onSheet hs _ (L.axisPoint_mem_offSet x ⟨ha.1, by linarith [ha.2]⟩
      (by linarith [ha.2]))
  · refine closure_mono subset_union_right
      (hP₂c b ⟨by linarith [hb.1], le_rfl⟩ _ ?_
        (Or.inr ⟨⟨by linarith [hb.1], hb.2⟩, by linarith [hb.1], rfl⟩))
    exact L.pi_onSheet hs _ (L.axisPoint_mem_offSet x ⟨by linarith [hb.1], hb.2⟩
      (by linarith [hb.1]))

section Sites

variable (hc : L.IsStripCircles π root s α β)
include hπ hs hne hall hc

/-- The piece between the first two named crossings, through the stub after the gap. -/
theorem exists_alphaPiece_zero_one (x : X) : ∃ P : Set Y, IsPreconnected P ∧ P.Nonempty ∧
    P ⊆ (⋃ a, range (α a)) \ (⋃ b, range (β b)) ∧
    L.sitePoint π s x 0 ∈ closure P ∧ L.sitePoint π s x 1 ∈ closure P ∧
    ∀ v ∈ Ioo (-(2 / 5) : ℝ) 0, L.onSheet s (parity (L.num x)) x ⟨0, v⟩ ∈ P := by
  rw [L.sitePoint_of_ne π s (by decide), L.sitePoint_of_ne π s (by decide)]
  exact L.exists_axisPiece hπ hs hne hall hc x (L.num x) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
    (fun v hv => isOffRims_parity (by linarith [hv.1]) (by linarith [hv.2]))
    fun v hv => isOffRims_parity_succ (by linarith [hv.1]) (by linarith [hv.2])
      (by linarith [hv.2])

/-- The piece between the next two named crossings, through the stub after the gap. -/
theorem exists_alphaPiece_two_three (x : X) : ∃ P : Set Y, IsPreconnected P ∧ P.Nonempty ∧
    P ⊆ (⋃ a, range (α a)) \ (⋃ b, range (β b)) ∧
    L.sitePoint π s x 2 ∈ closure P ∧ L.sitePoint π s x 3 ∈ closure P ∧
    ∀ v ∈ Ioo (-(2 / 5) : ℝ) 0, L.onSheet s (parity (L.num x + 1)) x ⟨0, v⟩ ∈ P := by
  have hp : parity (L.num x + 1 + 1) = parity (L.num x) :=
    Fin.ext (by simp only [parity]; omega)
  obtain ⟨P, hP, hne', hsub, ha, hb, hm⟩ := L.exists_axisPiece hπ hs hne hall hc x (L.num x + 1)
    (a := -(9 / 20)) (b := 7 / 20) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (fun v hv => isOffRims_parity_succ (by linarith [hv.1]) (by linarith [hv.2])
      (by linarith [hv.2]))
    fun v hv => by
      rw [hp]
      exact isOffRims_parity (by linarith [hv.1]) (by linarith [hv.2])
  rw [hp] at hb
  rw [L.sitePoint_of_ne π s (by decide), L.sitePoint_of_ne π s (by decide)]
  exact ⟨P, hP, hne', hsub, hb, ha, fun v hv => hm v ⟨by linarith [hv.1], hv.2⟩⟩

/-- **The pieces of the alpha circles between named crossings.** -/
theorem exists_alphaPiece (x : X) {i j : Fin 8}
    (hij : (i, j) ∈ [((0 : Fin 8), (1 : Fin 8)), (0, 6), (2, 3), (2, 7), (3, 6), (1, 7)]) :
    ∃ P : Set Y, IsPreconnected P ∧ P.Nonempty ∧ P ⊆ (⋃ a, range (α a)) \ (⋃ b, range (β b)) ∧
      L.sitePoint π s x i ∈ closure P ∧ L.sitePoint π s x j ∈ closure P := by
  have hbot : L.stripPoint x ⟨0, -1⟩ ∈ L.data.carrier :=
    L.stripPoint_lowerEnd_mem_carrier x .cross false
  have htop : L.stripPoint x ⟨0, 1 / 2⟩ ∈ L.data.carrier :=
    L.stripPoint_lowerEnd_mem_carrier x .cross true
  have hp := L.proj_sitePoint hπ hs x
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨P, h1, h2, h3, h4, h5, -⟩ := L.exists_alphaPiece_zero_one hπ hs hne hall hc x
    exact ⟨P, h1, h2, h3, h4, h5⟩
  · obtain ⟨P, h1, h2, h3, -, h5⟩ := L.exists_sheetPiece hs hne hπ hc x (parity (L.num x))
      (a := -1) (b := -(2 / 5)) (by norm_num) le_rfl (by norm_num) fun v hv =>
      ⟨by linarith [hv.2], isOffRims_parity (by linarith [hv.2]) (by linarith [hv.2])⟩
    exact ⟨P, h1, h2, h3, h5 _ ⟨by norm_num, le_rfl⟩ _ (hp 0) (Or.inr ⟨⟨by norm_num, by norm_num⟩,
      by norm_num, L.sitePoint_of_ne π s (by decide)⟩),
      h5 _ ⟨le_rfl, by norm_num⟩ _ (hp 6) (Or.inl hbot)⟩
  · obtain ⟨P, h1, h2, h3, h4, h5, -⟩ := L.exists_alphaPiece_two_three hπ hs hne hall hc x
    exact ⟨P, h1, h2, h3, h4, h5⟩
  · obtain ⟨P, hP, hPne, hPs, -, hPc⟩ := L.exists_sheetPiece hs hne hπ hc x (parity (L.num x))
      (a := 7 / 20) (b := 1 / 2) (by norm_num) (by norm_num) le_rfl fun v hv =>
      ⟨by linarith [hv.1], isOffRims_parity (by linarith [hv.1]) (by linarith [hv.1])⟩
    obtain ⟨Q, hQ, -, hQs, -, hQc⟩ := L.exists_sheetPiece hs hne hπ hc x (parity (L.num x + 1))
      (a := 9 / 20) (b := 1 / 2) (by norm_num) (by norm_num) le_rfl fun v hv =>
      ⟨by linarith [hv.1], isOffRims_parity_succ (by linarith [hv.1]) (by linarith [hv.1])
        (by linarith [hv.1])⟩
    obtain ⟨y, hy, -⟩ := existsUnique_of_mem hπ htop
    have hyP : y ∈ closure P := hPc _ ⟨by norm_num, le_rfl⟩ y hy (Or.inl htop)
    have hyQ : y ∈ closure Q := hQc _ ⟨by norm_num, le_rfl⟩ y hy (Or.inl htop)
    have hys : y ∈ (⋃ a, range (α a)) \ ⋃ b, range (β b) := by
      refine ⟨L.mem_alpha_of_lowerArc hc (Or.inl rfl) hy (mem_lowerArc_cross.2
        ⟨rfl, by norm_num⟩), L.notMem_beta_near hc (by norm_num) hy (fun h => ?_) (fun h => ?_)
        fun h => ?_⟩
      · linarith [(mem_upperArc_south.1 h).2.2]
      · rcases axisPoint_mem_eastRim h with h' | h' <;> linarith
      · rcases axisPoint_mem_northRim le_rfl h with h' | h' | h' <;> linarith
    refine ⟨(P ∪ {y}) ∪ (Q ∪ {y}), IsPreconnected.union' ⟨y, Or.inr rfl, Or.inr rfl⟩
      (hP.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.2 hyP)))
      (hQ.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.2 hyQ))),
      hPne.mono (subset_union_left.trans subset_union_left),
      union_subset (union_subset hPs (singleton_subset_iff.2 hys))
        (union_subset hQs (singleton_subset_iff.2 hys)), ?_, ?_⟩
    · exact closure_mono (subset_union_left.trans subset_union_left)
        (hPc _ ⟨le_rfl, by norm_num⟩ _ (hp 2) (Or.inr ⟨⟨by norm_num, by norm_num⟩,
          by norm_num, L.sitePoint_of_ne π s (by decide)⟩))
    · exact closure_mono (subset_union_left.trans subset_union_right)
        (hQc _ ⟨le_rfl, by norm_num⟩ _ (hp 7) (Or.inr ⟨⟨by norm_num, by norm_num⟩,
          by norm_num, L.sitePoint_of_ne π s (by decide)⟩))
  · obtain ⟨P, h1, h2, h3, -, h5⟩ := L.exists_sheetPiece hs hne hπ hc x (parity (L.num x + 1))
      (a := -1) (b := -(9 / 20)) (by norm_num) le_rfl (by norm_num) fun v hv =>
      ⟨by linarith [hv.2], isOffRims_parity_succ (by linarith [hv.2]) (by linarith [hv.2])
        (by linarith [hv.2])⟩
    exact ⟨P, h1, h2, h3, h5 _ ⟨by norm_num, le_rfl⟩ _ (hp 3) (Or.inr ⟨⟨by norm_num, by norm_num⟩,
      by norm_num, L.sitePoint_of_ne π s (by decide)⟩),
      h5 _ ⟨le_rfl, by norm_num⟩ _ (hp 6) (Or.inl hbot)⟩
  · obtain ⟨P, h1, h2, h3, -, h5⟩ := L.exists_sheetPiece hs hne hπ hc x (parity (L.num x + 1))
      (a := 67 / 160) (b := 9 / 20) (by norm_num) (by norm_num) (by norm_num) fun v hv =>
      ⟨by linarith [hv.1], isOffRims_parity_succ (by linarith [hv.1]) (by linarith [hv.1])
        (by linarith [hv.2])⟩
    exact ⟨P, h1, h2, h3, h5 _ ⟨le_rfl, by norm_num⟩ _ (hp 1) (Or.inr ⟨⟨by norm_num, by norm_num⟩,
      by norm_num, L.sitePoint_of_ne π s (by decide)⟩),
      h5 _ ⟨by norm_num, le_rfl⟩ _ (hp 7) (Or.inr ⟨⟨by norm_num, by norm_num⟩,
      by norm_num, L.sitePoint_of_ne π s (by decide)⟩)⟩

/-! ### The pieces of the beta circles -/

omit hπ hne hall [T2Space Y] in
/-- The lift of a part of a loop off the alpha circles. -/
theorem exists_rimPiece (x : X) {r : UpperRole (L.num x)} (hr : r ≠ .south) {S : Set ℂ}
    (hS : IsPreconnected S) (hSne : S.Nonempty) (hSr : S ⊆ upperRim (L.turn x) r)
    (hSA : ∀ z ∈ S, z ∈ coreBox ∧ z.re ≠ 0 ∧ (z.im = 0 → z.re < 2)) {i j : Fin 8}
    (hi6 : i ≠ 6) (hj6 : j ≠ 6) (hi : siteSheet (L.num x) i = upperSheet r)
    (hj : siteSheet (L.num x) j = upperSheet r) (hic : sitePlace i ∈ closure S)
    (hjc : sitePlace j ∈ closure S) :
    ∃ P : Set Y, IsPreconnected P ∧ P.Nonempty ∧ P ⊆ (⋃ b, range (β b)) \ (⋃ a, range (α a)) ∧
      L.sitePoint π s x i ∈ closure P ∧ L.sitePoint π s x j ∈ closure P := by
  have hoff : S ⊆ L.offSet x := fun z hz => L.mem_offSet_of_upperRim (hSr hz)
  have hcl : ∀ k, k ≠ 6 → siteSheet (L.num x) k = upperSheet r → sitePlace k ∈ closure S →
      L.sitePoint π s x k ∈ closure (L.onSheet s (upperSheet r) x '' S) := by
    intro k hk hks hkc
    obtain ⟨r', -, -, hr'⟩ := sitePlace_mem_upperRim (e := L.turn x) (n := L.num x) hk
    rw [L.sitePoint_of_ne π s hk, hks]
    exact L.onSheet_mem_closure hoff (L.mem_offSet_of_upperRim hr') hkc
  refine ⟨L.onSheet s (upperSheet r) x '' S,
    hS.image _ ((L.continuousOn_onSheet_offSet _).mono hoff),
    hSne.image _, ?_, hcl i hi6 hi hic, hcl j hj6 hj hjc⟩
  rintro _ ⟨z, hz, rfl⟩
  have hp := L.pi_onSheet hs (upperSheet r) (hoff hz)
  refine ⟨(hc.beta_rim x r hr z (hSr hz) (hoff hz) _ hp).2 (L.onSheet_eq s _ (hoff hz)),
    fun h => ?_⟩
  obtain ⟨hbox, hre, him⟩ := hSA z hz
  obtain ⟨x', z', e, h'⟩ := hc.alpha_over _ h
  have hz' : z' ∈ strip (L.turn x') (L.num x') := by
    rcases h' with h' | ⟨q, -, -, h'⟩
    exacts [gapDisc_subset_strip h'.1, lowerArc_subset_strip q h']
  obtain ⟨rfl, rfl⟩ := L.place_inj (coreBox_subset_strip hbox) hz'
    (equatorPoint_injective (hp.symm.trans e))
  rcases h' with h' | ⟨q, hq, -, h'⟩
  · exact notMem_gapRim_of_coreBox hbox h'
  · rcases lowerArc_coreBox_cases hq hbox h' with h' | ⟨h0, h2⟩
    · exact hre h'
    · exact absurd (him h0) (not_lt.2 h2)

omit hπ hne hall [T2Space Y] in
/-- **The pieces of the beta circles between named crossings.** -/
theorem exists_betaPiece (x : X) {i j : Fin 8}
    (hij : (i, j) ∈ [((0 : Fin 8), (2 : Fin 8)), (0, 4), (2, 4), (1, 3), (1, 7)]) :
    ∃ P : Set Y, IsPreconnected P ∧ P.Nonempty ∧ P ⊆ (⋃ b, range (β b)) \ (⋃ a, range (α a)) ∧
      L.sitePoint π s x i ∈ closure P ∧ L.sitePoint π s x j ∈ closure P := by
  have hcore : ∀ {u v : ℝ}, -(7 / 8) ≤ u → u ≤ 11 / 5 → -(9 / 20) ≤ v → v ≤ 9 / 20 →
      (⟨u, v⟩ : ℂ) ∈ coreBox := fun h1 h2 h3 h4 =>
    ⟨⟨show -(9 / 10) < _ by linarith, show _ < (23 / 10 : ℝ) by linarith⟩,
      show -(12 / 25) < _ by linarith, show _ < (12 / 25 : ℝ) by linarith⟩
  have hrow : ∀ {I : Set ℝ} {c : ℝ}, Convex ℝ I → IsPreconnected (I ×ℂ {c} : Set ℂ) :=
    fun hI => ((hI.linear_preimage Complex.reLm).inter
      ((convex_singleton _).linear_preimage Complex.imLm)).isPreconnected
  have hcol : ∀ {c : ℝ} {I : Set ℝ}, Convex ℝ I → IsPreconnected ({c} ×ℂ I : Set ℂ) :=
    fun hI => (((convex_singleton _).linear_preimage Complex.reLm).inter
      (hI.linear_preimage Complex.imLm)).isPreconnected
  have hclo : ∀ {I J : Set ℝ} {z : ℂ}, z.re ∈ closure I → z.im ∈ closure J →
      z ∈ closure (I ×ℂ J) := fun h1 h2 => by
    rw [Complex.closure_reProdIm]
    exact ⟨h1, h2⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine L.exists_rimPiece hs hc x (r := .east) (by simp)
      (S := (Ico (-(7 / 10)) 0 ×ℂ {(-(2 / 5) : ℝ)}) ∪
        (({(-(7 / 10) : ℝ)} ×ℂ Icc (-(2 / 5)) (7 / 20)) ∪ (Ico (-(7 / 10)) 0 ×ℂ {(7 / 20 : ℝ)})))
      ?_ ?_ ?_ ?_ (by decide) (by decide) rfl rfl ?_ ?_
    · refine IsPreconnected.union (⟨-(7 / 10), -(2 / 5)⟩ : ℂ) ⟨⟨le_rfl, by norm_num⟩, rfl⟩
        (Or.inl ⟨rfl, le_rfl, by norm_num⟩) (hrow (convex_Ico _ _)) ?_
      exact IsPreconnected.union (⟨-(7 / 10), 7 / 20⟩ : ℂ) ⟨rfl, by norm_num, le_rfl⟩
        ⟨⟨le_rfl, by norm_num⟩, rfl⟩ (hcol (convex_Icc _ _)) (hrow (convex_Ico _ _))
    · exact ⟨⟨-(7 / 10), -(2 / 5)⟩, Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩⟩
    · rintro ⟨u, v⟩ (⟨⟨h1, h2⟩, rfl : v = _⟩ | ⟨rfl : u = _, h1, h2⟩ | ⟨⟨h1, h2⟩, rfl : v = _⟩) <;>
        dsimp only at h1 h2
      · exact mem_eastRim_of_side ⟨h1, show u ≤ _ by linarith⟩ (by norm_num)
          (Or.inr (Or.inr (Or.inl rfl)))
      · exact mem_eastRim_of_side (by norm_num) ⟨h1, h2⟩ (Or.inl rfl)
      · exact mem_eastRim_of_side ⟨h1, show u ≤ _ by linarith⟩ (by norm_num)
          (Or.inr (Or.inr (Or.inr rfl)))
    · rintro ⟨u, v⟩ (⟨⟨h1, h2⟩, rfl : v = _⟩ | ⟨rfl : u = _, h1, h2⟩ | ⟨⟨h1, h2⟩, rfl : v = _⟩) <;>
        dsimp only at h1 h2 ⊢ <;>
        exact ⟨hcore (by linarith) (by linarith) (by linarith) (by linarith),
          by linarith, fun _ => by linarith⟩
    · exact closure_mono subset_union_left (hclo (by norm_num [sitePlace_values])
        (subset_closure rfl))
    · exact closure_mono (subset_union_right.trans subset_union_right)
        (hclo (by norm_num [sitePlace_values]) (subset_closure rfl))
  · refine L.exists_rimPiece hs hc x (r := .east) (by simp)
      (S := (Ioc 0 (11 / 5) ×ℂ {(-(2 / 5) : ℝ)}) ∪ ({(11 / 5 : ℝ)} ×ℂ Ico (-(2 / 5)) 0))
      ?_ ?_ ?_ ?_ (by decide) (by decide) rfl rfl ?_ ?_
    · exact IsPreconnected.union (⟨11 / 5, -(2 / 5)⟩ : ℂ) ⟨⟨by norm_num, le_rfl⟩, rfl⟩
        ⟨rfl, le_rfl, by norm_num⟩ (hrow (convex_Ioc _ _)) (hcol (convex_Ico _ _))
    · exact ⟨⟨11 / 5, -(2 / 5)⟩, Or.inl ⟨⟨by norm_num, le_rfl⟩, rfl⟩⟩
    · rintro ⟨u, v⟩ (⟨⟨h1, h2⟩, rfl : v = _⟩ | ⟨rfl : u = _, h1, h2⟩) <;> dsimp only at h1 h2
      · exact mem_eastRim_of_side ⟨show _ ≤ u by linarith, h2⟩ (by norm_num)
          (Or.inr (Or.inr (Or.inl rfl)))
      · exact mem_eastRim_of_side (by norm_num) ⟨h1, show v ≤ _ by linarith⟩
          (Or.inr (Or.inl rfl))
    · rintro ⟨u, v⟩ (⟨⟨h1, h2⟩, rfl : v = _⟩ | ⟨rfl : u = _, h1, h2⟩) <;>
        dsimp only at h1 h2 ⊢ <;>
        exact ⟨hcore (by linarith) (by linarith) (by linarith) (by linarith),
          by linarith, fun h => by linarith⟩
    · exact closure_mono subset_union_left (hclo (by norm_num [sitePlace_values])
        (subset_closure rfl))
    · exact closure_mono subset_union_right (hclo (subset_closure rfl)
        (by norm_num [sitePlace_values]))
  · refine L.exists_rimPiece hs hc x (r := .east) (by simp)
      (S := (Ioc 0 (11 / 5) ×ℂ {(7 / 20 : ℝ)}) ∪ ({(11 / 5 : ℝ)} ×ℂ Ioc 0 (7 / 20)))
      ?_ ?_ ?_ ?_ (by decide) (by decide) rfl rfl ?_ ?_
    · exact IsPreconnected.union (⟨11 / 5, 7 / 20⟩ : ℂ) ⟨⟨by norm_num, le_rfl⟩, rfl⟩
        ⟨rfl, by norm_num, le_rfl⟩ (hrow (convex_Ioc _ _)) (hcol (convex_Ioc _ _))
    · exact ⟨⟨11 / 5, 7 / 20⟩, Or.inl ⟨⟨by norm_num, le_rfl⟩, rfl⟩⟩
    · rintro ⟨u, v⟩ (⟨⟨h1, h2⟩, rfl : v = _⟩ | ⟨rfl : u = _, h1, h2⟩) <;> dsimp only at h1 h2
      · exact mem_eastRim_of_side ⟨show _ ≤ u by linarith, h2⟩ (by norm_num)
          (Or.inr (Or.inr (Or.inr rfl)))
      · exact mem_eastRim_of_side (by norm_num) ⟨show _ ≤ v by linarith, h2⟩
          (Or.inr (Or.inl rfl))
    · rintro ⟨u, v⟩ (⟨⟨h1, h2⟩, rfl : v = _⟩ | ⟨rfl : u = _, h1, h2⟩) <;>
        dsimp only at h1 h2 ⊢ <;>
        exact ⟨hcore (by linarith) (by linarith) (by linarith) (by linarith),
          by linarith, fun h => by linarith⟩
    · exact closure_mono subset_union_left (hclo (by norm_num [sitePlace_values])
        (subset_closure rfl))
    · exact closure_mono subset_union_right (hclo (subset_closure rfl)
        (by norm_num [sitePlace_values]))
  · have hg : Continuous fun v : ℝ => (⟨bendLeft v, v⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_bendLeft.prodMk continuous_id)
    obtain ⟨hl, hr'⟩ := bend_of_le (y := -(9 / 20 : ℝ)) (by norm_num)
    refine L.exists_rimPiece hs hc x (r := .north) (by simp)
      (S := (Ico (-(3 / 4)) 0 ×ℂ {(-(9 / 20) : ℝ)}) ∪
        (fun v : ℝ => (⟨bendLeft v, v⟩ : ℂ)) '' Ico (-(9 / 20)) (67 / 160))
      ?_ ?_ ?_ ?_ (by decide) (by decide) rfl rfl ?_ ?_
    · exact IsPreconnected.union (⟨-(3 / 4), -(9 / 20)⟩ : ℂ) ⟨⟨le_rfl, by norm_num⟩, rfl⟩
        ⟨_, ⟨le_rfl, by norm_num⟩, Complex.ext hl rfl⟩ (hrow (convex_Ico _ _))
        (isPreconnected_Ico.image _ hg.continuousOn)
    · exact ⟨⟨-(3 / 4), -(9 / 20)⟩, Or.inl ⟨⟨le_rfl, by norm_num⟩, rfl⟩⟩
    · rintro w (⟨⟨h1, h2⟩, h3⟩ | ⟨v, hv, rfl⟩)
      · refine mem_northRim_of_side ?_ ⟨h3.ge, by rw [show w.im = _ from h3]; norm_num⟩
          (Or.inr (Or.inr h3))
        rw [show w.im = _ from h3, hl, hr']
        exact ⟨h1, by linarith⟩
      · exact bendLeftPoint_mem_northRim ⟨hv.1, by linarith [hv.2]⟩
    · rintro w (⟨⟨h1, h2⟩, h3⟩ | ⟨v, ⟨h1, h2⟩, rfl⟩)
      · have h3' : w.im = -(9 / 20) := h3
        exact ⟨hcore (u := w.re) (v := w.im) (by linarith) (by linarith) (by linarith)
          (by linarith), h2.ne, fun _ => by linarith⟩
      · obtain ⟨b1, b2⟩ := bendLeft_neg h2
        exact ⟨hcore (by linarith) (by linarith) h1 (by linarith), b2.ne,
          fun _ => show bendLeft v < 2 by linarith⟩
    · refine closure_mono subset_union_right
        (image_closure_subset_closure_image hg ⟨67 / 160, ?_, Complex.ext ?_ rfl⟩)
      · rw [closure_Ico (by norm_num)]
        exact ⟨by norm_num, le_rfl⟩
      · show bendLeft (67 / 160) = (0 : ℝ)
        rw [(bend_of_mid (by norm_num) (by norm_num)).1]
        norm_num
    · exact closure_mono subset_union_left (hclo (by norm_num [sitePlace_values])
        (subset_closure rfl))
  · have hg : Continuous fun v : ℝ => (⟨bendLeft v, v⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_bendLeft.prodMk continuous_id)
    have hends : bendLeft (67 / 160) = 0 ∧ bendLeft (9 / 20) = 0 := by
      rw [(bend_of_mid (by norm_num) (by norm_num)).1,
        (bend_of_down (by norm_num) (by norm_num)).1]
      norm_num
    refine L.exists_rimPiece hs hc x (r := .north) (by simp)
      (S := (fun v : ℝ => (⟨bendLeft v, v⟩ : ℂ)) '' Ioo (67 / 160) (9 / 20))
      (isPreconnected_Ioo.image _ hg.continuousOn) ((nonempty_Ioo.2 (by norm_num)).image _)
      ?_ ?_ (by decide) (by decide) rfl rfl ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact bendLeftPoint_mem_northRim ⟨by linarith [hv.1], hv.2.le⟩
    · rintro _ ⟨v, ⟨h1, h2⟩, rfl⟩
      obtain ⟨b1, b2⟩ := bendLeft_pos h1 h2
      exact ⟨hcore (by linarith) (by linarith) (by linarith) h2.le, b1.ne',
        fun _ => show bendLeft v < 2 by linarith⟩
    · refine image_closure_subset_closure_image hg ⟨67 / 160, ?_, Complex.ext hends.1 rfl⟩
      rw [closure_Ioo (by norm_num)]
      exact ⟨le_rfl, by norm_num⟩
    · refine image_closure_subset_closure_image hg ⟨9 / 20, ?_, Complex.ext hends.2 rfl⟩
      rw [closure_Ioo (by norm_num)]
      exact ⟨by norm_num, le_rfl⟩

end Sites

end StripLayout

end FloerAnalysis.BDC

end
