/-
Figures made straight in all tubes of a system.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.SmallCoupons
import Canon.Homfly.GraphBasis.Proofs.Spanning.TubeStrands
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Tubes that go on to a face

A tube may go on to a face of the cube.  A figure that is straight there near the face is made
straight up to the middle of the tube by a stretch.  Then its coupons are made small, which leaves a
band of every other tube free, so that there is one strand in each of these.

## Main definitions

* `SkeinStructure.GraphBasis.tubeWindow`: the heights of the closed middle of a tube.

## Main results

* `SkeinStructure.GraphBasis.mem_closure_straight_tubes`: a figure straight in all tubes.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- The heights of the closed middle of a tube. -/
def tubeWindow (e : Option Bool) : Set ℝ :=
  midHeights ∪ tubeMid e

/-- The closed middle is in the tube. -/
theorem tubeWindow_subset (e : Option Bool) : tubeWindow e ⊆ tubeHeights e :=
  union_subset_union_left _ (Icc_subset_Icc (by norm_num) (by norm_num))

/-- The column is in the tube. -/
theorem column_subset_tube (e : Option Bool) : column ⊆ overSquare (tubeHeights e) :=
  fun _ hp => ⟨hp.1, Or.inl hp.2⟩

/-- The points of a tube that ends in both directions. -/
theorem overSquare_tubeHeights_none : overSquare (tubeHeights none) = column := by
  rw [tubeHeights, tubeMid, union_eq_self_of_subset_right
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num)))]
  rfl

/-- The closed middle of a tube that ends in both directions. -/
theorem tubeWindow_none : tubeWindow none = midHeights :=
  union_eq_self_of_subset_right Ioo_subset_Icc_self

/-- **Heights moved to the middle.**  A height `z₀` of the middle can be moved to its end, so that
the heights beyond it become the closed middle. -/
private theorem exists_profile (up : Bool) {z₀ : ℝ} (hz₀ : z₀ ∈ tubeMid (some up)) :
    ∃ lo hi w : ℝ, lo < z₀ ∧ lo < w ∧ z₀ < hi ∧ w < hi ∧ Icc lo hi ⊆ tubeHeights (some up) ∧
      ∀ g : ℝ → ℝ, StrictMono g → Surjective g → g z₀ = w → (∀ t ∉ Ioo lo hi, g t = t) →
        (∀ u ∈ tubeHeights (some up), g u ∈ tubeHeights (some up)) ∧
        (∀ u ∈ tubeHeights (some up), g u ∈ tubeWindow (some up) ↔ u ∈ beyond up z₀) ∧
        ∀ v ∈ tubeWindow (some up), ∃ u ∈ tubeHeights (some up) ∩ beyond up z₀, g u = v := by
  cases up
  · have eH : ∀ u, u ∈ tubeWindow (some false) ↔ -2 < u ∧ u ≤ 5 / 8 := fun u => by
      simp only [tubeWindow, midHeights, tubeMid, mem_union, mem_Icc, mem_Ioo]
      constructor
      · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
      · rintro ⟨h, h'⟩
        rcases le_or_gt (3 / 8) u with h'' | h''
        · exact Or.inl ⟨h'', h'⟩
        · exact Or.inr ⟨h, by linarith⟩
    have eB : ∀ u, u ∈ tubeHeights (some false) ↔ -2 < u ∧ u ≤ 2 := fun u => by
      simp only [tubeHeights, tubeMid, mem_union, mem_Icc, mem_Ioo]
      constructor
      · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
      · rintro ⟨h, h'⟩
        rcases le_or_gt (-1) u with h'' | h''
        · exact Or.inl ⟨h'', h'⟩
        · exact Or.inr ⟨h, by linarith⟩
    obtain ⟨h₁, h₂⟩ : z₀ ∈ Ioo (-2 : ℝ) (5 / 8) := hz₀
    refine ⟨(z₀ - 2) / 2, 2, 5 / 8, by linarith, by linarith, by linarith, by norm_num,
      fun u hu => (eB u).2 ⟨by linarith [hu.1], hu.2⟩, fun g gm gs gz gf => ?_⟩
    have g3 : g (-2) = -2 := gf _ fun h => by linarith [h.1]
    have g2 : g 2 = 2 := gf _ fun h => lt_irrefl _ h.2
    refine ⟨fun u hu => (eB _).2 ⟨g3 ▸ gm ((eB u).1 hu).1, g2 ▸ gm.monotone ((eB u).1 hu).2⟩,
      fun u hu => ?_, fun v hv => ?_⟩
    · rw [eH, ← gz, gm.le_iff_le]
      exact and_iff_right (g3 ▸ gm ((eB u).1 hu).1)
    · obtain ⟨u, rfl⟩ := gs v
      have h := (eH _).1 hv
      have hu : u ≤ z₀ := gm.le_iff_le.1 (gz.symm ▸ h.2)
      exact ⟨u, ⟨(eB u).2 ⟨gm.lt_iff_lt.1 (g3.symm ▸ h.1), by linarith⟩, hu⟩, rfl⟩
  · have eH : ∀ u, u ∈ tubeWindow (some true) ↔ 3 / 8 ≤ u ∧ u < 3 := fun u => by
      simp only [tubeWindow, midHeights, tubeMid, mem_union, mem_Icc, mem_Ioo]
      constructor
      · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
      · rintro ⟨h, h'⟩
        rcases le_or_gt u (5 / 8) with h'' | h''
        · exact Or.inl ⟨h, h''⟩
        · exact Or.inr ⟨by linarith, h'⟩
    have eB : ∀ u, u ∈ tubeHeights (some true) ↔ -1 ≤ u ∧ u < 3 := fun u => by
      simp only [tubeHeights, tubeMid, mem_union, mem_Icc, mem_Ioo]
      constructor
      · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
      · rintro ⟨h, h'⟩
        rcases le_or_gt u 2 with h'' | h''
        · exact Or.inl ⟨h, h''⟩
        · exact Or.inr ⟨by linarith, h'⟩
    obtain ⟨h₁, h₂⟩ : z₀ ∈ Ioo (3 / 8 : ℝ) 3 := hz₀
    refine ⟨-1, (z₀ + 3) / 2, 3 / 8, by linarith, by norm_num, by linarith, by linarith,
      fun u hu => (eB u).2 ⟨hu.1, by linarith [hu.2]⟩, fun g gm gs gz gf => ?_⟩
    have g3 : g 3 = 3 := gf 3 fun h => by linarith [h.2]
    have g1 : g (-1) = -1 := gf _ fun h => lt_irrefl _ h.1
    refine ⟨fun u hu => (eB _).2 ⟨g1 ▸ gm.monotone ((eB u).1 hu).1, g3 ▸ gm ((eB u).1 hu).2⟩,
      fun u hu => ?_, fun v hv => ?_⟩
    · rw [eH, ← gz, gm.le_iff_le]
      exact and_iff_left (g3 ▸ gm ((eB u).1 hu).2)
    · obtain ⟨u, rfl⟩ := gs v
      have h := (eH _).1 hv
      have hu : z₀ ≤ u := gm.le_iff_le.1 (gz.symm ▸ h.1)
      exact ⟨u, ⟨(eB u).2 ⟨by linarith, gm.lt_iff_lt.1 (g3.symm ▸ h.2)⟩, hu⟩, rfl⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S₀ S : DecoratedSurface C} {M : DecoratedCobordism S₀ S} {G : Figure C} {O U : Set (ℝ × ℝ × ℝ)}
  {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {s : ℝ}

/-- **A tube made straight towards a face.**  A shown figure that is straight near the face in a
tube that goes on to it can be made straight up to the middle of the tube. -/
theorem IsShown.exists_endMove (hG : IsShown M G) (hGO : PointsIn G O) {up : Bool}
    (hK : IsChartInto (drawingSpace M) (overSquare (tubeHeights (some up))) U K) (hs : 0 < s)
    (hs' : s ≤ 1 / 2) (hmem : ∀ p ∈ overSquare (tubeHeights (some up)),
      K p ∈ O ↔ |p.1 - 1 / 2| < s ∧ |p.2.1 - 1 / 2| < s)
    {x : Option C} {z₀ : ℝ} (hz₀ : z₀ ∈ tubeMid (some up))
    (hst : IsStraightOver K (tubeHeights (some up) ∩ beyond up z₀) x G) :
    ∃ φ, IsSupportedIn φ (K '' overSquare (tubeHeights (some up)) ∩ O) ∧
      IsStraightOver K (tubeWindow (some up)) x (G.map φ) := by
  obtain ⟨lo, hi, w, h₁, h₂, h₃, h₄, hlh, hprof⟩ := exists_profile up hz₀
  obtain ⟨hUo, hsub, hΨ, hinj, hmaps, hdet⟩ := hK
  obtain ⟨r, hr, hr', hside, hside'⟩ := hG.exists_radius hGO (a := lo) (b := hi)
    ⟨hUo, (overSquare_mono hlh).trans hsub, hΨ, hinj, hmaps, hdet⟩ hs
    fun p hp h => (hmem p (overSquare_mono hlh hp)).1 h
  set R : ℝ := (r + s) / 2 with hR
  have hbox : {p : ℝ × ℝ × ℝ | |p.1 - 1 / 2| ≤ R ∧ |p.2.1 - 1 / 2| ≤ R ∧
      p.2.2 ∈ Icc lo hi} ⊆ overSquare (tubeHeights (some up)) := fun p hp => by
    obtain ⟨hx, hy, hz⟩ := hp
    rw [abs_le] at hx hy
    exact ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hy.1], by linarith [hy.2]⟩,
      hlh hz⟩
  have hm₁ := le_max_left z₀ w
  have hm₂ := le_max_right z₀ w
  have hm := max_lt h₃ h₄
  obtain ⟨g, φ, gc, gd, gz, -, ⟨lo', hi', hlo', hhi', gf⟩, hφ, V, hV, hVdom, hVsq, hφV⟩ :=
    exists_stretch_column hUo hΨ hinj hdet (lo := lo) (hi := hi) (a := z₀)
      (b := (max z₀ w + hi) / 2) (a' := w) (b' := (max z₀ w + hi) / 2) (r₀ := r) (r := R)
      h₁ (by linarith) (by linarith) h₂ (by linarith) (by linarith) hr.le (by linarith)
      (hbox.trans hsub)
  have gfix : ∀ t ∉ Ioo lo hi, g t = t := fun t ht =>
    gf t fun h => ht ⟨hlo'.trans_le h.1, h.2.trans_lt hhi'⟩
  obtain ⟨gm, gs⟩ := strictMono_surjective_of_eq_id gc gd
    (fun t ht => gf t fun h => by linarith [h.1] : ∀ t, t ≤ lo → g t = t)
    (fun t ht => gf t fun h => by linarith [h.2] : ∀ t, hi ≤ t → g t = t)
  obtain ⟨gB, gH, gsur⟩ := hprof g gm gs gz gfix
  set Ω : Set (ℝ × ℝ × ℝ) :=
    {p | |p.1 - 1 / 2| < R ∧ |p.2.1 - 1 / 2| < R ∧ p.2.2 ∈ Ioo lo hi} with hΩ
  have hΩbox : Ω ⊆ overSquare (tubeHeights (some up)) := fun p hp =>
    hbox ⟨hp.1.le, hp.2.1.le, Ioo_subset_Icc_self hp.2.2⟩
  have hsupp : IsSupportedIn φ (K '' overSquare (tubeHeights (some up)) ∩ O) :=
    hφ.mono fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨mem_image_of_mem _ (hΩbox hp), (hmem p (hΩbox hp)).2
      ⟨hp.1.trans (by linarith), hp.2.1.trans (by linarith)⟩⟩
  -- the figure follows the profile in the tube
  have hmove : ∀ p ∈ overSquare (tubeHeights (some up)),
      ((∃ z ∈ G.1, z.1 = K p) ∨ ∃ x ∈ G.2, ∃ q, x.1 q = K p) →
        φ (K p) = K (p.1, p.2.1, g p.2.2) := fun p hp hmem' => by
    by_cases hz : p.2.2 ∈ Icc lo hi
    · refine hφV p (hVsq ⟨hsub hp, ?_⟩)
      rcases hmem' with ⟨z, hz', e⟩ | ⟨y, hy, q, e⟩
      · exact (hside z hz' p ⟨hp.1, hz⟩ e).imp le_of_lt le_of_lt
      · exact (hside' y hy q p ⟨hp.1, hz⟩ e).imp le_of_lt le_of_lt
    · rw [gfix _ fun h => hz (Ioo_subset_Icc_self h)]
      refine hφ.apply_eq ?_
      rintro ⟨p', hp', e⟩
      obtain rfl := hinj (hsub (hΩbox hp')) (hsub hp) e
      exact hz (Ioo_subset_Icc_self hp'.2.2)
  have hback : ∀ x q, x ∈ O → q ∈ overSquare (tubeWindow (some up)) → φ x = K q →
      ((∃ z ∈ G.1, z.1 = x) ∨ ∃ y ∈ G.2, ∃ q, y.1 q = x) →
      x ∈ K '' overSquare (tubeHeights (some up) ∩ beyond up z₀) := by
    intro x q hx hq e hmem'
    have hqbox := overSquare_mono (tubeWindow_subset _) hq
    have hqO : φ x ∈ O := (hsupp.mono inter_subset_right).apply_mem_iff.2 hx
    obtain ⟨⟨p, hp, rfl⟩, -⟩ := hsupp.apply_mem_iff.1
      (show φ x ∈ K '' overSquare (tubeHeights (some up)) ∩ O from
        ⟨e ▸ mem_image_of_mem _ hqbox, hqO⟩)
    have hqp : q = (p.1, p.2.1, g p.2.2) :=
      hinj (hsub hqbox) (hsub ⟨hp.1, gB _ hp.2⟩) (e.symm.trans (hmove p hp hmem'))
    rw [hqp] at hq
    exact ⟨p, ⟨hp.1, hp.2, (gH _ hp.2).1 hq.2⟩, rfl⟩
  -- the derivative on the axis
  have hsq : ∀ u ∈ tubeHeights (some up),
      ((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ) ∈ overSquare (tubeHeights (some up)) := fun u hu =>
    ⟨⟨by norm_num [unitSquare], by norm_num [unitSquare]⟩, hu⟩
  have haxis : ∀ u ∈ tubeHeights (some up), ∀ c (a b k : ℝ),
      (φ (push K ((1 / 2, 1 / 2, u), (0, 0, a), (b, 0, k), c)).1,
        fderiv ℝ φ (K (1 / 2, 1 / 2, u)) (fderiv ℝ K (1 / 2, 1 / 2, u) (0, 0, a)),
        fderiv ℝ φ (K (1 / 2, 1 / 2, u)) (fderiv ℝ K (1 / 2, 1 / 2, u) (b, 0, k)), c) =
      push K ((1 / 2, 1 / 2, g u), (0, 0, deriv g u * a), (b, 0, deriv g u * k), (c : C)) :=
    fun u hu c a b k => by
    have hpuV : ((1 / 2, 1 / 2, u) : ℝ × ℝ × ℝ) ∈ V :=
      hVsq ⟨hsub (hsq u hu), by simpa using hr.le, by simpa using hr.le⟩
    have key := fderiv_stretch_apply hUo hΨ gc hV hVdom hφV hpuV (hsub (hsq _ (gB u hu)))
    simp only [push, key, hφV _ hpuV]
  have hdg : ∀ u, deriv g u ≠ 0 := fun u => (gd u).ne'
  refine ⟨φ, hsupp, ?_, ?_⟩
  · rintro z ⟨q, hq, e⟩
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc, u, hu, a, ha, b, hb, k, rfl⟩ := (hst.1 z (hback _ q (hGO.1 z hz) hq e.symm
        (Or.inl ⟨z, hz, rfl⟩))).1 hz
      exact ⟨c, hc, g u, (gH u hu.1).2 hu.2, _, mul_pos (gd u) ha, b, hb, _, haxis u hu.1 c a b k⟩
    · rintro ⟨c, hc, v, hv, a, ha, b, hb, k, rfl⟩
      obtain ⟨u, hu, rfl⟩ := gsur v hv
      refine ⟨_, (hst.1 (push K ((1 / 2, 1 / 2, u), (0, 0, a / deriv g u),
        (b, 0, k / deriv g u), c)) ⟨_, ⟨(hsq u hu.1).1, hu⟩, rfl⟩).2
          ⟨c, hc, u, hu, _, div_pos ha (gd u), b, hb, _, rfl⟩, ?_⟩
      refine (haxis u hu.1 c _ b _).trans ?_
      rw [mul_div_cancel₀ _ (hdg u), mul_div_cancel₀ _ (hdg u)]
  · rintro _ ⟨y, hy, rfl⟩ q' ⟨q, hq, e⟩
    exact hst.2 y hy q' (hback _ q (hGO.2 y hy q') hq e.symm (Or.inr ⟨y, hy, q', rfl⟩))

/-- The closed middle of a tube that goes on to a face is closed away from the face. -/
private theorem eventually_notMem_window {up : Bool}
    (hK : ContinuousOn K (overSquare (tubeHeights (some up)))) {l : ℝ}
    (hlim : ∀ η > 0, ∃ z₀ ∈ tubeMid (some up),
      ∀ p ∈ overSquare (tubeHeights (some up) ∩ beyond up z₀), |(K p).2.2 - l| < η)
    {x : ℝ × ℝ × ℝ} (hx : x.2.2 ≠ l) (hxW : x ∉ K '' overSquare (tubeWindow (some up))) :
    ∀ᶠ y in 𝓝 x, y ∉ K '' overSquare (tubeWindow (some up)) := by
  have hη : 0 < |x.2.2 - l| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hx))
  obtain ⟨z₀, hz₀, hfar⟩ := hlim _ hη
  obtain ⟨a, c, hac, hrest⟩ : ∃ a c : ℝ, Icc a c ⊆ tubeWindow (some up) ∧
      ∀ u ∈ tubeWindow (some up), u ∉ Icc a c → u ∈ beyond up z₀ := by
    cases up
    · obtain ⟨h₁, h₂⟩ : z₀ ∈ Ioo (-2 : ℝ) (5 / 8) := hz₀
      refine ⟨z₀, 5 / 8, fun u hu => ?_, fun u hu h => ?_⟩
      · rcases le_or_gt (3 / 8) u with h | h
        · exact Or.inl ⟨h, hu.2⟩
        · exact Or.inr ⟨by linarith [hu.1], by linarith⟩
      · refine (not_le.1 fun h' => h ⟨h', ?_⟩).le
        rcases hu with hu | hu <;> linarith [hu.2]
    · obtain ⟨h₁, h₂⟩ : z₀ ∈ Ioo (3 / 8 : ℝ) 3 := hz₀
      refine ⟨3 / 8, z₀, fun u hu => ?_, fun u hu h => ?_⟩
      · rcases le_or_gt u (5 / 8) with h | h
        · exact Or.inl ⟨hu.1, h⟩
        · exact Or.inr ⟨by linarith, by linarith [hu.2]⟩
      · refine (not_le.1 fun h' => h ⟨?_, h'⟩).le
        rcases hu with hu | hu <;> linarith [hu.1]
  have hQc : IsClosed (K '' overSquare (Icc a c)) :=
    ((isCompact_overSquare a c).image_of_continuousOn
      (hK.mono (overSquare_mono (hac.trans (tubeWindow_subset _))))).isClosed
  have hcont : ∀ᶠ y in 𝓝 x, |x.2.2 - l| / 2 < |y.2.2 - l| :=
    (show Continuous fun y : ℝ × ℝ × ℝ => |y.2.2 - l| by fun_prop).continuousAt.eventually_const_lt
      (half_lt_self (abs_pos.2 (sub_ne_zero.2 hx)))
  filter_upwards [hcont, hQc.isOpen_compl.mem_nhds fun h =>
    hxW (image_mono (overSquare_mono hac) h)] with y hy' hy
  rintro ⟨p, hp, rfl⟩
  by_cases hpc : p.2.2 ∈ Icc a c
  · exact hy (mem_image_of_mem _ ⟨hp.1, hpc⟩)
  · exact lt_asymm hy' (hfar p ⟨hp.1, tubeWindow_subset _ hp.2, hrest _ hp.2 hpc⟩)

/-- **A figure straight in all tubes.**  Let `f` be a function of shown figures that is the same
after supported moves and lies in the closure of its values after straight strands in a column are
replaced by one strand of a colour in `P`.  Let disjoint tubes meet an open set of the drawing space
in squares about their axes, and let a shown figure in this set be straight near the face in
every tube that goes on to a face.  Then its value is in the closure of those of figures that are
straight in the closed middle of every tube, with one strand of a colour in `P` if the tube does not
go on to a face. -/
theorem mem_closure_straight_tubes {N : Type*} {f : Figure C → N}
    (hf : ∀ {G g}, IsShown M G → IsSupportedIn g (drawingSpace M) → f (G.map g) = f G)
    (cl : ClosureOperator (Set N)) {P : Set C}
    (hfuse : ∀ (X : FreeMonoidalCategory (C × Bool)) {U K rest},
      IsChartInto (drawingSpace M) column U K → Avoids rest K →
      IsShown M (rest ⊔ (columnFigure (RibbonDiagramB.id X)).map K) →
      f (rest ⊔ (columnFigure (RibbonDiagramB.id X)).map K) ∈ cl
        {y | ∃ Δ, (∃ c ∈ P, IsFusedStrand c Δ) ∧ IsShown M (rest ⊔ Δ.map K) ∧
          y = f (rest ⊔ Δ.map K)})
    {ι : Type*} [Finite ι] {e : ι → Option Bool} {K : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {U : ι → Set (ℝ × ℝ × ℝ)}
    (hK : ∀ i, IsChartInto (drawingSpace M) (overSquare (tubeHeights (e i))) (U i) (K i))
    (hdisj : Pairwise fun i j => Disjoint (K i '' overSquare (tubeHeights (e i)))
      (K j '' overSquare (tubeHeights (e j))))
    (hO : IsOpen O) (hOM : O ⊆ drawingSpace M) (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hmem : ∀ i, ∀ p ∈ overSquare (tubeHeights (e i)),
      K i p ∈ O ↔ |p.1 - 1 / 2| < s ∧ |p.2.1 - 1 / 2| < s)
    (hlim : ∀ i up, e i = some up → ∃ l, (∀ p ∈ O, p.2.2 ≠ l) ∧ ∀ η > 0, ∃ z₀ ∈ tubeMid (e i),
      ∀ p ∈ overSquare (tubeHeights (e i) ∩ beyond up z₀), |(K i p).2.2 - l| < η)
    (hG : IsShown M G) (hGO : PointsIn G O) {x : ι → Option C}
    (hend : ∀ i up, e i = some up → ∃ z₀ ∈ tubeMid (e i),
      IsStraightOver (K i) (tubeHeights (e i) ∩ beyond up z₀) (x i) G) :
    f G ∈ cl {y | ∃ G', IsShown M G' ∧ PointsIn G' O ∧
      (∀ i, (e i).isSome → IsStraightOver (K i) (tubeWindow (e i)) (x i) G') ∧
      (∀ i, e i = none → ∃ c ∈ P, IsStraightOver (K i) (tubeWindow (e i)) (some c) G') ∧
      y = f G'} := by
  classical
  cases nonempty_fintype ι
  set T : ι → Set (ℝ × ℝ × ℝ) := fun i => K i '' overSquare (tubeHeights (e i)) with hT
  set W : ι → Set (ℝ × ℝ × ℝ) := fun i => K i '' overSquare (tubeWindow (e i)) with hW
  have hWT : ∀ i, W i ⊆ T i := fun i => image_mono (overSquare_mono (tubeWindow_subset _))
  -- the tubes that go on to a face
  have hfaces : ∀ J : Finset ι, (∀ i ∈ J, (e i).isSome) →
      ∃ φ, IsSupportedIn φ (⋃ i ∈ J, T i ∩ O) ∧
        ∀ i ∈ J, IsStraightOver (K i) (tubeWindow (e i)) (x i) (G.map φ) := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact fun _ => ⟨_, .refl _, fun b hb => absurd hb (Finset.notMem_empty b)⟩
    | @insert a J ha ih =>
      intro hJ
      obtain ⟨φ, hφ, hstr⟩ := ih fun i hi => hJ i (Finset.mem_insert_of_mem hi)
      obtain ⟨up, hup⟩ := Option.isSome_iff_exists.1 (hJ a (Finset.mem_insert_self a J))
      have hφO : IsSupportedIn φ O := hφ.mono (iUnion₂_subset fun _ _ => inter_subset_right)
      have hdis : Disjoint (⋃ i ∈ J, T i ∩ O) (T a) := disjoint_iUnion₂_left.2 fun i hi =>
        (hdisj (ne_of_mem_of_not_mem hi ha)).mono_left inter_subset_left
      obtain ⟨z₀, hz₀, hz₀'⟩ := hend a up hup
      have hst := hz₀'.of_agreeOff (agreeOff_map G hφ)
        (hdis.mono_right (image_mono (overSquare_mono inter_subset_left)))
      have hKa := hK a
      have hma := hmem a
      rw [hup] at hz₀ hst hKa hma
      obtain ⟨ψ, hψ, hmove⟩ := (hG.map (hφO.mono hOM)).exists_endMove (hGO.map hφO) hKa hs hs' hma
        hz₀ hst
      rw [← hup] at hψ hmove
      refine ⟨φ.trans ψ, (hφ.mono ?_).trans (hψ.mono ?_), fun i hi => ?_⟩
      · exact biUnion_mono (fun b hb => Finset.mem_insert_of_mem hb) fun _ _ => subset_rfl
      · exact subset_biUnion_of_mem (u := fun i => T i ∩ O) (Finset.mem_insert_self a J)
      rw [map_trans]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hmove
      · exact (hstr i hi).of_agreeOff (agreeOff_map _ hψ)
          (((hdisj (ne_of_mem_of_not_mem hi ha).symm).mono_left inter_subset_left).mono_right
            (hWT i))
  obtain ⟨φ₁, hφ₁, hstr⟩ := hfaces (Finset.univ.filter fun i => (e i).isSome)
    fun i hi => (Finset.mem_filter.1 hi).2
  have hφ₁O : IsSupportedIn φ₁ O := hφ₁.mono (iUnion₂_subset fun _ _ => inter_subset_right)
  have hG₁ := hG.map (hφ₁O.mono hOM)
  have hG₁O := hGO.map hφ₁O
  -- the coupons
  set O' : Set (ℝ × ℝ × ℝ) := {p | p ∈ O ∧ ∀ i, (e i).isSome → p ∉ W i} with hO'def
  have hO' : IsOpen O' := isOpen_iff_mem_nhds.2 fun p hp => inter_mem (hO.mem_nhds hp.1)
    (eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi => by
      obtain ⟨up, hup⟩ := Option.isSome_iff_exists.1 hi
      obtain ⟨l, hl, hlim'⟩ := hlim i up hup
      have hp' := hp.2 i hi
      have hc := (hK i).2.2.1.continuousOn.mono (hK i).2.1
      simp only [hW] at hp' ⊢
      rw [hup] at hlim' hp' hc ⊢
      exact eventually_notMem_window hc hlim' (hl p hp.1) hp')
  obtain ⟨D, -, g₀, -, he⟩ := id hG₁
  obtain ⟨ρ, hρ, hband⟩ := exists_band_radius (C := C) K
    (fun i => (hK i).2.2.1.continuousOn.mono ((column_subset_tube _).trans (hK i).2.1))
    (fun i => (hK i).2.2.2.1.mono ((column_subset_tube _).trans (hK i).2.1)) D.graph.coupons
  obtain ⟨φ₂, hφ₂, hsmall⟩ := hG₁.exists_small_coupons hO' (fun w hw q => ⟨hG₁O.2 w hw q,
    fun i hi => (hstr i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)).2 w hw q⟩) hρ
  have hφ₂O : IsSupportedIn φ₂ O := hφ₂.mono fun p hp => hp.1
  have hback : (innerFigure D.figure).map g₀.symm = G.map φ₁ := by rw [he, map_map_symm]
  have hfree : ∀ i, LeavesBand (K i) ((G.map φ₁).map φ₂) := by
    refine hband _ (fun i => (⇑φ₂ ∘ (⇑g₀.symm ∘ unitSquare.domRestrict (D.plaque i)),
      Arrow.mk (D.colouring.coupon i))) ?_ hsmall
    rw [← hback]
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  -- the other tubes
  rw [← hf hG (hφ₁O.mono hOM), ← hf hG₁ (hφ₂O.mono hOM)]
  refine cl.closure_min ?_ (cl.isClosed_closure _) (mem_closure_straight hf cl hfuse
    (ι := {i // e i = none}) (K := fun i => K i.1) (U := fun i => U i.1)
    (fun i => ⟨(hK i.1).1, (column_subset_tube _).trans (hK i.1).2.1, (hK i.1).2.2⟩)
    (fun i j hij => (hdisj fun h => hij (Subtype.ext h)).mono (image_mono (column_subset_tube _))
      (image_mono (column_subset_tube _))) hOM hs hs'
    (fun i p hp => hmem i.1 p (column_subset_tube _ hp)) (hG₁.map (hφ₂O.mono hOM)) (hG₁O.map hφ₂O)
    fun i => hfree i.1)
  rintro _ ⟨G', hG', hG'O, ha, hc, rfl⟩
  refine cl.le_closure _ ⟨G', hG', hG'O, fun i hi => ?_, fun i hi => ?_, rfl⟩
  · refine ((hstr i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)).of_agreeOff
      (agreeOff_map _ hφ₂) (disjoint_left.2 fun p hp hp' => hp.2 i hi hp')).of_agreeOff ha ?_
    refine disjoint_iUnion_left.2 fun j => ((hdisj fun h => ?_).mono
      (image_mono (column_subset_tube _)) (hWT i))
    rw [← h, j.2] at hi
    exact absurd hi (by simp)
  · rw [hi, tubeWindow_none]
    exact hc ⟨i, hi⟩

end SkeinStructure.GraphBasis

end
