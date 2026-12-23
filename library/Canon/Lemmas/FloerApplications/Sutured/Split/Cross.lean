/-
Open sets bounded by two cuts that cross once.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CutFunction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Nothing is bounded by two cuts crossing once

Let two cuts meet in one point only, as the axes of a coordinate, and be connected off it.  Along
each of them the side on which an open set bounded by them lies is constant off the crossing, and
the cut functions orient the sides, so the four quadrants at the crossing agree.  So the set or
its closure is open and closed.

## Main results

* `FarFloer.Sutured.quadrant_subset_iff`: quadrants on one side of an axis agree.
* `FarFloer.Sutured.isClopen_or_isClopen_closure_of_cross`: the set or its closure is clopen.
-/

open Set Filter Metric Topology
open FloerAnalysis.Isotopy (IsCutFunction)

noncomputable section

namespace FarFloer.Sutured

variable {S : Type*} [TopologicalSpace S] {A B C : Set S} {c : S → ℝ}

/-- The open set `C` has points near `x` on the side of the cut on which its function is less by
`s` than at `x`. -/
def HasSide (A C : Set S) (c : S → ℝ) (s : ℝ) (x : S) : Prop :=
  ∃ᶠ y in 𝓝 x, y ∈ C ∧ y ∉ A ∧ |c y + s - c x| < 1 / 2

/-- The sides of a cut near one of its points, and the values of the cut function next to the
points of the cut there. -/
theorem exists_sides_nhds (h : IsCutFunction A c) {p : S} (hp : p ∈ A) {N : Set S} (hN : N ∈ 𝓝 p) :
    ∃ (U Up Um : Set S), IsOpen U ∧ p ∈ U ∧ U ⊆ N ∧ IsOpen Up ∧ IsOpen Um ∧ IsPreconnected Up ∧
      IsPreconnected Um ∧ Disjoint Up Um ∧ Up ∪ Um = U \ A ∧
      ∀ x ∈ U ∩ A, x ∈ closure Up ∧ x ∈ closure Um ∧ ∀ᶠ y in 𝓝 x, y ∉ A →
        (|c y + 1 - c x| < 1 / 2 ↔ y ∈ Up) ∧ (|c y + 0 - c x| < 1 / 2 ↔ y ∈ Um) := by
  obtain ⟨U, Up, Um, g, hU, hpU, hUN, hUpo, hUmo, hUp, hUm, hd, hun, -, -, hg, hgp, hgm⟩ :=
    h.sides p hp N hN
  refine ⟨U, Up, Um, hU, hpU, hUN, hUpo, hUmo, hUp, hUm, hd, hun, fun x hx => ?_⟩
  have hgx : g x = c x := hgm x ⟨hx.1, fun hxp => (hun.subset (Or.inl hxp)).2 hx.2⟩
  -- the sides of the point itself
  obtain ⟨U', Vp, Vm, g', hU', hxU', hU'U, -, -, -, -, hd', hun', hxp, hxm, hg', hgp', hgm'⟩ :=
    h.sides x hx.2 U (hU.mem_nhds hx.1)
  have hgx' : g' x = c x := hgm' x ⟨hxU', fun hxp => (hun'.subset (Or.inl hxp)).2 hx.2⟩
  have hclose : ∀ᶠ y in 𝓝 x, |g y - c x| < 1 / 4 ∧ |g' y - c x| < 1 / 4 ∧ y ∈ U' := by
    have h1 : Tendsto g (𝓝 x) (𝓝 (c x)) := hgx ▸ (hg.continuousAt (hU.mem_nhds hx.1)).tendsto
    have h2 : Tendsto g' (𝓝 x) (𝓝 (c x)) := hgx' ▸ (hg'.continuousAt (hU'.mem_nhds hxU')).tendsto
    filter_upwards [h1.eventually (ball_mem_nhds (c x) (by norm_num : (0 : ℝ) < 1 / 4)),
      h2.eventually (ball_mem_nhds (c x) (by norm_num : (0 : ℝ) < 1 / 4)), hU'.mem_nhds hxU']
      with y hy hy' hyU
    exact ⟨by rwa [← Real.dist_eq], by rwa [← Real.dist_eq], hyU⟩
  have key : ∀ᶠ y in 𝓝 x, y ∉ A → (y ∈ Vp → y ∈ Up) ∧ (y ∈ Vm → y ∈ Um) ∧
      (|c y + 1 - c x| < 1 / 2 ↔ y ∈ Up) ∧ (|c y + 0 - c x| < 1 / 2 ↔ y ∈ Um) := by
    filter_upwards [hclose] with y ⟨hy, hy', hyU'⟩ hyA
    have hVm : y ∈ Vm → g' y = c y := fun hvm =>
      hgm' y ⟨hyU', fun hvp => disjoint_left.1 hd' hvp hvm⟩
    rw [abs_lt] at hy hy'
    simp only [abs_lt, add_zero]
    rcases (hun.symm.subset ⟨hU'U hyU', hyA⟩ : y ∈ Up ∪ Um) with hyp | hym
    · have hym : y ∉ Um := fun h' => disjoint_left.1 hd hyp h'
      rw [hgp y hyp] at hy
      exact ⟨fun _ => hyp, fun hvm => absurd (hVm hvm) fun e => by rw [e] at hy'; linarith,
        iff_of_true ⟨by linarith, by linarith⟩ hyp, iff_of_false (fun h' => by linarith [h'.1]) hym⟩
    · have hyp : y ∉ Up := fun h' => disjoint_left.1 hd h' hym
      rw [hgm y ⟨(hun.subset (Or.inr hym)).1, hyp⟩] at hy
      exact ⟨fun hvp => absurd (hgp' y hvp) fun e => by rw [e] at hy'; linarith, fun _ => hym,
        iff_of_false (fun h' => by linarith [h'.2]) hyp, iff_of_true ⟨by linarith, by linarith⟩ hym⟩
  have hcl : ∀ {V W : Set S}, x ∈ closure V → V ⊆ Aᶜ →
      (∀ᶠ y in 𝓝 x, y ∉ A → (y ∈ V → y ∈ W)) → x ∈ closure W := fun hV hVA hev =>
    mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 hV).and_eventually hev).mono
      fun y hy => hy.2 (hVA hy.1) hy.1)
  exact ⟨hcl hxp (fun y hy => (hun'.subset (Or.inl hy)).2) (key.mono fun y hy hyA => (hy hyA).1),
    hcl hxm (fun y hy => (hun'.subset (Or.inr hy)).2) (key.mono fun y hy hyA => (hy hyA).2.1),
    key.mono fun y hy hyA => (hy hyA).2.2⟩

/-- In an open set where `C` has no frontier off the cut, each side of a small neighbourhood of a
point of the cut is in `C` or misses it. -/
theorem exists_sides_of_frontier (h : IsCutFunction A c) (hC : IsOpen C) {V : Set S}
    (hV : IsOpen V) (hfr : frontier C ∩ V ⊆ A) {z : S} (hz : z ∈ A) (hzV : z ∈ V) :
    ∃ (U Up Um : Set S), IsOpen U ∧ IsOpen Up ∧ IsOpen Um ∧ z ∈ U ∧ Up ∪ Um = U \ A ∧
      ((Up ∩ C).Nonempty → Up ⊆ C) ∧ ((Um ∩ C).Nonempty → Um ⊆ C) ∧
      ∀ x ∈ U ∩ A, x ∈ closure Up ∧ x ∈ closure Um ∧
        (HasSide A C c 1 x ↔ Up ⊆ C) ∧ (HasSide A C c 0 x ↔ Um ⊆ C) := by
  obtain ⟨U, Up, Um, hU, hzU, hUV, hUpo, hUmo, hUp, hUm, -, hun, hsides⟩ :=
    exists_sides_nhds h hz (hV.mem_nhds hzV)
  have hall : ∀ T, IsPreconnected T → T ⊆ U \ A → (T ∩ C).Nonempty → T ⊆ C := fun T hT hTA hne =>
    hT.subset_of_closure_inter_subset hC hne fun v hv =>
      by_contra fun hvC => (hTA hv.2).2
        (hfr ⟨⟨hv.1, fun hvi => hvC (interior_subset hvi)⟩, hUV (hTA hv.2).1⟩)
  refine ⟨U, Up, Um, hU, hUpo, hUmo, hzU, hun, hall Up hUp (subset_union_left.trans hun.subset),
    hall Um hUm (subset_union_right.trans hun.subset), fun x hx => ?_⟩
  obtain ⟨hxp, hxm, hev⟩ := hsides x hx
  refine ⟨hxp, hxm, ?_, ?_⟩
  · refine ⟨fun hfq => ?_, fun hTC => ?_⟩
    · obtain ⟨y, ⟨hyC, hyA, hys⟩, hy⟩ := (Filter.Frequently.and_eventually hfq hev).exists
      exact hall Up hUp (subset_union_left.trans hun.subset) ⟨y, (hy hyA).1.1 hys, hyC⟩
    · exact ((mem_closure_iff_frequently.1 hxp).and_eventually hev).mono fun y hy =>
        have hyA := (hun.subset (Or.inl hy.1)).2
        ⟨hTC hy.1, hyA, (hy.2 hyA).1.2 hy.1⟩
  · refine ⟨fun hfq => ?_, fun hTC => ?_⟩
    · obtain ⟨y, ⟨hyC, hyA, hys⟩, hy⟩ := (Filter.Frequently.and_eventually hfq hev).exists
      exact hall Um hUm (subset_union_right.trans hun.subset) ⟨y, (hy hyA).2.1 hys, hyC⟩
    · exact ((mem_closure_iff_frequently.1 hxm).and_eventually hev).mono fun y hy =>
        have hyA := (hun.subset (Or.inr hy.1)).2
        ⟨hTC hy.1, hyA, (hy.2 hyA).2.2 hy.1⟩

/-- The sides are constant along a preconnected part of the cut. -/
theorem hasSide_iff (h : IsCutFunction A c) (hC : IsOpen C) {V : Set S} (hV : IsOpen V)
    (hfr : frontier C ∩ V ⊆ A) {L : Set S} (hL : IsPreconnected L) (hLA : L ⊆ A) (hLV : L ⊆ V)
    {s : ℝ} (hs : s = 0 ∨ s = 1) {x x' : S} (hx : x ∈ L) (hx' : x' ∈ L) :
    HasSide A C c s x ↔ HasSide A C c s x' := by
  refine hL.induction₂' (fun z z' => HasSide A C c s z ↔ HasSide A C c s z') (fun z hz => ?_)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) hx hx'
  obtain ⟨U, Up, Um, hU, -, -, hzU, -, -, -, hsides⟩ :=
    exists_sides_of_frontier h hC hV hfr (hLA hz) (hLV hz)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU), self_mem_nhdsWithin] with w hw hwL
  have key : HasSide A C c s z ↔ HasSide A C c s w := by
    rcases hs with rfl | rfl
    · exact ((hsides z ⟨hzU, hLA hz⟩).2.2.2).trans (hsides w ⟨hw, hLA hwL⟩).2.2.2.symm
    · exact ((hsides z ⟨hzU, hLA hz⟩).2.2.1).trans (hsides w ⟨hw, hLA hwL⟩).2.2.1.symm
  exact ⟨key, key.symm⟩

/-- Along a preconnected part of the cut the points at which the closure of the set is a
neighbourhood, and those off the closure, are all or none. -/
theorem closure_along_cut (h : IsCutFunction A c) (hC : IsOpen C) (hdis : Disjoint C A) {V : Set S}
    (hV : IsOpen V) (hfr : frontier C ∩ V ⊆ A) {L : Set S} (hL : IsPreconnected L) (hLA : L ⊆ A)
    (hLV : L ⊆ V) {w x : S} (hw : w ∈ L) (hx : x ∈ L) :
    (w ∈ interior (closure C) → x ∈ interior (closure C)) ∧ (w ∉ closure C → x ∉ closure C) := by
  obtain ⟨U, Up, Um, hU, hUpo, hUmo, hwU, -, hpC, hmC, hsw⟩ :=
    exists_sides_of_frontier h hC hV hfr (hLA hw) (hLV hw)
  obtain ⟨hwp, hwm, hs1, hs0⟩ := hsw w ⟨hwU, hLA hw⟩
  obtain ⟨U', Vp, Vm, hU', -, -, hxU', hun', hpC', hmC', hsx⟩ :=
    exists_sides_of_frontier h hC hV hfr (hLA hx) (hLV hx)
  obtain ⟨-, -, hx1, hx0⟩ := hsx x ⟨hxU', hLA hx⟩
  have e1 := hasSide_iff h hC hV hfr hL hLA hLV (s := 1) (Or.inr rfl) hw hx
  have e0 := hasSide_iff h hC hV hfr hL hLA hLV (s := 0) (Or.inl rfl) hw hx
  constructor
  · intro hwi
    have hmeet : ∀ {T : Set S}, IsOpen T → w ∈ closure T → (T ∩ C).Nonempty := fun hT hcl => by
      obtain ⟨y, hyi, hyT⟩ := mem_closure_iff.1 hcl _ isOpen_interior hwi
      exact mem_closure_iff.1 (interior_subset hyi) _ hT hyT
    have hp : Vp ⊆ C := hx1.1 (e1.1 (hs1.2 (hpC (hmeet hUpo hwp))))
    have hm : Vm ⊆ C := hx0.1 (e0.1 (hs0.2 (hmC (hmeet hUmo hwm))))
    refine mem_interior.2 ⟨U', fun y hy => ?_, hU', hxU'⟩
    by_cases hyA : y ∈ A
    · exact closure_mono hp (hsx y ⟨hy, hyA⟩).1
    · exact subset_closure ((hun'.symm.subset ⟨hy, hyA⟩).elim (@hp y) (@hm y))
  · intro hwc hxc
    obtain ⟨y, hyU, hyC⟩ := mem_closure_iff.1 hxc U' hU' hxU'
    have hne : HasSide A C c 1 w ∨ HasSide A C c 0 w := by
      rcases (hun'.symm.subset ⟨hyU, fun hyA => disjoint_left.1 hdis hyC hyA⟩) with hy | hy
      exacts [Or.inl (e1.2 (hx1.2 (hpC' ⟨y, hy, hyC⟩))), Or.inr (e0.2 (hx0.2 (hmC' ⟨y, hy, hyC⟩)))]
    rcases hne with h' | h'
    exacts [hwc (mem_closure_iff_frequently.2 (h'.mono fun y hy => hy.1)),
      hwc (mem_closure_iff_frequently.2 (h'.mono fun y hy => hy.1))]

/-- The part of a small disc in the coordinate where two linear forms are positive. -/
def corner (φ : OpenPartialHomeomorph S ℂ) (r : ℝ) (p q : ℂ →L[ℝ] ℝ) : Set S :=
  φ.symm '' (ball 0 r ∩ ({z | 0 < p z} ∩ {z | 0 < q z}))

/-- **Two quadrants on one side of an axis agree.** -/
theorem quadrant_subset_iff (h : IsCutFunction A c) (hC : IsOpen C) (hfr : frontier C ⊆ A ∪ B)
    (hB : IsClosed B) (φ : OpenPartialHomeomorph S ℂ) {x₀ : S} (hx₀ : x₀ ∈ φ.source)
    (hφ : φ x₀ = 0) {p q : ℂ →L[ℝ] ℝ} {u v : ℂ} (hu : p u = 1 ∧ q u = 0)
    (hv : p v = 0 ∧ q v = 1)
    (hA : ∀ y ∈ φ.source, y ∈ A ↔ p (φ y) = 0) (hBq : ∀ y ∈ φ.source, y ∈ B ↔ q (φ y) = 0)
    (hAB : A ∩ B = {x₀}) (hcon : IsPreconnected (A \ {x₀})) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), corner φ r p q ⊆ C ↔ corner φ r p (-q) ⊆ C := by
  obtain ⟨hx₀A, -⟩ : x₀ ∈ A ∩ B := hAB.symm.subset rfl
  obtain ⟨U, Up, Um, hU, hxU, hUs, hUpo, hUmo, -, -, hd, hun, hsides⟩ :=
    exists_sides_nhds h hx₀A (φ.open_source.mem_nhds hx₀)
  have hT : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
    rw [← hφ]
    exact (φ.isOpen_inter_preimage_symm hU).mem_nhds ⟨φ.map_source hx₀, by
      rwa [mem_preimage, φ.left_inv hx₀]⟩
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 hT
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hrt : ball (0 : ℂ) r ⊆ φ.target := fun z hz => (hRU (ball_subset_ball hr.2.le hz)).1
  have hrU : φ.symm '' ball 0 r ⊆ U := fun _ ⟨z, hz, hzy⟩ =>
    hzy ▸ (hRU (ball_subset_ball hr.2.le hz)).2
  have hopen : IsOpen (φ.symm '' ball 0 r) :=
    φ.symm.isOpen_image_of_subset_source isOpen_ball hrt
  have hoff : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) r → (φ.symm z ∈ A ↔ p z = 0) ∧
      (φ.symm z ∈ B ↔ q z = 0) := fun {z} hz => by
    rw [hA _ (φ.map_target (hrt hz)), hBq _ (φ.map_target (hrt hz)), φ.right_inv (hrt hz)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  -- each half disc lies on one side
  set H := φ.symm '' (ball 0 r ∩ {z | 0 < p z}) with hHdef
  set H' := φ.symm '' (ball 0 r ∩ {z | p z < 0}) with hH'def
  have hHall : φ.symm '' ball 0 r \ A ⊆ H ∪ H' := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzA⟩
    rcases lt_trichotomy (p z) 0 with hlt | heq | hgt
    exacts [Or.inr ⟨z, ⟨hz, hlt⟩, rfl⟩, absurd ((hoff hz).1.2 heq) hzA, Or.inl ⟨z, ⟨hz, hgt⟩, rfl⟩]
  have hone : ∀ {Z : Set ℂ}, Convex ℝ Z → (∀ z ∈ Z, p z ≠ 0) →
      φ.symm '' (ball 0 r ∩ Z) ⊆ Up ∨ φ.symm '' (ball 0 r ∩ Z) ⊆ Um := fun {Z} hZ hne => by
    have hpre : IsPreconnected (φ.symm '' (ball 0 r ∩ Z)) :=
      ((convex_ball 0 r).inter hZ).isPreconnected.image φ.symm
      (φ.symm.continuousOn.mono fun z hz => hrt hz.1)
    have hsub : φ.symm '' (ball 0 r ∩ Z) ⊆ Up ∪ Um := by
      rw [hun]
      rintro _ ⟨z, ⟨hz, hzZ⟩, rfl⟩
      exact ⟨hrU (mem_image_of_mem _ hz), fun hzA => hne z hzZ ((hoff hz).1.1 hzA)⟩
    by_cases hm : (φ.symm '' (ball 0 r ∩ Z) ∩ Up).Nonempty
    · exact Or.inl (hpre.subset_left_of_subset_union hUpo hUmo hd hsub hm)
    · exact Or.inr fun y hy => (hsub hy).resolve_left fun hyp => hm ⟨y, hy, hyp⟩
  have hx₀r : x₀ ∈ φ.symm '' ball 0 r := ⟨0, mem_ball_self hr.1, hφ ▸ φ.left_inv hx₀⟩
  have hboth : ∀ {T : Set S}, x₀ ∈ closure T → T ⊆ U \ A → ¬ Disjoint T (H ∪ H') :=
    fun {T} hcl hTA hdis => by
      obtain ⟨y, hy, hyT⟩ := mem_closure_iff.1 hcl _ hopen hx₀r
      exact disjoint_left.1 hdis hyT (hHall ⟨hy, (hTA hyT).2⟩)
  obtain ⟨hcp, hcm, -⟩ := hsides x₀ ⟨hxU, hx₀A⟩
  obtain ⟨s, hs, hside⟩ : ∃ s : ℝ, (s = 0 ∨ s = 1) ∧ ∀ w ∈ U ∩ A, ∀ᶠ y in 𝓝 w,
      y ∈ φ.symm '' ball 0 r → y ∉ A → (|c y + s - c w| < 1 / 2 ↔ y ∈ H) := by
    have hH := hone (convex_halfSpace_gt p.toLinearMap.isLinear 0) fun z hz => ne_of_gt hz
    have hH' := hone (convex_halfSpace_lt p.toLinearMap.isLinear 0) fun z hz => ne_of_lt hz
    rcases hH with hH | hH <;> rcases hH' with hH' | hH'
    · exact absurd (disjoint_union_right.2 ⟨hd.symm.mono_right hH, hd.symm.mono_right hH'⟩)
        (hboth hcm (subset_union_right.trans hun.subset))
    · refine ⟨1, Or.inr rfl, fun w hw => (hsides w hw).2.2.mono fun y hy hyr hyA => ?_⟩
      exact (hy hyA).1.trans ⟨fun hyp => (hHall ⟨hyr, hyA⟩).resolve_right fun h' =>
        disjoint_left.1 hd hyp (hH' h'), fun h' => hH h'⟩
    · refine ⟨0, Or.inl rfl, fun w hw => (hsides w hw).2.2.mono fun y hy hyr hyA => ?_⟩
      exact (hy hyA).2.trans ⟨fun hym => (hHall ⟨hyr, hyA⟩).resolve_right fun h' =>
        disjoint_left.1 hd (hH' h') hym, fun h' => hH h'⟩
    · exact absurd (disjoint_union_right.2 ⟨hd.mono_right hH, hd.mono_right hH'⟩)
        (hboth hcp (subset_union_left.trans hun.subset))
  -- a quadrant is in the set exactly when the set is on that side of its edge
  have hquad : ∀ (q' : ℂ →L[ℝ] ℝ) (z : ℂ), (∀ w, q' w = 0 ↔ q w = 0) → q' u = 0 → z ∈ ball 0 r →
      p z = 0 → 0 < q' z →
      (HasSide A C c s (φ.symm z) ↔ corner φ r p q' ⊆ C) := by
    intro q' z hq' hq'u hz hpz hqz
    have hwA : φ.symm z ∈ A := (hoff hz).1.2 hpz
    have hev := hside (φ.symm z) ⟨hrU (mem_image_of_mem _ hz), hwA⟩
    have hN : φ.symm '' (ball 0 r ∩ {w | 0 < q' w}) ∈ 𝓝 (φ.symm z) :=
      (φ.symm.isOpen_image_of_subset_source
        (isOpen_ball.inter (isOpen_lt continuous_const q'.continuous))
        fun w hw => hrt hw.1).mem_nhds (mem_image_of_mem _ ⟨hz, hqz⟩)
    refine ⟨fun hfq => ?_, fun hsub => ?_⟩
    · obtain ⟨y, ⟨hyC, hyA, hys⟩, hy, w, ⟨hwr, hwq⟩, rfl⟩ :=
        (Filter.Frequently.and_eventually hfq (hev.and hN)).exists
      obtain ⟨w', ⟨hw', hw'p⟩, he⟩ := (hy (mem_image_of_mem _ hwr) hyA).1 hys
      obtain rfl : w' = w := φ.symm.injOn (hrt hw') (hrt hwr) he
      have hpre : IsPreconnected (corner φ r p q') := ((convex_ball 0 r).inter
        ((convex_halfSpace_gt p.toLinearMap.isLinear 0).inter
          (convex_halfSpace_gt q'.toLinearMap.isLinear 0))).isPreconnected.image φ.symm
            (φ.symm.continuousOn.mono fun z hz => hrt hz.1)
      refine hpre.subset_of_closure_inter_subset hC
        ⟨φ.symm w', mem_image_of_mem _ ⟨hwr, hw'p, hwq⟩, hyC⟩ ?_
      rintro _ ⟨hcl, v, ⟨hvr, hvp, hvq⟩, rfl⟩
      by_contra hvC
      rcases hfr ⟨hcl, fun hvi => hvC (interior_subset hvi)⟩ with hvA | hvB
      exacts [hvp.ne' ((hoff hvr).1.1 hvA), hvq.ne' ((hq' v).2 ((hoff hvr).2.1 hvB))]
    · have hcurve : Tendsto (fun t : ℝ => φ.symm (z + t • u)) (𝓝[>] 0) (𝓝 (φ.symm z)) := by
        refine (φ.symm.continuousAt (hrt hz)).tendsto.comp ?_
        refine ((Continuous.tendsto' (by fun_prop) 0 z (by simp)).mono_left nhdsWithin_le_nhds)
      refine hcurve.frequently (Filter.Eventually.frequently ?_)
      filter_upwards [self_mem_nhdsWithin,
        hcurve.eventually (hopen.mem_nhds (mem_image_of_mem _ hz)),
        (((Continuous.tendsto' (f := fun t : ℝ => z + t • u) (by fun_prop) 0 z (by simp)).mono_left
          nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds hz)),
        hcurve.eventually hev] with t ht hball hzt hy
      have hpt : 0 < p (z + t • u) := by
        rw [map_add, map_smul, hpz, hu.1]
        simpa using ht
      have hqt : 0 < q' (z + t • u) := by
        rw [map_add, map_smul, hq'u]
        simpa using hqz
      have htA : φ.symm (z + t • u) ∉ A := fun h' => hpt.ne' ((hoff hzt).1.1 h')
      exact ⟨hsub (mem_image_of_mem _ ⟨hzt, hpt, hqt⟩), htA,
        (hy hball htA).2 (mem_image_of_mem _ ⟨hzt, hpt⟩)⟩
  obtain ⟨t, ht, htr⟩ : ∃ t : ℝ, 0 < t ∧ ∀ ε : ℝ, |ε| = t → ε • v ∈ ball (0 : ℂ) r := by
    refine ⟨r / (‖v‖ + 1) / 2, by have := hr.1; positivity, fun ε hε => ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hε, div_div, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [hr.1, norm_nonneg v]
  have hpv : ∀ ε : ℝ, p (ε • v) = 0 ∧ q (ε • v) = ε := fun ε => by
    rw [map_smul, map_smul, hv.1, hv.2]
    simp
  have hL : ∀ ε : ℝ, |ε| = t → φ.symm (ε • v) ∈ A \ {x₀} := fun ε hε => by
    refine ⟨(hoff (htr ε hε)).1.2 (hpv ε).1, fun he => ?_⟩
    have hB' := (hoff (htr ε hε)).2.1 (he ▸ (hAB.symm.subset rfl).2)
    rw [(hpv ε).2] at hB'
    rw [hB', abs_zero] at hε
    exact ht.ne hε
  rw [← hquad q (t • v) (fun _ => Iff.rfl) hu.2 (htr t (abs_of_pos ht)) (hpv t).1
      ((hpv t).2.symm ▸ ht),
    ← hquad (-q) ((-t) • v) (fun w => by simp) (by simp [hu.2]) (htr (-t) (by simp [abs_of_pos ht]))
      (hpv (-t)).1 (by rw [neg_apply, (hpv (-t)).2, neg_neg]; exact ht)]
  exact hasSide_iff h hC hB.isOpen_compl (fun y hy => (hfr hy.1).resolve_right hy.2) hcon
    sdiff_subset (fun y hy hyB => hy.2 (hAB.subset ⟨hy.1, hyB⟩)) hs (hL t (abs_of_pos ht))
    (hL (-t) (by simp [abs_of_pos ht]))

/-- **An open set bounded by two cuts crossing once, or its closure, is open and closed.** -/
theorem isClopen_or_isClopen_closure_of_cross {cB : S → ℝ} (hcA : IsCutFunction A c)
    (hcB : IsCutFunction B cB) (φ : OpenPartialHomeomorph S ℂ) {x₀ : S} (hx₀ : x₀ ∈ φ.source)
    (hφ : φ x₀ = 0) (hA : ∀ y ∈ φ.source, y ∈ A ↔ (φ y).im = 0)
    (hB : ∀ y ∈ φ.source, y ∈ B ↔ (φ y).re = 0) (hAB : A ∩ B = {x₀})
    (hA' : IsPreconnected (A \ {x₀})) (hB' : IsPreconnected (B \ {x₀}))
    (hC : IsOpen C) (hdis : Disjoint C (A ∪ B)) (hfr : frontier C ⊆ A ∪ B) :
    IsClopen C ∨ IsClopen (closure C) := by
  have hfr' : frontier C ⊆ B ∪ A := union_comm A B ▸ hfr
  have hBA : B ∩ A = {x₀} := inter_comm A B ▸ hAB
  have h1 := quadrant_subset_iff hcA hC hfr hcB.isClosed φ hx₀ hφ (p := Complex.imCLM)
    (q := Complex.reCLM) (u := Complex.I) (v := 1) (by simp) (by simp) hA hB hAB hA'
  have h2 := quadrant_subset_iff hcA hC hfr hcB.isClosed φ hx₀ hφ (p := -Complex.imCLM)
    (q := Complex.reCLM) (u := -Complex.I) (v := 1) (by simp) (by simp)
    (fun y hy => by simp [hA y hy]) hB hAB hA'
  have h3 := quadrant_subset_iff hcB hC hfr' hcA.isClosed φ hx₀ hφ (p := Complex.reCLM)
    (q := Complex.imCLM) (u := 1) (v := Complex.I) (by simp) (by simp) hB hA hBA hB'
  obtain ⟨R, hR, hRt⟩ := Metric.mem_nhds_iff.1
    (hφ ▸ φ.open_target.mem_nhds (φ.map_source hx₀) : φ.target ∈ 𝓝 (0 : ℂ))
  obtain ⟨r, ⟨e1, e2, e3⟩, hr⟩ := ((h1.and (h2.and h3)).and (Ioo_mem_nhdsGT hR)).exists
  have hswap : ∀ p q : ℂ →L[ℝ] ℝ, corner φ r p q = corner φ r q p := fun p q => by
    simp only [corner]
    rw [inter_comm {z | 0 < p z}]
  rw [hswap Complex.reCLM Complex.imCLM, hswap Complex.reCLM (-Complex.imCLM)] at e3
  have hrt : ball (0 : ℂ) r ⊆ φ.target := (ball_subset_ball hr.2.le).trans hRt
  set b := φ.symm '' ball 0 r
  have hbo : IsOpen b := φ.symm.isOpen_image_of_subset_source isOpen_ball hrt
  have hxb : x₀ ∈ b := ⟨0, mem_ball_self hr.1, hφ ▸ φ.left_inv hx₀⟩
  -- all or none of the points of the disc off the axes are in the set
  have hboxoff : ∀ y ∈ b \ (A ∪ B), (y ∈ C ↔ corner φ r Complex.imCLM Complex.reCLM ⊆ C) := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzN⟩
    have him : z.im ≠ 0 := fun h => hzN (Or.inl ((hA _ (φ.map_target (hrt hz))).2
      (by rwa [φ.right_inv (hrt hz)])))
    have hre : z.re ≠ 0 := fun h => hzN (Or.inr ((hB _ (φ.map_target (hrt hz))).2
      (by rwa [φ.right_inv (hrt hz)])))
    have hmeet : ∀ p q : ℂ →L[ℝ] ℝ, 0 < p z → 0 < q z →
        (∀ w, 0 < p w → 0 < q w → w.im ≠ 0 ∧ w.re ≠ 0) →
        (φ.symm z ∈ C ↔ corner φ r p q ⊆ C) := by
      intro p q hp hq hpq
      refine ⟨fun hzC => ?_, fun hsub => hsub (mem_image_of_mem _ ⟨hz, hp, hq⟩)⟩
      have hpre : IsPreconnected (corner φ r p q) := ((convex_ball 0 r).inter
        ((convex_halfSpace_gt p.toLinearMap.isLinear 0).inter
          (convex_halfSpace_gt q.toLinearMap.isLinear 0))).isPreconnected.image φ.symm
            (φ.symm.continuousOn.mono fun w hw => hrt hw.1)
      refine hpre.subset_of_closure_inter_subset hC
        ⟨φ.symm z, mem_image_of_mem _ ⟨hz, hp, hq⟩, hzC⟩ ?_
      rintro _ ⟨hcl, w, ⟨hwr, hwp, hwq⟩, rfl⟩
      by_contra hwC
      have hw := hfr ⟨hcl, fun hi => hwC (interior_subset hi)⟩
      rw [mem_union, hA _ (φ.map_target (hrt hwr)), hB _ (φ.map_target (hrt hwr)),
        φ.right_inv (hrt hwr)] at hw
      exact hw.elim (hpq w hwp hwq).1 (hpq w hwp hwq).2
    rcases lt_or_gt_of_ne him with hi | hi <;> rcases lt_or_gt_of_ne hre with hq | hq
    · rw [hmeet (-Complex.imCLM) (-Complex.reCLM) (by simpa) (by simpa)
        (fun w h h' => ⟨ne_of_lt (by simpa using h), ne_of_lt (by simpa using h')⟩), ← e2, ← e3]
    · rw [hmeet (-Complex.imCLM) Complex.reCLM (by simpa) hq
        (fun w h h' => ⟨ne_of_lt (by simpa using h), ne_of_gt h'⟩), ← e3]
    · rw [hmeet Complex.imCLM (-Complex.reCLM) hi (by simpa)
        (fun w h h' => ⟨ne_of_gt h, ne_of_lt (by simpa using h')⟩), ← e1]
    · exact hmeet Complex.imCLM Complex.reCLM hi hq fun w h h' => ⟨ne_of_gt h, ne_of_gt h'⟩
  -- the points of the axes in the disc
  have haxis : ∀ (v : ℂ), ‖v‖ = 1 → φ.symm (((r / 2 : ℝ) : ℂ) * v) ∈ b ∧
      φ (φ.symm (((r / 2 : ℝ) : ℂ) * v)) = ((r / 2 : ℝ) : ℂ) * v := fun v hv => by
    have hm : ((r / 2 : ℝ) : ℂ) * v ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_mul, hv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr.1)]
      linarith [hr.1]
    exact ⟨mem_image_of_mem _ hm, φ.right_inv (hrt hm)⟩
  obtain ⟨hab, hae⟩ := haxis 1 norm_one
  obtain ⟨hbb, hbe⟩ := haxis Complex.I Complex.norm_I
  have hbs : ∀ {y}, y ∈ b → y ∈ φ.source := fun {y} ⟨z, hz, hzy⟩ => hzy ▸ φ.map_target (hrt hz)
  have haA : φ.symm (((r / 2 : ℝ) : ℂ) * 1) ∈ A \ {x₀} := by
    refine ⟨(hA _ (hbs hab)).2 (by rw [hae]; simp), fun he => ?_⟩
    have := hae
    rw [mem_singleton_iff.1 he, hφ] at this
    replace this := congrArg Complex.re this
    simp at this
    linarith [hr.1]
  have hbB : φ.symm (((r / 2 : ℝ) : ℂ) * Complex.I) ∈ B \ {x₀} := by
    refine ⟨(hB _ (hbs hbb)).2 (by rw [hbe]; simp), fun he => ?_⟩
    have := hbe
    rw [mem_singleton_iff.1 he, hφ] at this
    replace this := congrArg Complex.im this
    simp at this
    linarith [hr.1]
  have hd := disjoint_union_right.1 hdis
  have hP : ∀ x ∈ A ∪ B,
      (b ⊆ closure C → x ∈ interior (closure C)) ∧ (Disjoint b C → x ∉ closure C) := by
    intro x hx
    by_cases hxx : x = x₀
    · subst hxx
      exact ⟨fun hb => interior_maximal hb hbo hxb, fun hb hcl => by
        obtain ⟨y, hy, hyC⟩ := mem_closure_iff.1 hcl b hbo hxb
        exact disjoint_left.1 hb hy hyC⟩
    have step : ∀ {w : S}, w ∈ b →
        ((w ∈ interior (closure C) → x ∈ interior (closure C)) ∧
          (w ∉ closure C → x ∉ closure C)) →
        (b ⊆ closure C → x ∈ interior (closure C)) ∧ (Disjoint b C → x ∉ closure C) :=
      fun {w} hwb himp => ⟨fun hb => himp.1 (interior_maximal hb hbo hwb),
        fun hb => himp.2 fun hcl => by
        obtain ⟨y, hy, hyC⟩ := mem_closure_iff.1 hcl b hbo hwb
        exact disjoint_left.1 hb hy hyC⟩
    rcases hx with hxA | hxB
    · exact step hab (closure_along_cut hcA hC hd.1 hcB.isClosed.isOpen_compl
        (fun y hy => (hfr hy.1).resolve_right hy.2) hA' sdiff_subset
        (fun y hy hyB => hy.2 (hAB.subset ⟨hy.1, hyB⟩)) haA ⟨hxA, hxx⟩)
    · exact step hbb (closure_along_cut hcB hC hd.2 hcA.isClosed.isOpen_compl
        (fun y hy => (hfr' hy.1).resolve_right hy.2) hB' sdiff_subset
        (fun y hy hyA => hy.2 (hAB.subset ⟨hyA, hy.1⟩)) hbB ⟨hxB, hxx⟩)
  by_cases hall : corner φ r Complex.imCLM Complex.reCLM ⊆ C
  · right
    have hb : b ⊆ closure C := by
      rintro _ ⟨z, hz, rfl⟩
      have hlim : Tendsto (fun t : ℝ => z + (t : ℂ) * (1 + Complex.I)) (𝓝[≠] 0) (𝓝 z) :=
        (Continuous.tendsto' (by fun_prop) 0 z (by simp)).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ((φ.symm.continuousAt (hrt hz)).tendsto.comp hlim) ?_
      have himne : ∀ᶠ t : ℝ in 𝓝[≠] 0, z.im + t ≠ 0 ∧ z.re + t ≠ 0 := by
        have hfin : ∀ a : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, a + t ≠ 0 := fun a => by
          rcases eq_or_ne a 0 with rfl | ha
          · filter_upwards [self_mem_nhdsWithin] with t ht
            simpa using ht
          · exact ((Continuous.tendsto' (f := fun t : ℝ => a + t) (by fun_prop) 0 a
              (by simp)).mono_left nhdsWithin_le_nhds).eventually (isOpen_ne.mem_nhds ha)
        exact (hfin z.im).and (hfin z.re)
      filter_upwards [himne, hlim.eventually (isOpen_ball.mem_nhds hz)] with t ht htb
      refine (hboxoff _ ⟨mem_image_of_mem _ htb, ?_⟩).2 hall
      rw [mem_union, hA _ (φ.map_target (hrt htb)), hB _ (φ.map_target (hrt htb)),
        φ.right_inv (hrt htb)]
      simp [ht.1, ht.2]
    refine ⟨isClosed_closure, ?_⟩
    rw [← subset_interior_iff_isOpen]
    intro x hx
    by_cases hxC : x ∈ C
    · exact interior_mono subset_closure (hC.interior_eq.symm ▸ hxC)
    exact (hP x (hfr ⟨hx, fun hi => hxC (interior_subset hi)⟩)).1 hb
  · left
    have hb : Disjoint b C := disjoint_left.2 fun y hy hyC =>
      hall ((hboxoff y ⟨hy, fun hn => disjoint_left.1 hdis hyC hn⟩).1 hyC)
    refine ⟨closure_subset_iff_isClosed.1 fun x hx => ?_, hC⟩
    by_contra hxC
    exact (hP x (hfr ⟨hx, fun hi => hxC (interior_subset hi)⟩)).2 hb hx

end FarFloer.Sutured

end
