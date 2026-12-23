/-
The half disc between a chord and an arc of the rim.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.EdgeArcs
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.SkeinStructure.Guts.ChordHalves

/-!
# Half discs

A Jordan curve in the disc is the rim of a square in it, whose inside is inside the disc.  In
particular a chord and one of the arcs of the rim between its ends are the rim of a half disc,
which holds every connected set off the chord that meets it.

## Main results

* `SkeinStructure.Guts.exists_square_fill`: the square in the disc.
* `SkeinStructure.Guts.exists_halfDisc`: the half disc.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- The place of a point of the upper three sides of the square on them, from `0` to `1`. -/
def roofPlace (y : I × I) : ℝ :=
  (y.1 : ℝ) + (1 - 2 * (y.1 : ℝ)) * (y.2 : ℝ) / 3

/-- The place depends continuously on the point. -/
theorem continuous_roofPlace : Continuous roofPlace := by
  unfold roofPlace
  fun_prop

/-- The places lie between `0` and `1`. -/
theorem roofPlace_mem (y : I × I) : roofPlace y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨⟨u, hu0, hu1⟩, ⟨s, hs0, hs1⟩⟩ := y
  simp only [roofPlace]
  constructor <;> nlinarith [mul_nonneg hu0 (sub_nonneg.2 hs1),
    mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hs1)]

/-- On the upper three sides a point is determined by its place. -/
theorem eq_of_roofPlace_eq {y y' : I × I} (hy : y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1)
    (hy' : y'.1 = 0 ∨ y'.1 = 1 ∨ y'.2 = 1) (h : roofPlace y = roofPlace y') : y = y' := by
  obtain ⟨u, s⟩ := y
  obtain ⟨u', s'⟩ := y'
  dsimp only at hy hy'
  have := u.2.1; have := u.2.2; have := s.2.1; have := s.2.2
  have := u'.2.1; have := u'.2.2; have := s'.2.1; have := s'.2.2
  suffices (u : ℝ) = u' ∧ (s : ℝ) = s' from Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)
  simp only [roofPlace] at h
  rcases hy with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
    simp only [Icc.coe_zero, Icc.coe_one] at * <;> constructor <;>
      first | trivial | linarith

/-- The upper three sides hold every place. -/
theorem exists_roofPlace_eq {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ∃ y : I × I, (y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1) ∧ roofPlace y = p := by
  obtain ⟨h0, h1⟩ := hp
  rcases le_total p (1 / 3) with h | h
  · exact ⟨(0, ⟨3 * p, by linarith, by linarith⟩), Or.inl rfl, by simp [roofPlace]⟩
  rcases le_total p (2 / 3) with h' | h'
  · refine ⟨(⟨3 * p - 1, by linarith, by linarith⟩, 1), Or.inr (Or.inr rfl), ?_⟩
    simp only [roofPlace, Icc.coe_one]
    ring
  · refine ⟨(1, ⟨3 * (1 - p), by linarith, by linarith⟩), Or.inr (Or.inl rfl), ?_⟩
    simp only [roofPlace, Icc.coe_one]
    ring

/-- The point of the plane of a point of the square. -/
def squarePoint (y : I × I) : ℂ :=
  ⟨y.1, y.2⟩

/-- The point of the plane depends continuously on the point of the square. -/
theorem continuous_squarePoint : Continuous squarePoint :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

/-- The sides of the square are its frontier in the plane. -/
theorem squarePoint_mem_frontier_iff (y : I × I) :
    squarePoint y ∈ frontier Jordan.unitSquare ↔ y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1 := by
  obtain ⟨u, s⟩ := y
  have hm : squarePoint (u, s) ∈ Jordan.unitSquare := ⟨u.2.1, u.2.2, s.2.1, s.2.2⟩
  simp only [Jordan.frontier_unitSquare, mem_ofPred_eq, hm, true_and]
  simp only [squarePoint, Subtype.ext_iff, Icc.coe_zero, Icc.coe_one]
  tauto

/-- The square in the plane is the image of the square. -/
theorem range_squarePoint : range squarePoint = Jordan.unitSquare := by
  ext w
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1.2.1, y.1.2.2, y.2.2.1, y.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(⟨w.re, h1, h2⟩, ⟨w.im, h3, h4⟩), rfl⟩

/-- **A Jordan curve in the disc is the rim of a square in it.** -/
theorem exists_square_fill {γ : I × I → closedBall (0 : ℂ) 1}
    (hγ : ContinuousOn γ {y | y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1})
    (hγi : InjOn γ {y | y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1}) :
    ∃ H : C(I × I, closedBall (0 : ℂ) 1), Function.Injective H ∧
      EqOn H γ {y | y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1} ∧
      (∀ y, ¬(y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1) → ‖(H y : ℂ)‖ < 1) ∧
      Subtype.val '' range H =
        Jordan.cell (Subtype.val '' (γ '' {y | y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1})) ∧
      Jordan.IsJordanCurve
        (Subtype.val '' (γ '' {y | y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1})) := by
  set S : Set (I × I) := {y | y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1} with hS
  let back : ℂ → I × I := fun w =>
    (projIcc 0 1 zero_le_one w.re, projIcc 0 1 zero_le_one w.im)
  have hback : ∀ y, back (squarePoint y) = y := fun y =>
    Prod.ext (projIcc_val zero_le_one _) (projIcc_val zero_le_one _)
  have hmem : ∀ w ∈ frontier Jordan.unitSquare, back w ∈ S ∧ squarePoint (back w) = w := by
    intro w hw
    obtain ⟨y, rfl⟩ := range_squarePoint.ge (Jordan.isClosed_unitSquare.frontier_subset hw)
    rw [hback]
    exact ⟨(squarePoint_mem_frontier_iff y).1 hw, rfl⟩
  let h₀ : ℂ → ℂ := fun w => (γ (back w) : ℂ)
  have hc : ContinuousOn h₀ (frontier Jordan.unitSquare) :=
    continuous_subtype_val.comp_continuousOn
      (hγ.comp ((continuous_projIcc.comp Complex.continuous_re).prodMk
        (continuous_projIcc.comp Complex.continuous_im)).continuousOn fun w hw => (hmem w hw).1)
  have hi : InjOn h₀ (frontier Jordan.unitSquare) := fun w hw w' hw' h => by
    rw [← (hmem w hw).2, ← (hmem w' hw').2,
      hγi (hmem w hw).1 (hmem w' hw').1 (Subtype.ext h)]
  have himg : h₀ '' frontier Jordan.unitSquare = Subtype.val '' (γ '' S) := by
    rw [image_image]
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨back w, (hmem w hw).1, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨squarePoint y, (squarePoint_mem_frontier_iff y).2 hy, by simp only [h₀, hback]⟩
  obtain ⟨γQ, hγQ, hiQ, hrQ⟩ := Jordan.isJordanCurve_frontier_unitSquare
  have hJ : Jordan.IsJordanCurve (Subtype.val '' (γ '' S)) := by
    refine ⟨h₀ ∘ γQ, hc.comp_continuous hγQ fun ζ => hrQ ▸ mem_range_self ζ,
      fun ζ ζ' h => hiQ (hi (hrQ ▸ mem_range_self ζ) (hrQ ▸ mem_range_self ζ') h), ?_⟩
    rw [range_comp, hrQ, himg]
  obtain ⟨G, hG⟩ := Jordan.exists_homeomorph_plane Jordan.isJordanCurve_frontier_unitSquare hJ
    hc hi himg
  have hGJ : G '' frontier Jordan.unitSquare = Subtype.val '' (γ '' S) :=
    hG.image_eq.trans himg
  have hcell : G '' Jordan.unitSquare = Jordan.cell (Subtype.val '' (γ '' S)) := by
    rw [← hGJ, Jordan.cell_image, Jordan.cell, Jordan.inside_union_frontier_unitSquare]
  have hinside : Jordan.inside (Subtype.val '' (γ '' S)) ⊆ closedBall 0 1 :=
    Jordan.inside_subset_closedBall fun x ⟨z, _, hz⟩ => hz ▸ z.2
  have hball : ∀ y, G (squarePoint y) ∈ closedBall (0 : ℂ) 1 := fun y => by
    have h : G (squarePoint y) ∈ Jordan.cell (Subtype.val '' (γ '' S)) :=
      hcell ▸ mem_image_of_mem G (range_squarePoint ▸ mem_range_self y)
    rcases h with h | ⟨z, -, hz⟩
    · exact hinside h
    · exact hz ▸ z.2
  refine ⟨⟨fun y => ⟨G (squarePoint y), hball y⟩,
    (G.continuous.comp continuous_squarePoint).subtype_mk _⟩, fun y y' h => ?_, fun y hy => ?_,
    fun y hy => ?_, ?_, hJ⟩
  · have := G.injective (congrArg Subtype.val h)
    rw [← hback y, this, hback]
  · refine Subtype.ext ((hG ((squarePoint_mem_frontier_iff y).2 hy)).trans ?_)
    simp only [h₀, hback]
  · have h1 : squarePoint y ∈ interior Jordan.unitSquare := by
      have h := range_squarePoint ▸ mem_range_self y
      by_contra hn
      exact hy ((squarePoint_mem_frontier_iff y).1 ⟨subset_closure h, hn⟩)
    have hin : G (squarePoint y) ∈ interior (closedBall (0 : ℂ) 1) := by
      refine interior_maximal hinside (Jordan.isOpen_inside hJ.isCompact.isClosed) ?_
      rw [← hGJ, Jordan.inside_image, Jordan.inside_frontier_unitSquare]
      exact mem_image_of_mem G h1
    rw [interior_closedBall _ one_ne_zero] at hin
    exact mem_ball_zero_iff.1 hin
  · rw [← hcell, ← range_squarePoint, ← range_comp, ← range_comp]
    rfl

/-- **The half disc of a chord and an arc of the rim between its ends**, parametrised by the
square with the chord on the bottom and the arc on the other sides. -/
theorem exists_halfDisc {α : C(I, closedBall (0 : ℂ) 1)} (hα : Function.Injective α)
    (hrim : ∀ u, ‖(α u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1) {a b : ℝ} (ha : α 0 = DiscSystem.rimPoint a)
    (hb : α 1 = DiscSystem.rimPoint b) (hab : a ≠ b) (hlt : |b - a| < 2 * π) :
    ∃ H : C(I × I, closedBall (0 : ℂ) 1), Function.Injective H ∧ (∀ u, H (u, 0) = α u) ∧
      (∀ y, (y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1) →
        H y = DiscSystem.rimPoint (a + (b - a) * roofPlace y)) ∧
      (∀ y, ‖(H y : ℂ)‖ = 1 ↔ y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1) ∧
      (∀ c ∈ uIcc a b, DiscSystem.rimPoint c ∈ range H) ∧
      (∀ z ∈ range H, ‖(z : ℂ)‖ = 1 → ∃ c ∈ uIcc a b, z = DiscSystem.rimPoint c) ∧
      ∀ S : Set (closedBall (0 : ℂ) 1), IsPreconnected S → Disjoint S (range α) →
        (S ∩ range H).Nonempty → S ⊆ range H := by
  set c : I × I → ℝ := fun y => a + (b - a) * roofPlace y with hc
  have hcmem : ∀ y, c y ∈ uIcc a b := fun y => by
    obtain ⟨h0, h1⟩ := roofPlace_mem y
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]
      constructor <;> simp only [hc] <;> nlinarith
    · rw [uIcc_of_ge h]
      constructor <;> simp only [hc] <;> nlinarith
  have hrp : ∀ {c c'}, c ∈ uIcc a b → c' ∈ uIcc a b →
      DiscSystem.rimPoint c = DiscSystem.rimPoint c' → c = c' := by
    intro c c' h h' e
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (Subtype.ext (Subtype.ext_iff.1 e :))
    have h1 : |(l : ℝ) * (2 * π)| < 2 * π := by
      rw [show (l : ℝ) * (2 * π) = c - c' by linarith]
      exact (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc h' h)).trans_lt hlt
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos, ← Int.cast_abs,
      ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
    simpa [h1] using hl
  classical
  let γ : I × I → closedBall (0 : ℂ) 1 := fun y =>
    if y.2 = 0 then α y.1 else DiscSystem.rimPoint (c y)
  have hγroof : ∀ y : I × I, (y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1) → γ y = DiscSystem.rimPoint (c y) := by
    rintro ⟨u, s⟩ hy
    by_cases hs : s = 0
    · subst hs
      rcases hy with h | h | h
      · dsimp only at h
        subst h
        simp [γ, hc, roofPlace, ha]
      · dsimp only at h
        subst h
        simp [γ, hc, roofPlace, hb]
      · exact absurd h zero_ne_one
    · simp [γ, hs]
  set B : Set (I × I) := {y | y.2 = 0}
  set U : Set (I × I) := {y | y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 1}
  have hSBU : {y : I × I | y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1} = B ∪ U := by
    ext y
    simp only [B, U, mem_union, mem_ofPred_eq]
    tauto
  have hBc : IsClosed B := isClosed_eq continuous_snd continuous_const
  have hUc : IsClosed U := (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const))
  have hγc : ContinuousOn γ (B ∪ U) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hBc hUc
    · exact (α.continuous.comp continuous_fst).continuousOn.congr fun y (hy : y.2 = 0) => if_pos hy
    · exact (DiscSystem.continuous_rimPoint.comp (continuous_const.add
        (continuous_const.mul continuous_roofPlace))).continuousOn.congr hγroof
  have hγB : ∀ y, y ∈ B → γ y = α y.1 := fun y hy => if_pos hy
  have hγi : InjOn γ (B ∪ U) := by
    have key : ∀ y ∈ B, ∀ y' ∈ U, γ y = γ y' → y = y' := by
      intro y hy y' hy' h
      rw [hγB y hy, hγroof y' hy'] at h
      have hn : ‖(α y.1 : ℂ)‖ = 1 := by rw [h]; exact Circle.norm_coe _
      have hyU : y ∈ U := ((hrim _).1 hn).elim Or.inl fun e => Or.inr (Or.inl e)
      rw [← hγB y hy, hγroof y hyU] at h
      exact eq_of_roofPlace_eq hyU hy' (mul_left_cancel₀ (sub_ne_zero.2 hab.symm)
        (add_left_cancel (hrp (hcmem y) (hcmem y') h)))
    rintro y (hy | hy) y' (hy' | hy') h
    · rw [hγB y hy, hγB y' hy'] at h
      exact Prod.ext (hα h) (hy.trans hy'.symm)
    · exact key y hy y' hy' h
    · exact (key y' hy' y hy h.symm).symm
    · rw [hγroof y hy, hγroof y' hy'] at h
      exact eq_of_roofPlace_eq hy hy' (mul_left_cancel₀ (sub_ne_zero.2 hab.symm)
        (add_left_cancel (hrp (hcmem y) (hcmem y') h)))
  obtain ⟨H, hHi, hHγ, hHin, hHcell, hJ⟩ := exists_square_fill (hSBU ▸ hγc) (hSBU ▸ hγi)
  rw [hSBU] at hHcell hJ hHγ
  have hHα : ∀ u, H (u, 0) = α u := fun u =>
    (hHγ (Or.inl rfl)).trans (hγB (u, 0) rfl)
  have hHroof : ∀ y ∈ U, H y = DiscSystem.rimPoint (c y) := fun y hy =>
    (hHγ (Or.inr hy)).trans (hγroof y hy)
  have hnorm : ∀ y, ‖(H y : ℂ)‖ = 1 ↔ y ∈ U := fun y => by
    constructor
    · intro h
      by_contra hy
      by_cases h0 : y.2 = 0
      · rw [show y = (y.1, 0) from Prod.ext rfl h0, hHα] at h
        exact hy (((hrim _).1 h).elim Or.inl fun e => Or.inr (Or.inl e))
      · exact (hHin y fun h' => by simp only [U, mem_ofPred_eq] at hy; tauto).ne h
    · intro hy
      rw [hHroof y hy]
      exact Circle.norm_coe _
  have harc : ∀ d ∈ uIcc a b, DiscSystem.rimPoint d ∈ γ '' U := fun d hd => by
    have hp : (d - a) / (b - a) ∈ Icc (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hab with h | h
      · rw [uIcc_of_le h.le] at hd
        rw [mem_Icc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
        constructor <;> linarith [hd.1, hd.2]
      · rw [uIcc_of_ge h.le] at hd
        rw [mem_Icc, le_div_iff_of_neg (by linarith), div_le_iff_of_neg (by linarith)]
        constructor <;> linarith [hd.1, hd.2]
    obtain ⟨y, hy, hyp⟩ := exists_roofPlace_eq hp
    refine ⟨y, hy, ?_⟩
    rw [hγroof y hy, hc]
    dsimp only
    rw [hyp, mul_div_cancel₀ _ (sub_ne_zero.2 hab.symm), add_sub_cancel]
  refine ⟨H, hHi, hHα, hHroof, hnorm, fun d hd => ?_, fun z hz hn => ?_,
    fun S hS hSα hne => ?_⟩
  · obtain ⟨y, hy, hy'⟩ := harc d hd
    exact ⟨y, (hHγ (Or.inr hy)).trans hy'⟩
  · obtain ⟨y, rfl⟩ := hz
    exact ⟨c y, hcmem y, hHroof y ((hnorm y).1 hn)⟩
  -- off the chord the half disc is open
  set J := (Subtype.val '' (γ '' (B ∪ U)) : Set ℂ)
  have hcellH : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ Jordan.cell J → z ∈ range H := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := hHcell.ge hz
    rwa [← Subtype.ext hwz]
  have hopen : IsOpen (range H \ range α) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨y, rfl⟩, hyα⟩
    have hyJ : (H y : ℂ) ∈ Jordan.cell J := hHcell.le ⟨_, mem_range_self y, rfl⟩
    have hαcl : (range α)ᶜ ∈ 𝓝 (H y) :=
      (isCompact_range α.continuous).isClosed.isOpen_compl.mem_nhds hyα
    by_cases hU : y ∈ U
    swap
    · refine Filter.inter_mem ?_ hαcl
      refine Filter.mem_of_superset (((Jordan.isOpen_inside hJ.isCompact.isClosed).preimage
        continuous_subtype_val).mem_nhds (hyJ.resolve_right ?_)) fun z hz => hcellH z (Or.inl hz)
      rintro ⟨_, ⟨y', hy', rfl⟩, he⟩
      rw [← hHγ hy'] at he
      obtain rfl := hHi (Subtype.ext he)
      exact hy'.elim (fun h => hyα ⟨y'.1, by rw [← hHα, ← (show y'.2 = 0 from h)]⟩) hU
    -- beside an inner point of the arc
    have hlu : c y ∈ Ioo (min a b) (max a b) := by
      have h := hcmem y
      have hya : c y ≠ a := fun e => hyα ⟨0, by rw [hHroof y hU, e, ha]⟩
      have hyb : c y ≠ b := fun e => hyα ⟨1, by rw [hHroof y hU, e, hb]⟩
      refine ⟨lt_of_le_of_ne h.1 fun e => ?_, lt_of_le_of_ne h.2 fun e => ?_⟩
      · rcases min_choice a b with h' | h' <;> rw [h'] at e
        exacts [hya e.symm, hyb e.symm]
      · rcases max_choice a b with h' | h' <;> rw [h'] at e
        exacts [hya e, hyb e]
    let rest : Set (closedBall (0 : ℂ) 1) :=
      DiscSystem.rimPoint '' Icc (max a b) (min a b + 2 * π) ∪ range α
    have hyrest : H y ∉ rest := by
      rintro (⟨d, hd, he⟩ | h)
      · rw [hHroof y hU] at he
        obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (Subtype.ext (Subtype.ext_iff.1 he :))
        have a1 : (0 : ℝ) < l := by nlinarith [hd.1, hlu.2, Real.pi_pos]
        have a2 : (l : ℝ) < 1 := by nlinarith [hd.2, hlu.1, Real.pi_pos]
        norm_cast at a1 a2
        omega
      · exact hyα h
    have hrest : IsClosed rest :=
      ((isCompact_Icc.image DiscSystem.continuous_rimPoint).union
        (isCompact_range α.continuous)).isClosed
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hrest.isOpen_compl.mem_nhds hyrest)
    -- near it the open disc is inside
    have hN : ball (0 : ℂ) 1 ∩ ball (H y : ℂ) r ⊆ Jordan.inside J := by
      have hdis : Disjoint (ball (0 : ℂ) 1 ∩ ball (H y : ℂ) r) J := by
        rw [disjoint_left]
        rintro _ hx ⟨_, ⟨y', hy', rfl⟩, rfl⟩
        rcases hy' with hy' | hy'
        · rw [hγB y' hy'] at hx
          exact hball (show α y'.1 ∈ ball (H y) r from hx.2) (Or.inr (mem_range_self _))
        · rw [hγroof y' hy'] at hx
          exact (mem_ball_zero_iff.1 hx.1).ne (Circle.norm_coe _)
      obtain ⟨x, hxN, hxin⟩ : ((ball (0 : ℂ) 1 ∩ ball (H y : ℂ) r) ∩ Jordan.inside J).Nonempty := by
        have hin : ball (0 : ℂ) 1 ⊇ Jordan.inside J := fun x hx => by
          have h1 : Jordan.inside J ⊆ interior (closedBall (0 : ℂ) 1) :=
            interior_maximal (Jordan.inside_subset_closedBall fun x ⟨z, _, hz⟩ => hz ▸ z.2)
              (Jordan.isOpen_inside hJ.isCompact.isClosed)
          rw [interior_closedBall _ one_ne_zero] at h1
          exact h1 hx
        have hcl : (H y : ℂ) ∈ closure (Jordan.inside J) := by rwa [← hJ.cell_eq_closure]
        obtain ⟨x, hx, hxi⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hr)
        exact ⟨x, ⟨hin hxi, hx⟩, hxi⟩
      intro x hx
      refine ⟨fun h => disjoint_left.1 hdis hx h, ?_⟩
      have hsub := (((convex_ball (0 : ℂ) 1).inter (convex_ball _ r)).isPreconnected
        ).subset_connectedComponentIn hxN hdis.subset_compl_right hx
      rw [← connectedComponentIn_eq hsub]
      exact hxin.2
    refine Filter.mem_of_superset (ball_mem_nhds _ hr) fun z hz => ⟨?_, fun h => ?_⟩
    swap
    · exact hball hz (Or.inr h)
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h1 | h1
    · exact hcellH z (Or.inl (hN ⟨mem_ball_zero_iff.2 h1, hz⟩))
    · obtain ⟨t, ht, htz⟩ := exists_exp_eq h1 (min a b)
      have hz' : z = DiscSystem.rimPoint t := Subtype.ext htz.symm
      have htab : t ∈ uIcc a b := by
        refine ⟨ht.1, not_lt.1 fun hlt' => hball hz (Or.inl ⟨t, ⟨hlt'.le, ht.2.le⟩, hz'.symm⟩)⟩
      obtain ⟨y', hy', hyz⟩ := harc t htab
      exact hcellH z (Or.inr ⟨_, ⟨y', Or.inr hy', hyz⟩, by rw [hz']⟩)
  -- connected sets off the chord
  have hSsub : S ⊆ (range H \ range α) ∪ (range H)ᶜ := fun x hx =>
    (em (x ∈ range H)).imp (fun h => ⟨h, disjoint_left.1 hSα hx⟩) id
  refine (hS.subset_left_of_subset_union hopen (isCompact_range H.continuous).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left sdiff_subset) hSsub ?_).trans sdiff_subset
  obtain ⟨x, hx, hxH⟩ := hne
  exact ⟨x, hx, hxH, disjoint_left.1 hSα hx⟩

end SkeinStructure.Guts

end
