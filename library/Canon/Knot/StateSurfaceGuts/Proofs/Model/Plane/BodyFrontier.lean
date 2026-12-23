/-
The frontier of the body under a level of the white discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Pockets
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Shell
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Strips

/-!
# The frontier of the body

The body under a level is the box under the height of the level with the tunnels on top.  A point
of it is inside unless it is on the side or the bottom of the box, on the top beyond the feet of
the outer leaves, on one of these leaves, on a seam, or at the inner end of a leaf, so the frontier
is in the surface, the tubes and the levels of the white discs.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.frontier_underBody_subset`
-/

open Real Set Metric Filter Topology

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

variable {h : ℝ → ℝ} {r c s p t u : ℝ}

/-- The knees are above all floors. -/
theorem neg_three_quarters_lt_knee (hh : IsHeight h c) (hp : p ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-width) width) : -(3 / 4) < (knee h p t).2.2 := by
  rw [knee_eq hh]
  have h1 := mul_le_mul (hh.halfLength_le hp) (cos_le_one (tilt p t))
    (cos_pos_of_mem_Ioo (tilt_mem hp ht)).le (by norm_num)
  simp only [outer]
  linarith [hh.le_quarter p]

/-- Each place of the horizontal part beyond the leaf is taken by the level. -/
theorem exists_levelPoint_eq_floor (hh : IsHeight h c) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hu : |u| ∈ Icc (2 + s) reach) : ∃ t, |t| ∈ Icc 2 reach ∧
      levelPoint h r c s p t = (p, stripPos h p u, floor (2 + s)) := by
  have hc : Continuous fun a => a + s * tent a := by
    simp only [tent]
    fun_prop
  obtain ⟨a, ha, e : a + s * tent a = |u|⟩ := intermediate_value_Icc
    (show (2 : ℝ) ≤ reach by norm_num [reach]) hc.continuousOn
    (show |u| ∈ Icc (2 + s * tent 2) (reach + s * tent reach) by
      rw [tent_two, tent_of_reach_le le_rfl, mul_one, mul_zero, add_zero]
      exact hu)
  have ha0 : 0 < a := by linarith [ha.1]
  have hu0 : 0 < |u| := by linarith [hu.1, hs.1]
  obtain ⟨t, hta, hleaf, hslide⟩ : ∃ t, |t| = a ∧ (a = 2 → leafOf s t = u) ∧
      slide s t = u := by
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0] at e
      refine ⟨a, abs_of_pos ha0, fun h2 => ?_, ?_⟩
      · subst h2
        simp only [tent_two, mul_one] at e
        rw [leafOf, if_pos (by norm_num), e]
      · rw [slide, if_pos ha0.le]
        exact e
    · rw [abs_of_neg h0] at e
      refine ⟨-a, by rw [abs_neg, abs_of_pos ha0], fun h2 => ?_, ?_⟩
      · subst h2
        simp only [tent_two, mul_one] at e
        rw [leafOf, if_neg (by norm_num)]
        linarith
      · rw [slide, if_neg (by linarith), neg_neg]
        linarith
  refine ⟨t, hta ▸ ha, ?_⟩
  rcases ha.1.eq_or_lt with h2 | h2
  · rw [levelPoint_of_le (by rw [hta, ← h2]), leafParam_of_le (by rw [hta, ← h2]), hta, ← h2,
      show (4 : ℝ) * (2 - 3 / 2) = 2 by norm_num, point_two_eq hh, floor_leafOf hs, hleaf h2.symm]
  · rw [levelPoint_of_lt (by rwa [hta]), hslide]

end SkeinStructure.Guts.BoxLeaf

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram (PlaneDiagram)
open Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D) (S : X.StateDiscs) {r R s : ℝ}

/-- A point under the height of the level is inside the body. -/
theorem lift_mem_interior_underBody {q : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hq : ‖q‖ < R + s)
    (hz : z ∈ Ioo (-(R + s)) (SkeinStructure.Guts.BoxLeaf.floor (2 + s))) :
    lift q z ∈ interior (X.underBody r R s) := by
  refine interior_maximal ?_ (liftHomeo.isOpenMap _ (isOpen_ball.prod isOpen_Ioo))
    ⟨(q, z), ⟨mem_ball_zero_iff.2 hq, hz⟩, rfl⟩
  rintro _ ⟨⟨q', z'⟩, ⟨hq', hz'⟩, rfl⟩
  exact Or.inl ⟨q', z', rfl, (mem_ball_zero_iff.1 hq').le, hz'.1.le, hz'.2.le⟩

/-- Over the strip between the leaves the body goes up to the knees. -/
theorem stripPlane_mem_interior_underBody (hs : s ∈ Ioo (-1 : ℝ) 1) (x : D.crossings) {p u z : ℝ}
    (hp : |p| < 1) (hu : |u| < 2 + s) (hq : ‖X.stripPlane x (p, u)‖ < R + s)
    (hz : z ∈ Ioo (-(R + s)) (-(3 / 4))) :
    lift (X.stripPlane x (p, u)) z ∈ interior (X.underBody r R s) := by
  set U : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-(2 + s)) (2 + s) with hU
  refine interior_maximal ?_ (liftHomeo.isOpenMap _
    (((X.isOpen_image_stripPlane x (U := U) (isOpen_Ioo.prod isOpen_Ioo)
      (prod_mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
        (Ioo_subset_Ioo (by linarith [hs.2]) (by linarith [hs.2])))).inter
          (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := R + s))).prod isOpen_Ioo))
    ⟨(X.stripPlane x (p, u), z),
      ⟨⟨⟨(p, u), ⟨abs_lt.1 hp, abs_lt.1 hu⟩, rfl⟩, mem_ball_zero_iff.2 hq⟩, hz⟩, rfl⟩
  rintro _ ⟨⟨_, z'⟩, ⟨⟨⟨⟨p', u'⟩, ⟨hp', hu'⟩, rfl⟩, hq'⟩, hz'⟩, rfl⟩
  rcases le_or_gt z' (SkeinStructure.Guts.BoxLeaf.floor (2 + s)) with hle | hgt
  · exact Or.inl ⟨_, z', rfl, (mem_ball_zero_iff.1 hq').le, hz'.1.le, hle⟩
  have hh := isHeight_bandProfile
  have huw : u' ∈ Icc (-width) width := by
    simp only [width]
    exact ⟨by linarith [hu'.1, hs.2], by linarith [hu'.2, hs.2]⟩
  have hk := neg_three_quarters_lt_knee hh (Ioo_subset_Icc_self hp') huw
  set k := (knee bandProfile p' u').2.2 with hkdef
  set f := SkeinStructure.Guts.BoxLeaf.floor u' with hfdef
  have hf : f < z' := by
    refine lt_of_le_of_lt ?_ hgt
    simp only [hfdef, SkeinStructure.Guts.BoxLeaf.floor, speed,
      abs_of_pos (by linarith [hs.1] : 0 < 2 + s)]
    linarith [abs_le.2 ⟨hu'.1.le, hu'.2.le⟩]
  have hkz : z' < k := hz'.2.trans hk
  refine Or.inr (mem_iUnion.2 ⟨x, _, ⟨p', Ioo_subset_Icc_self hp', u', Ioo_subset_Icc_self hu',
    1 + (k - z') / (k - f), ⟨?_, ?_⟩, rfl⟩, ?_⟩)
  · have : 0 < (k - z') / (k - f) := div_pos (by linarith) (by linarith)
    linarith
  · have : (k - z') / (k - f) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    linarith
  · have h1 : 1 < 1 + (k - z') / (k - f) := by
      have : 0 < (k - z') / (k - f) := div_pos (by linarith) (by linarith)
      linarith
    rw [point_of_one_lt h1, ← hkdef, ← hfdef,
      show (knee bandProfile p' u').2.1 = stripPos bandProfile p' u' by rw [knee_eq hh]; rfl]
    refine lift_inj.2 ⟨rfl, ?_⟩
    have hne : k - f ≠ 0 := by linarith
    field_simp
    ring

/-- Between the outer leaves, away from their ends, the tunnels are inside the body. -/
theorem boxSpace_point_mem_interior_underBody (hr : r ∈ Ioo 0 outer) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (x : D.crossings) {p t l : ℝ} (hp : |p| < 1) (ht : |t| < 2 + s) (hl : l ∈ Ioo (0 : ℝ) 2) :
    X.boxSpace x (point bandProfile r crossingWidth p t l) ∈
      interior (X.underBody r R s) := by
  have hh := isHeight_bandProfile
  set W : Set (ℝ × ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-(2 + s)) (2 + s) ×ˢ Ioo 0 2 with hW
  have hsub : W ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-width) width ×ˢ Icc 0 2 :=
    prod_mono Ioo_subset_Icc_self (prod_mono (fun v hv => by
      simp only [width]
      exact ⟨by linarith [hv.1, hs.2], by linarith [hv.2, hs.2]⟩) Ioo_subset_Icc_self)
  let g : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun w =>
    X.boxSpace x (point bandProfile r crossingWidth w.1 w.2.1 w.2.2)
  have hinj : InjOn g W := fun a ha b hb e => by
    obtain ⟨ha1, ha2, ha3⟩ := hsub ha
    obtain ⟨hb1, hb2, hb3⟩ := hsub hb
    refine injOn_point hh hr (hsub ha) (hsub hb) (X.boxSpace_inj ?_ ?_ e)
    · obtain ⟨h1, h2⟩ := abs_le.1 (point_near hh hr ha1 ha2 ha3).1
      exact ⟨(abs_le.2 ha1).trans one_le_two, abs_le.2 ⟨by linarith [ha1.2], by linarith [ha1.1]⟩⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 (point_near hh hr hb1 hb2 hb3).1
      exact ⟨(abs_le.2 hb1).trans one_le_two, abs_le.2 ⟨by linarith [hb1.2], by linarith [hb1.1]⟩⟩
  have hopen : IsOpen (g '' W) := Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp)
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
    ((X.continuous_boxSpace x).comp (continuous_point hh r)).continuousOn hinj
  refine interior_maximal ?_ hopen ⟨(p, t, l), ⟨abs_lt.1 hp, abs_lt.1 ht, hl⟩, rfl⟩
  rintro _ ⟨⟨p', t', l'⟩, ⟨hp', ht', hl'⟩, rfl⟩
  exact Or.inr (mem_iUnion.2 ⟨x, _, ⟨p', Ioo_subset_Icc_self hp', t', Ioo_subset_Icc_self ht', l',
    Ioo_subset_Icc_self hl', rfl⟩, rfl⟩)

variable {X}

/-- A level point over a collar is on the level of the face of that collar. -/
theorem exists_levelPoint_mem_levelSet (hR : S.IsRoom R) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (x : D.crossings) {p t : ℝ} (hp : |p| < 1) (ht : |t| ∈ Icc (3 / 2) reach) :
    ∃ K, X.IsFace K ∧
      X.boxSpace x (levelPoint bandProfile r crossingWidth s p t) ∈ X.levelSet K r R s := by
  obtain ⟨σ, hσ, e⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ t = σ * |t| := by
    rcases le_or_gt 0 t with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
  have habs : ∀ {w : ℝ}, 0 ≤ w → |σ * w| = w := fun {w} hw => by
    rcases hσ with rfl | rfl <;> simp [abs_of_nonneg hw]
  set K := connectedComponentIn X.faceGraphᶜ (X.stripPlane x (p, σ * 2))
  have hn2 : X.stripPlane x (p, σ * 2) ∉ X.faceGraph :=
    X.stripPlane_notMem_faceGraph x (hp.le.trans (by norm_num))
      (by rw [habs zero_le_two]; norm_num) hp.ne (Or.inr (by rw [habs zero_le_two]; norm_num))
  have hK : X.IsFace K := ⟨_, hn2, rfl⟩
  have hmem : X.stripPlane x (p, σ * 2) ∈ K := mem_connectedComponentIn hn2
  have hmaps : MapsTo (fun w => X.stripPlane x (p, σ * w)) (Ioo (3 / 2) (7 / 2)) K := fun w hw =>
    hK.collar_subset (abs_lt.1 hp) (by rw [habs zero_le_two]; norm_num) hmem (abs_lt.1 hp)
      (by rw [habs (by linarith [hw.1])]; exact hw)
      (by rcases hσ with rfl | rfl <;> nlinarith [hw.1])
  have hcl : X.stripPlane x (p, t) ∈ closure K := by
    rw [e]
    refine map_mem_closure (f := fun w => X.stripPlane x (p, σ * w))
      ((X.continuous_stripPlane x).comp (by fun_prop)) ?_ hmaps
    rw [closure_Ioo (by norm_num)]
    exact ⟨ht.1, ht.2.trans (by norm_num [reach])⟩
  have hP : X.IsCollar K (X.stripPlane x (p, t)) (x, p, t) :=
    ⟨⟨p, abs_lt.1 hp, σ * 2, by rw [habs zero_le_two]; norm_num [reach], hmem⟩,
      abs_le.1 hp.le, ht, rfl⟩
  refine ⟨K, hK, Or.inl ⟨_, ⟨hcl, mem_closedBall_zero_iff.2 ?_⟩, X.levelMap_of_isCollar hP⟩⟩
  linarith [norm_le_of_isCollar hR hP, hs.1]

variable (X)

/-- **The frontier of the body under a level is in the surface, the tubes and that level.** -/
theorem frontier_underBody_subset (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)
    (hs : s ∈ Ioo (-1 : ℝ) 1) : frontier (X.underBody r R s) ⊆
      S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R s := by
  intro P hP
  rw [(X.isCompact_underBody r R s).isClosed.frontier_eq] at hP
  obtain ⟨hPB, hPi⟩ := hP
  have hlev : ∀ {K}, X.IsFace K → P ∈ X.levelSet K r R s →
      P ∈ S.canSurface (1 / 4) one_pos ∪ X.plugs r ∪ ⋃ K, ⋃ (_ : X.IsFace K), X.levelSet K r R s :=
    fun hK h => Or.inr (mem_iUnion₂.2 ⟨_, hK, h⟩)
  obtain ⟨hf1, hf2⟩ := floor_mem hs
  have hbox : ∀ (x : D.crossings) {p u : ℝ}, |p| ≤ 1 → ‖X.stripPlane x (p, u)‖ ≤ R - 1 :=
    fun x {p u} hp => by simpa using hR.2.2 x (X.stripPlane_mem_box x (hp.trans (by norm_num)))
  rcases hPB with ⟨q, z, rfl, hq, hz1, hz2⟩ | hPB
  · by_cases hedge : ‖q‖ = R + s ∨ z = -(R + s)
    · obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℝ (Fin 2), R - 1 < ‖y‖ :=
        ⟨EuclideanSpace.single 0 (R + 1), by
          rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith [hR.1])]; linarith⟩
      have hyG : y ∉ X.faceGraph := fun h => by
        have := faceGraph_subset_closedBall hR h
        rw [mem_closedBall_zero_iff] at this
        linarith
      have hK : X.IsFace (connectedComponentIn X.faceGraphᶜ y) := ⟨y, hyG, rfl⟩
      refine hlev hK (Or.inr ⟨fun hb => ?_, q, z, rfl,
        hedge.imp (fun h => ⟨h, hz1, hz2⟩) fun h => ⟨hq, h⟩⟩)
      linarith [hK.norm_le_of_isBounded hR hb (subset_closure (mem_connectedComponentIn hyG))]
    push Not at hedge
    have hq' : ‖q‖ < R + s := hq.lt_of_ne hedge.1
    have hz1' : -(R + s) < z := hz1.lt_of_ne hedge.2.symm
    obtain rfl : z = SkeinStructure.Guts.BoxLeaf.floor (2 + s) :=
      le_antisymm hz2 (not_lt.1 fun h => hPi (X.lift_mem_interior_underBody hq' ⟨hz1', h⟩))
    by_cases hstrip : ∃ x p u, |p| < 1 ∧ |u| ≤ reach ∧ q = X.stripPlane x (p, u)
    · obtain ⟨x, p, u, hp, hu, rfl⟩ := hstrip
      rcases lt_or_ge |u| (2 + s) with hlt | hge
      · exact absurd (X.stripPlane_mem_interior_underBody hs x hp hlt hq' ⟨hz1', hf2⟩) hPi
      · obtain ⟨t, ht, e⟩ := exists_levelPoint_eq_floor (r := r) (p := p)
          isHeight_bandProfile hs ⟨hge, hu⟩
        obtain ⟨K, hK, h⟩ := exists_levelPoint_mem_levelSet S (r := r) hR hs x hp
          ⟨le_trans (by norm_num) ht.1, ht.2⟩
        rw [e] at h
        exact hlev hK h
    push Not at hstrip
    by_cases hc : q ∈ X.stateCurves
    · exact Or.inl (Or.inl ((S.mem_canSurface_iff one_pos).2
        (Or.inl ⟨hc, by linarith, by linarith⟩)))
    have hcoll : ∀ {x : D.crossings} {p u : ℝ}, |p| ≤ 1 → |u| ≤ reach →
        q ≠ X.stripPlane x (p, u) := fun {x p u} hp hu e => by
      rcases hp.eq_or_lt with h1 | h1
      · exact hc (e ▸ (X.stripPlane_mem_stateCurves_iff_of_mem x (hp.trans (by norm_num))
          (hu.trans (by norm_num [reach]))).2 h1)
      · exact hstrip x p u h1 hu e
    have hqG : q ∉ X.faceGraph := by
      rintro (h | h)
      · exact hc h
      · obtain ⟨x, ⟨p, u⟩, ⟨hp, hu⟩, e⟩ := mem_iUnion.1 h
        exact hcoll (abs_le.2 hp) ((abs_le.2 hu).trans (by norm_num [reach])) e.symm
    refine hlev ⟨q, hqG, rfl⟩ (Or.inl ⟨q, ⟨subset_closure (mem_connectedComponentIn hqG),
      mem_closedBall_zero_iff.2 hq⟩, X.levelMap_of_forall_not ?_⟩)
    rintro ⟨x, p, u⟩ ⟨-, hp, hu, e⟩
    exact hcoll (abs_le.2 hp) hu.2 e.symm
  obtain ⟨x, Q, ⟨p, hp, t, ht, l, hl, rfl⟩, rfl⟩ := mem_iUnion.1 hPB
  have hh := isHeight_bandProfile
  have htw : t ∈ Icc (-width) width := by
    simp only [width]
    exact ⟨by linarith [hs.2, ht.1], by linarith [hs.2, ht.2]⟩
  rcases (abs_le.2 hp).eq_or_lt with hp1 | hp1
  · refine Or.inl (Or.inl ((S.mem_canSurface_iff one_pos).2 (Or.inl
      ⟨X.boxPlane_mem_stateCurves x hp1 (point_seam hh hr hp1 htw hl),
        ?_, point_height_nonpos hh hr hp htw hl⟩)))
    linarith [(point_near hh hr hp htw hl).2.1]
  rcases (abs_le.2 ht).eq_or_lt with ht1 | ht1
  · -- an outer leaf
    obtain ⟨t', habs, hleaf⟩ : ∃ t', |t'| = 3 / 2 + l / 4 ∧ leafOf s t' = t := by
      have h0 : (0 : ℝ) ≤ 3 / 2 + l / 4 := by linarith [hl.1]
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h] at ht1
        exact ⟨_, abs_of_nonneg h0, by rw [leafOf, if_pos h0, ht1]⟩
      · rw [abs_of_neg h] at ht1
        refine ⟨-(3 / 2 + l / 4), by rw [abs_neg, abs_of_nonneg h0], ?_⟩
        rw [leafOf, if_neg (by linarith [hl.1])]
        linarith
    have h2 : |t'| ≤ 2 := by rw [habs]; linarith [hl.2]
    obtain ⟨K, hK, h⟩ := exists_levelPoint_mem_levelSet S (r := r) hR hs x hp1 (t := t')
      ⟨by rw [habs]; linarith [hl.1], h2.trans (by norm_num [reach])⟩
    rw [levelPoint_of_le h2, hleaf, leafParam_of_le h2, habs,
      show 4 * (3 / 2 + l / 4 - 3 / 2) = l by ring] at h
    exact hlev hK h
  rcases hl.2.eq_or_lt with rfl | hl2
  · refine absurd ?_ hPi
    rw [point_two_eq hh]
    refine X.stripPlane_mem_interior_underBody hs x hp1 ht1
      (by linarith [hbox x (u := t) hp1.le, hs.1]) ⟨?_, ?_⟩
    · simp only [SkeinStructure.Guts.BoxLeaf.floor, speed]
      linarith [abs_nonneg t, hR.1, hs.1]
    · simp only [SkeinStructure.Guts.BoxLeaf.floor, speed]
      linarith [hs.2]
  rcases hl.1.eq_or_lt with rfl | hl0
  swap
  · exact absurd (X.boxSpace_point_mem_interior_underBody hr hs x hp1 ht1 ⟨hl0, hl2⟩) hPi
  -- the inner end of a leaf
  rw [point_zero]
  set τ := innerParam crossingWidth p t with hτ
  by_cases hτm : τ ∈ Icc 0 (2 * π)
  · rw [innerRadius_of_mem hτm, innerAngle_of_mem hτm, boxSpace_polar]
    refine Or.inl (Or.inr ⟨x, p, _, ?_, ?_, rfl⟩)
    · have := abs_tubePlane_le_eighth hτm htw
      rw [hτ, tubePlane_innerParam] at this
      linarith
    · rw [neg_add_cancel_comm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
  refine Or.inl (Or.inl ?_)
  have e : SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p (innerRadius r τ)
      (innerAngle τ) = (p, (innerRadius r τ - 1) * p, (innerRadius r τ - 1) * bandProfile p) := by
    rcases not_and_or.1 hτm with h | h
    · rw [innerAngle_of_nonpos (le_of_not_ge h)]
      simp [SkeinStructure.Guts.BoxLeaf.sectionPoint]
      constructor <;> ring
    · rw [innerAngle_of_ge (not_le.1 h).le]
      simp [SkeinStructure.Guts.BoxLeaf.sectionPoint]
      constructor <;> ring
  rw [e]
  obtain ⟨e1, e2⟩ := innerRadius_mem hr.2 τ
  exact (S.mem_canSurface_iff one_pos).2 (Or.inr (Or.inr ⟨x, X.boxSpace_mem_band x hp
    ⟨by linarith [hr.1], by simp only [outer] at e2; linarith⟩⟩))

end SkeinStructure.StateSurface.BoxSystem

end
