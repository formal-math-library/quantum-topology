/-
Where the levels of the white discs lie.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Levels
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Walls.Cans

/-!
# The place of the levels of the white discs

Inside a face the levels are under the plane and off the surface of cans.  On the frontier they are
on the walls, or, at the inner ends of the collars, on the bands and the tubes.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsFace.levelMap_notMem_canSurface`
* `SkeinStructure.StateSurface.BoxSystem.IsFace.levelMap_of_mem_frontier`
-/

open Real Set

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

open SkeinStructure.StateSurface

variable {h : ℝ → ℝ} {r c s p t : ℝ}

/-- A level is not far under the plane, and inside the wide square. -/
theorem levelPoint_bounds (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hp : p ∈ Icc (-1 : ℝ) 1) (ht : |t| ∈ Icc (3 / 2) reach) :
    -(3 / 2) < (levelPoint h r c s p t).2.2 := by
  have hf : -(3 / 2) < floor (2 + s) := by
    simp only [floor, speed, abs_of_pos (by linarith [hs.1] : 0 < 2 + s)]
    linarith [hs.1]
  rcases le_or_gt |t| 2 with h2 | h2
  · rw [levelPoint_of_le h2]
    rcases le_or_gt (leafParam t) 1 with h1 | h1
    · have hl : leafParam t ∈ Icc (0 : ℝ) 1 := ⟨by rw [leafParam_of_le h2]; linarith [ht.1], h1⟩
      rw [point_of_le_one h1]
      set τ := innerParam c p (leafOf s t)
      set ρ := (1 - leafParam t) * innerRadius r τ + leafParam t * outer with hρdef
      have hρ : 0 ≤ ρ ∧ ρ ≤ outer := by
        obtain ⟨e1, e2⟩ := innerRadius_mem hr.2 τ
        constructor <;> simp only [hρdef] <;> nlinarith [hl.1, hl.2, hr.1, hr.2]
      have h4 : ((bend h r c p (leafOf s t) (leafParam t)).2.1 + p) ^ 2 +
          ((bend h r c p (leafOf s t) (leafParam t)).2.2 + h p) ^ 2 =
          (ρ * halfLength (h p) p) ^ 2 := sectionPoint_dist_sq _ _ _ _
      have hL0 := halfLength_pos (hh.ne_zero p)
      have h5 : (ρ * halfLength (h p) p) ^ 2 ≤ (5 / 16) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hρ.1 hL0.le)
          ((mul_le_mul hρ.2 (hh.halfLength_le hp) hL0.le (by norm_num [outer])).trans
            (by norm_num [outer])) 2
      obtain ⟨z1, -⟩ := abs_le.1 (abs_le_of_sq_le_sq (le_of_add_le_of_nonneg_right
        (h4.trans_le h5) (sq_nonneg _)) (by norm_num))
      linarith [hh.le_quarter p]
    · have hl2 : leafParam t ≤ 2 := min_le_left _ _
      rw [point_of_one_lt h1]
      have hk := (knee_height_mem hh hp (leafOf_mem_width hs t)).1
      rw [floor_leafOf hs] at hk
      show -(3 / 2) < (2 - leafParam t) * (knee h p (leafOf s t)).2.2 +
        (leafParam t - 1) * floor (leafOf s t)
      rw [floor_leafOf hs]
      nlinarith
  · rw [levelPoint_of_lt h2]
    exact hf

/-- At the ends of a crossing the leaves stand over the corner segment. -/
theorem point_seam {l : ℝ} (hh : IsHeight bandProfile crossingWidth) (hr : r ∈ Ioo 0 outer)
    (hp : |p| = 1) (ht : t ∈ Icc (-width) width) (hl : l ∈ Icc (0 : ℝ) 2) :
    |(point bandProfile r crossingWidth p t l).2.1| ≤ 1 := by
  have hp' : p ∈ Icc (-1 : ℝ) 1 := abs_le.1 hp.le
  rcases le_or_gt l 1 with h1 | h1
  · have h0 : bandProfile p = 0 := by simp [bandProfile, profile_eq_zero hp.ge]
    have hc : crossingWidth ≤ 1 :=
      (mul_le_of_le_one_right (by norm_num) (profile_le_one _)).trans (by norm_num)
    rw [point_of_le_one h1, bend]
    set τ := innerParam crossingWidth p t with hτ
    set ρ := (1 - l) * innerRadius r τ + l * outer with hρdef
    set α := (1 - l) * innerAngle τ + l * outerAngle (bandProfile p) p t with hα
    have hρ : 0 ≤ ρ ∧ ρ ≤ outer := by
      obtain ⟨e1, e2⟩ := innerRadius_mem hr.2 τ
      constructor <;> simp only [hρdef] <;> nlinarith [hl.1, hr.1, hr.2]
    show |-p + ρ * (p * cos α - bandProfile p * sin α)| ≤ 1
    have hcos : 0 ≤ cos α ∧ cos α ≤ 1 := by
      refine ⟨?_, cos_le_one _⟩
      obtain ⟨ht1, ht2⟩ := tilt_mem hp' ht
      obtain ⟨hw1, hw2⟩ := ht
      simp only [width] at hw1 hw2
      rcases eq_or_eq_neg_of_abs_eq hp with rfl | rfl
      · have hτ2 : innerAngle τ = 2 * π :=
          innerAngle_of_ge (le_innerParam hh.pos hc ⟨hw1, hw2⟩)
        have he : outerAngle (bandProfile 1) 1 t = 3 * π / 2 + (π / 4 + speed * t) := by
          simp only [outerAngle, downAngle, tilt, h0, halfLength]
          norm_num
          ring
        rw [← cos_sub_two_pi]
        refine cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;>
          simp only [hα, hτ2, he, speed] <;> nlinarith [pi_gt_three, hl.1]
      · have hτ0 : innerAngle τ = 0 :=
          innerAngle_of_nonpos (innerParam_nonpos hh.pos (by linarith) ⟨hw1, hw2⟩)
        have he : outerAngle (bandProfile (-1)) (-1) t = π / 2 + (-(π / 4) + speed * t) := by
          simp only [outerAngle, downAngle, tilt, h0, halfLength]
          norm_num
          ring
        refine cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;>
          simp only [hα, hτ0, he, speed] <;> nlinarith [pi_gt_three, hl.1]
    simp only [outer] at hρ
    rw [h0, zero_mul, sub_zero, abs_le]
    rcases eq_or_eq_neg_of_abs_eq hp with rfl | rfl <;> constructor <;> nlinarith
  · rw [point_of_one_lt h1, knee_eq hh]
    exact (abs_stripPos_lt_one hh hp' ((abs_le.2 ht).trans (by norm_num [width]))).le

/-- At the ends of a strip the levels stand over the corner segment. -/
theorem levelPoint_seam (hh : IsHeight bandProfile crossingWidth) (hr : r ∈ Ioo 0 outer)
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hp : |p| = 1) (ht : |t| ∈ Icc (3 / 2) reach) :
    |(levelPoint bandProfile r crossingWidth s p t).2.1| ≤ 1 := by
  rcases le_or_gt |t| 2 with h2 | h2
  · rw [levelPoint_of_le h2]
    exact point_seam hh hr hp (leafOf_mem_width hs t)
      ⟨by rw [leafParam_of_le h2]; linarith [ht.1], min_le_left _ _⟩
  · rw [levelPoint_of_lt h2]
    refine (abs_stripPos_lt_one hh (abs_le.1 hp.le) ?_).le
    obtain ⟨h1, h3, h4⟩ := slide_mem hs ⟨h2, ht.2⟩
    have hr' : reach ≤ 7 / 2 := by norm_num [reach]
    by_cases h0 : 0 ≤ t
    · rw [h1 h0, abs_of_pos (by linarith [h4.1, hs.1])]
      exact h4.2.trans hr'
    · rw [h3 h0, abs_neg, abs_of_pos (by linarith [h4.1, hs.1])]
      exact h4.2.trans hr'

end SkeinStructure.Guts.BoxLeaf

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {K : Set (EuclideanSpace ℝ (Fin 2))}
  {r : ℝ}

/-- Between the corner segments of a box there is no state curve. -/
theorem boxPlane_notMem_stateCurves (X : BoxSystem D) (x : D.crossings) {p q : ℝ} (hp : |p| < 1)
    (hq : |q| ≤ 2) : X.boxPlane x (p, q) ∉ X.stateCurves := by
  intro h
  obtain ⟨p1, p2⟩ := abs_lt.1 hp
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have hw : ((p + q) / 2, (q - p) / 2) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 :=
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have key : ∀ σ, (σ = 1 ∨ σ = -1) → ∀ τ ∈ Ioo (-1 : ℝ) 2,
      X.box x (cornerPath σ τ) ≠ X.boxPlane x (p, q) := by
    intro σ hσ τ hτ e
    have e' := X.injOn_box x (cornerPath_mem_wide hσ (Ioo_subset_Icc_self hτ))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hw) e
    simp only [cornerPath, Prod.mk.injEq] at e'
    obtain ⟨e1, e2⟩ := e'
    rcases le_total τ 0 with a | a <;> rcases le_total τ 1 with b | b <;>
      simp only [max_eq_left, max_eq_right, a, b, sub_nonneg, sub_nonpos] at e1 e2 <;>
      rcases hσ with rfl | rfl <;> linarith
  rcases X.stateCurves_subset x h with (⟨τ, hτ, e⟩ | ⟨τ, hτ, e⟩) | ho
  · exact key 1 (Or.inl rfl) τ hτ e
  · exact key (-1) (Or.inr rfl) τ hτ e
  · exact X.disjoint_otherPart hw ho

/-- **Inside a face the levels are under the plane and off the surface.** -/
theorem IsFace.levelMap_notMem_canSurface (S : X.StateDiscs) (hK : X.IsFace K)
    (hr : r ∈ Ioo 0 outer) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ K) :
    X.levelMap K r s q ∉ S.canSurface (1 / 4) one_pos ∧ X.levelMap K r s q 2 ≤ 0 := by
  have hnΓ : q ∉ X.stateCurves := fun h => hK.subset_compl hq (Or.inl h)
  have hbd : ∀ {δ : ℝ} {x : D.crossings} {P : EuclideanSpace ℝ (Fin 3)}, 0 < δ →
      P ∈ band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) → -δ ≤ P 2 :=
    fun {δ x P} hδ hP => by
      obtain ⟨s', -, u, hu, rfl⟩ := hP
      have := (abs_le.1 (abs_band_height_le (s := s') hδ hu)).1
      simpa [lift] using this
  by_cases h : ∃ P, X.IsCollar K q P
  · obtain ⟨⟨x, p, t⟩, hP⟩ := h
    obtain ⟨-, hp, ht, e⟩ := id hP
    simp only at hp ht e
    have hp1 : |p| < 1 := (abs_le.2 hp).lt_of_ne fun h1 => hnΓ
      (e ▸ (X.stripPlane_mem_stateCurves_iff_of_mem x ((abs_le.2 hp).trans (by norm_num))
        (ht.2.trans (by norm_num [reach]))).2 h1)
    have ht' : 3 / 2 < |t| := ht.1.lt_of_ne fun h1 => hK.subset_compl hq (Or.inr
      (e ▸ mem_iUnion.2 ⟨x, (p, t), ⟨hp, abs_le.1 h1.ge⟩, rfl⟩))
    obtain ⟨h1, h2, -⟩ := levelPoint_of_mem (c := crossingWidth) isHeight_bandProfile hr hs hp ht'
    have hz := levelPoint_bounds (c := crossingWidth) isHeight_bandProfile hr hs hp ht
    have hq2 := abs_levelPoint_snd_le hr hs hp ht
    set L := levelPoint bandProfile r crossingWidth s p t with hL
    rw [X.levelMap_of_isCollar hP, ← hL]
    refine ⟨fun hmem => ?_, by simpa [boxSpace, lift] using h1⟩
    rcases (S.mem_canSurface_iff one_pos).1 hmem with ⟨hc, -⟩ | ⟨j, -, hzj⟩ | ⟨y, hy⟩
    · rw [levelPoint_fst] at hc
      exact boxPlane_notMem_stateCurves X x hp1 hq2 hc
    · linarith [S.depth_nonneg j (X.boxPlane x (L.1, L.2.1))]
    · obtain ⟨p', hp', u, hu, e'⟩ := X.exists_boxSpace_of_mem_band y hy
      have hu2 : |u * p'| ≤ 2 := by
        rw [abs_mul]
        exact (mul_le_one₀ (abs_le.2 hu) (abs_nonneg _) (abs_le.2 hp')).trans one_le_two
      obtain rfl : y = x := by
        by_contra hne
        have hw : ∀ {z : D.crossings} {a b : ℝ}, |a| ≤ 2 → |b| ≤ 2 →
            X.boxPlane z (a, b) ∈ X.box z '' wide := fun {z a b} h1 h2 => by
          obtain ⟨a1, a2⟩ := abs_le.1 h1
          obtain ⟨b1, b2⟩ := abs_le.1 h2
          refine ⟨_, ?_, rfl⟩
          simp only [wide, mem_prod, mem_Icc]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        refine disjoint_left.1 (X.disjoint_box hne) (hw (a := p') ((abs_le.2 hp').trans one_le_two)
          hu2) ?_
        rw [← (lift_inj.1 e').1, levelPoint_fst]
        exact hw ((abs_le.2 hp).trans one_le_two) hq2
      have e'' := X.boxSpace_inj (P := L) (Q := (p', u * p', u * bandProfile p'))
        ⟨by rw [hL, levelPoint_fst]; exact (abs_le.2 hp).trans one_le_two, hq2⟩
        ⟨(abs_le.2 hp').trans one_le_two, hu2⟩ e'
      obtain rfl : p = p' := by
        rw [← levelPoint_fst r s p t, ← hL, e'']
      exact h2 u hu e''
  · push Not at h
    rw [X.levelMap_of_forall_not h]
    set f := SkeinStructure.Guts.BoxLeaf.floor (2 + s) with hf
    have hlt := floor_lt hs
    have hgt : -(3 / 2) < f := by
      simp only [hf, SkeinStructure.Guts.BoxLeaf.floor, speed,
        abs_of_pos (by linarith [hs.1] : 0 < 2 + s)]
      linarith [hs.1]
    refine ⟨fun hmem => ?_, by simp [lift]; linarith⟩
    rcases (S.mem_canSurface_iff one_pos).1 hmem with ⟨hc, -⟩ | ⟨j, -, hzj⟩ | ⟨y, hy⟩
    · exact hnΓ hc
    · linarith [S.depth_nonneg j q]
    · have := hbd (by norm_num) hy
      simp [lift] at this
      linarith

/-- **On the frontier the levels are on a wall, or at the inner end of a leaf.** -/
theorem IsFace.levelMap_of_mem_frontier (S : X.StateDiscs) (hK : X.IsFace K)
    (hr : r ∈ Ioo 0 outer) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ frontier K) :
    X.levelMap K r s q ∈ S.canSurface (1 / 4) one_pos ∨
      ∃ x p t, |p| < 1 ∧ |t| = 3 / 2 ∧ q = X.stripPlane x (p, t) ∧ X.Enters K x ∧
        X.levelMap K r s q = X.boxSpace x (SkeinStructure.Guts.BoxLeaf.sectionPoint
          (bandProfile p) p (innerRadius r (innerParam crossingWidth p (leafOf s t)))
          (innerAngle (innerParam crossingWidth p (leafOf s t)))) := by
  have hqc : q ∈ closure K := hq.1
  have hΓ : q ∈ X.faceGraph := by
    by_contra hc
    obtain ⟨q₀, -, rfl⟩ := id hK
    have hin : q ∉ connectedComponentIn X.faceGraphᶜ q₀ := fun h =>
      hq.2 (by rwa [hK.isOpen.interior_eq])
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hqc _
      X.isCompact_faceGraph.isClosed.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hc)
    refine hin ?_
    rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hc
  by_cases h : ∃ P, X.IsCollar K q P
  · obtain ⟨⟨x, p, t⟩, hP⟩ := h
    obtain ⟨hx, hp, ht, e⟩ := id hP
    simp only at hx hp ht e
    rcases (abs_le.2 hp).eq_or_lt with hp1 | hp1
    · left
      have h1 := levelPoint_seam isHeight_bandProfile hr hs hp1 ht
      have hz := levelPoint_bounds (c := crossingWidth) isHeight_bandProfile hr hs hp ht
      have hz0 : (levelPoint bandProfile r crossingWidth s p t).2.2 ≤ 0 := by
        rcases le_or_gt |t| 2 with h2 | h2
        · rw [levelPoint_of_le h2]
          exact point_height_nonpos isHeight_bandProfile hr hp (leafOf_mem_width hs t)
            ⟨by rw [leafParam_of_le h2]; linarith [ht.1], min_le_left _ _⟩
        · rw [levelPoint_of_lt h2]
          linarith [floor_lt hs]
      rw [X.levelMap_of_isCollar hP]
      refine (S.mem_canSurface_iff one_pos).2 (Or.inl ⟨?_, by linarith, hz0⟩)
      rw [levelPoint_fst]
      set b := (levelPoint bandProfile r crossingWidth s p t).2.1
      obtain ⟨b1, b2⟩ := abs_le.1 h1
      refine Or.inr (mem_iUnion.2 ⟨x, _, ⟨p, (1 - b / p) / 2, eq_or_eq_neg_of_abs_eq hp1, ?_, rfl⟩,
        ?_⟩)
      · rcases eq_or_eq_neg_of_abs_eq hp1 with rfl | rfl <;> constructor <;> linarith
      · simp only [boxPlane]
        congr 1
        rcases eq_or_eq_neg_of_abs_eq hp1 with rfl | rfl <;> ext <;> simp <;> ring
    · right
      have ht1 : |t| = 3 / 2 := by
        refine le_antisymm (not_lt.1 fun h1 => ?_) ht.1
        exact X.stripPlane_notMem_faceGraph x (hp1.le.trans (by norm_num))
          (ht.2.trans (by norm_num [reach])) hp1.ne (Or.inr h1) (e ▸ hΓ)
      refine ⟨x, p, t, hp1, ht1, e.symm, hx, ?_⟩
      rw [X.levelMap_of_isCollar hP, levelPoint_of_le (by rw [ht1]; norm_num),
        leafParam_of_le (by rw [ht1]; norm_num), ht1,
        show (4 : ℝ) * (3 / 2 - 3 / 2) = 0 by norm_num, point_zero]
  · push Not at h
    left
    rw [X.levelMap_of_forall_not h]
    have hlt := floor_lt hs
    refine (S.mem_canSurface_iff one_pos).2 (Or.inl ⟨?_, ?_, by linarith⟩)
    · rcases hΓ with hc | hstrip
      · exact hc
      obtain ⟨x, ⟨p, t⟩, ⟨hp, ht⟩, e⟩ := mem_iUnion.1 hstrip
      rcases (abs_le.2 hp).eq_or_lt with hp1 | hp1
      · exact e ▸ (X.stripPlane_mem_stateCurves_iff_of_mem x ((abs_le.2 hp).trans (by norm_num))
          ((abs_le.2 ht).trans (by norm_num))).2 hp1
      · exfalso
        obtain ⟨h2, hx⟩ := hK.enters_of_mem_closure (abs_lt.1 hp1)
          ((abs_le.2 ht).trans (by norm_num [reach])) (e ▸ hqc)
        exact h (x, p, t) ⟨hx, hp, ⟨h2, (abs_le.2 ht).trans (by norm_num [reach])⟩, e⟩
    · simp only [SkeinStructure.Guts.BoxLeaf.floor, speed,
        abs_of_pos (by linarith [hs.1] : 0 < 2 + s)]
      linarith [hs.1]

end SkeinStructure.StateSurface.BoxSystem

end
