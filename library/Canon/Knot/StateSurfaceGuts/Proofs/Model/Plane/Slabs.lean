/-
The slabs of the faces in the cut-open exterior.
-/
import Canon.Knot.StateSurface.Proofs.Exterior
import Canon.Knot.StateSurfaceGuts.Proofs.Model.LiftCut
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Clear
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Shell
import Canon.Lemmas.Manifold3.CutAlongSurface
import Canon.Lemmas.SkeinStructure.Guts.ArcComplement
import Canon.Lemmas.SkeinStructure.Guts.BoundaryDomain
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorFrontier

/-!
# The slabs of the plane system

In an exterior clear of the levels with round middle tubes, each level of a face is a proper disc:
off the surface and in the inside within its rim, and along the rim on the surface but for one arc
on the tube in each collar of the face.  So the levels lift to the cut-open exterior as slabs with
as many edges as collars, and the slabs of the faces are apart.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsFace.exists_slab`
* `SkeinStructure.StateSurface.BoxSystem.exists_planeSlabs`
-/

open Real Set Metric Filter Topology Manifold3
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {S : X.StateDiscs}
  {K : Set (EuclideanSpace ℝ (Fin 2))} {H : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2)} {b : Bool} {r R s : ℝ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The point at the angle `α` of a tube in section coordinates. -/
theorem boxSpace_polar (x : D.crossings) (p ρ α : ℝ) :
    X.boxSpace x (SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p ρ α) =
      X.sectionPoint (1 / 4) x p (-1 + ρ * Complex.exp (α * Complex.I)) := by
  simp only [boxSpace, boxPlane, sectionPoint, SkeinStructure.Guts.BoxLeaf.sectionPoint,
    bandProfile, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
  congr 1
  · congr 1
    ext <;> simp only <;> ring
  · ring

/-- The middle tubes are off the surface but for their points on the band. -/
theorem tubePoint_notMem_canSurface (S : X.StateDiscs) (hr : r ∈ Ioo 0 outer) (x : D.crossings)
    {p α : ℝ} (hp : |p| < crossingWidth) (hα : α ∈ Ioo 0 (2 * π)) :
    X.boxSpace x (SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p r α) ∉
      S.canSurface (1 / 4) one_pos := by
  have hc := crossingWidth_mem
  have hp1 : |p| < 1 := hp.trans_le (hc.2.trans (by norm_num))
  have hpI : p ∈ Icc (-1 : ℝ) 1 := abs_le.1 hp1.le
  set η := bandProfile p
  set P := SkeinStructure.Guts.BoxLeaf.sectionPoint η p r α with hP
  have hne := isHeight_bandProfile.ne_zero p
  have hL := halfLength_pos hne
  have hd : (P.2.1 + p) ^ 2 + (P.2.2 + η) ^ 2 = (r * halfLength η p) ^ 2 :=
    sectionPoint_dist_sq _ _ _ _
  have hb : (r * halfLength η p) ^ 2 ≤ (5 / 16) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hr.1.le hL.le) ((mul_le_mul hr.2.le
      (isHeight_bandProfile.halfLength_le hpI) hL.le (by norm_num [outer])).trans
        (by norm_num [outer])) 2
  obtain ⟨q1, q2⟩ := abs_le.1 (abs_le_of_sq_le_sq
    (le_of_add_le_of_nonneg_left (hd.trans_le hb) (sq_nonneg _)) (by norm_num))
  obtain ⟨z1, -⟩ := abs_le.1 (abs_le_of_sq_le_sq
    (le_of_add_le_of_nonneg_right (hd.trans_le hb) (sq_nonneg _)) (by norm_num))
  have hq : |P.2.1| ≤ 2 := abs_le.2 ⟨by linarith [(abs_lt.1 hp1).2],
    by linarith [(abs_lt.1 hp1).1]⟩
  have hz : -3 * (1 : ℝ) < P.2.2 := by linarith [isHeight_bandProfile.le_quarter p]
  intro hF
  rcases (S.mem_canSurface_iff one_pos).1 hF with ⟨hc', -⟩ | ⟨j, -, hz'⟩ | ⟨y, hy⟩
  · exact boxPlane_notMem_stateCurves X x hp1 hq hc'
  · linarith [S.depth_nonneg j (X.boxPlane x (P.1, P.2.1))]
  · obtain ⟨p', hp', u, hu, e⟩ := X.exists_boxSpace_of_mem_band y hy
    have hu2 : |u * p'| ≤ 2 := by
      rw [abs_mul]
      exact (mul_le_one₀ (abs_le.2 hu) (abs_nonneg _) (abs_le.2 hp')).trans one_le_two
    obtain rfl : y = x := by
      by_contra hyx
      refine disjoint_left.1 (X.disjoint_box hyx)
        (X.boxPlane_mem_box y (a := (p', u * p')) ((abs_le.2 hp').trans one_le_two) hu2) ?_
      rw [← (lift_inj.1 e).1]
      exact X.boxPlane_mem_box x (a := (p, P.2.1)) (hp1.le.trans one_le_two) hq
    have e' := X.boxSpace_inj (P := P) (Q := (p', u * p', u * bandProfile p'))
      ⟨hp1.le.trans one_le_two, hq⟩ ⟨(abs_le.2 hp').trans one_le_two, hu2⟩ e
    obtain rfl : p = p' := congrArg Prod.fst e'
    have hband : (p, u * p, u * η) = SkeinStructure.Guts.BoxLeaf.sectionPoint η p (u + 1) 0 := by
      simp [SkeinStructure.Guts.BoxLeaf.sectionPoint]
      constructor <;> ring
    have e'' : P = SkeinStructure.Guts.BoxLeaf.sectionPoint η p (u + 1) 0 := e'.trans hband
    rcases eq_or_lt_of_le hu.1 with h1 | h1
    · rw [e'', sectionPoint_dist_sq, ← h1] at hd
      nlinarith [mul_pos hr.1 hL]
    · obtain ⟨-, k, hk⟩ := (sectionPoint_eq_iff hne hr.1 (by linarith)).1 e''
      have hk0 : (k : ℝ) < 0 := by nlinarith [hα.1, pi_pos]
      have hk1 : (-1 : ℝ) < k := by nlinarith [hα.2, pi_pos]
      norm_cast at hk0 hk1
      omega

/-- The points of the levels are in an exterior clear of them. -/
theorem stereoInv_levelMap_mem (hr : r ∈ Ioo 0 outer) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hclear : Eᶜ ⊆ X.clearNhd)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    (q : EuclideanSpace ℝ (Fin 2)) : Knot.stereoInv (X.levelMap K r s q) ∈ E := by
  rcases IsFace.levelMap_mem_clearSet_or X (K := K) hr hs q with h | ⟨x, p, ζ, hp, hζ, hr', e⟩
  · by_contra hE
    obtain ⟨P, hP, e⟩ := hclear hE
    exact hP (Knot.stereoInv_injective e ▸ h)
  · rw [e]
    exact (hround x p ζ hp hζ).2 hr'

/-- The discs are in an exterior clear of the levels. -/
theorem stereoInv_faceDisc_mem (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hclear : Eᶜ ⊆ X.clearNhd)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    (z : ℂ) : Knot.stereoInv (X.faceDisc K H b r R (s, z)) ∈ E := by
  have hlow : ∀ P : EuclideanSpace ℝ (Fin 3), P 2 ≤ -(3 / 4) → Knot.stereoInv P ∈ E :=
      fun P hP => by
    by_contra hE
    obtain ⟨Q, hQ, e⟩ := hclear hE
    exact hQ (Or.inl (Knot.stereoInv_injective e ▸ hP))
  simp only [faceDisc, shellMap]
  split_ifs with h0 h1
  · exact hlow _ (by simp [lift]; linarith [hR.1, hs.1])
  · exact stereoInv_levelMap_mem hr hs hclear hround _
  · refine hlow _ ?_
    obtain ⟨p, w, e, -, hp⟩ := bendDown_mem (a := R + s)
      (h := SkeinStructure.Guts.BoxLeaf.floor (2 + s)) (by linarith [hR.1, hs.1])
      (by linarith [(floor_mem hs).1, hR.1, hs.1]) (not_le.1 h1)
    rw [e]
    rcases hp with ⟨-, hw⟩ | ⟨-, rfl⟩
    · simp [lift]; linarith [hw.2, (floor_mem hs).2]
    · simp [lift]; linarith [hR.1, hs.1]

/-- **Inside the rim the discs are interior in the exterior.** -/
theorem IsFace.stereoInv_faceDisc_mem_interior (hK : X.IsFace K) (hr : r ∈ Ioo 0 outer)
    (hR : S.IsRoom R) (hH : K = H '' circleSide b) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hclear : Eᶜ ⊆ X.clearNhd)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    {z : ℂ} (hz : ‖z‖ < 1) : Knot.stereoInv (X.faceDisc K H b r R (s, z)) ∈ interior E := by
  set U : Set (ℝ × ℂ) := Ioo (-1) 1 ×ˢ ball 0 1
  have hU : U ⊆ Ioo (-1) 1 ×ˢ closedBall 0 1 := prod_mono Subset.rfl ball_subset_closedBall
  have hopen : IsOpen (X.faceDisc K H b r R '' U) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp [Complex.finrank_real_complex])
      (isOpen_Ioo.prod isOpen_ball)
      ((hK.continuousOn_faceDisc S hR hH).mono hU) ((hK.injOn_faceDisc S hr hR hH).mono hU)
  refine interior_maximal ?_ (Knot.isOpenEmbedding_stereoInv.isOpenMap _ hopen)
    (mem_image_of_mem _ (mem_image_of_mem _ (show (s, z) ∈ U from ⟨hs, mem_ball_zero_iff.2 hz⟩)))
  rintro _ ⟨_, ⟨⟨a, w⟩, ⟨ha, -⟩, rfl⟩, rfl⟩
  exact stereoInv_faceDisc_mem hr hR ha hclear hround w

/-- Along the rim a disc is the straightened level. -/
theorem IsFace.faceDisc_rim (hK : X.IsFace K) (hR : S.IsRoom R)
    (hHf : frontier K = H '' sphere 0 1) (hs : s ∈ Ioo (-1 : ℝ) 1) {z : ℂ} (hz : ‖z‖ = 1) :
    X.faceDisc K H b r R (s, z) = X.levelMap K r s (X.straighten K s (H z)) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hn : ‖H z‖ ≤ R + s := by
    have := faceGraph_subset_closedBall hR (hK.frontier_subset
      (hHf ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)))
    rw [mem_closedBall_zero_iff] at this
    linarith [hs.1]
  rw [faceDisc, if_neg fun h => hz0 h.2,
    (sideParam_mem hz.le fun h => hz0 h.2).2.2 hz, shellMap, if_pos hn]

/-- **Along the rim a disc is off the surface exactly in the windows, and there on the tubes.** -/
theorem IsFace.faceDisc_rim_cases (hK : X.IsFace K) (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)
    (hHf : frontier K = H '' sphere 0 1) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    {z : ℂ} (hz : ‖z‖ = 1) :
    (X.faceDisc K H b r R (s, z) ∈ S.canSurface (1 / 4) one_pos ↔ H z ∉ X.window K) ∧
      (H z ∈ X.window K → Knot.stereoInv (X.faceDisc K H b r R (s, z)) ∉ interior E) := by
  rw [hK.faceDisc_rim hR hHf hs hz]
  by_cases hw : H z ∈ X.window K
  · obtain ⟨x, p, α, hp, hα, e⟩ := levelMap_straighten_of_mem_window (r := r) hs hw
    rw [e]
    refine ⟨iff_of_false (tubePoint_notMem_canSurface S hr x hp hα) (not_not.2 hw),
      fun _ hint => ?_⟩
    have hp2 : |p| ≤ 1 / 2 := hp.le.trans (crossingWidth_mem.2.trans (by norm_num))
    set γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun ρ => Knot.stereoInv
      (X.boxSpace x (SkeinStructure.Guts.BoxLeaf.sectionPoint (bandProfile p) p ρ α)) with hγdef
    have hγ : Continuous γ := Knot.isOpenEmbedding_stereoInv.continuous.comp
      ((X.continuous_boxSpace x).comp
        (by simp only [SkeinStructure.Guts.BoxLeaf.sectionPoint]; fun_prop))
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1
      (hγ.continuousAt.preimage_mem_nhds (x := r) (isOpen_interior.mem_nhds hint))
    set ρ := max (r / 2) (r - d / 2)
    have hρ : 0 < ρ ∧ ρ < r := ⟨lt_max_of_lt_left (by linarith [hr.1]),
      max_lt (by linarith [hr.1]) (by linarith)⟩
    have hin : γ ρ ∈ E := interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (r / 2) (r - d / 2), hρ.2]))
    simp only [hγdef, boxSpace_polar] at hin
    have hn : ‖-1 + (ρ : ℂ) * Complex.exp (α * Complex.I) + 1‖ = ρ := by
      rw [neg_add_cancel_comm, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
        mul_one, Real.norm_eq_abs, abs_of_pos hρ.1]
    have h2 : ρ ≤ 1 / 2 := hρ.2.le.trans (hr.2.le.trans (by norm_num [outer]))
    linarith [(hround x p _ hp2 (hn.le.trans h2)).1 hin, hn, hρ.2]
  · exact ⟨iff_of_true (hK.levelMap_straighten_of_notMem_window S hr hs
      (hHf ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)) hw) hw, fun h => absurd h hw⟩

/-- The inner ends of the collars are apart. -/
theorem stripPlane_end_inj (X : BoxSystem D) {k l : D.crossings × Bool} {p p' : ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1) (hp' : p' ∈ Icc (-1 : ℝ) 1)
    (e : X.stripPlane k.1 (p, StripFigure.sign k.2 * (3 / 2)) =
      X.stripPlane l.1 (p', StripFigure.sign l.2 * (3 / 2))) : k = l ∧ p = p' := by
  obtain ⟨x, a⟩ := k
  obtain ⟨y, c⟩ := l
  simp only at e
  have hsgn : ∀ a : Bool, StripFigure.sign a * (3 / 2) ∈ Icc (-(7 / 2) : ℝ) (7 / 2) := fun a => by
    cases a <;> norm_num [StripFigure.sign]
  have h6 : ∀ {q : ℝ}, q ∈ Icc (-1 : ℝ) 1 → |q| ≤ 6 / 5 := fun hq =>
    (abs_le.2 hq).trans (by norm_num)
  obtain rfl : x = y := by
    by_contra hxy
    exact disjoint_left.1 (X.disjoint_box hxy) (X.stripPlane_mem_box x (h6 hp))
      (e ▸ X.stripPlane_mem_box y (h6 hp'))
  have e' := X.injOn_stripPlane x (mk_mem_prod hp (hsgn a)) (mk_mem_prod hp' (hsgn c)) e
  obtain ⟨rfl, hs⟩ := Prod.ext_iff.1 e'
  refine ⟨?_, rfl⟩
  cases a <;> cases c <;> first | rfl | (norm_num [StripFigure.sign] at hs)

/-- **The rim outside the windows is made of as many closed arcs as the face has collars.** -/
theorem IsFace.exists_arcsBetween_window (hK : X.IsFace K) (hHf : frontier K = H '' sphere 0 1)
    (hk : 0 < (X.sideSet K).ncard) :
    ∃ θ : Fin (2 * (X.sideSet K).ncard + 1) → ℝ, StrictMono θ ∧
      θ (Fin.last _) = θ 0 + 2 * π ∧ arcsBetween θ = {z | ‖z‖ = 1 ∧ H z ∉ X.window K} := by
  classical
  have : Nonempty ↥(X.sideSet K) := (Set.ncard_pos (Set.toFinite _)).1 hk |>.coe_sort
  let _ : Fintype ↥(X.sideSet K) := Fintype.ofFinite _
  have hcard : Fintype.card ↥(X.sideSet K) = (X.sideSet K).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [← hcard]
  set w := crossingWidth / 4 with hwdef
  have hc := crossingWidth_mem
  have hw1 : w ≤ 1 := by simp only [hwdef]; linarith [hc.2]
  have hw0 : 0 < w := by simp only [hwdef]; linarith [hc.1]
  set γ : ↥(X.sideSet K) → ℝ → ℂ := fun k p =>
    H.symm (X.stripPlane k.1.1 (p, StripFigure.sign k.1.2 * (3 / 2))) with hγ
  have hmem : ∀ k : ↥(X.sideSet K), ∀ p ∈ Icc (-w) w, ‖γ k p‖ = 1 := by
    rintro ⟨⟨x, e⟩, he⟩ p hp
    have hp' : p ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hfr : X.stripPlane x (p, StripFigure.sign e * (3 / 2)) ∈ frontier K := by
      rw [hK.isOpen.frontier_eq]
      refine ⟨mem_closure_of_side he hp' ?_, fun h => hK.subset_compl h (Or.inr ?_)⟩
      · rw [← mul_assoc, StripFigure.sign_mul_sign]; norm_num
      · exact mem_iUnion.2 ⟨x, _, ⟨hp', by cases e <;> norm_num [StripFigure.sign]⟩, rfl⟩
    rw [hHf] at hfr
    obtain ⟨v, hv, e'⟩ := hfr
    rw [hγ]
    simp only
    rw [← e', H.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.1 hv
  have hwide : ∀ p ∈ Icc (-w) w, p ∈ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  obtain ⟨θ, h1, h2, h3⟩ := exists_arcsBetween_eq_diff γ (a := -w) (b := w) (by linarith)
    (fun k =>
      (H.symm.continuous.comp ((X.continuous_stripPlane _).comp (by fun_prop))).continuousOn)
    (fun k p hp p' hp' e =>
      (X.stripPlane_end_inj (hwide p hp) (hwide p' hp') (H.symm.injective e)).2)
    hmem fun k l hkl => disjoint_left.2 fun v ⟨p, hp, e⟩ ⟨p', hp', e'⟩ => hkl (Subtype.ext
      (X.stripPlane_end_inj (hwide p hp) (hwide p' hp') (H.symm.injective (e.trans e'.symm))).1)
  refine ⟨θ, h1, h2, h3.trans ?_⟩
  ext z
  simp only [Set.mem_sdiff, mem_sphere_zero_iff_norm, mem_ofPred, mem_iUnion, mem_image, window,
    exists_prop]
  refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨k, p, hp, rfl⟩
    exact ⟨k.1, k.2, p, hp, (H.apply_symm_apply _).symm⟩
  · rintro ⟨k, hk, p, hp, e⟩
    exact ⟨⟨k, hk⟩, p, hp, by simp only [hγ, e, H.symm_apply_apply]⟩

/-- The levels of the heights are told by the heights. -/
theorem slabLevel_injective : Function.Injective slabLevel := fun a c e => by
  have ha : (0 : ℝ) < 1 + |a| := by positivity
  have hc : (0 : ℝ) < 1 + |c| := by positivity
  rw [slabLevel, slabLevel, div_eq_div_iff ha.ne' hc.ne'] at e
  rcases le_total 0 a with h1 | h1 <;> rcases le_total 0 c with h2 | h2 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h1, h2] at e <;> nlinarith

variable {Y : Type*} [TopologicalSpace Y] {proj : Y → E}

/-- **The slab of a face.** -/
theorem IsFace.exists_slab (hK : X.IsFace K) (hH : K = H '' circleSide b)
    (hHf : frontier K = H '' sphere 0 1)
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    (hproj : IsCutAlongSurface
      (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) : Set E) proj)
    (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R) (hR' : S.IsDeep R) (hclear : Eᶜ ⊆ X.clearNhd)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖)) :
    ∃ c : closedBall (0 : ℂ) 1 × ℝ → Y, IsOpenEmbedding c ∧
      (∀ p, c p ∈ TopManifold.boundary 3 Y ↔ ‖(p.1 : ℂ)‖ = 1) ∧
      (∀ p, c p ∈ proj ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) ↔
        ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ ((p.1 : ℂ) ^ (X.sideSet K).ncard).im) ∧
      (∀ t, (fun y => (proj y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) '' (c '' {p | p.2 = t}) =
        Knot.stereoInv '' X.levelSet K r R (slabLevel t)) ∧
      (∀ p, ‖(p.1 : ℂ)‖ < 1 → ∃ w : ℂ, ‖w‖ < 1 ∧
        (proj (c p) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          Knot.stereoInv (X.faceDisc K H b r R (slabLevel p.2, w))) ∧
      ∀ t, InjOn (fun z => (proj (c (z, t)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) univ := by
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  have := compactSpace_exterior hE
  set T : Set E := Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)
  have hT : IsClosed T := isClosed_exterior_allAStateSurface hF
  have hTiff : ∀ (P : EuclideanSpace ℝ (Fin 3)) (hP : Knot.stereoInv P ∈ E),
      (⟨_, hP⟩ : E) ∈ T ↔ P ∈ S.canSurface (1 / 4) one_pos := fun P hP =>
    Knot.stereoInv_injective.mem_set_image
  let Φ : closedBall (0 : ℂ) 1 × ℝ → E := fun p =>
    ⟨Knot.stereoInv (X.faceDisc K H b r R (slabLevel p.2, (p.1 : ℂ))),
      stereoInv_faceDisc_mem hr hR (slabLevel_mem p.2) hclear hround _⟩
  have hlev : Continuous slabLevel := by
    unfold slabLevel
    exact continuous_neg.div (by fun_prop) fun t => by positivity
  have hΦ : Continuous Φ := by
    refine Continuous.subtype_mk (Knot.isOpenEmbedding_stereoInv.continuous.comp
      ((hK.continuousOn_faceDisc S hR hH).comp_continuous
        (f := fun p : closedBall (0 : ℂ) 1 × ℝ => (slabLevel p.2, (p.1 : ℂ))) (by fun_prop)
        fun p => ⟨slabLevel_mem _, p.1.2⟩)) _
  have hΦi : Function.Injective Φ := fun p q e => by
    have e' := hK.injOn_faceDisc S hr hR hH (mk_mem_prod (slabLevel_mem p.2) p.1.2)
      (mk_mem_prod (slabLevel_mem q.2) q.1.2)
      (Knot.stereoInv_injective (congrArg Subtype.val e))
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
    exact Prod.ext (Subtype.ext e2) (slabLevel_injective e1)
  -- the lift
  set B₀ : Set (closedBall (0 : ℂ) 1 × ℝ) := {p | ‖(p.1 : ℂ)‖ < 1}
  have hd : Dense B₀ := fun p => by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set d := min (ε / 2) 1
    have hd0 : 0 < d := lt_min (by linarith) one_pos
    have hd1 : d ≤ 1 := min_le_right _ _
    have hp : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
    have hn : ‖((1 - d : ℝ) : ℂ) * p.1‖ = (1 - d) * ‖(p.1 : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hle : ‖((1 - d : ℝ) : ℂ) * p.1‖ < 1 := by
      rw [hn]
      nlinarith [norm_nonneg (p.1 : ℂ)]
    refine ⟨(⟨((1 - d : ℝ) : ℂ) * p.1, mem_closedBall_zero_iff.2 hle.le⟩, p.2), hle, ?_⟩
    rw [Prod.dist_eq, dist_self, Subtype.dist_eq, dist_eq_norm,
      max_eq_left (norm_nonneg _), show (p.1 : ℂ) - ((1 - d : ℝ) : ℂ) * p.1 = (d : ℂ) * p.1 by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0]
    nlinarith [min_le_left (ε / 2) 1, norm_nonneg (p.1 : ℂ)]
  have hoff : ∀ p ∈ B₀, Φ p ∉ T := fun p hp => (hTiff _ _).not.2
    (hK.faceDisc_notMem_canSurface hr hR hR' hH (slabLevel_mem p.2) hp)
  obtain ⟨c, hc⟩ := exists_lift_cut_of_preconnected hM hT
    (exists_sideChart_allAStateSurface hF hE) hproj hΦ hd hoff fun p _ W hW => by
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hW
      refine ⟨ball p ε, ball_mem_nhds p hε, hsub, ?_⟩
      set ι : closedBall (0 : ℂ) 1 × ℝ → ℂ × ℝ := fun q => ((q.1 : ℂ), q.2)
      have hι : IsInducing ι := IsInducing.subtypeVal.prodMap IsInducing.id
      rw [← hι.isPreconnected_image,
        show ι '' (ball p ε ∩ B₀) = (ball (p.1 : ℂ) ε ∩ ball 0 1) ×ˢ ball p.2 ε by
          ext ⟨v, t⟩
          constructor
          · rintro ⟨q, ⟨hq, hq'⟩, e⟩
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq] at hq
            exact ⟨⟨hq.1, mem_ball_zero_iff.2 hq'⟩, hq.2⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨(⟨v, ball_subset_closedBall h2⟩, t), ⟨?_, mem_ball_zero_iff.1 h2⟩, rfl⟩
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq]
            exact ⟨h1, h3⟩]
      exact ((((convex_ball _ _).inter (convex_ball _ _)).prod
        (convex_ball _ _))).isPreconnected
  have hci : Function.Injective c := fun p q e => hΦi (by rw [← hc p, ← hc q, e])
  have hbd : ∀ p, c p ∈ TopManifold.boundary 3 Y ↔ ‖(p.1 : ℂ)‖ = 1 := fun p => by
    rw [IsCutAlongSurface.boundary_eq hT hproj, mem_union]
    show proj (c p) ∈ T ∨ proj (c p) ∈ TopManifold.boundary 3 E ↔ _
    rw [hc, mem_boundary_exterior_iff hE]
    rcases (mem_closedBall_zero_iff.1 p.1.2).lt_or_eq with h | h
    · exact iff_of_false (not_or.2 ⟨hoff p h, not_not.2
        (hK.stereoInv_faceDisc_mem_interior hr hR hH (slabLevel_mem p.2) hclear hround h)⟩) h.ne
    · refine iff_of_true ?_ h
      obtain ⟨h1, h2⟩ := hK.faceDisc_rim_cases (b := b) hr hR hHf (slabLevel_mem p.2) hround h
      by_cases hw : H (p.1 : ℂ) ∈ X.window K
      · exact Or.inr (h2 hw)
      · exact Or.inl ((hTiff _ _).2 (h1.2 hw))
  have hce : IsOpenEmbedding c := isOpenEmbedding_discProduct hproj.2.1 c.continuous hci hbd
  have hP : ∀ p, c p ∈ proj ⁻¹' T ↔ ‖(p.1 : ℂ)‖ = 1 ∧ H (p.1 : ℂ) ∉ X.window K := fun p => by
    rw [mem_preimage, hc]
    rcases (mem_closedBall_zero_iff.1 p.1.2).lt_or_eq with h | h
    · exact iff_of_false (hoff p h) fun h' => h.ne h'.1
    · rw [(hTiff _ _).trans
        (hK.faceDisc_rim_cases (b := b) hr hR hHf (slabLevel_mem p.2) hround h).1,
        and_iff_right h]
  -- the rim is moved so that the edges are the standard ones
  obtain ⟨g, c', hc', hce', hgn, hbd', hP'⟩ : ∃ (g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
      (c' : closedBall (0 : ℂ) 1 × ℝ → Y), (∀ z t, c' (z, t) = c (g z, t)) ∧ IsOpenEmbedding c' ∧
      (∀ z, ‖(g z : ℂ)‖ < 1 ↔ ‖(z : ℂ)‖ < 1) ∧
      (∀ p, c' p ∈ TopManifold.boundary 3 Y ↔ ‖(p.1 : ℂ)‖ = 1) ∧
      ∀ p, c' p ∈ proj ⁻¹' T ↔ ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ ((p.1 : ℂ) ^ (X.sideSet K).ncard).im := by
    rcases Nat.eq_zero_or_pos (X.sideSet K).ncard with h0 | hk
    · refine ⟨Homeomorph.refl _, c, fun z t => rfl, hce, fun z => Iff.rfl, hbd, fun p => ?_⟩
      have hw : X.window K = ∅ := by
        simp [window, (Set.ncard_eq_zero (Set.toFinite _)).1 h0]
      rw [hP, hw, h0]
      simp
    · obtain ⟨θ, hθ, hθT, hθP⟩ := hK.exists_arcsBetween_window hHf hk
      obtain ⟨g, c', hc', -, he, hb', hp'⟩ := exists_slab_of_product hce hbd hk hθ hθT
        fun p => by rw [hP, hθP]; rfl
      refine ⟨g, c', he, hc', fun z => ?_, hb', hp'⟩
      have h1 := (hb' (z, 0)).symm
      rw [he, hbd] at h1
      have a1 := mem_closedBall_zero_iff.1 (g z).2
      have a2 := mem_closedBall_zero_iff.1 z.2
      rw [lt_iff_le_and_ne, lt_iff_le_and_ne, and_iff_right a1, and_iff_right a2]
      exact not_congr h1.symm
  refine ⟨c', hce', hbd', hP', fun t => ?_, fun p hp => ⟨g p.1, (hgn p.1).2 hp, ?_⟩,
    fun t z _ z' _ e => g.injective (congrArg Prod.fst (hΦi (a₁ := (g z, t)) (a₂ := (g z', t))
      (Subtype.ext (by simpa only [hc', hc] using e))))⟩
  · rw [← hK.image_faceDisc S hR hH (slabLevel_mem t), image_image, image_image]
    ext v
    constructor
    · rintro ⟨⟨z, t'⟩, (rfl : t' = t), rfl⟩
      exact ⟨g z, (g z).2, by simp only [hc', hc, Φ]⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz⟩ := g.surjective ⟨w, hw⟩
      exact ⟨(z, t), rfl, by simp only [hc', hc, Φ, hz]⟩
  · obtain ⟨z, t⟩ := p
    simp only [hc', hc, Φ]

/-- **The slabs of all the faces** in the cut-open exterior, apart from each other. -/
theorem exists_planeSlabs {P : Diagram.PD} {o : P.Orientation} (h : P.Presents o D)
    (hc : P.IsConnected) (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    (hproj : IsCutAlongSurface
      (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) : Set E) proj)
    (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R) (hR' : S.IsDeep R) (hclear : Eᶜ ⊆ X.clearNhd)
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖)) :
    ∃ (m : ℕ) (face : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
      (c : Fin m → closedBall (0 : ℂ) 1 × ℝ → Y),
      (∀ i, X.IsFace (face i)) ∧ Function.Injective face ∧
      (∀ K, X.IsFace K → ∃ i, face i = K) ∧ (∀ i, IsOpenEmbedding (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (∀ i p, c i p ∈ TopManifold.boundary 3 Y ↔ ‖(p.1 : ℂ)‖ = 1) ∧
      (∀ i p, c i p ∈ proj ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) ↔
        ‖(p.1 : ℂ)‖ = 1 ∧ 0 ≤ ((p.1 : ℂ) ^ (X.sideSet (face i)).ncard).im) ∧
      (∀ i t,
        (fun y => (proj y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) '' (c i '' {p | p.2 = t}) =
        Knot.stereoInv '' X.levelSet (face i) r R (slabLevel t)) ∧
      ∀ i t, InjOn (fun z => (proj (c i (z, t)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        univ := by
  classical
  let e := (X.finite_faces.toFinset.equivFin).symm
  let face : Fin X.finite_faces.toFinset.card → Set (EuclideanSpace ℝ (Fin 2)) := fun i => (e i).1
  have hface : ∀ i, X.IsFace (face i) := fun i => X.finite_faces.mem_toFinset.1 (e i).2
  choose H b hH hHf using fun i => (hface i).exists_homeomorph h hc
  choose c hce hbd hP hlev hin hinj using fun i =>
    (hface i).exists_slab (hH i) (hHf i) hF hE hproj hr hR hR' hclear hround
  refine ⟨_, face, c, hface, fun i j hij => e.injective (Subtype.ext hij), fun K hK =>
    ⟨e.symm ⟨K, X.finite_faces.mem_toFinset.2 hK⟩, by simp [face]⟩, hce, fun i j hij => ?_, hbd,
    hP, hlev, hinj⟩
  refine disjoint_left.2 fun y hi hj => ?_
  have hX : TopManifold.IsTopologicalManifold 3 Y := hproj.2.1
  obtain ⟨v, ⟨⟨p, rfl⟩, q, hq⟩, hv⟩ := (TopManifold.dense_compl_boundary_of_forall_exists_chart
    hX.exists_halfSpace_chart).inter_open_nonempty _
      ((hce i).isOpen_range.inter (hce j).isOpen_range) ⟨y, hi, hj⟩
  have hpn : ‖(p.1 : ℂ)‖ < 1 := (mem_closedBall_zero_iff.1 p.1.2).lt_of_ne
    fun h1 => hv ((hbd i p).2 h1)
  have hqn : ‖(q.1 : ℂ)‖ < 1 := (mem_closedBall_zero_iff.1 q.1.2).lt_of_ne
    fun h1 => hv (hq ▸ (hbd j q).2 h1)
  obtain ⟨w, hw, ew⟩ := hin i p hpn
  obtain ⟨w', hw', ew'⟩ := hin j q hqn
  rw [hq, ew] at ew'
  exact (hface i).faceDisc_ne (hface j) (fun h' => hij (e.injective (Subtype.ext h'))) hr hR
    (hH i) (hH j) (slabLevel_mem p.2) (slabLevel_mem q.2) hw hw' (Knot.stereoInv_injective ew')

end SkeinStructure.StateSurface.BoxSystem

end
