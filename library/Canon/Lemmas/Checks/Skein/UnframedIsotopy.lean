/-
Lê's comparison of threaded knots needs isotopies that carry the framings.
-/
import Canon.Lemmas.Skein.BandCoreKnot
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.ThreadSum
import Canon.Lemmas.MixedLemmas.Skein.TwistedCircle
import Canon.Skein.ThreadUnion

/-!
# Isotopies of knots without their framings

Corollary 2.7 of Lê compares `T_N(K) ∪ K₁` with `T_N(K) ∪ K₂` for disjoint framed knots `K`, `K₁`
and `K₂` of which the last two are joined by an isotopy.  If the isotopy moves the cores alone and
not the framings, the corollary is false: at `ξ = 1` and `N = 1`, where no sign occurs, it fails
for three rings of `ℝ³` far from each other, two flat ones and one with a full twist.

## Main results

* `Checks.UnframedIsotopy.exists_threadUnion_ne`
-/

open Set Real Polynomial Skein Skein.Kink
open scoped Manifold ContDiff

noncomputable section

namespace Checks.UnframedIsotopy

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The flat ring about the circle of radius `2` with the centre `v`. -/
def flatRing (v : E3) (_ : Fin 1) (p : ℝ × ℝ) : E3 :=
  v + (4 / 3 : ℝ) • tiltedBand 0 p

/-- The homothety with the ratio `4 / 3` that sends the origin to `v` is an oriented ball. -/
theorem isOrientedBall_homothety (v : E3) :
    IsOrientedBall (Manifold.Orientation.euclidean 3) fun p : E3 => v + (4 / 3 : ℝ) • p :=
  (isLatticeCover_id (V := E3)).isOrientedBall (Manifold.Orientation.Preserves.id _) v
    (l := 4 / 3) (by norm_num) fun _ hγ h0 => absurd ((AddSubgroup.mem_bot).1 hγ) h0

theorem isBandFamily_flatRing (v : E3) : IsBandFamily 𝓘(ℝ, E3) (flatRing v) :=
  (isBandFamily_tiltedBand 0).comp_of_preserves (isOrientedBall_homothety v).1
    (fun _ _ e => smul_right_injective _ (by norm_num : (4 / 3 : ℝ) ≠ 0) (add_left_cancel e))
    (isOrientedBall_homothety v).2.1

theorem bandSet_flatRing (v : E3) :
    bandSet (flatRing v) = (fun p : E3 => v + (4 / 3 : ℝ) • p) '' standardAnnulus := by
  rw [← bandSet_tiltedBand_zero]
  exact bandSet_comp (fun p : E3 => v + (4 / 3 : ℝ) • p) fun _ : Fin 1 => tiltedBand 0

/-- The core of the flat ring. -/
theorem flatRing_core (v : E3) (x : ℝ) :
    flatRing v 0 (x / (2 * π), 0) = v + coilCurve 0 x := by
  have h : 2 * π * (x / (2 * π)) = x := by field_simp
  refine congrArg (v + ·) ?_
  ext k
  fin_cases k <;> simp [tiltedBand, coilCurve, h] <;> ring

/-- The flat ring lies in the cube of side `8` about its centre. -/
theorem abs_sub_le_of_mem_flatRing {v x : E3} (h : x ∈ bandSet (flatRing v)) (k : Fin 3) :
    |x k - v k| ≤ 4 := by
  obtain ⟨i, s, t, ht, rfl⟩ := h
  have h1 : |tiltedBand 0 (s, t) k| ≤ 3 := tiltedBand_mem_standardBall 0 ht k
  simp only [flatRing, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  linarith

/-- The union of a framed link and a flat ring away from it has `-2` times its class. -/
theorem mk_union_flatRing {v : E3} {L L' : FramedLink 𝓘(ℝ, E3) E3}
    (hL : ∀ x ∈ (L : Set E3), 4 < |x 0 - v 0|)
    (hL' : (L' : Set E3) = (L : Set E3) ∪ bandSet (flatRing v)) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ 1 L' =
      (-2 : ℂ) • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ 1 L := by
  have h : IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' := by
    refine ⟨_, isOrientedBall_homothety v, disjoint_left.2 ?_,
      hL'.trans (by rw [bandSet_flatRing])⟩
    rintro _ ⟨p, hp, rfl⟩ hx
    have h1 := hL _ hx
    have h2 : |p 0| ≤ 3 := hp 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul] at h1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)] at h1
    linarith
  rw [SkeinModule.mk_trivialUnion _ ℂ 1 h, neg_smul]
  norm_num

/-- Threading `T_1` along one link beside another gives the class of their union. -/
theorem threadUnion_chebyshev_one {m n : ℕ} {b : Fin m → ℝ × ℝ → E3} {c : Fin n → ℝ × ℝ → E3}
    (h : AreDisjointFramedLinks 𝓘(ℝ, E3) b c) {L : FramedLink 𝓘(ℝ, E3) E3}
    (hL : (L : Set E3) = bandSet c ∪ bandSet b) :
    threadUnion (Manifold.Orientation.euclidean 3) 1 (Chebyshev.C ℂ 1) b c =
      SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ 1 L := by
  rw [Chebyshev.C_one]
  refine (threadSum_X fun k : Fin m → ℕ => SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ 1
    (cable 𝓘(ℝ, E3) (Fin.append b c) (Fin.append k fun _ => 1))).trans (congrArg _ ?_)
  have h1 : Fin.append (1 : Fin m → ℕ) (fun _ : Fin n => 1) = fun _ => 1 := by
    funext i
    induction i using Fin.addCases <;> simp
  rw [h1]
  exact cable_one (h.1.append h.2.1 h.2.2) L (hL.trans (by rw [bandSet_append, union_comm]))

/-- **Corollary 2.7 of Lê fails for isotopies of knots that do not carry the framings.**  At
`ξ = 1` and `N = 1`, where `μ = 1`, there are three disjoint framed knots `b`, `c` and `c'` in `ℝ³`
and an isotopy away from `b` between the knots of `c` and `c'` for which `T_1(b) ∪ c` and
`T_1(b) ∪ c'` differ. -/
theorem exists_threadUnion_ne :
    ∃ (b c c' : Fin 1 → ℝ × ℝ → E3) (F : ℝ → ℝ → E3),
      AreDisjointFramedLinks 𝓘(ℝ, E3) b c ∧ AreDisjointFramedLinks 𝓘(ℝ, E3) b c' ∧
      AreDisjointFramedLinks 𝓘(ℝ, E3) c c' ∧
      Knot.IsKnotIsotopy 𝓘(ℝ, E3) (range fun x => c 0 (x / (2 * π), 0))
        (range fun x => c' 0 (x / (2 * π), 0)) F ∧
      (∀ x, ∀ t ∈ Icc (1 : ℝ) 2, F x t ∉ bandSet b) ∧
      threadUnion (Manifold.Orientation.euclidean 3) 1 (Chebyshev.C ℂ 1) b c ≠
        threadUnion (Manifold.Orientation.euclidean 3) 1 (Chebyshev.C ℂ 1) b c' := by
  obtain ⟨ε, hε, H⟩ := exists_pos_forall_isotopic_curveRibbon (C := coilCurve)
    (V := fun _ => turnField) contDiff_coilCurve (contDiff_turnField.comp contDiff_snd)
    coilCurve_periodic (fun _ => turnField_periodic)
    (fun u hu s t h => coilCurve_injective hu.1 h)
    (fun u _ t => linearIndependent_coilCurve u t)
  obtain ⟨ε', hε', H'⟩ := exists_pos_forall_isotopic_kink
  obtain ⟨w, hw0, hw1, hw, hw'⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ w ≤ ε ∧ w ≤ ε' :=
    ⟨min 1 (min ε ε'), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨hb, -, -⟩ := H w hw0 hw
  set c' := curveBand (fun _ : Fin 1 => coilCurve 0) (fun _ => turnField) w with hc'
  -- the places of the three rings
  have hfar : ∀ x : E3, |x 0| ≤ 4 → 4 < |x 0 - (!₂[(20 : ℝ), 0, 0] : E3) 0| := fun x hx => by
    rw [abs_le] at hx
    rw [lt_abs]
    right
    simp only [Matrix.cons_val_zero]
    linarith
  have h0 : ∀ x ∈ bandSet (flatRing !₂[(20 : ℝ), 0, 0]), 16 ≤ x 0 := fun x hx => by
    have := abs_sub_le_of_mem_flatRing hx 0
    simp only [Matrix.cons_val_zero, abs_le] at this
    linarith
  have h1 (r : ℝ) : ∀ x ∈ bandSet (flatRing (r • !₂[(0 : ℝ), 0, 10])), |x 0| ≤ 4 := fun x hx => by
    simpa using abs_sub_le_of_mem_flatRing hx 0
  have h2 : ∀ x ∈ bandSet (flatRing ((1 : ℝ) • !₂[(0 : ℝ), 0, 10])), 6 ≤ x 2 := fun x hx => by
    have := abs_sub_le_of_mem_flatRing hx 2
    simp [abs_le] at this
    linarith
  have h3 : ∀ x ∈ bandSet c', |x 0| ≤ 4 ∧ x 2 ≤ 1 := by
    rintro _ ⟨i, s, t, ht, rfl⟩
    have hwt : |w * t| ≤ 1 := by
      rw [abs_mul, abs_of_pos hw0]
      exact mul_le_one₀ hw1 (abs_nonneg t) ht
    set θ := 2 * π * s
    have hc := abs_cos_le_one θ
    have hs := abs_sin_le_one θ
    have e0 : c' i (s, t) 0 = 2 * cos θ + w * t * (cos θ * cos θ) := by
      simp [hc', curveBand, coilCurve, turnField, θ]
    have e2 : c' i (s, t) 2 = -(w * t * sin θ) := by
      simp [hc', curveBand, coilCurve, turnField, θ]
    have h4 : |w * t * (cos θ * cos θ)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ hwt (abs_nonneg _) (by rw [abs_mul]; exact mul_le_one₀ hc (abs_nonneg _) hc)
    have h5 : |w * t * sin θ| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ hwt (abs_nonneg _) hs
    rw [e0, e2]
    rw [abs_le] at hc h4 h5 ⊢
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hF := isBandFamily_flatRing !₂[(20 : ℝ), 0, 0]
  have hG := isBandFamily_flatRing ((1 : ℝ) • !₂[(0 : ℝ), 0, 10])
  have hbc : Disjoint (bandSet (flatRing !₂[(20 : ℝ), 0, 0]))
      (bandSet (flatRing ((1 : ℝ) • !₂[(0 : ℝ), 0, 10]))) :=
    disjoint_left.2 fun x hx hx' => by linarith [h0 x hx, (abs_le.1 (h1 1 x hx')).2]
  have hbc' : Disjoint (bandSet (flatRing !₂[(20 : ℝ), 0, 0])) (bandSet c') :=
    disjoint_left.2 fun x hx hx' => by linarith [h0 x hx, (abs_le.1 (h3 x hx').1).2]
  refine ⟨_, _, c', fun x t => (2 - t) • !₂[(0 : ℝ), 0, 10] + coilCurve 0 x, ⟨hF, hG, hbc⟩,
    ⟨hF, hb, hbc'⟩, ⟨hG, hb, disjoint_left.2 fun x hx hx' => by linarith [h2 x hx, (h3 x hx').2]⟩,
    ⟨?_, fun t _ => ?_, ?_, ?_⟩, fun x t ht hx => ?_, fun he => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (((contDiff_const.sub contDiff_snd).smul contDiff_const).add (contDiff_coilCurve.comp
      (contDiff_const.prodMk contDiff_fst))).contMDiff.contMDiffOn
  · obtain ⟨L, hL⟩ := (isBandFamily_flatRing ((2 - t) • !₂[(0 : ℝ), 0, 10])).exists_coreKnot 0
    exact ⟨L, funext fun x => (hL x).trans (flatRing_core _ x)⟩
  · refine congrArg range (funext fun x => ?_)
    rw [flatRing_core]
    norm_num
  · refine congrArg range (funext fun x => ?_)
    rw [hc', curveBand_zero_right, mul_div_cancel₀ x two_pi_pos.ne']
    simp
  · have h4 : (2 - t) • !₂[(0 : ℝ), 0, 10] + coilCurve 0 x ∈
        bandSet (flatRing ((2 - t) • !₂[(0 : ℝ), 0, 10])) :=
      ⟨0, x / (2 * π), 0, by simp, flatRing_core _ x⟩
    linarith [h0 _ hx, (abs_le.1 (h1 _ _ h4)).2]
  · let K : FramedLink 𝓘(ℝ, E3) E3 := ⟨_, 1, _, hG, rfl⟩
    let K' : FramedLink 𝓘(ℝ, E3) E3 := ⟨_, 1, _, hb, rfl⟩
    let L : FramedLink 𝓘(ℝ, E3) E3 := ⟨_, _, _, hG.append hF hbc.symm, rfl⟩
    let L' : FramedLink 𝓘(ℝ, E3) E3 := ⟨_, _, _, hb.append hF hbc'.symm, rfl⟩
    have hL := bandSet_append (flatRing ((1 : ℝ) • !₂[(0 : ℝ), 0, 10]))
      (flatRing !₂[(20 : ℝ), 0, 0])
    have hL' := bandSet_append c' (flatRing !₂[(20 : ℝ), 0, 0])
    have e1 := mk_union_flatRing (L := K) (L' := L) (fun x hx => hfar x (h1 1 x hx)) hL
    have e2 := mk_union_flatRing (L := K') (L' := L') (fun x hx => hfar x (h3 x hx).1) hL'
    have e3 := mk_union_flatRing (v := (1 : ℝ) • !₂[(0 : ℝ), 0, 10]) (L := ∅) (L' := K) (by simp)
      (by rw [FramedLink.coe_empty, empty_union]; rfl)
    have e4 : SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ 1 K' =
        (2 : ℂ) • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ 1 ∅ :=
      (SkeinModule.mk_eq_of_isotopic _ ℂ 1 ((H' w hw0 hw').2 K'
        ((bandSet_curveBand_eq_curveRibbon _ _ hw0).trans (twistRibbon_eq w).symm))).trans
          ((mk_kink ℂ 1).trans (by norm_num))
    rw [threadUnion_chebyshev_one ⟨hF, hG, hbc⟩ (L := L) hL,
      threadUnion_chebyshev_one ⟨hF, hb, hbc'⟩ (L := L') hL', e1, e2, e3, e4] at he
    have h5 := congrArg (SkeinModule.bracketEquiv 1) he
    simp only [map_smul, SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty] at h5
    norm_num at h5

end Checks.UnframedIsotopy
