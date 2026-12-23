/-
Strands of a block seen along the verticals.
-/
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Plane
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Finger

/-!
# The strips of the strands of a block

Seen along the verticals the ribbon tube of a strand is a strip, over each point of which it
spans an interval round the middle of the strand.  High up the strands are upright in the discs of
their fingers, where the middle is the line through the strands of the disc.

## Main definitions

* `Canon.CraneYetter.stripPoint`: a point of the strip of a strand;
* `Canon.CraneYetter.stripHeight`: half the interval over it, let off above the bottom of a cone.

## Main results

* `Canon.CraneYetter.exists_extendZero`: a function of a patch of the plane extended by zero.
-/

open Set Real Filter Topology Complex

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The parameters of the strip of a strand up to a thousandth above the bottoms of the cones. -/
def stripBox : Set (ℝ × ℝ) := Icc (-(2877 / 2000)) (1 + 2877 / 2000) ×ˢ Icc (-1) 1

/-- A point of the strip of a strand. -/
def stripPoint (B : BlockArcs) (j : Fin 10) (q : ℝ × ℝ) : ℝ × ℝ :=
  groundPoint (ribbonTube (B.arc j) (q.1, (q.2 : ℂ)))

/-- Half the vertical interval of a tube over a point of its strip, let off above the bottoms of
the cones. -/
def stripHeight (B : BlockArcs) (j : Fin 10) (q : ℝ × ℝ) : ℝ :=
  tubeRadius * √(1 - q.2 ^ 2) * unitClamp (1000 * (383 / 16 + 1 / 1000 - (stripPoint B j q).2))

theorem shadowNormal_apply_two (w : E) : shadowNormal w 2 = 0 := by simp [shadowNormal]

theorem groundPoint_ribbonTube (B : BlockArcs) (j : Fin 10) (s : ℝ) (e : ℂ) :
    groundPoint (ribbonTube (B.arc j) (s, e)) = stripPoint B j (s, e.re) := by
  simp [stripPoint, groundPoint, ribbonTube]

theorem ribbonTube_apply_two (B : BlockArcs) (j : Fin 10) (s : ℝ) (e : ℂ) :
    ribbonTube (B.arc j) (s, e) 2 = B.arc j s 2 + tubeRadius * e.im := by
  simp [ribbonTube, shadowNormal_apply_two]

theorem continuous_stripPoint (B : BlockArcs) (j : Fin 10) : Continuous (stripPoint B j) := by
  have hd : Continuous (deriv (B.arc j)) := (B.contDiff_arc j).continuous_deriv (by simp)
  have hc := (B.contDiff_arc j).continuous
  have happ : ∀ i : Fin 3, Continuous fun v : E => v i := fun i => PiLp.continuous_apply 2 _ i
  have hi : Continuous fun q : ℝ × ℝ =>
      (√(deriv (B.arc j) q.1 0 ^ 2 + deriv (B.arc j) q.1 1 ^ 2))⁻¹ := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp
      ((((happ 0).comp (hd.comp continuous_fst)).pow 2).add
        (((happ 1).comp (hd.comp continuous_fst)).pow 2))) fun q => (sqrt_pos.2 ?_).ne'
    rcases B.shadow_regular j q.1 with h | h <;>
      [linarith [pow_two_pos_of_ne_zero h, sq_nonneg (deriv (B.arc j) q.1 1)];
       linarith [pow_two_pos_of_ne_zero h, sq_nonneg (deriv (B.arc j) q.1 0)]]
  have e : stripPoint B j = fun q : ℝ × ℝ =>
      (B.arc j q.1 0 + tubeRadius * q.2 *
          ((√(deriv (B.arc j) q.1 0 ^ 2 + deriv (B.arc j) q.1 1 ^ 2))⁻¹ * -deriv (B.arc j) q.1 1),
        B.arc j q.1 1 + tubeRadius * q.2 *
          ((√(deriv (B.arc j) q.1 0 ^ 2 + deriv (B.arc j) q.1 1 ^ 2))⁻¹ * deriv (B.arc j) q.1 0)) := by
    funext q
    simp [stripPoint, groundPoint, ribbonTube, shadowNormal]
  have ha : ∀ i : Fin 3, Continuous fun q : ℝ × ℝ => B.arc j q.1 i := fun i =>
    Continuous.comp' (happ i) (hc.comp continuous_fst)
  have hv : ∀ i : Fin 3, Continuous fun q : ℝ × ℝ => deriv (B.arc j) q.1 i := fun i =>
    Continuous.comp' (happ i) (hd.comp continuous_fst)
  have hr : Continuous fun q : ℝ × ℝ => tubeRadius * q.2 := continuous_const.mul continuous_snd
  rw [e]
  exact ((ha 0).add (hr.mul (hi.mul (hv 1).neg))).prodMk ((ha 1).add (hr.mul (hi.mul (hv 0))))

theorem continuous_stripHeight (B : BlockArcs) (j : Fin 10) : Continuous (stripHeight B j) := by
  have := continuous_stripPoint B j
  exact (continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_snd.pow 2)))).mul (continuous_unitClamp.comp
      (continuous_const.mul (continuous_const.sub (continuous_snd.comp this))))

theorem stripHeight_nonneg (B : BlockArcs) (j : Fin 10) (q : ℝ × ℝ) : 0 ≤ stripHeight B j q :=
  mul_nonneg (mul_nonneg (by norm_num [tubeRadius]) (sqrt_nonneg _)) (unitClamp_mem _).1

theorem capMiddle_strand (m : Fin 4) {x : ℝ} (hx : |x - (strandPlace m).1| ≤ tubeRadius) :
    capMiddle x = (strandPlace m).2 := by
  rw [tubeRadius, abs_le] at hx
  obtain ⟨h1, h2⟩ := hx
  fin_cases m <;> simp [strandPlace] at h1 h2 ⊢ <;> simp only [capMiddle, unitClamp] <;>
    rcases le_total 0 x with hx | hx <;>
    first
    | (exfalso; linarith [show (250 : ℝ)⁻¹ = 1 / 250 by norm_num])
    | (rw [abs_of_nonneg hx]; rw [min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith)]; norm_num)
    | (rw [abs_of_nonpos hx]; rw [min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith)]; norm_num)
    | (rw [abs_of_nonneg hx]; rw [min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith)]; norm_num)
    | (rw [abs_of_nonpos hx]; rw [min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith)]; norm_num)

theorem abs_slot_lt (m : Fin 4) {x : ℝ} (hx : |x - (strandPlace m).1| ≤ tubeRadius) :
    |x| < 3 / 80 := by
  rw [tubeRadius, abs_le] at hx
  rw [abs_lt]
  fin_cases m <;> simp [strandPlace] at hx <;> constructor <;> linarith [hx.1, hx.2]

/-- A continuous function on a compact patch of the plane that vanishes on its edge, extended by
zero. -/
theorem exists_extendZero {P : ℝ × ℝ → ℝ × ℝ} {v : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hP : Continuous P) (hi : InjOn P K) (hv : ContinuousOn v K)
    (h0 : ∀ q ∈ K, q ∉ interior K → v q = 0) :
    ∃ H : ℝ × ℝ → ℝ, Continuous H ∧ (∀ q ∈ K, H (P q) = v q) ∧ ∀ x, x ∉ P '' K → H x = 0 := by
  classical
  refine ⟨fun x => if h : x ∈ P '' K then v h.choose else 0, ?_, fun q hq => ?_,
    fun x hx => dif_neg hx⟩
  swap
  · have h : P q ∈ P '' K := mem_image_of_mem P hq
    simp only [dif_pos h]
    rw [hi h.choose_spec.1 hq h.choose_spec.2]
  set H := fun x => if h : x ∈ P '' K then v h.choose else 0 with hH
  have hHP : ∀ q ∈ K, H (P q) = v q := fun q hq => by
    have h : P q ∈ P '' K := mem_image_of_mem P hq
    simp only [hH, dif_pos h]
    rw [hi h.choose_spec.1 hq h.choose_spec.2]
  have hclosed : IsClosed (P '' interior K)ᶜ :=
    (isOpen_image_of_continuousOn_injOn isOpen_interior hP.continuousOn
      (hi.mono interior_subset)).isClosed_compl
  have huniv : (univ : Set (ℝ × ℝ)) = P '' K ∪ (P '' interior K)ᶜ := by
    refine (eq_univ_of_forall fun x => ?_).symm
    by_cases hx : x ∈ P '' interior K
    · exact .inl (image_mono interior_subset hx)
    · exact .inr hx
  rw [← continuousOn_univ, huniv]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hK.image hP).isClosed hclosed
  · have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have he : IsClosedEmbedding fun q : K => P q :=
      (hP.comp continuous_subtype_val).isClosedEmbedding fun a b e => Subtype.ext (hi a.2 b.2 e)
    refine fun x ⟨q, hq, e⟩ => ?_
    have hmap := he.isInducing.map_nhds_eq ⟨q, hq⟩
    simp only [e] at hmap
    have hr : range (fun q : K => P q) = P '' K := by ext; simp
    rw [ContinuousWithinAt, ← hr, ← hmap, ← e, hHP q hq]
    refine tendsto_map'_iff.2 ?_
    exact ((continuousOn_iff_continuous_domRestrict.1 hv).tendsto ⟨q, hq⟩).congr fun a =>
      (hHP a a.2).symm
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx => ?_
    by_cases h : x ∈ P '' K
    · obtain ⟨q, hq, rfl⟩ := h
      exact (hHP q hq).trans (h0 q hq fun hqi => hx ⟨q, hqi, rfl⟩)
    · exact dif_neg h

end Canon.CraneYetter

end
