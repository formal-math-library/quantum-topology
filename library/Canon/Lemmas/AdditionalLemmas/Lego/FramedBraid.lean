/-
Words in the half twists of neighbouring holes and the twists of the holes of the model disc.
-/
import Canon.Braid.Homological.HalfTwist
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.RotationWord
import Canon.Lemmas.AdditionalLemmas.Lego.FramedBraidGroup
import Canon.Lemmas.AdditionalLemmas.Lego.Turning
import Canon.Lemmas.ConfigurationSpace.DiscBraidIso

/-!
# The framed braid group acts faithfully on the disc with holes

The half twists of neighbouring holes and the twists of single holes of the model disc satisfy the
relations of the framed braid group up to isotopy, and no others.  The braid of a word is read off
from the centres of the holes, and the integer of a hole from the turning of one of its radii.

## Main results

* `AdditionalLemmas.Lego.mem_normalClosure_of_modelIsotopic`: a word which is isotopic to the identity is
  a consequence of the relators of the framed braid group.
-/

open Metric Set BordismPresentation.GenusZero Surface Braid

noncomputable section

namespace AdditionalLemmas.Lego

variable {k : ℕ} {g g' : ℂ ≃ₜ ℂ}

/-- The homeomorphisms of the plane which fix the points of norm at least `k + 1` and permute the
centres of the `k` holes. -/
def centreGroup (k : ℕ) : Subgroup (ℂ ≃ₜ ℂ) where
  carrier := {g | (∀ z, (k : ℝ) + 1 ≤ ‖z‖ → g z = z) ∧
    ∀ z, (∃ i < k, holeCentre k i = g z) ↔ ∃ i < k, holeCentre k i = z}
  one_mem' := ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
  mul_mem' {a b} ha hb := ⟨fun z hz => by rw [Homeomorph.mul_apply, hb.1 z hz, ha.1 z hz],
    fun z => by rw [Homeomorph.mul_apply, ha.2, hb.2]⟩
  inv_mem' {a} ha := ⟨fun z hz => a.symm_apply_eq.2 (ha.1 z hz).symm, fun z => by
    rw [← ha.2 (a⁻¹ z)]
    exact iff_of_eq (by rw [show a (a⁻¹ z) = z from a.apply_symm_apply z])⟩

private theorem norm_scale : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
  rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]

private theorem scale_ne : (k : ℂ) + 1 ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_scale]; positivity)

/-- A member of the group keeps the disc of radius `k + 1`, here scaled to the unit disc. -/
theorem norm_scaled_le (hg : g ∈ centreGroup k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((k : ℂ) + 1)⁻¹ * g (((k : ℂ) + 1) * z)‖ ≤ 1 := by
  rw [norm_mul, norm_inv, norm_scale, inv_mul_le_iff₀ (by positivity), mul_one]
  by_contra h
  have h' := g.injective (hg.1 (g _) (not_le.1 h).le)
  rw [h', norm_mul, norm_scale] at h
  exact h (mul_le_of_le_one_right (by positivity) hz)

/-- The standard punctures are the scaled centres of the holes. -/
theorem mem_punctures_iff {w : ℂ} : w ∈ punctures (standardPunctures k) ↔
    ∃ i < k, holeCentre k i = ((k : ℂ) + 1) * w := by
  have h (i : ℕ) : (standardCoord k i : ℂ) = w ↔ holeCentre k i = ((k : ℂ) + 1) * w := by
    rw [← mul_right_inj' (scale_ne (k := k)), standardCoord, holeCentre]
    push_cast
    rw [mul_div_cancel₀ _ scale_ne]
  rw [mem_punctures_standardPunctures]
  exact ⟨fun ⟨j, hj⟩ => ⟨j, j.2, (h j).1 hj⟩, fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, (h i).2 e⟩⟩

/-- A member of the group as a homeomorphism of the unit disc with its standard punctures. -/
def toDisc (k : ℕ) : centreGroup k →* discHomeoGroup (standardPunctures k) where
  toFun g := ⟨
    { toFun := fun z => ⟨((k : ℂ) + 1)⁻¹ * g.1 (((k : ℂ) + 1) * z),
        mem_closedBall_zero_iff.2 (norm_scaled_le g.2 (mem_closedBall_zero_iff.1 z.2))⟩
      invFun := fun z => ⟨((k : ℂ) + 1)⁻¹ * g⁻¹.1 (((k : ℂ) + 1) * z),
        mem_closedBall_zero_iff.2 (norm_scaled_le g⁻¹.2 (mem_closedBall_zero_iff.1 z.2))⟩
      left_inv := fun z => Subtype.ext <| by
        show ((k : ℂ) + 1)⁻¹ * g.1.symm (((k : ℂ) + 1) * (((k : ℂ) + 1)⁻¹ * _)) = _
        rw [mul_inv_cancel_left₀ scale_ne, g.1.symm_apply_apply, inv_mul_cancel_left₀ scale_ne]
      right_inv := fun z => Subtype.ext <| by
        show ((k : ℂ) + 1)⁻¹ * g.1 (((k : ℂ) + 1) * (((k : ℂ) + 1)⁻¹ * g.1.symm _)) = _
        rw [mul_inv_cancel_left₀ scale_ne, g.1.apply_symm_apply, inv_mul_cancel_left₀ scale_ne]
      continuous_toFun := by
        have := g.1.continuous
        fun_prop
      continuous_invFun := by
        have := g⁻¹.1.continuous
        fun_prop },
    fun z hz => Subtype.ext <| by
      show ((k : ℂ) + 1)⁻¹ * g.1 (((k : ℂ) + 1) * z) = z
      rw [g.2.1 _ (by rw [norm_mul, norm_scale, hz, mul_one]), inv_mul_cancel_left₀ scale_ne],
    fun z => by
      show ((k : ℂ) + 1)⁻¹ * g.1 (((k : ℂ) + 1) * z) ∈ _ ↔ _
      rw [mem_punctures_iff, mul_inv_cancel_left₀ scale_ne, g.2.2, mem_punctures_iff]⟩
  map_one' := Subtype.ext <| Homeomorph.ext fun z => Subtype.ext <|
    inv_mul_cancel_left₀ scale_ne _
  map_mul' g g' := Subtype.ext <| Homeomorph.ext fun z => Subtype.ext <| by
    show _ = ((k : ℂ) + 1)⁻¹ * g.1 (((k : ℂ) + 1) * (((k : ℂ) + 1)⁻¹ * g'.1 _))
    rw [mul_inv_cancel_left₀ scale_ne]
    rfl

/-- The values of the homeomorphism of the unit disc. -/
theorem toDisc_apply (g : centreGroup k) (z : closedBall (0 : ℂ) 1) :
    (((toDisc k g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) z : closedBall (0 : ℂ) 1) : ℂ) =
      ((k : ℂ) + 1)⁻¹ * g.1 (((k : ℂ) + 1) * z) :=
  rfl

/-- Isotopic members of the group have the same class in the braid group of the disc. -/
theorem mk_toDisc_eq {g g' : centreGroup k}
    (h : Homeomorph.IsotopicThrough (centreGroup k) g g') :
    (QuotientGroup.mk (toDisc k g) : DiscBraidGroup (standardPunctures k)) =
      QuotientGroup.mk (toDisc k g') := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  refine Homeomorph.mk_eq_mk_iff_isotopicThrough.2 (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => ⟨((k : ℂ) + 1)⁻¹ * F (p.1, ((k : ℂ) + 1) * p.2), ?_⟩, ?_⟩, fun z => ?_, fun z => ?_,
      fun t => ?_⟩)
  · obtain ⟨l, hl, hlF⟩ := hF p.1
    rw [← hlF]
    exact mem_closedBall_zero_iff.2 (norm_scaled_le hl (mem_closedBall_zero_iff.1 p.2.2))
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Subtype.ext (by rw [toDisc_apply, ← h0]; rfl)
  · exact Subtype.ext (by rw [toDisc_apply, ← h1]; rfl)
  · obtain ⟨l, hl, hlF⟩ := hF t
    exact ⟨toDisc k ⟨l, hl⟩, (toDisc k ⟨l, hl⟩).2, fun z => Subtype.ext (by
      rw [toDisc_apply, hlF]; rfl)⟩

/-- Membership in the group. -/
theorem mem_centreGroup_of_forall (h : ∀ z, (k : ℝ) + 1 ≤ ‖z‖ → g z = z)
    (h₁ : ∀ i < k, ∃ j < k, holeCentre k j = g (holeCentre k i))
    (h₂ : ∀ i < k, ∃ j < k, holeCentre k j = g.symm (holeCentre k i)) : g ∈ centreGroup k := by
  refine ⟨h, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi, e⟩
    obtain ⟨j, hj, e'⟩ := h₂ i hi
    exact ⟨j, hj, by rw [e', e, g.symm_apply_apply]⟩
  · rintro ⟨i, hi, rfl⟩
    exact h₁ i hi

/-- A turn about the centre of a hole within distance two. -/
theorem turnHomeo_holeCentre_mem {j : ℕ} (hj : j < k) {a b : ℝ} (hab : a < b) (hb : b ≤ 2) (θ : ℝ) :
    Planar.turnHomeo (holeCentre k j) θ a b ∈ centreGroup k := by
  have key (θ : ℝ) (i : ℕ) : Planar.turn (holeCentre k j) θ a b (holeCentre k i) =
      holeCentre k i := by
    rcases eq_or_ne i j with rfl | hij
    · simp [Planar.turn]
    · exact Planar.turn_of_ge hab (hb.trans (two_le_norm_holeCentre_sub hij))
  refine mem_centreGroup_of_forall (fun z hz => Planar.turn_of_ge hab ?_)
    (fun i hi => ⟨i, hi, (key θ i).symm⟩) fun i hi => ⟨i, hi, (key (-θ) i).symm⟩
  have h1 := norm_holeCentre_le hj
  have h2 := norm_sub_norm_le z (holeCentre k j)
  linarith

/-- A half turn about the midpoint of two neighbouring holes within distance three. -/
theorem turnHomeo_nodeCentre_mem {i : ℕ} (hi : i + 1 < k) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hb : b ≤ 3) : Planar.turnHomeo (nodeCentre k i 2) Real.pi a b ∈ centreGroup k := by
  have hc : nodeCentre k i 2 = holeCentre k i + 1 := nodeCentre_two k i
  have key (θ : ℝ) (hθ : Complex.exp ((θ : ℂ) * Complex.I) = -1) (j : ℕ) (hj : j < k) :
      ∃ l < k, holeCentre k l = Planar.turn (nodeCentre k i 2) θ a b (holeCentre k j) := by
    rcases eq_or_ne j i with rfl | h1
    · refine ⟨j + 1, hi, ?_⟩
      rw [Planar.turn_of_le hab (by rw [hc, sub_add_cancel_left, norm_neg, norm_one]; exact ha), hθ,
        hc, holeCentre_succ]
      ring
    rcases eq_or_ne j (i + 1) with rfl | h2
    · refine ⟨i, by omega, ?_⟩
      rw [Planar.turn_of_le hab (by
        rw [hc, holeCentre_succ, show holeCentre k i + 2 - (holeCentre k i + 1) = 1 by ring,
          norm_one]; exact ha), hθ, hc, holeCentre_succ]
      ring
    · refine ⟨j, hj, (Planar.turn_of_ge hab (hb.trans ?_)).symm⟩
      rw [holeCentre_eq_nodeCentre, norm_nodeCentre_sub]
      push_cast
      rcases Nat.lt_or_ge j i with h | h
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        exact le_trans (by linarith) (neg_le_abs _)
      · have : (i : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : i + 2 ≤ j)
        exact le_trans (by linarith) (le_abs_self _)
  refine mem_centreGroup_of_forall (fun z hz => Planar.turn_of_ge hab ?_)
    (key Real.pi Complex.exp_pi_mul_I)
    (key (-Real.pi) (by push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num))
  have h1 : ‖nodeCentre k i 2‖ ≤ (k : ℝ) - 2 := by
    have : (i : ℝ) + 2 ≤ k := by exact_mod_cast hi
    have h0 : (0 : ℝ) ≤ i := by positivity
    rw [nodeCentre, Complex.norm_real, Real.norm_eq_abs]
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 := norm_sub_norm_le z (nodeCentre k i 2)
  linarith

/-- Turns about one point depend continuously on the angle and the radii. -/
theorem isotopicThrough_turnHomeo {G : Subgroup (ℂ ≃ₜ ℂ)} {c : ℂ} {θ a b : unitInterval → ℝ}
    (hθ : Continuous θ) (ha : Continuous a) (hb : Continuous b) (hab : ∀ u, a u < b u)
    (hG : ∀ u, Planar.turnHomeo c (θ u) (a u) (b u) ∈ G) :
    Homeomorph.IsotopicThrough G (Planar.turnHomeo c (θ 0) (a 0) (b 0))
      (Planar.turnHomeo c (θ 1) (a 1) (b 1)) := by
  have hp : Continuous fun q : unitInterval × ℂ => Planar.profile (a q.1) (b q.1) ‖q.2 - c‖ := by
    unfold Planar.profile
    exact continuous_const.max (continuous_const.min (Continuous.div (by fun_prop) (by fun_prop)
      fun q => (sub_pos.2 (hab q.1)).ne'))
  have hcont : Continuous fun q : unitInterval × ℂ =>
      Planar.turn c (θ q.1) (a q.1) (b q.1) q.2 := by
    unfold Planar.turn
    fun_prop
  exact Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hcont⟩, fun _ => rfl, fun _ => rfl,
    fun u => ⟨_, hG u, fun _ => rfl⟩⟩

/-- A turn about the centre of a hole is trivial as a braid. -/
theorem mk_turnHomeo_holeCentre {j : ℕ} (hj : j < k) {a b : ℝ} (hab : a < b) (hb : b ≤ 2) (θ : ℝ) :
    (QuotientGroup.mk (toDisc k ⟨_, turnHomeo_holeCentre_mem hj hab hb θ⟩) :
      DiscBraidGroup (standardPunctures k)) = 1 := by
  have h := isotopicThrough_turnHomeo (G := centreGroup k) (c := holeCentre k j)
    (θ := fun u => (1 - u) * θ) (a := fun _ => a) (b := fun _ => b) (by fun_prop) continuous_const
    continuous_const (fun _ => hab) fun u => turnHomeo_holeCentre_mem hj hab hb _
  have e : Planar.turnHomeo (holeCentre k j) ((1 - (1 : unitInterval)) * θ) a b = 1 := by
    ext z
    simp [Planar.turnHomeo, Planar.turn]
  have e' : Planar.turnHomeo (holeCentre k j) ((1 - (0 : unitInterval)) * θ) a b =
      Planar.turnHomeo (holeCentre k j) θ a b := by simp
  rw [e, e'] at h
  exact (mk_toDisc_eq (g' := 1) h).trans (by rw [map_one]; rfl)

/-- The half turn of radii one and two about the midpoint of neighbouring holes is the standard half
twist of the disc. -/
theorem toDisc_turnHomeo (i : Fin (k - 1)) (h : Planar.turnHomeo (nodeCentre k i 2) Real.pi 1 2 ∈
    centreGroup k) : toDisc k ⟨_, h⟩ = halfTwist k i := by
  refine Subtype.ext (Homeomorph.ext fun z => Subtype.ext ?_)
  rw [toDisc_apply]
  show ((k : ℂ) + 1)⁻¹ * Planar.turn (nodeCentre k i 2) Real.pi 1 2 (((k : ℂ) + 1) * z) =
    DiscTwist.rotate (standardMid k i) (2 / ((k : ℝ) + 1)) Real.pi z
  have hm : nodeCentre k i 2 = ((k : ℂ) + 1) * (standardMid k i : ℝ) := by
    rw [nodeCentre, standardMid]
    push_cast
    rw [mul_div_cancel₀ _ scale_ne]
  have hr : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hp : Planar.profile 1 2 ‖((k : ℂ) + 1) * z - nodeCentre k i 2‖ =
      DiscTwist.profile (2 / ((k : ℝ) + 1)) ‖(z : ℂ) - (standardMid k i : ℝ)‖ := by
    rw [hm, ← mul_sub, norm_mul, norm_scale, Planar.profile, DiscTwist.profile]
    congr 2
    field_simp
    ring
  rw [Planar.turn, DiscTwist.rotate, hp, hm, ← mul_sub, mul_assoc, ← mul_add,
    inv_mul_cancel_left₀ scale_ne]

/-- The half twist of neighbouring holes is the standard half twist of the disc, as a braid. -/
theorem mk_adjacentTwist (i : Fin (k - 1)) (h : adjacentTwist k i ∈ centreGroup k) :
    (QuotientGroup.mk (toDisc k ⟨_, h⟩) : DiscBraidGroup (standardPunctures k)) =
      QuotientGroup.mk (halfTwist k i) := by
  have hi : (i : ℕ) + 1 < k := by omega
  have hC := isotopicThrough_turnHomeo (G := centreGroup k) (c := nodeCentre k i 2)
    (θ := fun _ => Real.pi) (a := fun u => (1 - u) * (8 / 5) + u * 1)
    (b := fun u => (1 - u) * (7 / 4) + u * 2) continuous_const (by fun_prop) (by fun_prop)
    (fun u => by nlinarith [u.2.1, u.2.2]) fun u => turnHomeo_nodeCentre_mem hi
      (by nlinarith [u.2.1, u.2.2]) (by nlinarith [u.2.1, u.2.2]) (by nlinarith [u.2.1, u.2.2])
  have e : (⟨adjacentTwist k i, h⟩ : centreGroup k) =
      ⟨_, turnHomeo_nodeCentre_mem (a := 8 / 5) (b := 7 / 4) hi (by norm_num) (by norm_num)
        (by norm_num)⟩ *
      (⟨_, turnHomeo_holeCentre_mem (a := 1 / 2) (b := 3 / 5) (by omega : (i : ℕ) < k) (by norm_num)
        (by norm_num) (-Real.pi)⟩ *
      ⟨_, turnHomeo_holeCentre_mem (a := 1 / 2) (b := 3 / 5) hi (by norm_num) (by norm_num)
        (-Real.pi)⟩) := rfl
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, sub_self, one_mul, zero_mul,
    add_zero, zero_add, mul_one] at hC
  rw [e, map_mul, map_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    mk_turnHomeo_holeCentre (by omega) (by norm_num) (by norm_num),
    mk_turnHomeo_holeCentre hi (by norm_num) (by norm_num), mul_one, mul_one,
    ← toDisc_turnHomeo i hC.mem_right]
  exact mk_toDisc_eq hC

/-- A homeomorphism which fixes the points of norm at least `R` moves no point further than
`2 R`. -/
theorem norm_sub_le_of_fixed {R : ℝ} (hR : 0 ≤ R) (hg : ∀ z, R ≤ ‖z‖ → g z = z) (z : ℂ) :
    ‖g z - z‖ ≤ 2 * R := by
  rcases le_or_gt R ‖z‖ with hz | hz
  · rw [hg z hz, sub_self, norm_zero]
    positivity
  · have h : ‖g z‖ < R := by
      by_contra h
      rw [g.injective (hg _ (not_lt.1 h))] at h
      exact h hz
    linarith [norm_sub_le (g z) z]

private theorem mulAutArrow_perm_apply (π : Equiv.Perm (Fin k)) (f : Fin k → Multiplicative ℤ)
    (i : Fin k) : mulAutArrow π f (π i) = f i :=
  congrArg f (π.symm_apply_apply i)

/-- The homeomorphism `g` of the plane translates the holes, and `b` is its framed braid. -/
structure IsFramedBraidOf (φ : BraidGroup k →* DiscBraidGroup (standardPunctures k))
    (g : ℂ ≃ₜ ℂ) (b : FramedBraidGroup k) : Prop where
  fixed : ∀ z, (k : ℝ) + 1 ≤ ‖z‖ → g z = z
  translate : ∀ (i : Fin k) z, ‖z - holeCentre k i‖ ≤ 1 / 2 →
    g z = z + (holeCentre k (BraidGroup.toPerm k b.right i) - holeCentre k i)
  turning_eq : ∀ i : Fin k, turning g (holeCentre k i) (holeCentre k i + 1 / 2) =
    (b.left (BraidGroup.toPerm k b.right i)).toAdd * (2 * Real.pi * Complex.I)
  mk_eq : ∀ h : g ∈ centreGroup k, (QuotientGroup.mk (toDisc k ⟨g, h⟩) :
    DiscBraidGroup (standardPunctures k)) = φ b.right

variable {φ : BraidGroup k →* DiscBraidGroup (standardPunctures k)}
  {b b' : FramedBraidGroup k}

/-- The centres of the holes are permuted. -/
theorem IsFramedBraidOf.apply_centre (h : IsFramedBraidOf φ g b) (i : Fin k) :
    g (holeCentre k i) = holeCentre k (BraidGroup.toPerm k b.right i) := by
  rw [h.translate i _ (by simp), add_sub_cancel]

/-- The right ends of the horizontal radii of the holes are permuted. -/
theorem IsFramedBraidOf.apply_edge (h : IsFramedBraidOf φ g b) (i : Fin k) :
    g (holeCentre k i + 1 / 2) = holeCentre k (BraidGroup.toPerm k b.right i) + 1 / 2 := by
  rw [h.translate i _ (by norm_num)]
  ring

/-- It belongs to the group above. -/
theorem IsFramedBraidOf.mem (h : IsFramedBraidOf φ g b) : g ∈ centreGroup k := by
  refine mem_centreGroup_of_forall h.fixed
    (fun i hi => ⟨_, Fin.is_lt _, (h.apply_centre ⟨i, hi⟩).symm⟩)
    fun i hi => ⟨_, ((BraidGroup.toPerm k b.right)⁻¹ ⟨i, hi⟩).2, ?_⟩
  rw [eq_comm, g.symm_apply_eq, h.apply_centre]
  simp

private theorem centre_ne_edge (z : ℂ) : z ≠ z + 1 / 2 := by simp

/-- The identity. -/
theorem IsFramedBraidOf.one : IsFramedBraidOf φ 1 1 where
  fixed _ _ := rfl
  translate i z _ := by simp
  turning_eq i := (turning_id (centre_ne_edge _)).trans (by simp)
  mk_eq h := by
    rw [SemidirectProduct.one_right, map_one]
    exact congrArg _ (map_one (toDisc k))

/-- Composites. -/
theorem IsFramedBraidOf.mul (h : IsFramedBraidOf φ g b) (h' : IsFramedBraidOf φ g' b') :
    IsFramedBraidOf φ (g * g') (b * b') where
  fixed z hz := by rw [Homeomorph.mul_apply, h'.fixed z hz, h.fixed z hz]
  translate i z hz := by
    have e := h'.translate i z hz
    rw [Homeomorph.mul_apply, h.translate (BraidGroup.toPerm k b'.right i) (g' z)
      (by rw [e]; convert hz using 2; ring), e, SemidirectProduct.mul_right, map_mul,
      Equiv.Perm.mul_apply]
    ring
  turning_eq i := by
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    have e := turning_comp g.continuous g.injective (norm_sub_le_of_fixed hk h.fixed)
      g'.continuous g'.injective (norm_sub_le_of_fixed hk h'.fixed)
      (centre_ne_edge (holeCentre k i))
    rw [h'.apply_centre, h'.apply_edge, h.turning_eq, h'.turning_eq] at e
    refine e.trans ?_
    rw [SemidirectProduct.mul_right, map_mul, Equiv.Perm.mul_apply, SemidirectProduct.mul_left,
      Pi.mul_apply, MonoidHom.comp_apply, mulAutArrow_perm_apply, toAdd_mul, Int.cast_add]
    ring
  mk_eq hm := by
    rw [SemidirectProduct.mul_right, map_mul, ← h.mk_eq h.mem, ← h'.mk_eq h'.mem,
      ← QuotientGroup.mk_mul, ← map_mul]
    rfl

/-- Inverses. -/
theorem IsFramedBraidOf.inv (h : IsFramedBraidOf φ g b) : IsFramedBraidOf φ g⁻¹ b⁻¹ := by
  set π := BraidGroup.toPerm k b.right with hπ
  have hr : BraidGroup.toPerm k b⁻¹.right = π⁻¹ := by
    rw [SemidirectProduct.inv_right, map_inv]
  have hfix (z : ℂ) (hz : (k : ℝ) + 1 ≤ ‖z‖) : g⁻¹ z = z :=
    g.symm_apply_eq.2 (h.fixed z hz).symm
  have htr (i : Fin k) (z : ℂ) (hz : ‖z - holeCentre k i‖ ≤ 1 / 2) :
      g⁻¹ z = z + (holeCentre k (π⁻¹ i : Fin k) - holeCentre k i) := by
    refine g.symm_apply_eq.2 ?_
    rw [h.translate (π⁻¹ i) _ (by convert hz using 2; ring), ← hπ,
      show π (π⁻¹ i) = i from π.apply_symm_apply i]
    ring
  refine ⟨hfix, fun i z hz => by rw [hr, htr i z hz], fun i => ?_, fun hm => ?_⟩
  · have hk : (0 : ℝ) ≤ k + 1 := by positivity
    have e := turning_comp g.continuous g.injective (norm_sub_le_of_fixed hk h.fixed)
      g⁻¹.continuous g⁻¹.injective (norm_sub_le_of_fixed hk hfix) (centre_ne_edge (holeCentre k i))
    rw [show g ∘ (g⁻¹ : ℂ ≃ₜ ℂ) = id from funext g.apply_symm_apply, turning_id (centre_ne_edge _),
      htr i _ (by simp), htr i _ (by norm_num), add_sub_cancel,
      show holeCentre k i + 1 / 2 + (holeCentre k (π⁻¹ i : Fin k) - holeCentre k i) =
        holeCentre k (π⁻¹ i : Fin k) + 1 / 2 by ring, h.turning_eq, ← hπ,
      show π (π⁻¹ i) = i from π.apply_symm_apply i] at e
    rw [eq_neg_of_add_eq_zero_left e.symm, hr, SemidirectProduct.inv_left, map_inv,
      MonoidHom.comp_apply, map_inv (BraidGroup.toPerm k), ← hπ, Pi.inv_apply,
      mulAutArrow_perm_apply]
    simp
  · rw [SemidirectProduct.inv_right, map_inv, ← h.mk_eq h.mem]
    exact congrArg _ (map_inv (toDisc k) ⟨g, h.mem⟩)


/-- The framed braid of a half twist of neighbouring holes. -/
theorem isFramedBraidOf_adjacentTwist (hk : 2 ≤ k)
    (hφ : ∀ i, φ (BraidGroup.σ i) = QuotientGroup.mk (halfTwist k i)) (i : Fin (k - 1)) :
    IsFramedBraidOf φ (adjacentTwist k i) (framedBraid k (FreeGroup.of (Sum.inl i))) := by
  have hi : (i : ℕ) + 1 < k := by omega
  have e : framedBraid k (FreeGroup.of (Sum.inl i)) = SemidirectProduct.inr (BraidGroup.σ i) := by
    simp [framedBraid, framedGen]
  have hR : nodeRadius k ≤ k + 1 := by
    have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
    simp only [nodeRadius]
    linarith
  have hfix (s : ℝ) (z : ℂ) (hz : (k : ℝ) + 1 ≤ ‖z‖) : partialTwist k i s z = z :=
    partialTwist_apply_of_le hi s (hR.trans hz)
  rw [e]
  refine ⟨fun z hz => ?_, fun j z hz => ?_, fun j => ?_, fun h => ?_⟩
  · rw [← partialTwist_one, hfix 1 z hz]
  · rw [SemidirectProduct.right_inr, adjacentTwist_apply_of_mem_hole hz]
    have hc := holeCentre_succ k i
    split_ifs with h₁ h₂
    · rw [show j = ⟨i, by omega⟩ from Fin.ext h₁, BraidGroup.toPerm_σ_apply_left, hc]
      ring
    · rw [show j = ⟨i + 1, hi⟩ from Fin.ext h₂, BraidGroup.toPerm_σ_apply_right, hc]
      ring
    · rw [BraidGroup.toPerm_σ_apply_of_ne i j h₁ h₂, sub_self, add_zero]
  · have h := turning_family (K := fun u => partialTwist k i u) (continuous_partialTwist k i)
      (fun u => (partialTwist k i u).injective)
      (fun u => norm_sub_le_of_fixed (by positivity) (hfix u)) (centre_ne_edge (holeCentre k j))
    have e' (u : unitInterval) : partialTwist k i u (holeCentre k j) -
        partialTwist k i u (holeCentre k j + 1 / 2) = -(1 / 2) := by
      have h₁ := (partialTwist_disc i u j).2 0 (by norm_num)
      rw [add_zero] at h₁
      rw [h₁, (partialTwist_disc i u j).2 (1 / 2) (by norm_num)]
      ring
    simp only [e', Icc.coe_one, Icc.coe_zero, partialTwist_one, partialTwist_zero] at h
    rw [h, show ((1 : ℂ ≃ₜ ℂ) : ℂ → ℂ) = id from rfl, turning_id (centre_ne_edge _),
      Complex.logChange_const (by norm_num)]
    simp
  · rw [SemidirectProduct.right_inr, hφ, mk_adjacentTwist i h]


/-- The framed braid of the twist of a hole. -/
theorem isFramedBraidOf_holeTwist (hk : 2 ≤ k) (j : Fin k) :
    IsFramedBraidOf φ (holeTwist k j) (framedBraid k (FreeGroup.of (Sum.inr j))) := by
  have e : framedBraid k (FreeGroup.of (Sum.inr j)) =
      SemidirectProduct.inl (Pi.mulSingle j (Multiplicative.ofAdd 1)) := by
    simp [framedBraid, framedGen]
  have hfix (θ : ℝ) (z : ℂ) (hz : (k : ℝ) + 1 ≤ ‖z‖) :
      Planar.turnHomeo (holeCentre k j) θ (1 / 2) (3 / 5) z = z :=
    (turnHomeo_holeCentre_mem j.2 (by norm_num) (by norm_num) θ).1 z hz
  have htr (θ : ℝ) (i : Fin k) (z : ℂ) (hz : ‖z - holeCentre k i‖ ≤ 1 / 2) :
      Planar.turnHomeo (holeCentre k j) θ (1 / 2) (3 / 5) z = if i = j then
        holeCentre k i + Complex.exp (θ * Complex.I) * (z - holeCentre k i) else z := by
    split_ifs with h
    · subst h
      exact (Planar.turn_of_le (by norm_num) hz).trans (by ring)
    · refine Planar.turn_of_ge (by norm_num) ?_
      have h1 := two_le_norm_holeCentre_sub (k := k) (Fin.val_ne_of_ne h)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (holeCentre k i) z (holeCentre k j)
      rw [norm_sub_rev (holeCentre k i) z] at h2
      linarith
  rw [e]
  refine ⟨hfix _, fun i z hz => ?_, fun i => ?_, fun h => ?_⟩
  · rw [SemidirectProduct.right_inl, map_one, holeTwist, htr _ i z hz]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    simp
  · have hc := Planar.continuous_profile (1 / 2) (3 / 5)
    have h := turning_family
      (K := fun u => Planar.turnHomeo (holeCentre k j) (2 * Real.pi * u) (1 / 2) (3 / 5))
      (by
        show Continuous fun q : unitInterval × ℂ =>
          Planar.turn (holeCentre k j) (2 * Real.pi * q.1) (1 / 2) (3 / 5) q.2
        unfold Planar.turn
        fun_prop)
      (fun u => (Planar.turnHomeo (holeCentre k j) (2 * Real.pi * u) (1 / 2) (3 / 5)).injective)
      (fun u => norm_sub_le_of_fixed (by positivity) (hfix _)) (centre_ne_edge (holeCentre k i))
    have h0 : (Planar.turnHomeo (holeCentre k j) (2 * Real.pi * 0) (1 / 2) (3 / 5) : ℂ → ℂ) =
        id := by
      ext z
      simp [Planar.turnHomeo, Planar.turn]
    simp only [Icc.coe_one, Icc.coe_zero, mul_one, h0, turning_id (centre_ne_edge _),
      zero_add] at h
    rw [holeTwist, h, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      map_one (BraidGroup.toPerm k), Equiv.Perm.one_apply]
    have e' (u : unitInterval) := congrArg₂ (· - ·)
      (htr (2 * Real.pi * u) i (holeCentre k i) (by simp))
      (htr (2 * Real.pi * u) i (holeCentre k i + 1 / 2) (by norm_num))
    rcases eq_or_ne i j with rfl | hij
    · have e'' (u : unitInterval) : Planar.turnHomeo (holeCentre k i) (2 * Real.pi * u) (1 / 2)
          (3 / 5) (holeCentre k i) - Planar.turnHomeo (holeCentre k i) (2 * Real.pi * u) (1 / 2)
          (3 / 5) (holeCentre k i + 1 / 2) =
          -(1 / 2) * Complex.exp (2 * Real.pi * Complex.I * u) := by
        refine (e' u).trans ?_
        rw [if_pos rfl, if_pos rfl, show ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I =
          2 * Real.pi * Complex.I * u by push_cast; ring]
        ring
      rw [funext e'', Pi.mulSingle_eq_same, Complex.logChange_const_mul (by norm_num)
        (by fun_prop) fun s => Complex.exp_ne_zero _, Complex.logChange_exp_two_pi]
      simp
    · simp only [if_neg hij] at e'
      rw [funext e', Pi.mulSingle_eq_of_ne hij,
        Complex.logChange_const (sub_ne_zero.2 (centre_ne_edge _))]
      simp
  · rw [SemidirectProduct.right_inl, map_one]
    exact mk_turnHomeo_holeCentre j.2 (by norm_num) (by norm_num) _


/-- The word in the half twists and the twists of the holes. -/
def wordHomeo (k : ℕ) : FreeGroup (Fin (k - 1) ⊕ Fin k) →* (ℂ ≃ₜ ℂ) :=
  FreeGroup.lift (Sum.elim (fun i => adjacentTwist k i) fun j => holeTwist k j)

/-- The framed braid of a word. -/
theorem isFramedBraidOf_wordHomeo (hk : 2 ≤ k)
    (hφ : ∀ i, φ (BraidGroup.σ i) = QuotientGroup.mk (halfTwist k i))
    (w : FreeGroup (Fin (k - 1) ⊕ Fin k)) :
    IsFramedBraidOf φ (wordHomeo k w) (framedBraid k w) := by
  have key (x : Fin (k - 1) ⊕ Fin k) :
      IsFramedBraidOf φ (wordHomeo k (FreeGroup.of x)) (framedBraid k (FreeGroup.of x)) := by
    rw [wordHomeo, FreeGroup.lift_apply_of]
    rcases x with i | j
    · exact isFramedBraidOf_adjacentTwist hk hφ i
    · exact isFramedBraidOf_holeTwist hk j
  refine FreeGroup.induction_on w ?_ key (fun x _ => ?_) fun x y hx hy => ?_
  · simpa only [map_one] using IsFramedBraidOf.one
  · simpa only [map_inv] using (key x).inv
  · simpa only [map_mul] using hx.mul hy

/-- The model lies in the disc of radius `k + 1`. -/
theorem nodeRadius_le (k : ℕ) : nodeRadius k ≤ k + 1 := by
  have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
  simp only [nodeRadius]
  linarith

/-- The outside of that disc is outside the open model. -/
theorem notMem_modelRegion_of_le {z : ℂ} (hz : (k : ℝ) + 1 ≤ ‖z‖) : z ∉ modelRegion k := fun h =>
  absurd (mem_modelRegion.1 h).1 (not_lt.2 ((nodeRadius_le k).trans hz))

/-- The holes are outside the open model. -/
theorem notMem_modelRegion_of_mem_hole {i : ℕ} (hi : i < k) {z : ℂ}
    (hz : ‖z - holeCentre k i‖ ≤ 1 / 2) : z ∉ modelRegion k := fun h =>
  absurd ((mem_modelRegion.1 h).2 i hi) (not_lt.2 hz)

/-- Homeomorphisms which fix everything off the open model belong to the group above. -/
theorem fixing_le_centreGroup (k : ℕ) : Homeomorph.fixing (modelRegion k)ᶜ ≤ centreGroup k := by
  intro g hg
  have h (i : ℕ) (hi : i < k) : g (holeCentre k i) = holeCentre k i :=
    hg _ (notMem_modelRegion_of_mem_hole hi (by simp))
  exact mem_centreGroup_of_forall (fun z hz => hg z (notMem_modelRegion_of_le hz))
    (fun i hi => ⟨i, hi, (h i hi).symm⟩) fun i hi => ⟨i, hi, (g.symm_apply_eq.2 (h i hi).symm).symm⟩

/-- **The framed braid group acts faithfully.**  A word in the half twists of neighbouring holes and
the twists of the holes which is isotopic to the identity is a consequence of the relators of the
framed braid group. -/
theorem mem_normalClosure_of_modelIsotopic (hk : 2 ≤ k) {w : FreeGroup (Fin (k - 1) ⊕ Fin k)}
    (hw : ModelIsotopic k (wordHomeo k w) 1) :
    w ∈ Subgroup.normalClosure (framedRelators k) := by
  obtain ⟨φ, hφ, hσ⟩ := exists_braidGroup_hom_bijective k
  have h := isFramedBraidOf_wordHomeo hk hσ w
  rw [ModelIsotopic, inv_one, one_mul] at hw
  have hr : (framedBraid k w).right = 1 := by
    refine hφ.1 ?_
    rw [map_one, ← h.mk_eq h.mem]
    exact (mk_toDisc_eq (g' := 1) (isotopicThrough_mono (fixing_le_centreGroup k) hw)).trans
      (by rw [map_one]; rfl)
  refine mem_normalClosure_of_framedBraid_eq_one (SemidirectProduct.ext (funext fun i => ?_) hr)
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hw
  choose l hl hlF using hF
  have hfix (u : unitInterval) (z : ℂ) (hz : ‖z - holeCentre k i‖ ≤ 1 / 2) : l u z = z :=
    hl u z (notMem_modelRegion_of_mem_hole i.2 hz)
  have e := turning_family (K := fun u => l u) (by simpa only [hlF] using F.continuous)
    (fun u => (l u).injective) (fun u => norm_sub_le_of_fixed (R := k + 1) (by positivity)
      fun z hz => hl u z (notMem_modelRegion_of_le hz)) (centre_ne_edge (holeCentre k i))
  have e0 : (l 0 : ℂ → ℂ) = wordHomeo k w := funext fun z => (hlF 0 z).trans (h0 z)
  have e1 : (l 1 : ℂ → ℂ) = id := funext fun z => (hlF 1 z).trans (h1 z)
  have ht := h.turning_eq i
  simp only [hfix _ _ (show ‖holeCentre k i - holeCentre k i‖ ≤ 1 / 2 by simp),
    hfix _ _ (show ‖holeCentre k i + 1 / 2 - holeCentre k i‖ ≤ 1 / 2 by norm_num), e0, e1,
    turning_id (centre_ne_edge _), Complex.logChange_const (sub_ne_zero.2 (centre_ne_edge _)),
    add_zero, ht, hr, map_one, Equiv.Perm.one_apply] at e
  simpa [Complex.I_ne_zero, Real.pi_ne_zero] using e.symm

end AdditionalLemmas.Lego
