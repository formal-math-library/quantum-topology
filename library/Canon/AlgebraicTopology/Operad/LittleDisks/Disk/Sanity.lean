/-
Tests for little disks.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Disk
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Tests for little disks

* A little disk is the same as a map `v ↦ a v + b`, `a > 0`, of the closed unit disk into itself;
  its image is the closed disk of radius `a` about `b`, the map is injective and determines the
  disk; pairs `(a, b)` that are not little disks; the topology is that of the parameters.
* Two little disks are apart exactly when the interiors of their images are disjoint; tangent
  disks are apart, overlapping ones are not.
* The map of a composite is the composite of the maps; composition is associative, has the
  identity disk as unit, is not commutative, keeps disks apart, and is continuous.
-/

noncomputable section

namespace Operad.LittleDiskSanity

universe u

open Function Topology Metric Set

section General

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The identity disk `v ↦ v`. -/
def one : LittleDisk E := ⟨1, 0, one_pos, by simp, fun _ ↦ rfl⟩

/-- A nonzero vector divided by its norm is a unit vector. -/
theorem norm_unit {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- A little disk maps the closed unit disk into itself. -/
theorem mapsTo_closedBall (d : LittleDisk E) :
    MapsTo (fun v : E ↦ d.radius • v + d.centre) (closedBall 0 1) (closedBall 0 1) := by
  intro v hv
  rw [mem_closedBall_zero_iff] at hv ⊢
  have h := norm_add_le (d.radius • v) d.centre
  rw [norm_smul, Real.norm_of_nonneg d.radius_pos.le] at h
  nlinarith [mul_le_mul_of_nonneg_left hv d.radius_pos.le, d.radius_add_norm_le]

/-- The image of the closed unit disk under a little disk is the closed disk of radius `radius`
about `centre`. -/
theorem image_closedBall (d : LittleDisk E) :
    (fun v : E ↦ d.radius • v + d.centre) '' closedBall 0 1 = closedBall d.centre d.radius := by
  ext w
  simp only [mem_image, mem_closedBall, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg d.radius_pos.le]
    nlinarith [d.radius_pos]
  · intro hw
    refine ⟨d.radius⁻¹ • (w - d.centre), ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg d.radius_pos.le, inv_mul_le_iff₀ d.radius_pos,
        mul_one]
      exact hw
    · rw [smul_smul, mul_inv_cancel₀ d.radius_pos.ne', one_smul, sub_add_cancel]

/-- The map of a little disk is injective. -/
theorem injective_apply (d : LittleDisk E) :
    Injective fun v : E ↦ d.radius • v + d.centre := by
  intro v w h
  exact smul_right_injective E d.radius_pos.ne' (add_right_cancel h)

/-- The little disks are exactly the maps `v ↦ a v + b` with `a > 0` that take the closed unit
disk into itself. -/
theorem exists_littleDisk_iff [Nontrivial E] (a : ℝ) (b : E) :
    (∃ d : LittleDisk E, d.radius = a ∧ d.centre = b) ↔
      0 < a ∧ MapsTo (fun v : E ↦ a • v + b) (closedBall 0 1) (closedBall 0 1) := by
  constructor
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨d.radius_pos, mapsTo_closedBall d⟩
  · rintro ⟨ha, h⟩
    refine ⟨⟨a, b, ha, ?_, fun h ↦ absurd h (not_subsingleton E)⟩, rfl, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : E, ‖u‖ = 1 ∧ ‖a • u + b‖ = a + ‖b‖ := by
      by_cases hb : b = 0
      · obtain ⟨x, hx⟩ := exists_ne (0 : E)
        refine ⟨‖x‖⁻¹ • x, norm_unit hx, ?_⟩
        rw [hb, add_zero, norm_zero, add_zero, norm_smul, norm_unit hx, mul_one,
          Real.norm_of_nonneg ha.le]
      · refine ⟨‖b‖⁻¹ • b, norm_unit hb, ?_⟩
        have h1 : a • ‖b‖⁻¹ • b + b = (a * ‖b‖⁻¹ + 1) • b := by
          rw [add_smul, mul_smul, one_smul]
        have h2 : 0 < ‖b‖ := norm_pos_iff.2 hb
        rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
    have h3 := h (mem_closedBall_zero_iff.2 hu.1.le)
    rw [mem_closedBall_zero_iff, hu.2] at h3
    exact h3

/-- A little disk is determined by its map on the unit disk, also when the space is zero. -/
theorem eq_of_apply_eq (d e : LittleDisk E)
    (h : ∀ v ∈ closedBall (0 : E) 1, d.radius • v + d.centre = e.radius • v + e.centre) :
    d = e := by
  have hc : d.centre = e.centre := by
    simpa using h 0 (mem_closedBall_self zero_le_one)
  rcases subsingleton_or_nontrivial E with h0 | h0
  · exact LittleDisk.ext ((d.radius_eq_one h0).trans (e.radius_eq_one h0).symm) hc
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hu : ‖x‖⁻¹ • x ∈ closedBall (0 : E) 1 :=
    mem_closedBall_zero_iff.2 (norm_unit hx).le
  have h1 := h _ hu
  rw [hc, add_left_inj] at h1
  have h2 : (d.radius - e.radius) • ‖x‖⁻¹ • x = 0 := by rw [sub_smul, h1, sub_self]
  have h3 : ‖x‖⁻¹ • x ≠ 0 := by
    intro h0
    have := norm_unit hx
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  exact LittleDisk.ext (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h3)) hc

/-- The little disks carry the topology of their parameters: the map to the pairs `(a, b)` is
an embedding. -/
theorem isEmbedding_radius_centre :
    IsEmbedding fun d : LittleDisk E ↦ (d.radius, d.centre) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ LittleDisk.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

/-- Outside the zero space the parameters of a little disk are exactly the pairs `(a, b)` with
`a > 0` and `a + ‖b‖ ≤ 1`. -/
theorem range_radius_centre [Nontrivial E] :
    range (fun d : LittleDisk E ↦ (d.radius, d.centre)) = {p | 0 < p.1 ∧ p.1 + ‖p.2‖ ≤ 1} :=
  Set.ext fun p ↦ ⟨by rintro ⟨d, rfl⟩; exact ⟨d.radius_pos, d.radius_add_norm_le⟩,
    fun h ↦ ⟨⟨p.1, p.2, h.1, h.2, fun hE ↦ absurd hE (not_subsingleton E)⟩, rfl⟩⟩

/-- The zero space has a single little disk, as its unit disk has a single map to itself. -/
theorem existsUnique_littleDisk_of_subsingleton [Subsingleton E] :
    ∃! d : LittleDisk E, MapsTo (fun v : E ↦ d.radius • v + d.centre) (closedBall 0 1)
      (closedBall 0 1) :=
  ⟨one, mapsTo_closedBall one, fun d _ ↦
    eq_of_apply_eq d one fun _ _ ↦ Subsingleton.elim _ _⟩

end General


section Apart

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two little disks are apart exactly when the distance of their centres is at least the sum
of their radii. -/
theorem apart_iff_le_dist (d e : LittleDisk E) :
    d.Apart e ↔ d.radius + e.radius ≤ dist d.centre e.centre :=
  disjoint_ball_ball_iff d.radius_pos e.radius_pos

/-- Two little disks are apart exactly when the interiors of their images are disjoint. -/
theorem apart_iff_disjoint_interior_image (d e : LittleDisk E) :
    d.Apart e ↔ Disjoint (interior ((fun v : E ↦ d.radius • v + d.centre) '' closedBall 0 1))
      (interior ((fun v : E ↦ e.radius • v + e.centre) '' closedBall 0 1)) := by
  rw [image_closedBall, image_closedBall, interior_closedBall _ d.radius_pos.ne',
    interior_closedBall _ e.radius_pos.ne']
  rfl

/-- Being apart is symmetric. -/
theorem apart_comm (d e : LittleDisk E) : d.Apart e ↔ e.Apart d := by
  simp only [LittleDisk.apart_iff, norm_sub_rev d.centre e.centre, add_comm d.radius e.radius]

/-- No little disk is apart from itself. -/
theorem not_apart_self (d : LittleDisk E) : ¬ d.Apart d := by
  intro h
  simp only [LittleDisk.apart_iff, sub_self, norm_zero] at h
  linarith [d.radius_pos]

/-- In the zero space no two little disks are apart. -/
theorem not_apart_of_subsingleton [Subsingleton E] (d e : LittleDisk E) : ¬ d.Apart e := by
  intro h
  simp only [LittleDisk.apart_iff, Subsingleton.elim d.centre e.centre, sub_self, norm_zero] at h
  linarith [d.radius_pos, e.radius_pos]

end Apart

section Comp

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The map of the composite `d ∘ e` is the composite of the maps of `d` and `e`. -/
theorem comp_apply (d e : LittleDisk E) (v : E) :
    (d.comp e).radius • v + (d.comp e).centre =
      d.radius • (e.radius • v + e.centre) + d.centre := by
  simp only [LittleDisk.comp, smul_add, smul_smul, add_assoc]

/-- Composition of little disks is associative. -/
theorem comp_assoc (d e f : LittleDisk E) : (d.comp e).comp f = d.comp (e.comp f) := by
  ext <;> simp only [LittleDisk.comp, smul_add, smul_smul, add_assoc, mul_assoc]

/-- The identity disk is a left unit. -/
theorem one_comp (d : LittleDisk E) : one.comp d = d := by
  ext <;> simp only [LittleDisk.comp, one, one_mul, one_smul, add_zero]

/-- The identity disk is a right unit. -/
theorem comp_one (d : LittleDisk E) : d.comp one = d := by
  ext <;> simp only [LittleDisk.comp, one, mul_one, smul_zero, zero_add]

/-- The image of a composite `d ∘ e` lies in the image of `d`. -/
theorem closedBall_comp_subset (d e : LittleDisk E) :
    closedBall (d.comp e).centre (d.comp e).radius ⊆ closedBall d.centre d.radius := by
  rw [← image_closedBall, ← image_closedBall]
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨e.radius • v + e.centre, mapsTo_closedBall e hv, (comp_apply d e v).symm⟩

/-- The interior of the image of a composite `d ∘ e` lies in the interior of the image of `d`. -/
theorem ball_comp_subset (d e : LittleDisk E) :
    ball (d.comp e).centre (d.comp e).radius ⊆ ball d.centre d.radius := by
  rw [← interior_closedBall _ (d.comp e).radius_pos.ne', ← interior_closedBall _ d.radius_pos.ne']
  exact interior_mono (closedBall_comp_subset d e)

/-- Composing with a disk on the left keeps two disks apart. -/
theorem apart_comp_left (D e e' : LittleDisk E) (h : e.Apart e') :
    (D.comp e).Apart (D.comp e') := by
  simp only [LittleDisk.apart_iff, LittleDisk.comp] at h ⊢
  rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg D.radius_pos.le]
  nlinarith [D.radius_pos]

/-- Disks inside two disks that are apart are apart. -/
theorem apart_comp_comp (D D' e e' : LittleDisk E) (h : D.Apart D') :
    (D.comp e).Apart (D'.comp e') := by
  exact h.mono (ball_comp_subset D e) (ball_comp_subset D' e')

/-- Composition is continuous in the topology of the parameters. -/
theorem continuous_comp :
    Continuous fun p : LittleDisk E × LittleDisk E ↦ p.1.comp p.2 := by
  have hrc : Continuous fun d : LittleDisk E ↦ (d.radius, d.centre) := continuous_induced_dom
  have h1 := hrc.comp (continuous_fst (X := LittleDisk E) (Y := LittleDisk E))
  have h2 := hrc.comp (continuous_snd (X := LittleDisk E) (Y := LittleDisk E))
  exact continuous_induced_rng.2 (((continuous_fst.comp h1).mul (continuous_fst.comp h2)).prodMk
    (((continuous_fst.comp h1).smul (continuous_snd.comp h2)).add (continuous_snd.comp h1)))

end Comp


section Real

/-- The little disk `v ↦ a v + b` of the interval `[-1, 1]`. -/
def diskR (a b : ℝ) (ha : 0 < a) (h : a + |b| ≤ 1) : LittleDisk ℝ :=
  ⟨a, b, ha, by rwa [Real.norm_eq_abs], fun h ↦ absurd h (not_subsingleton ℝ)⟩

/-- The disk `(1/4, 1/2)`, with image `[1/4, 3/4]`. -/
def dQ : LittleDisk ℝ :=
  diskR (1 / 4) (1 / 2) (by norm_num) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num)

/-- The disk `(1/4, −1/2)`, with image `[−3/4, −1/4]`. -/
def dQ' : LittleDisk ℝ :=
  diskR (1 / 4) (-1 / 2) (by norm_num)
    (by rw [abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]; norm_num)

/-- The disk `(1/2, 1/4)`, with image `[−1/4, 3/4]`. -/
def dH : LittleDisk ℝ :=
  diskR (1 / 2) (1 / 4) (by norm_num) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num)

/-- The disk `(1/4, −1/4)`, with image `[−1/2, 0]`. -/
def dH' : LittleDisk ℝ :=
  diskR (1 / 4) (-1 / 4) (by norm_num)
    (by rw [abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)]; norm_num)

/-- The disk `(1/2, 1/2)`, with image `[0, 1]`. -/
def dT : LittleDisk ℝ :=
  diskR (1 / 2) (1 / 2) (by norm_num) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num)

/-- The disk `(1/2, −1/2)`, with image `[−1, 0]`. -/
def dT' : LittleDisk ℝ :=
  diskR (1 / 2) (-1 / 2) (by norm_num)
    (by rw [abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]; norm_num)

/-- The identity `v ↦ v` is a little disk of the interval. -/
theorem exists_littleDisk_one : ∃ d : LittleDisk ℝ, d.radius = 1 ∧ d.centre = 0 :=
  ⟨one, rfl, rfl⟩

/-- `v ↦ v/2 + 3/4` is not a little disk: it takes `1` to `5/4`. -/
theorem not_exists_littleDisk_half_three_quarters :
    ¬ ∃ d : LittleDisk ℝ, d.radius = 1 / 2 ∧ d.centre = 3 / 4 := by
  rintro ⟨d, h1, h2⟩
  have h := d.radius_add_norm_le
  rw [h1, h2, Real.norm_of_nonneg (by norm_num)] at h
  norm_num at h

/-- `v ↦ v + 1` is not a little disk, although `a ≤ 1` and `|b| ≤ 1`. -/
theorem not_exists_littleDisk_one_one : ¬ ∃ d : LittleDisk ℝ, d.radius = 1 ∧ d.centre = 1 := by
  rintro ⟨d, h1, h2⟩
  have h := d.radius_add_norm_le
  rw [h1, h2, norm_one] at h
  norm_num at h

/-- The map of a little disk of the interval is injective: the radius does not vanish. -/
theorem injective_apply_real :
    ∀ d : LittleDisk ℝ, Injective fun v : ℝ ↦ d.radius * v + d.centre :=
  fun d ↦ injective_apply d

/-- A little disk of the interval `[-1, 1]` maps it into itself. -/
theorem mapsTo_Icc_real :
    ∀ d : LittleDisk ℝ, MapsTo (fun v : ℝ ↦ d.radius * v + d.centre) (Icc (-1) 1) (Icc (-1) 1) := by
  intro d
  have h := mapsTo_closedBall d
  rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at h

/-- The image of the interval `[-1, 1]` under a little disk `(a, b)` is `[b - a, b + a]`. -/
theorem image_Icc_real (d : LittleDisk ℝ) :
    (fun v : ℝ ↦ d.radius * v + d.centre) '' Icc (-1) 1 =
      Icc (d.centre - d.radius) (d.centre + d.radius) := by
  have h := image_closedBall d
  rwa [Real.closedBall_eq_Icc, Real.closedBall_eq_Icc, zero_sub, zero_add] at h

/-- The disks with images `[1/4, 3/4]` and `[−3/4, −1/4]` are apart. -/
theorem apart_dQ_dQ' : dQ.Apart dQ' := by
  refine (LittleDisk.apart_iff _ _).2 ?_
  show 1 / 4 + 1 / 4 ≤ ‖(1 / 2 : ℝ) - -1 / 2‖
  norm_num

/-- Tangent disks are apart: the images `[0, 1]` and `[−1, 0]` meet in the point `0` only. -/
theorem apart_dT_dT' : dT.Apart dT' := by
  refine (LittleDisk.apart_iff _ _).2 ?_
  show 1 / 2 + 1 / 2 ≤ ‖(1 / 2 : ℝ) - -1 / 2‖
  norm_num

/-- The images of the tangent disks do meet. -/
theorem zero_mem_inter_dT_dT' :
    (0 : ℝ) ∈ closedBall dT.centre dT.radius ∩ closedBall dT'.centre dT'.radius := by
  constructor <;>
  · rw [Real.closedBall_eq_Icc]
    simp only [dT, dT', diskR]
    constructor <;> norm_num

/-- The disks with images `[−1/4, 3/4]` and `[−1/2, 0]` overlap, although neither centre lies in
the other disk. -/
theorem not_apart_dH_dH' : ¬ dH.Apart dH' := by
  rw [LittleDisk.apart_iff]
  show ¬ 1 / 2 + 1 / 4 ≤ ‖(1 / 4 : ℝ) - -1 / 4‖
  rw [show (1 / 4 : ℝ) - -1 / 4 = 1 / 2 by norm_num, Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- `(1/2, 1/4) ∘ (1/4, 1/2) = (1/8, 1/2)`: the map `v ↦ (v/4 + 1/2)/2 + 1/4`. -/
theorem comp_dH_dQ : (dH.comp dQ).radius = 1 / 8 ∧ (dH.comp dQ).centre = 1 / 2 := by
  constructor <;>
  · simp only [LittleDisk.comp, dH, dQ, diskR, smul_eq_mul]; norm_num

/-- `(1/4, 1/2) ∘ (1/2, 1/4) = (1/8, 9/16)`: the map `v ↦ (v/2 + 1/4)/4 + 1/2`. -/
theorem comp_dQ_dH : (dQ.comp dH).radius = 1 / 8 ∧ (dQ.comp dH).centre = 9 / 16 := by
  constructor <;>
  · simp only [LittleDisk.comp, dH, dQ, diskR, smul_eq_mul]; norm_num

/-- Composition of little disks is not commutative. -/
theorem comp_ne_comm : dH.comp dQ ≠ dQ.comp dH := by
  intro h
  have h1 := congrArg LittleDisk.centre h
  rw [comp_dH_dQ.2, comp_dQ_dH.2] at h1
  norm_num at h1

end Real

end Operad.LittleDiskSanity

end
