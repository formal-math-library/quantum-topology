/-
State surfaces with vertical walls under the state circles.
-/
import Canon.Knot.StateSurface.Proofs.Model.Discs

/-!
# Cans under the state circles

Under each state circle stands the vertical wall down to the height `-3ε`, closed by the graph of
`-(3ε + depth)` over the inside.  For `δ < ε` the bands of height `δ` are above the floors and meet
the walls in the corner segments only, so walls, floors and bands are an all-`A` state surface.
Off the floors the surface is vertical beside the bands, which no lowness of `δ` is needed for.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.canHomeo`: the flat disc bent into a can.
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.canSurface`: the cans and the bands.
* `SkeinStructure.StateSurface.BoxSystem.sectionPoint`: the coordinates `(p, ζ)` over a box, in
  which the band is `-1 ≤ ζ ≤ 1` with the undercrossing arc at `ζ = -1`.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.mem_canSurface_iff`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.isAllAStateSurface_canSurface`
-/

open Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- The profile is at most one. -/
theorem profile_le_one (u : ℝ) : profile u ≤ 1 := by
  rcases le_or_gt (1 - u ^ 2) 0 with h | h
  · rw [profile, expNegInvGlue.zero_of_nonpos h]
    exact zero_le_one
  · rw [profile, expNegInvGlue, if_neg h.not_ge]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 h.le))

/-- The height of the band of height `δ` over the section `s` is between `-δ` and `δ`. -/
theorem abs_band_height_le {δ s u : ℝ} (hδ : 0 < δ) (hu : u ∈ Icc (0 : ℝ) 1) :
    |(1 - u) * (δ * profile s) + u * -(δ * profile (-s))| ≤ δ := by
  rw [profile_neg, show (1 - u) * (δ * profile s) + u * -(δ * profile s) =
    (1 - 2 * u) * (δ * profile s) by ring, abs_mul, abs_of_nonneg (mul_nonneg hδ.le
    (profile_nonneg s))]
  refine (mul_le_mul (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (mul_le_of_le_one_right hδ.le (profile_le_one s)) (mul_nonneg hδ.le (profile_nonneg s))
    zero_le_one).trans_eq (one_mul δ)

/-- The flat unit disc bent into a can of height `3ε`: first into the bowl with floor at `-3ε`
over the disc of radius a half, then widened level by level until its side is vertical. -/
def canModel {ε : ℝ} (hε : 0 < ε) : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun p :=
    (((1 / (1 + max (-3 * ε) (min 0 (p.2 - 3 * ε * max 0 (min 1 (2 - 2 * ‖p.1‖)))) / (6 * ε)) :
      ℝ) : ℂ) * p.1, p.2 - 3 * ε * max 0 (min 1 (2 - 2 * ‖p.1‖)))
  invFun p :=
    (((1 + max (-3 * ε) (min 0 p.2) / (6 * ε) : ℝ) : ℂ) * p.1,
      p.2 + 3 * ε * max 0 (min 1 (2 - 2 *
        ‖((1 + max (-3 * ε) (min 0 p.2) / (6 * ε) : ℝ) : ℂ) * p.1‖)))
  left_inv p := by
    have hne : ∀ z, (1 + max (-3 * ε) (min 0 z) / (6 * ε) : ℝ) ≠ 0 := fun z => by
      have := div_le_div_of_nonneg_right (le_max_left (-3 * ε) (min 0 z))
        (by positivity : 0 ≤ 6 * ε)
      rw [show -3 * ε / (6 * ε) = -1 / 2 by field_simp; ring] at this
      linarith
    simp only [← mul_assoc, ← Complex.ofReal_mul, mul_one_div, div_self (hne _),
      Complex.ofReal_one, one_mul, sub_add_cancel]
  right_inv p := by
    have hne : ∀ z, (1 + max (-3 * ε) (min 0 z) / (6 * ε) : ℝ) ≠ 0 := fun z => by
      have := div_le_div_of_nonneg_right (le_max_left (-3 * ε) (min 0 z))
        (by positivity : 0 ≤ 6 * ε)
      rw [show -3 * ε / (6 * ε) = -1 / 2 by field_simp; ring] at this
      linarith
    simp only [add_sub_cancel_right, ← mul_assoc, ← Complex.ofReal_mul, one_div,
      inv_mul_cancel₀ (hne _), Complex.ofReal_one, one_mul]
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.mul (Complex.continuous_ofReal.comp
      (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)) continuous_fst) (by fun_prop)
    have := div_le_div_of_nonneg_right (le_max_left (-3 * ε)
      (min 0 (p.2 - 3 * ε * max 0 (min 1 (2 - 2 * ‖p.1‖))))) (by positivity : 0 ≤ 6 * ε)
    rw [show -3 * ε / (6 * ε) = -1 / 2 by field_simp; ring] at this
    linarith
  continuous_invFun := by fun_prop

/-- The bent disc has the bottom and the side of the can. -/
theorem image_canModel {ε : ℝ} (hε : 0 < ε) :
    canModel hε '' (closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ)) =
      (closedBall (0 : ℂ) 1 ×ˢ ({-3 * ε} : Set ℝ)) ∪
        (sphere (0 : ℂ) 1 ×ˢ Icc (-3 * ε) 0) := by
  ext ⟨w, z⟩
  constructor
  · rintro ⟨⟨v, _⟩, ⟨hv, rfl : _ = (0 : ℝ)⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    rw [mem_closedBall_zero_iff] at hv
    rcases le_total ‖v‖ (1 / 2) with h | h
    · left
      simp only [canModel, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
      rw [min_eq_left (show (1 : ℝ) ≤ 2 - 2 * ‖v‖ by linarith), max_eq_right zero_le_one,
        min_eq_right (show (0 : ℝ) - 3 * ε * 1 ≤ 0 by linarith),
        max_eq_right (show -3 * ε ≤ 0 - 3 * ε * 1 by linarith),
        show (0 : ℝ) - 3 * ε * 1 = -3 * ε by ring,
        show 1 / (1 + -3 * ε / (6 * ε)) = (2 : ℝ) by field_simp; ring]
      refine ⟨mem_closedBall_zero_iff.2 ?_, rfl⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg two_pos.le]
      linarith
    · right
      simp only [canModel, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
      rw [min_eq_right (show 2 - 2 * ‖v‖ ≤ 1 by linarith),
        max_eq_right (show 0 ≤ 2 - 2 * ‖v‖ by linarith),
        min_eq_right (show (0 : ℝ) - 3 * ε * (2 - 2 * ‖v‖) ≤ 0 by nlinarith),
        max_eq_right (show -3 * ε ≤ 0 - 3 * ε * (2 - 2 * ‖v‖) by nlinarith),
        show 1 / (1 + (0 - 3 * ε * (2 - 2 * ‖v‖)) / (6 * ε)) = 1 / ‖v‖ by
          congr 1
          field_simp
          ring]
      refine ⟨mem_sphere_zero_iff_norm.2 ?_, by nlinarith, by nlinarith⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div,
        inv_mul_cancel₀ (by linarith)]
  · intro h
    refine ⟨(canModel hε).symm (w, z), ?_, (canModel hε).apply_symm_apply _⟩
    simp only [canModel, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk, mem_prod,
      mem_closedBall_zero_iff, mem_singleton_iff]
    rcases h with ⟨hw, rfl : z = _⟩ | ⟨hw, hz⟩
    · rw [mem_closedBall_zero_iff] at hw
      rw [min_eq_right (show -3 * ε ≤ 0 by linarith), max_self,
        show 1 + -3 * ε / (6 * ε) = (1 / 2 : ℝ) by field_simp; ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        min_eq_left (by linarith), max_eq_right zero_le_one]
      exact ⟨by linarith, by ring⟩
    · rw [mem_sphere_zero_iff_norm] at hw
      have h6 : -1 / 2 ≤ z / (6 * ε) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hz.1]
      have h6' : z / (6 * ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz.2 (by positivity)
      rw [min_eq_right hz.2, max_eq_right hz.1, norm_mul, Complex.norm_real, hw, mul_one,
        Real.norm_of_nonneg (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]
      exact ⟨by linarith, by field_simp; ring⟩

variable {n : ℕ}

namespace BoxSystem

variable {D : PlaneDiagram n} (X : BoxSystem D)

/-- The point with the coordinates `(p, ζ)` over a box: in the section `u - v = p` the band runs
from `ζ = -1` on the undercrossing arc to `ζ = 1` on the overcrossing arc. -/
def sectionPoint (δ : ℝ) (x : D.crossings) (p : ℝ) (ζ : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  lift (X.box x ((p + (ζ * ⟨p, δ * profile p⟩).re) / 2, ((ζ * ⟨p, δ * profile p⟩).re - p) / 2))
    (ζ * ⟨p, δ * profile p⟩).im

namespace StateDiscs

variable {X} (S : X.StateDiscs) {δ ε : ℝ}

/-- The flat disc of the model bent into the can under a state circle. -/
def canHomeo (hε : 0 < ε) (j : Fin S.count) : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  (canModel hε).trans <|
    ({  toFun := fun p => (S.param j p.1, p.2 - S.depth j (S.param j p.1))
        invFun := fun p => ((S.param j).symm p.1, p.2 + S.depth j p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        continuous_toFun := ((S.param j).continuous.comp continuous_fst).prodMk
          (continuous_snd.sub
            ((S.continuous_depth j).comp ((S.param j).continuous.comp continuous_fst)))
        continuous_invFun := ((S.param j).symm.continuous.comp continuous_fst).prodMk
          (continuous_snd.add ((S.continuous_depth j).comp continuous_fst)) } :
      ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ).trans liftHomeo

/-- The cans of height `3ε` and the bands of height `δ`. -/
def canSurface (δ : ℝ) (hε : 0 < ε) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ j, Set.range fun z : closedBall (0 : ℂ) 1 => S.canHomeo hε j ((z : ℂ), 0)) ∪
    ⋃ x, band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s))

/-- A can is its wall and its floor. -/
theorem mem_range_can_iff (hε : 0 < ε) (j : Fin S.count) {q : EuclideanSpace ℝ (Fin 2)} {z : ℝ} :
    lift q z ∈ (Set.range fun w : closedBall (0 : ℂ) 1 => S.canHomeo hε j ((w : ℂ), 0)) ↔
      (q ∈ S.circle j ∧ z ∈ Icc (-3 * ε) 0) ∨
        (q ∈ S.disc j ∧ z = -(3 * ε + S.depth j q)) := by
  have hset : (Set.range fun w : closedBall (0 : ℂ) 1 => S.canHomeo hε j ((w : ℂ), 0)) =
      S.canHomeo hε j '' (closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ)) := by
    ext
    simp
  rw [hset, show (S.canHomeo hε j : ℂ × ℝ → _) =
    (fun p : ℂ × ℝ => lift (S.param j p.1) (p.2 - S.depth j (S.param j p.1))) ∘ canModel hε
      from rfl,
    image_comp, image_canModel]
  simp only [mem_image, mem_union, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨⟨w, a⟩, h, he⟩
    obtain ⟨rfl, rfl⟩ := lift_inj.1 he
    rcases h with ⟨hw, rfl : a = _⟩ | ⟨hw, ha⟩
    · exact Or.inr ⟨⟨w, hw, rfl⟩, by ring⟩
    · refine Or.inl ⟨⟨w, hw, rfl⟩, ?_⟩
      rwa [S.depth_eq_zero (mem_image_of_mem (S.param j) hw), sub_zero]
  · rintro (⟨⟨w, hw, rfl⟩, hz⟩ | ⟨⟨w, hw, rfl⟩, rfl⟩)
    · exact ⟨(w, z), Or.inr ⟨hw, hz⟩, by
        rw [S.depth_eq_zero (mem_image_of_mem (S.param j) hw), sub_zero]⟩
    · exact ⟨(w, -3 * ε), Or.inl ⟨hw, rfl⟩, by congr 1; ring⟩

/-- The points of the surface of cans. -/
theorem mem_canSurface_iff (hε : 0 < ε) {q : EuclideanSpace ℝ (Fin 2)} {z : ℝ} :
    lift q z ∈ S.canSurface δ hε ↔
      (q ∈ X.stateCurves ∧ z ∈ Icc (-3 * ε) 0) ∨
        (∃ j, q ∈ S.disc j ∧ z = -(3 * ε + S.depth j q)) ∨
        ∃ x, lift q z ∈ band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) := by
  simp only [canSurface, mem_union, mem_iUnion, S.mem_range_can_iff, exists_or, ← S.iUnion_eq,
    StateDiscs.circle]
  constructor
  · rintro ((⟨j, hq, hz⟩ | h) | h)
    exacts [Or.inl ⟨⟨j, hq⟩, hz⟩, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  · rintro (⟨⟨j, hq⟩, hz⟩ | h | h)
    exacts [Or.inl (Or.inl ⟨j, hq, hz⟩), Or.inl (Or.inr h), Or.inr h]

/-- The surface of cans is compact. -/
theorem isCompact_canSurface (hε : 0 < ε) : IsCompact (S.canSurface δ hε) := by
  refine (isCompact_iUnion fun j => ?_).union (isCompact_iUnion fun x => ?_)
  · exact isCompact_range ((S.canHomeo hε j).continuous.comp
      (continuous_subtype_val.prodMk continuous_const))
  · have hb : band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) =
        (fun w : ℝ × ℝ => liftHomeo (X.box x ((1 - w.2) * w.1, -(w.2 * w.1)),
          (1 - w.2) * (δ * profile w.1) + w.2 * -(δ * profile (-w.1)))) ''
            (Icc (-1) 1 ×ˢ Icc 0 1) := by
      ext p
      constructor
      · rintro ⟨s, hs, u, hu, rfl⟩
        exact ⟨(s, u), ⟨hs, hu⟩, rfl⟩
      · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
        exact ⟨s, hs, u, hu, rfl⟩
    rw [hb]
    have := contDiff_profile.continuous
    exact (isCompact_Icc.prod isCompact_Icc).image (liftHomeo.continuous.comp
      (((X.continuous_box x).comp (by fun_prop)).prodMk (by fun_prop)))

/-- In a box, over the part on or inside the corner segments, a state circle passes only on
them. -/
theorem abs_add_abs_eq_one_of_mem (x : D.crossings) {p : ℝ × ℝ} (hp : |p.1| + |p.2| ≤ 1)
    (h : X.box x p ∈ X.stateCurves) : |p.1| + |p.2| = 1 := by
  have ha : |p.1| ≤ 1 := by linarith [abs_nonneg p.2]
  have hb : |p.2| ≤ 1 := by linarith [abs_nonneg p.1]
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hw : p ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 :=
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have key : ∀ σ τ, (σ = 1 ∨ σ = -1) → τ ∈ Ioo (-1 : ℝ) 2 →
      X.box x (cornerPath σ τ) = X.box x p → |p.1| + |p.2| = 1 := fun σ τ hσ hτ he => by
    have hq := X.injOn_box x (cornerPath_mem_wide hσ (Ioo_subset_Icc_self hτ))
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hw) he
    subst hq
    exact le_antisymm hp (one_le_cornerPath hσ)
  rcases X.stateCurves_subset x h with (⟨τ, hτ, he⟩ | ⟨τ, hτ, he⟩) | ho
  · exact key 1 τ (Or.inl rfl) hτ he
  · exact key (-1) τ (Or.inr rfl) hτ he
  · exact absurd ho (X.disjoint_otherPart hw)

/-- The boxes and cans have the properties of the boxes and discs of an all-`A` state surface. -/
theorem canSurface_spec (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ < ε)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsProjectionOf L)
    (hflat : ∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0) :
    (Pairwise fun x y : D.crossings => Disjoint (X.box x '' square) (X.box y '' square)) ∧
      (∀ p ∈ L.carrier, (∀ x, vertProj p ∉ X.box x '' square) → p 2 = 0) ∧
      (∀ j, IsEmbedding fun w : closedBall (0 : ℂ) 1 => S.canHomeo hε j ((w : ℂ), 0)) ∧
      (Pairwise fun j k => Disjoint
        (range fun w : closedBall (0 : ℂ) 1 => S.canHomeo hε j ((w : ℂ), 0))
        (range fun w : closedBall (0 : ℂ) 1 => S.canHomeo hε k ((w : ℂ), 0))) ∧
      (∀ j (w : closedBall (0 : ℂ) 1), S.canHomeo hε j ((w : ℂ), 0) 2 ≤ 0 ∧
        (S.canHomeo hε j ((w : ℂ), 0) 2 = 0 ↔ ‖(w : ℂ)‖ = 1)) ∧
      (⋃ j, (fun w : closedBall (0 : ℂ) 1 => S.canHomeo hε j ((w : ℂ), 0)) ''
          {z | ‖(z : ℂ)‖ = 1}) = (fun q => lift q 0) '' X.stateCurves ∧
      ∀ j x, (range fun w : closedBall (0 : ℂ) 1 => S.canHomeo hε j ((w : ℂ), 0)) ∩
          band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) ⊆
        (fun q => lift q 0) '' (X.box x '' cornerSegments) := by
  have hlift : ∀ p : EuclideanSpace ℝ (Fin 3), ∃ q z, p = lift q z := fun p =>
    ⟨_, _, (liftHomeo.apply_symm_apply p).symm⟩
  have hcan : ∀ j (w : closedBall (0 : ℂ) 1), ∀ q z,
      S.canHomeo hε j ((w : ℂ), 0) = lift q z →
        (q ∈ S.circle j ∧ z ∈ Icc (-3 * ε) 0) ∨ (q ∈ S.disc j ∧ z = -(3 * ε + S.depth j q)) :=
    fun j w q z h => (S.mem_range_can_iff hε j).1 ⟨w, h⟩
  refine ⟨fun x y hxy => (X.disjoint_box hxy).mono (image_mono square_subset_wide)
      (image_mono square_subset_wide), fun p hp hout => ?_, fun j => ?_,
    fun j k hjk => disjoint_left.2 ?_, fun j w => ?_, ?_, fun j x => ?_⟩
  · obtain ⟨i, r, rfl⟩ := mem_iUnion.1 hp
    rw [← hL.1 i r] at hout
    rw [hflat i r hout]
    simp [lift]
  · exact ((S.canHomeo hε j).continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).isClosedEmbedding
      (fun a b h => Subtype.ext (congrArg Prod.fst ((S.canHomeo hε j).injective h))) |>.isEmbedding
  · rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    obtain ⟨q, z, hqz⟩ := hlift (S.canHomeo hε j ((v : ℂ), 0))
    -- two cans with a common point
    have h1 := hcan j v q z hqz
    have h2 := hcan k w q z (hw.trans hqz)
    have hd : ∀ {l}, q ∈ S.circle l → q ∈ S.disc l := fun h => S.circle_subset_disc _ h
    rcases h1 with ⟨hq, hz⟩ | ⟨hq, hz⟩ <;> rcases h2 with ⟨hq', hz'⟩ | ⟨hq', hz'⟩
    · exact disjoint_left.1 (S.disjoint hjk) hq hq'
    · rcases eq_or_lt_of_le (S.depth_nonneg k q) with h0 | h0
      · have : q ∈ S.circle k := ((S.disc_eq k ▸ hq').resolve_left
          fun hc => (S.depth_pos hc).ne h0)
        exact disjoint_left.1 (S.disjoint hjk) hq this
      · linarith [hz.1]
    · rcases eq_or_lt_of_le (S.depth_nonneg j q) with h0 | h0
      · have : q ∈ S.circle j := ((S.disc_eq j ▸ hq).resolve_left
          fun hc => (S.depth_pos hc).ne h0)
        exact disjoint_left.1 (S.disjoint hjk) this hq'
      · linarith [hz'.1]
    · rcases S.nested_or_disjoint hjk with h | h | h
      · linarith [S.depth_lt h hq']
      · linarith [S.depth_lt h hq]
      · exact disjoint_left.1 h hq hq'
  · obtain ⟨q, z, hqz⟩ := hlift (S.canHomeo hε j ((w : ℂ), 0))
    have hz : S.canHomeo hε j ((w : ℂ), 0) 2 = z := by rw [hqz]; simp [lift]
    have hform : S.canHomeo hε j ((w : ℂ), 0) 2 =
        (canModel hε ((w : ℂ), 0)).2 - S.depth j (S.param j (canModel hε ((w : ℂ), 0)).1) := by
      simp [canHomeo, liftHomeo, lift]
    have h2 : (canModel hε ((w : ℂ), 0)).2 = -(3 * ε * max 0 (min 1 (2 - 2 * ‖(w : ℂ)‖))) := by
      simp [canModel]
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · rw [hz]
      rcases hcan j w q z hqz with ⟨-, hz'⟩ | ⟨-, hz'⟩
      · exact hz'.2
      · linarith [S.depth_nonneg j q]
    · rw [hform, h2] at h
      by_contra hne
      have hlt : ‖(w : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 w.2) hne
      have : 0 < max 0 (min 1 (2 - 2 * ‖(w : ℂ)‖)) :=
        lt_max_iff.2 (Or.inr (lt_min one_pos (by linarith)))
      nlinarith [S.depth_nonneg j (S.param j (canModel hε ((w : ℂ), 0)).1), mul_pos hε this]
    · have hc : (canModel hε ((w : ℂ), 0)).1 = (w : ℂ) := by
        simp [canModel, h, hε.le]
      rw [hform, h2, hc, S.depth_eq_zero ⟨w, mem_sphere_zero_iff_norm.2 h, rfl⟩, h]
      norm_num
  · rw [← S.iUnion_eq, image_iUnion]
    refine iUnion_congr fun j => ?_
    have hrim : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 →
        S.canHomeo hε j ((w : ℂ), 0) = lift (S.param j w) 0 := fun w h => by
      have hc : canModel hε ((w : ℂ), 0) = ((w : ℂ), 0) := by simp [canModel, h, hε.le]
      simp [canHomeo, hc, liftHomeo, S.depth_eq_zero (j := j)
        ⟨(w : ℂ), mem_sphere_zero_iff_norm.2 h, rfl⟩]
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩, (hrim w hw).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨⟨w, sphere_subset_closedBall hw⟩, mem_sphere_zero_iff_norm.1 hw,
        hrim _ (mem_sphere_zero_iff_norm.1 hw)⟩
  · rintro p ⟨⟨w, hw⟩, s, hs, u, hu, rfl⟩
    have habs : |(1 - u) * s| + |-(u * s)| = |s| := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2), abs_of_nonneg hu.1]
      ring
    have hh := abs_le.1 (abs_band_height_le (s := s) hδ hu)
    rcases hcan j w _ _ hw with ⟨hq, hz⟩ | ⟨hq, hz⟩
    · have h1 := abs_add_abs_eq_one_of_mem x (p := ((1 - u) * s, -(u * s)))
        (habs.trans_le (abs_le.2 hs)) (S.circle_subset j hq)
      rw [habs] at h1
      refine ⟨_, ⟨_, ⟨s, u, eq_or_eq_neg_of_abs_eq h1, hu, rfl⟩, rfl⟩, lift_inj.2 ⟨rfl, ?_⟩⟩
      simp [profile_neg, profile_eq_zero h1.ge]
    · linarith [S.depth_nonneg j (X.box x ((1 - u) * s, -(u * s))), hh.1]

/-- **Cans and bands are an all-`A` state surface.** -/
theorem isAllAStateSurface_canSurface (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ < ε)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsProjectionOf L)
    (hflat : ∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0)
    (hbox : ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) (fun s => δ * profile s)
      (fun s => -(δ * profile s))) :
    D.IsAllAStateSurface L (S.canSurface δ hε) := by
  obtain ⟨hdisj, hflat', hemb, hdd, hheight, hrim, hband⟩ :=
    S.canSurface_spec hε hδ hδε hL hflat
  exact ⟨hL, X.box, fun _ s => δ * profile s, fun _ s => -(δ * profile s), hbox, hdisj, hflat',
    S.count, fun j w => S.canHomeo hε j ((w : ℂ), 0), hemb,
    fun j => ⟨S.canHomeo hε j, (S.canHomeo hε j).isOpenEmbedding, fun w => rfl⟩,
    hdd, hheight, hrim, hband, rfl⟩

end StateDiscs

end BoxSystem

end SkeinStructure.StateSurface

end
