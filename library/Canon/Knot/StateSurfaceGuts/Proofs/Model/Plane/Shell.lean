/-
The white discs of all the faces, the unbounded one bent round the box.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.LevelsApart
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Pockets.Label
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Straight
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.System

/-!
# The levels of the white discs as discs

A face is one side of a Jordan curve, so over its closure a level is a disc; the level of the
unbounded face leaves the horizontal plane at the radius `R + s`, goes down the side of the box
and across its bottom, whose centre is the point at infinity.  Read through the straightened
collars these discs are one continuous injective map of the level and the disc.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.faceDisc`: the levels as discs.
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.IsDeep`: a radius with room for the caps.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsFace.continuousOn_faceDisc`
* `SkeinStructure.StateSurface.BoxSystem.IsFace.injOn_faceDisc`
* `SkeinStructure.StateSurface.BoxSystem.IsFace.image_faceDisc`
* `SkeinStructure.StateSurface.BoxSystem.IsFace.faceDisc_ne`
-/

open Real Set Metric Filter Topology

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

/-- A level is between the floor of its box and the plane. -/
theorem floor_mem {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    floor (2 + s) ∈ Ioo (-(3 / 2) : ℝ) (-(3 / 4)) := by
  refine ⟨?_, floor_lt hs⟩
  simp only [floor, speed, abs_of_pos (by linarith [hs.1] : 0 < 2 + s)]
  linarith [hs.1]

end SkeinStructure.Guts.BoxLeaf

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n}

/-- `R` is beyond the state discs and under their caps. -/
def StateDiscs.IsDeep {X : BoxSystem D} (S : X.StateDiscs) (R : ℝ) : Prop :=
  ∀ j, ∀ q ∈ S.disc j, ‖q‖ + 1 ≤ R ∧ 4 + S.depth j q ≤ R

/-- There is depth for every large `R`. -/
theorem StateDiscs.exists_isDeep {X : BoxSystem D} (S : X.StateDiscs) :
    ∃ R₀, ∀ R ≥ R₀, S.IsDeep R := by
  obtain ⟨a, ha⟩ := (isCompact_iUnion fun j => (S.isCompact_disc j).image
    continuous_norm).bddAbove
  obtain ⟨b, hb⟩ := (isCompact_iUnion fun j => (S.isCompact_disc j).image
    (S.continuous_depth j)).bddAbove
  refine ⟨max (a + 1) (b + 4), fun R hR j q hq => ?_⟩
  have h1 := ha (mem_iUnion.2 ⟨j, mem_image_of_mem _ hq⟩)
  have h2 := hb (mem_iUnion.2 ⟨j, mem_image_of_mem _ hq⟩)
  simp only [ge_iff_le, max_le_iff] at hR
  exact ⟨by linarith, by linarith⟩

/-- Down the side of the box of size `a` from the height `h` and across its bottom. -/
def bendDown (a h : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  lift ((a / (‖q‖ * max 1 (‖q‖ - a))) • q) (h - min 1 (‖q‖ - a) * (h + a))

/-- The disc coordinates of a side of the circle. -/
def sideParam (b : Bool) (z : ℂ) : ℂ :=
  if b then z else ((starRingEnd ℂ) z)⁻¹

variable (X : BoxSystem D)

/-- The straightened levels, bent down outside the radius `R + s`. -/
def shellMap (K : Set (EuclideanSpace ℝ (Fin 2))) (r R : ℝ)
    (y : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  if ‖y.2‖ ≤ R + y.1 then X.levelMap K r y.1 (X.straighten K y.1 y.2)
  else bendDown (R + y.1) (SkeinStructure.Guts.BoxLeaf.floor (2 + y.1)) y.2

/-- The level `y.1` over a side of a Jordan curve as a disc. -/
def faceDisc (K : Set (EuclideanSpace ℝ (Fin 2))) (H : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2)) (b : Bool)
    (r R : ℝ) (y : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  if b = false ∧ y.2 = 0 then lift 0 (-(R + y.1))
  else X.shellMap K r R (y.1, H (sideParam b y.2))

variable {X}

section Bend

variable {a h : ℝ} {q q' : EuclideanSpace ℝ (Fin 2)}

/-- The radius of the foot of a bent point. -/
theorem norm_bendDown_foot (ha : 0 < a) (hq : a < ‖q‖) :
    ‖(a / (‖q‖ * max 1 (‖q‖ - a))) • q‖ = a / max 1 (‖q‖ - a) := by
  have hn : 0 < ‖q‖ := ha.trans hq
  have hm : (0 : ℝ) < max 1 (‖q‖ - a) := lt_max_of_lt_left one_pos
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha (mul_pos hn hm))]
  field_simp

/-- Bending down is injective outside the box. -/
theorem bendDown_inj (ha : 0 < a) (hah : 0 < h + a) (hq : a < ‖q‖) (hq' : a < ‖q'‖)
    (e : bendDown a h q = bendDown a h q') : q = q' := by
  obtain ⟨e1, e2⟩ := lift_inj.1 e
  have hm : ∀ u : ℝ, (0 : ℝ) < max 1 u := fun u => lt_max_of_lt_left one_pos
  have hmax : max 1 (‖q‖ - a) = max 1 (‖q'‖ - a) := by
    have h1 := congrArg norm e1
    rw [norm_bendDown_foot ha hq, norm_bendDown_foot ha hq'] at h1
    field_simp at h1
    linarith
  have hmin : min 1 (‖q‖ - a) = min 1 (‖q'‖ - a) :=
    mul_right_cancel₀ hah.ne' (by linarith)
  have hN : ‖q‖ = ‖q'‖ := by
    have h1 := min_add_max (1 : ℝ) (‖q‖ - a)
    rw [hmin, hmax, min_add_max] at h1
    linarith
  rw [hN] at e1
  exact smul_right_injective _ (div_pos ha (mul_pos (ha.trans hq') (hm _))).ne' e1

/-- Bent points are on the side or the bottom of the box. -/
theorem bendDown_mem (ha : 0 < a) (hah : 0 < h + a) (hq : a < ‖q‖) :
    ∃ p z, bendDown a h q = lift p z ∧ p ≠ 0 ∧
      ((‖p‖ = a ∧ z ∈ Ico (-a) h) ∨ (‖p‖ ≤ a ∧ z = -a)) := by
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [smul_ne_zero_iff]
    exact ⟨(div_pos ha (mul_pos (ha.trans hq) (lt_max_of_lt_left one_pos))).ne',
      fun h0 => by rw [h0, norm_zero] at hq; linarith⟩
  · rw [norm_bendDown_foot ha hq]
    rcases le_or_gt (‖q‖ - a) 1 with h1 | h1
    · refine Or.inl ⟨by rw [max_eq_left h1, div_one], ?_⟩
      rw [min_eq_right h1]
      constructor <;> nlinarith
    · refine Or.inr ⟨div_le_self ha.le (le_max_left _ _), ?_⟩
      rw [min_eq_left h1.le]
      ring

/-- Each point of the side below the top is bent onto. -/
theorem exists_bendDown_side (ha : 0 < a) (hah : 0 < h + a) {p : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hp : ‖p‖ = a) (hz : z ∈ Ico (-a) h) : ∃ q, a < ‖q‖ ∧ bendDown a h q = lift p z := by
  set u := (h - z) / (h + a) with hu
  have hu0 : 0 < u := div_pos (by linarith [hz.2]) hah
  have hu1 : u ≤ 1 := (div_le_one hah).2 (by linarith [hz.1])
  have hn : ‖((a + u) / a) • p‖ = a + u := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hp, div_mul_cancel₀ _ ha.ne']
  refine ⟨((a + u) / a) • p, by rw [hn]; linarith, ?_⟩
  rw [bendDown, hn, add_sub_cancel_left, max_eq_left hu1, min_eq_right hu1, mul_one, smul_smul,
    show a / (a + u) * ((a + u) / a) = 1 by field_simp, one_smul, hu, div_mul_cancel₀ _ hah.ne',
    sub_sub_cancel]

/-- Each point of the bottom but its centre is bent onto. -/
theorem exists_bendDown_bottom (ha : 0 < a) {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ a)
    (hp0 : p ≠ 0) : ∃ q, a < ‖q‖ ∧ bendDown a h q = lift p (-a) := by
  have hn0 : 0 < ‖p‖ := norm_pos_iff.2 hp0
  set u := a / ‖p‖ with hu
  have hu1 : 1 ≤ u := (one_le_div hn0).2 hp
  have hn : ‖((a + u) / ‖p‖) • p‖ = a + u := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hn0.ne']
  refine ⟨((a + u) / ‖p‖) • p, by rw [hn]; linarith, ?_⟩
  rw [bendDown, hn, add_sub_cancel_left, max_eq_right hu1, min_eq_left hu1, one_mul, smul_smul,
    show a / ((a + u) * u) * ((a + u) / ‖p‖) = 1 by rw [hu]; field_simp, one_smul,
    show h - (h + a) = -a by ring]

end Bend

variable {K : Set (EuclideanSpace ℝ (Fin 2))} {H : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2)} {b : Bool}
  {r R s : ℝ} {S : X.StateDiscs}

/-- The graph is in the room. -/
theorem faceGraph_subset_closedBall (hR : S.IsRoom R) :
    X.faceGraph ⊆ closedBall 0 (R - 1) := by
  rintro q (h | h)
  · exact hR.2.1 (S.stateCurves_subset_planeTrace h)
  · obtain ⟨x, ⟨p, t⟩, ⟨hp, -⟩, rfl⟩ := mem_iUnion.1 h
    exact hR.2.2 x (X.stripPlane_mem_box x ((abs_le.2 hp).trans (by norm_num)))

/-- Collars are in the room. -/
theorem norm_le_of_isCollar (hR : S.IsRoom R) {q : EuclideanSpace ℝ (Fin 2)}
    {P : D.crossings × ℝ × ℝ} (h : X.IsCollar K q P) : ‖q‖ ≤ R - 1 := by
  obtain ⟨-, hp, -, rfl⟩ := h
  simpa using hR.2.2 P.1 (X.stripPlane_mem_box P.1 ((abs_le.2 hp).trans (by norm_num)))

/-- The outside of a room is connected. -/
theorem isPreconnected_compl_room (a : ℝ) :
    IsPreconnected (closedBall (0 : EuclideanSpace ℝ (Fin 2)) a)ᶜ := by
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have h := (Jordan.isPreconnected_compl_closedBall 0 a).image e e.continuous.continuousOn
  rwa [image_compl_eq e.bijective, LinearIsometryEquiv.image_closedBall, map_zero] at h

/-- An unbounded face holds all that is outside the room. -/
theorem IsFace.mem_of_lt_norm (hK : X.IsFace K) (hR : S.IsRoom R)
    (hKb : ¬ Bornology.IsBounded K) {q : EuclideanSpace ℝ (Fin 2)} (hq : R - 1 < ‖q‖) : q ∈ K := by
  refine hK.subset_of_meets (isPreconnected_compl_room (R - 1))
    (compl_subset_compl.2 (faceGraph_subset_closedBall hR)) ?_
    (by simpa using hq)
  by_contra hne
  exact hKb ((isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := R - 1)).subset
    fun y hy => by_contra fun hy' => hne ⟨y, hy', hy⟩)

/-- A bounded face is in the room. -/
theorem IsFace.norm_le_of_isBounded (hK : X.IsFace K) (hR : S.IsRoom R)
    (hKb : Bornology.IsBounded K) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ closure K) :
    ‖q‖ ≤ R - 1 := by
  suffices K ⊆ closedBall 0 (R - 1) by
    simpa using (isClosed_closedBall.closure_subset_iff.2 this) hq
  intro y hy
  by_contra hy'
  have hsub := hK.subset_of_meets (isPreconnected_compl_room (R - 1))
    (compl_subset_compl.2 (faceGraph_subset_closedBall hR))
    ⟨y, hy', hy⟩
  refine NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 2))
    ((hKb.union (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := R - 1))).subset
      fun v _ => ?_)
  by_cases hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R - 1)
  exacts [Or.inr hv, Or.inl (hsub hv)]

/-- The move keeps the radius of the box. -/
theorem norm_straighten_le_iff (hR : S.IsRoom R) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin 2)) : ‖X.straighten K s q‖ ≤ R + s ↔ ‖q‖ ≤ R + s := by
  by_cases h : ∃ P, X.IsCollar K q P
  · obtain ⟨⟨x, p, t⟩, hP⟩ := h
    have h1 := norm_le_of_isCollar hR hP
    have h2 := norm_le_of_isCollar hR (isCollar_straighten hs hP)
    exact iff_of_true (by linarith [hs.1]) (by linarith [hs.1])
  · push Not at h
    rw [straighten_of_forall_not h]

/-- A level point is over the room and above the bottom, or horizontal. -/
theorem levelMap_shape (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin 2)) : ∃ p z, X.levelMap K r s q = lift p z ∧ -(3 / 2) < z ∧
      (‖p‖ ≤ R - 1 ∨ (p = q ∧ z = SkeinStructure.Guts.BoxLeaf.floor (2 + s))) := by
  by_cases h : ∃ P, X.IsCollar K q P
  · obtain ⟨⟨x, p, t⟩, hP⟩ := h
    obtain ⟨-, hp, ht, -⟩ := id hP
    rw [X.levelMap_of_isCollar hP]
    refine ⟨_, _, rfl, levelPoint_bounds isHeight_bandProfile hr hs hp ht, Or.inl ?_⟩
    simpa using hR.2.2 x (X.boxPlane_mem_box x
      (by rw [levelPoint_fst]; exact (abs_le.2 hp).trans one_le_two)
      (abs_levelPoint_snd_le hr hs hp ht))
  · push Not at h
    exact ⟨q, _, X.levelMap_of_forall_not h, (floor_mem hs).1, Or.inr ⟨rfl, rfl⟩⟩

/-- At the top of the side of the box a level is horizontal. -/
theorem levelMap_straighten_of_lt (hR : S.IsRoom R) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : R - 1 < ‖q‖) :
    X.levelMap K r s (X.straighten K s q) = lift q (SkeinStructure.Guts.BoxLeaf.floor (2 + s)) := by
  have h : ∀ P, ¬ X.IsCollar K q P := fun P hP => hq.not_ge (norm_le_of_isCollar hR hP)
  rw [straighten_of_forall_not h, X.levelMap_of_forall_not h]

/-- **The bent levels are continuous.** -/
theorem IsFace.continuousOn_shellMap (hK : X.IsFace K) (S : X.StateDiscs) (hR : S.IsRoom R) :
    ContinuousOn (X.shellMap K r R) (Ioo (-1) 1 ×ˢ closure K) := by
  have hlev : ContinuousOn
      (fun y : ℝ × EuclideanSpace ℝ (Fin 2) => X.levelMap K r y.1 (X.straighten K y.1 y.2))
      (Ioo (-1) 1 ×ˢ closure K) :=
    (hK.continuousOn_levelMap S r).comp
      (f := fun y : ℝ × EuclideanSpace ℝ (Fin 2) => (y.1, X.straighten K y.1 y.2))
      (continuousOn_fst.prodMk (hK.continuousOn_straighten S))
      fun y hy => ⟨hy.1, hK.straighten_mem_closure hy.1 hy.2⟩
  have hfl : Continuous fun y : ℝ × EuclideanSpace ℝ (Fin 2) =>
      SkeinStructure.Guts.BoxLeaf.floor (2 + y.1) := by
    simp only [SkeinStructure.Guts.BoxLeaf.floor]
    fun_prop
  refine ContinuousOn.if ?_ (hlev.mono inter_subset_left) (fun y hy => ?_)
  · rintro y ⟨hy, hfr⟩
    have e : ‖y.2‖ = R + y.1 := frontier_le_subset_eq (by fun_prop) (by fun_prop) hfr
    rw [levelMap_straighten_of_lt hR (by linarith [hy.1.1]), bendDown, e, sub_self,
      max_eq_left zero_le_one, min_eq_right zero_le_one, zero_mul, sub_zero, mul_one, div_self,
      one_smul]
    linarith [hy.1.1, hR.1]
  · obtain ⟨hy1, hy2⟩ := hy
    have hle : R + y.1 ≤ ‖y.2‖ := by
      refine closure_minimal (fun z hz => (not_le.1 hz).le)
        (isClosed_le (by fun_prop) (by fun_prop)) hy2
    have hne : ‖y.2‖ * max 1 (‖y.2‖ - (R + y.1)) ≠ 0 :=
      mul_ne_zero (by linarith [hy1.1.1, hR.1]) (lt_max_of_lt_left one_pos).ne'
    refine ContinuousAt.continuousWithinAt (liftHomeo.continuous.continuousAt.comp (f := fun
      z : ℝ × EuclideanSpace ℝ (Fin 2) => (((R + z.1) / (‖z.2‖ * max 1 (‖z.2‖ - (R + z.1)))) • z.2,
        SkeinStructure.Guts.BoxLeaf.floor (2 + z.1) - min 1 (‖z.2‖ - (R + z.1)) *
          (SkeinStructure.Guts.BoxLeaf.floor (2 + z.1) + (R + z.1)))) ?_)
    refine ContinuousAt.prodMk (by fun_prop (disch := exact hne)) ?_
    exact (hfl.sub ((by fun_prop : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
      min 1 (‖z.2‖ - (R + z.1))).mul (hfl.add (by fun_prop)))).continuousAt

/-- **The bent levels are injective.** -/
theorem IsFace.injOn_shellMap (hK : X.IsFace K) (S : X.StateDiscs) (hr : r ∈ Ioo 0 outer)
    (hR : S.IsRoom R) : InjOn (X.shellMap K r R) (Ioo (-1) 1 ×ˢ closure K) := by
  have hmix : ∀ {s s' : ℝ} {q q' : EuclideanSpace ℝ (Fin 2)}, s ∈ Ioo (-1 : ℝ) 1 →
      s' ∈ Ioo (-1 : ℝ) 1 → ‖q‖ ≤ R + s → R + s' < ‖q'‖ →
      X.levelMap K r s (X.straighten K s q) ≠
        bendDown (R + s') (SkeinStructure.Guts.BoxLeaf.floor (2 + s')) q' := by
    intro s s' q q' hs hs' hq hq' e
    obtain ⟨p, z, e1, hz, hp⟩ := levelMap_shape (K := K) hr hR hs (X.straighten K s q)
    obtain ⟨p', z', e2, -, hp'⟩ := bendDown_mem (a := R + s')
      (h := SkeinStructure.Guts.BoxLeaf.floor (2 + s')) (by linarith [hR.1, hs'.1])
      (by linarith [(floor_mem hs').1, hR.1, hs'.1]) hq'
    rw [e1, e2] at e
    obtain ⟨rfl, rfl⟩ := lift_inj.1 e
    rcases hp' with ⟨hn, hzI⟩ | ⟨-, hzb⟩
    · rcases hp with h | ⟨rfl, rfl⟩
      · linarith [hs'.1]
      · rw [norm_straighten_le_iff hR hs q |>.symm] at hq
        have h1 : SkeinStructure.Guts.BoxLeaf.floor (2 + s) <
            SkeinStructure.Guts.BoxLeaf.floor (2 + s') := hzI.2
        simp only [SkeinStructure.Guts.BoxLeaf.floor, speed,
          abs_of_pos (by linarith [hs.1] : 0 < 2 + s),
          abs_of_pos (by linarith [hs'.1] : 0 < 2 + s')] at h1
        linarith
    · linarith [hR.1, hs'.1]
  rintro ⟨s, q⟩ ⟨hs, hq⟩ ⟨s', q'⟩ ⟨hs', hq'⟩ e
  simp only [shellMap] at e
  split_ifs at e with h1 h2 h2
  · have e' := hK.injOn_levelMap S hr (mk_mem_prod hs (hK.straighten_mem_closure hs hq))
      (mk_mem_prod hs' (hK.straighten_mem_closure hs' hq')) e
    obtain ⟨rfl, e''⟩ := Prod.ext_iff.1 e'
    exact Prod.ext rfl (injOn_straighten hs (mem_univ _) (mem_univ _) e'')
  · exact absurd e (hmix hs hs' h1 (not_le.1 h2))
  · exact absurd e.symm (hmix hs' hs h2 (not_le.1 h1))
  · have ha : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → 0 < R + s ∧
        0 < SkeinStructure.Guts.BoxLeaf.floor (2 + s) + (R + s) := fun hs =>
      ⟨by linarith [hR.1, hs.1], by linarith [(floor_mem hs).1, hR.1, hs.1]⟩
    obtain ⟨p, z, e1, -, hp⟩ := bendDown_mem (ha hs).1 (ha hs).2 (not_le.1 h1)
    obtain ⟨p', z', e2, -, hp'⟩ := bendDown_mem (ha hs').1 (ha hs').2 (not_le.1 h2)
    obtain ⟨rfl, rfl⟩ := lift_inj.1 (e1.symm.trans (e.trans e2))
    obtain rfl : s = s' := by
      rcases hp with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hp' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
        first
        | linarith
        | linarith [a2.1]
        | linarith [b2.1]
    exact Prod.ext rfl (bendDown_inj (ha hs).1 (ha hs).2 (not_le.1 h1) (not_le.1 h2) e)

/-- The disc coordinates of a side are injective. -/
theorem sideParam_injective (b : Bool) : Function.Injective (sideParam b) := fun z w e => by
  cases b
  · exact (starRingEnd ℂ).injective (inv_injective e)
  · exact e

/-- The disc coordinates land on the side and, from the rim, on the circle. -/
theorem sideParam_mem {z : ℂ} (hz : ‖z‖ ≤ 1) (h0 : ¬ (b = false ∧ z = 0)) :
    sideParam b z ∈ closure (circleSide b) ∧
      (sideParam b z ∈ circleSide b ↔ ‖z‖ < 1) ∧ (‖z‖ = 1 → sideParam b z = z) := by
  cases b
  · have hn : 0 < ‖z‖ := norm_pos_iff.2 fun h => h0 ⟨rfl, h⟩
    have hp : ‖sideParam false z‖ = ‖z‖⁻¹ := by simp [sideParam, norm_inv]
    refine ⟨?_, ?_, fun h1 => ?_⟩
    · simp only [circleSide, Bool.false_eq_true, if_false, closure_compl,
        interior_closedBall _ one_ne_zero, mem_compl_iff, mem_ball_zero_iff, not_lt, hp]
      exact (one_le_inv₀ hn).2 hz
    · simp only [circleSide, Bool.false_eq_true, if_false, mem_compl_iff, mem_closedBall_zero_iff,
        not_le, hp]
      exact one_lt_inv₀ hn
    · simp [sideParam, Complex.inv_def, Complex.normSq_eq_norm_sq, h1]
  · simp [sideParam, circleSide, closure_ball, hz]

/-- The disc coordinates are onto the closed side. -/
theorem exists_sideParam_eq {w : ℂ} (hw : w ∈ closure (circleSide b)) :
    ∃ z, ‖z‖ ≤ 1 ∧ ¬ (b = false ∧ z = 0) ∧ sideParam b z = w := by
  cases b
  · simp only [circleSide, Bool.false_eq_true, if_false, closure_compl,
      interior_closedBall _ one_ne_zero, mem_compl_iff, mem_ball_zero_iff, not_lt] at hw
    refine ⟨(starRingEnd ℂ) w⁻¹, ?_, ?_, by simp [sideParam]⟩
    · rw [Complex.norm_conj, norm_inv]
      exact inv_le_one_of_one_le₀ hw
    · simp only [true_and, map_eq_zero, inv_eq_zero]
      exact norm_pos_iff.1 (by linarith)
  · simp only [circleSide, if_true, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hw
    exact ⟨w, hw, by simp, rfl⟩

/-- A bounded side is the inside. -/
theorem isBounded_iff_side (hH : K = H '' circleSide b) : Bornology.IsBounded K ↔ b = true := by
  subst hH
  cases b
  · refine iff_of_false (fun h => NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 2)) ?_)
      Bool.false_ne_true
    refine (h.union ((isCompact_closedBall (0 : ℂ) 1).image H.continuous).isBounded).subset
      fun q _ => ?_
    obtain ⟨w, rfl⟩ := H.surjective q
    by_cases hw : w ∈ closedBall (0 : ℂ) 1
    exacts [Or.inr (mem_image_of_mem _ hw), Or.inl (mem_image_of_mem _ hw)]
  · exact iff_of_true ((((isCompact_closedBall (0 : ℂ) 1).image H.continuous).isBounded).subset
      (image_mono (by simpa [circleSide] using ball_subset_closedBall))) rfl

/-- Disc coordinates off the centre land in the closure of the face, and in it inside the rim. -/
theorem mem_closure_side (hH : K = H '' circleSide b) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h0 : ¬ (b = false ∧ z = 0)) :
    H (sideParam b z) ∈ closure K ∧ (H (sideParam b z) ∈ K ↔ ‖z‖ < 1) := by
  obtain ⟨h1, h2, -⟩ := sideParam_mem hz h0
  rw [hH, ← H.image_closure, H.injective.mem_set_image, H.injective.mem_set_image]
  exact ⟨h1, h2⟩

/-- **The levels as discs are continuous.** -/
theorem IsFace.continuousOn_faceDisc (hK : X.IsFace K) (S : X.StateDiscs) (hR : S.IsRoom R)
    (hH : K = H '' circleSide b) :
    ContinuousOn (X.faceDisc K H b r R) (Ioo (-1) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  rintro ⟨s, z⟩ hy
  obtain ⟨hs, hz⟩ : s ∈ Ioo (-1 : ℝ) 1 ∧ ‖z‖ ≤ 1 := ⟨hy.1, mem_closedBall_zero_iff.1 hy.2⟩
  by_cases h0 : b = false ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := h0
    -- near the centre all is on the bottom, close to its middle
    have hval : X.faceDisc K H false r R (s, 0) = lift 0 (-(R + s)) := if_pos ⟨rfl, rfl⟩
    rw [ContinuousWithinAt, hval, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨d, hd, hlift⟩ : ∃ d > 0, ∀ (p : EuclideanSpace ℝ (Fin 2)) (a : ℝ),
        ‖p‖ < d → |a + (R + s)| < d → dist (lift p a) (lift 0 (-(R + s))) < ε := by
      have hc := (liftHomeo.continuous.continuousAt (x := ((0 : EuclideanSpace ℝ (Fin 2)),
        -(R + s))))
      obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.1 hc ε hε
      refine ⟨d, hd, fun p a h1 h2 => h (x := (p, a)) ?_⟩
      rw [Prod.dist_eq, dist_zero_right, Real.dist_eq, sub_neg_eq_add]
      exact max_lt h1 h2
    set M := R + 2 + (R + 1) / d with hM
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) M).image
      H.symm.continuous).isBounded.subset_closedBall 0
    have hB' : ∀ w, B < ‖w‖ → M < ‖H w‖ := fun w hw => by
      by_contra! h
      have := hB ⟨H w, mem_closedBall_zero_iff.2 h, H.symm_apply_apply w⟩
      rw [mem_closedBall_zero_iff] at this
      linarith
    have hev : ∀ᶠ y : ℝ × ℂ in 𝓝[Ioo (-1 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1] (s, 0),
        |y.1 - s| < d ∧ ‖y.2‖ * (|B| + 1) < 1 ∧ y ∈ Ioo (-1 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 := by
      refine Filter.Eventually.and (nhdsWithin_le_nhds ?_)
        (Filter.Eventually.and (nhdsWithin_le_nhds ?_) self_mem_nhdsWithin)
      · exact (Continuous.continuousAt (by fun_prop)).eventually_lt_const (by simpa using hd)
      · exact (Continuous.continuousAt (by fun_prop)).eventually_lt_const (by simp)
    filter_upwards [hev] with ⟨s', z'⟩ ⟨h1, h2, hs'I, _⟩
    simp only at h1 h2 hs'I
    rcases eq_or_ne z' 0 with rfl | hz'
    · rw [show X.faceDisc K H false r R (s', 0) = lift 0 (-(R + s')) from if_pos ⟨rfl, rfl⟩]
      refine hlift 0 _ (by simpa using hd) ?_
      rwa [show -(R + s') + (R + s) = -(s' - s) by ring, abs_neg]
    · rw [faceDisc, if_neg (fun h => hz' h.2), shellMap]
      set q := H (sideParam false z') with hqdef
      have hq : M < ‖q‖ := hB' _ (by
        have hn : 0 < ‖z'‖ := norm_pos_iff.2 hz'
        rw [show ‖sideParam false z'‖ = ‖z'‖⁻¹ by simp [sideParam, norm_inv]]
        refine (le_abs_self B).trans_lt ?_
        rw [← one_div, lt_div_iff₀ hn]
        linarith)
      simp only
      have hpos : 0 < (R + 1) / d := div_pos (by linarith [hR.1]) hd
      rw [if_neg (by linarith [hs'I.2, hR.1] : ¬ ‖q‖ ≤ R + s'), bendDown]
      refine hlift _ _ ?_ ?_
      · rw [norm_bendDown_foot (by linarith [hR.1, hs'I.1]) (by linarith [hs'I.2, hR.1]),
          max_eq_right (by linarith [hs'I.2])]
        rw [div_lt_iff₀ (by linarith [hs'I.2, hR.1])]
        have : (R + 1) / d * d = R + 1 := div_mul_cancel₀ _ hd.ne'
        nlinarith [hs'I.2]
      · rw [min_eq_left (by linarith [hs'I.2]), one_mul,
          show ∀ h : ℝ, h - (h + (R + s')) + (R + s) = -(s' - s) from fun h => by ring, abs_neg]
        exact h1
  · have hop : IsOpen {y : ℝ × ℂ | ¬ (b = false ∧ y.2 = 0)} := by
      cases b
      · simpa using isOpen_ne_fun continuous_snd continuous_const
      · simp
    refine (ContinuousWithinAt.congr_of_eventuallyEq (f := fun y : ℝ × ℂ =>
      X.shellMap K r R (y.1, H (sideParam b y.2))) ?_ ?_ (if_neg h0))
    · refine (((hK.continuousOn_shellMap S hR) (s, H (sideParam b z))
        ⟨hs, (mem_closure_side hH hz h0).1⟩).comp
          (s := (Ioo (-1 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) ∩ {y | ¬ (b = false ∧ y.2 = 0)})
          (f := fun y : ℝ × ℂ => (y.1, H (sideParam b y.2))) ?_ ?_).mono_of_mem_nhdsWithin
          (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (hop.mem_nhds (x := (s, z)) h0)))
      · refine (continuousAt_fst.prodMk (H.continuous.continuousAt.comp ?_)).continuousWithinAt
        cases b
        · simp only [sideParam, Bool.false_eq_true, if_false]
          refine ContinuousAt.inv₀ (by fun_prop) ?_
          simpa using fun h => h0 ⟨rfl, h⟩
        · simpa [sideParam] using continuousAt_snd
      · exact fun y hy' =>
          ⟨hy'.1.1, (mem_closure_side hH (mem_closedBall_zero_iff.1 hy'.1.2) hy'.2).1⟩
    · filter_upwards [nhdsWithin_le_nhds (hop.mem_nhds h0)] with y hy'
      exact if_neg hy'

/-- The levels have their points at the centre of the bottom at the centre of the disc only. -/
theorem IsFace.faceDisc_centre_ne (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R) {s' : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hs' : s' ∈ Ioo (-1 : ℝ) 1) (q : EuclideanSpace ℝ (Fin 2)) :
    lift 0 (-(R + s)) ≠ X.shellMap K r R (s', q) := by
  intro e
  simp only [shellMap] at e
  split_ifs at e with h1
  · obtain ⟨p, z, e1, hz, -⟩ := levelMap_shape (K := K) hr hR hs' (X.straighten K s' q)
    rw [e1] at e
    linarith [(lift_inj.1 e).2, hR.1, hs.1]
  · obtain ⟨p, z, e1, hp, -⟩ := bendDown_mem (a := R + s')
      (h := SkeinStructure.Guts.BoxLeaf.floor (2 + s')) (by linarith [hR.1, hs'.1])
      (by linarith [(floor_mem hs').1, hR.1, hs'.1]) (not_le.1 h1)
    rw [e1] at e
    exact hp (lift_inj.1 e).1.symm

/-- **The levels as discs are one injective map.** -/
theorem IsFace.injOn_faceDisc (hK : X.IsFace K) (S : X.StateDiscs) (hr : r ∈ Ioo 0 outer)
    (hR : S.IsRoom R) (hH : K = H '' circleSide b) :
    InjOn (X.faceDisc K H b r R) (Ioo (-1) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  rintro ⟨s, z⟩ ⟨hs, hz⟩ ⟨s', z'⟩ ⟨hs', hz'⟩ e
  simp only [mem_closedBall_zero_iff] at hz hz'
  simp only [faceDisc] at e
  split_ifs at e with h h' h'
  · obtain ⟨-, e2⟩ := lift_inj.1 e
    exact Prod.ext (by linarith) (h.2.trans h'.2.symm)
  · exact absurd e (IsFace.faceDisc_centre_ne hr hR hs hs' _)
  · exact absurd e.symm (IsFace.faceDisc_centre_ne hr hR hs' hs _)
  · have e' := hK.injOn_shellMap S hr hR (mk_mem_prod hs (mem_closure_side hH hz h).1)
      (mk_mem_prod hs' (mem_closure_side hH hz' h').1) e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
    exact Prod.ext e1 (sideParam_injective b (H.injective e2))

/-- **A disc is its level.** -/
theorem IsFace.image_faceDisc (hK : X.IsFace K) (S : X.StateDiscs) (hR : S.IsRoom R)
    (hH : K = H '' circleSide b) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    (fun z => X.faceDisc K H b r R (s, z)) '' closedBall (0 : ℂ) 1 = X.levelSet K r R s := by
  have ha : 0 < R + s ∧ 0 < SkeinStructure.Guts.BoxLeaf.floor (2 + s) + (R + s) :=
    ⟨by linarith [hR.1, hs.1], by linarith [(floor_mem hs).1, hR.1, hs.1]⟩
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    simp only [faceDisc]
    split_ifs with h0
    · refine Or.inr ⟨?_, 0, _, rfl, Or.inr ⟨by simpa using ha.1.le, rfl⟩⟩
      rw [isBounded_iff_side hH, h0.1]
      exact Bool.false_ne_true
    · obtain ⟨hq, -⟩ := mem_closure_side hH hz h0
      simp only [shellMap]
      split_ifs with h1
      · exact Or.inl ⟨_, ⟨hK.straighten_mem_closure hs hq,
          mem_closedBall_zero_iff.2 ((norm_straighten_le_iff hR hs _).2 h1)⟩, rfl⟩
      · refine Or.inr ⟨fun hb => ?_, ?_⟩
        · linarith [hK.norm_le_of_isBounded hR hb hq, not_le.1 h1, hs.1]
        · obtain ⟨p, w, e, -, hp⟩ := bendDown_mem ha.1 ha.2 (not_le.1 h1)
          refine ⟨p, w, e, hp.imp (fun h => ⟨h.1, h.2.1, h.2.2.le⟩) id⟩
  · have hlevel : ∀ q ∈ closure K, ‖q‖ ≤ R + s → X.levelMap K r s q ∈
        (fun z => X.faceDisc K H b r R (s, z)) '' closedBall (0 : ℂ) 1 := by
      intro q hq hqn
      obtain ⟨q₀, hq₀, rfl⟩ := hK.exists_straighten_eq s hq
      obtain ⟨w, rfl⟩ := H.surjective q₀
      rw [hH, ← H.image_closure, H.injective.mem_set_image] at hq₀
      obtain ⟨z, hz, h0, rfl⟩ := exists_sideParam_eq hq₀
      refine ⟨z, mem_closedBall_zero_iff.2 hz, ?_⟩
      simp only [faceDisc, if_neg h0, shellMap, if_pos ((norm_straighten_le_iff hR hs _).1 hqn)]
    rintro _ (⟨q, ⟨hq, hqn⟩, rfl⟩ | ⟨hKb, p, w, rfl, hp⟩)
    · exact hlevel q hq (mem_closedBall_zero_iff.1 hqn)
    have hb : b = false := by simpa [isBounded_iff_side hH] using hKb
    have hbent : ∀ q, R + s < ‖q‖ → bendDown (R + s) (SkeinStructure.Guts.BoxLeaf.floor (2 + s)) q ∈
        (fun z => X.faceDisc K H b r R (s, z)) '' closedBall (0 : ℂ) 1 := by
      intro q hq
      have hqK := subset_closure (hK.mem_of_lt_norm hR hKb (by linarith [hs.1] : R - 1 < ‖q‖))
      obtain ⟨v, rfl⟩ := H.surjective q
      rw [hH, ← H.image_closure, H.injective.mem_set_image] at hqK
      obtain ⟨z, hz, h0, rfl⟩ := exists_sideParam_eq hqK
      refine ⟨z, mem_closedBall_zero_iff.2 hz, ?_⟩
      simp only [faceDisc, if_neg h0, shellMap, if_neg hq.not_ge]
    rcases hp with ⟨hn, hw⟩ | ⟨hn, rfl⟩
    · rcases hw.2.eq_or_lt with rfl | hlt
      · have hpR : R - 1 < ‖p‖ := by linarith [hs.1]
        have h := hlevel p (subset_closure (hK.mem_of_lt_norm hR hKb hpR)) hn.le
        rwa [X.levelMap_of_forall_not fun P hP => hpR.not_ge (norm_le_of_isCollar hR hP)] at h
      · obtain ⟨q, hq, e⟩ := exists_bendDown_side ha.1 ha.2 hn ⟨hw.1, hlt⟩
        exact e ▸ hbent q hq
    · rcases eq_or_ne p 0 with rfl | hp0
      · exact ⟨0, by simp, if_pos ⟨hb, rfl⟩⟩
      · obtain ⟨q, hq, e⟩ := exists_bendDown_bottom
          (h := SkeinStructure.Guts.BoxLeaf.floor (2 + s)) ha.1 hn hp0
        exact e ▸ hbent q hq

/-- Inside the rim a point of a level is the level over the face or lies low and far out. -/
theorem IsFace.faceDisc_cases (hK : X.IsFace K) (hR : S.IsRoom R) (hH : K = H '' circleSide b)
    (hs : s ∈ Ioo (-1 : ℝ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (∃ q ∈ K, X.faceDisc K H b r R (s, z) = X.levelMap K r s q) ∨
      (¬ Bornology.IsBounded K ∧ ∃ p w, X.faceDisc K H b r R (s, z) = lift p w ∧
        w < -(3 / 4) ∧ ((‖p‖ = R + s ∧ -(R + s) ≤ w) ∨ w = -(R + s))) := by
  have ha : 0 < R + s ∧ 0 < SkeinStructure.Guts.BoxLeaf.floor (2 + s) + (R + s) :=
    ⟨by linarith [hR.1, hs.1], by linarith [(floor_mem hs).1, hR.1, hs.1]⟩
  simp only [faceDisc]
  split_ifs with h0
  · refine Or.inr ⟨?_, 0, _, rfl, by linarith [hR.1, hs.1], Or.inr rfl⟩
    rw [isBounded_iff_side hH, h0.1]
    exact Bool.false_ne_true
  · obtain ⟨hq, hqK⟩ := mem_closure_side hH hz.le h0
    simp only [shellMap]
    split_ifs with h1
    · exact Or.inl ⟨_, (hK.straighten_mem_iff hs hq).2 (hqK.2 hz), rfl⟩
    · refine Or.inr ⟨fun hb => ?_, ?_⟩
      · linarith [hK.norm_le_of_isBounded hR hb hq, not_le.1 h1, hs.1]
      · obtain ⟨p, w, e, -, hp⟩ := bendDown_mem ha.1 ha.2 (not_le.1 h1)
        refine ⟨p, w, e, ?_, hp.imp (fun h => ⟨h.1, h.2.1⟩) fun h => h.2⟩
        rcases hp with ⟨-, hw⟩ | ⟨-, rfl⟩
        · linarith [hw.2, (floor_mem hs).2]
        · linarith [hR.1, hs.1]

/-- **Inside the rim a level is off the surface.** -/
theorem IsFace.faceDisc_notMem_canSurface (hK : X.IsFace K) (hr : r ∈ Ioo 0 outer)
    (hR : S.IsRoom R) (hR' : S.IsDeep R) (hH : K = H '' circleSide b) (hs : s ∈ Ioo (-1 : ℝ) 1)
    {z : ℂ} (hz : ‖z‖ < 1) : X.faceDisc K H b r R (s, z) ∉ S.canSurface (1 / 4) one_pos := by
  rcases hK.faceDisc_cases (r := r) hR hH hs hz with ⟨q, hq, e⟩ | ⟨-, p, w, e, hw, hp⟩ <;> rw [e]
  · exact (hK.levelMap_notMem_canSurface S hr hs hq).1
  intro hF
  rcases (S.mem_canSurface_iff one_pos).1 hF with ⟨hc, hc'⟩ | ⟨j, hj, hw'⟩ | ⟨x, hb⟩
  · rcases hp with ⟨hn, -⟩ | rfl
    · have := hR.2.1 (S.stateCurves_subset_planeTrace hc)
      rw [mem_closedBall_zero_iff] at this
      linarith [hs.1]
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (S.iUnion_eq ▸ hc)
      have hd := S.depth_nonneg j p
      linarith [hc'.1, (hR' j p (image_mono sphere_subset_closedBall hj)).2, hs.1]
  · rcases hp with ⟨hn, -⟩ | rfl
    · linarith [(hR' j p hj).1, hs.1]
    · linarith [(hR' j p hj).2, hs.1]
  · obtain ⟨s', -, u, hu, e'⟩ := hb
    have h1 := (abs_le.1 (abs_band_height_le (s := s') (δ := (1 : ℝ) / 4) (by norm_num) hu)).1
    linarith [(lift_inj.1 e').2]

/-- **The discs of two faces are apart** inside their rims. -/
theorem IsFace.faceDisc_ne {K' : Set (EuclideanSpace ℝ (Fin 2))}
    {H' : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2)} {b' : Bool} (hK : X.IsFace K) (hK' : X.IsFace K')
    (hne : K ≠ K') (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R) (hH : K = H '' circleSide b)
    (hH' : K' = H' '' circleSide b') {s' : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hs' : s' ∈ Ioo (-1 : ℝ) 1) {z z' : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1) :
    X.faceDisc K H b r R (s, z) ≠ X.faceDisc K' H' b' r R (s', z') := by
  have hmix : ∀ {A B : Set (EuclideanSpace ℝ (Fin 2))} {a a' : ℝ}, X.IsFace A → X.IsFace B →
      A ≠ B → ¬ Bornology.IsBounded B → a ∈ Ioo (-1 : ℝ) 1 → a' ∈ Ioo (-1 : ℝ) 1 →
      ∀ q ∈ A, ∀ p w, X.levelMap A r a q = lift p w →
        ((‖p‖ = R + a' ∧ -(R + a') ≤ w) ∨ w = -(R + a')) → False := by
    intro A B a a' hA hB hAB hBu ha ha' q hq p w e hp
    obtain ⟨p', w', e', hw', hp'⟩ := levelMap_shape (K := A) hr hR ha q
    obtain ⟨rfl, rfl⟩ := lift_inj.1 (e.symm.trans e')
    rcases hp with ⟨hn, -⟩ | rfl
    · rcases hp' with h | ⟨rfl, -⟩
      · linarith [ha'.1]
      · exact hAB (hA.eq_of_mem hB hq (hB.mem_of_lt_norm hR hBu (by linarith [ha'.1])))
    · linarith [hR.1, ha'.1]
  rcases hK.faceDisc_cases (r := r) hR hH hs hz with ⟨q, hq, e⟩ | ⟨hu, p, w, e, -, hp⟩ <;>
    rcases hK'.faceDisc_cases (r := r) hR hH' hs' hz' with
      ⟨q', hq', e'⟩ | ⟨hu', p', w', e', -, hp'⟩ <;> rw [e, e']
  · exact hK.levelMap_ne hK' hne hr hs hs' hq hq'
  · exact fun h => hmix hK hK' hne hu' hs hs' q hq p' w' h hp'
  · exact fun h => hmix hK' hK hne.symm hu hs' hs q' hq' p w h.symm hp
  · obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℝ (Fin 2), R - 1 < ‖y‖ :=
      ⟨EuclideanSpace.single 0 (R + 1), by
        rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith [hR.1])]; linarith⟩
    exact absurd (hK.eq_of_mem hK' (hK.mem_of_lt_norm hR hu hy) (hK'.mem_of_lt_norm hR hu' hy)) hne

end SkeinStructure.StateSurface.BoxSystem

end
