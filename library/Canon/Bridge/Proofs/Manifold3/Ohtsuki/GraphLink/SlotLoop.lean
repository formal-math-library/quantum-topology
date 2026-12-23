/-
The motion of a slot as the track of a conjugate of the Borromean braid.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotBox
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotTrack
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotSqueeze
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotWord

/-!
# The motion of a slot

The loop of the straightened finger is carried to the motion of a slot by the bend and squeeze,
reached from the identity through embeddings of the plane under which the middle position passes
below the third. So the motion of a slot deforms to the track of a half twist, a conjugate of the
Borromean braid and the half twist undone.

## Main definitions

* `Manifold3.GraphLink.pushPoint s`: the way from the identity to the bend and squeeze.

## Main results

* `Manifold3.GraphLink.exists_word_slotMotion_forth`: the word of the motion of a slot.
-/

noncomputable section

open Set Function Canon
open scoped ContDiff
open Real (smoothTransition)

namespace Manifold3.GraphLink

open Canon.YGraphModel (boxPoint middlePoint fingerLoop flatten flatten_two flatten_eq_one)
open Canon.ClaspModel (clamp clamp_props contDiff_clamp injective_clamp exists_hasDerivAt_clamp)
open Canon.StrandSystem (base IsTripleMotion Track)
open Canon.BraidGroup (toPerm ofWord borromeanBraid)
open Canon.BraidWord (track invWord)
open Clasper.ModelBridge (step step_le_one step_nonneg step_eq_zero step_eq_one)

/-! ### The way to the bend and squeeze -/

/-- Each scaled shear of the plane is injective. -/
theorem injective_bentPoint (u : ℝ) : Injective (bentPoint u) := by
  intro v w h
  simp only [bentPoint, Prod.mk.injEq] at h
  obtain ⟨h₀, h₁⟩ := h
  have key : ∀ x : ℝ × ℝ, slotBend u (boxPoint x 0) 2 =
      -(u * (timeWeight (slotBend u (boxPoint x 0) 0) * slotBend u (boxPoint x 0) 1)) := fun x => by
    simp [slotBend, boxPoint]
  have e := injective_slotBend u (a₁ := boxPoint v 0) (a₂ := boxPoint w 0) (by
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
    · show slotBend u (boxPoint v 0) 2 = slotBend u (boxPoint w 0) 2
      rw [key, key, h₀, h₁])
  exact Prod.ext (by simpa [boxPoint] using congrArg (fun p : Canon.UnknotTube.V => p 0) e)
    (by simpa [boxPoint] using congrArg (fun p : Canon.UnknotTube.V => p 1) e)

/-- The shears depend smoothly on the scale and the point. -/
theorem contDiff_bentPoint : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => bentPoint x.1 x.2 := by
  have hbox : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => boxPoint x.2 0 := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [boxPoint] <;> fun_prop
  have h := contDiff_slotBend.comp (contDiff_fst.prodMk hbox)
  exact ((Canon.UnknotTube.contDiff_coord 0).comp h).prodMk
    ((Canon.UnknotTube.contDiff_coord 1).comp h)

/-- Bend by `s`, then squeeze by `s`. -/
def pushPoint (s : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (1 - s) • bentPoint s v + s • squeezePoint (bentPoint s v)

/-- The way starts at the identity. -/
theorem pushPoint_zero (v : ℝ × ℝ) : pushPoint 0 v = v := by
  simp [pushPoint, bentPoint, slotBend_zero, boxPoint]

/-- The way ends at the bend followed by the squeeze. -/
theorem pushPoint_one (v : ℝ × ℝ) : pushPoint 1 v = squeezePoint (bentPoint 1 v) := by
  simp [pushPoint]

/-- The way is smooth in time and point. -/
theorem contDiff_pushPoint : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => pushPoint x.1 x.2 :=
  ((contDiff_const.sub contDiff_fst).smul contDiff_bentPoint).add
    (contDiff_fst.smul (contDiff_squeezePoint.comp contDiff_bentPoint))

/-- A convex combination of the identity and an increasing map is increasing. -/
theorem strictMono_mix {f : ℝ → ℝ} (hf : StrictMono f) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMono fun x => (1 - s) * x + s * f x := fun x y hxy => by
  rcases eq_or_lt_of_le hs.1 with e | e
  · simpa [← e] using hxy
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 hs.2))
      (mul_lt_mul_of_pos_left (hf hxy) e)

/-- The clamp with these bounds is strictly increasing. -/
theorem strictMono_clamp : StrictMono (clamp 2 (5 / 2)) :=
  strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_clamp zero_le_two (show (2 : ℝ) < 5 / 2 by norm_num) t
    rwa [h.deriv]

/-- The clamp fixes zero. -/
theorem clamp_zero : clamp 2 (5 / 2) 0 = 0 :=
  (clamp_props zero_le_two (by norm_num) 0).1 (by norm_num)

/-- Each stage of the way is injective. -/
theorem injective_pushPoint {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Injective (pushPoint s) := by
  intro v w h
  simp only [pushPoint, squeezePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h
  exact injective_bentPoint s (Prod.ext ((strictMono_mix strictMono_rankMap hs).injective h.1)
    ((strictMono_mix strictMono_clamp hs).injective h.2))

/-- The first position stays. -/
theorem pushPoint_base_zero (s : ℝ) : pushPoint s (1, 0) = (1, 0) := by
  have hF : flatten 1 = 1 := flatten_eq_one (by norm_num)
  have hP : pushRight 0 = 0 := by rw [pushRight, step_eq_one (by norm_num) (by norm_num)]; ring
  have hL : liftRow 1 = 0 := by rw [liftRow, step_eq_zero (by norm_num) (by norm_num)]; ring
  have hN : tiltRow 0 = 0 := by rw [tiltRow, step_eq_zero (by norm_num) (by norm_num)]; ring
  have hD : dropRow 1 = 0 := by rw [dropRow, step_eq_zero (by norm_num) (by norm_num)]; ring
  have hb : bentPoint s (1, 0) = (1, 0) := by
    simp [bentPoint, slotBend, boxPoint, hF, hP, hL, hN, hD]
  simp [pushPoint, squeezePoint, hb, rankMap_one, clamp_zero]

/-- The third position stays on the row. -/
theorem pushPoint_base_two_snd {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (pushPoint s (3, 0)).2 = 0 := by
  have hF : flatten 3 = 1 := flatten_eq_one (by norm_num)
  have hP : pushRight 0 = 0 := by rw [pushRight, step_eq_one (by norm_num) (by norm_num)]; ring
  have hL : liftRow 3 = 2 := by rw [liftRow, step_eq_one (by norm_num) (by norm_num)]; ring
  have hN : tiltRow (s * 2) ≤ 0 := tiltRow_nonpos (by linarith [hs.2])
  have hD : dropRow (3 - s * tiltRow (s * 2)) = 2 := by
    rw [dropRow, step_eq_one (by norm_num)
      (by linarith [mul_nonpos_of_nonneg_of_nonpos hs.1 hN])]
    ring
  have hb : (bentPoint s (3, 0)).2 = 0 := by
    simp [bentPoint, slotBend, boxPoint, hF, hP, hL, hD]
  simp [pushPoint, squeezePoint, hb, clamp_zero]

/-- The middle position passes below the row. -/
theorem pushPoint_base_one_snd {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (pushPoint s (2, 0)).2 ≤ 0 := by
  obtain ⟨hs₀, hs₁⟩ := hs
  set Y₁ := s * (-(7 / 3) : ℝ) with hY₁
  set X₁ := 2 + s * pushRight Y₁ with hX₁
  set L := liftRow X₁ with hL
  set X₂ := X₁ - s * tiltRow (Y₁ + s * L) with hX₂
  have hY : (bentPoint s (2, 0)).2 = Y₁ + s * L - s * dropRow X₂ := by
    simp [bentPoint, slotBend, boxPoint, flatten_two, hY₁, hX₁, hL, hX₂]
  have hpush : pushRight Y₁ ≤ 2 := by
    have h₀ : 0 ≤ step (-(11 / 5)) (-(9 / 5)) Y₁ := step_nonneg
    rw [pushRight]; linarith
  have hmax := liftRow_le (X := X₁) (c := max 0 (2 + 7 / 3 * (X₁ - 3))) (le_max_left _ _)
    (le_max_right _ _)
  have key : Y₁ + s * L - s * dropRow X₂ ≤ 0 := by
    rcases le_or_gt L (7 / 3) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h hs₀, mul_nonneg hs₀ (dropRow_nonneg X₂)]
    · have hX : 3 < X₁ := by
        rcases max_choice 0 (2 + 7 / 3 * (X₁ - 3)) with e | e <;> rw [e] at hmax <;>
          linarith
      have hle : X₁ ≤ 2 + 2 * s := by nlinarith [mul_le_mul_of_nonneg_left hpush hs₀]
      have hL' : L ≤ 13 / 3 := by
        rcases max_choice 0 (2 + 7 / 3 * (X₁ - 3)) with e | e <;> rw [e] at hmax <;> linarith
      have hY₂ : Y₁ + s * L ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hL' hs₀]
      have hD : dropRow X₂ = 2 := by
        rw [dropRow, step_eq_one (by norm_num)
          (by linarith [mul_nonpos_of_nonneg_of_nonpos hs₀ (tiltRow_nonpos hY₂)])]
        ring
      rw [hD]
      nlinarith [mul_le_mul_of_nonneg_left hL' hs₀]
  rw [← hY] at key
  have hc : clamp 2 (5 / 2) (bentPoint s (2, 0)).2 ≤ 0 :=
    (strictMono_clamp.monotone key).trans_eq clamp_zero
  simp only [pushPoint, squeezePoint, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left key (sub_nonneg.2 hs₁),
    mul_le_mul_of_nonneg_left hc hs₀]

/-- At the end the positions are in the order of the slot. -/
theorem pushPoint_one_base (q : Fin 3) :
    pushPoint 1 (base (Equiv.swap (1 : Fin 3) 2 q)) = base q := by
  obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  · simpa [base, Equiv.swap_apply_of_ne_of_ne] using pushPoint_base_zero 1
  · have hF : flatten 3 = 1 := flatten_eq_one (by norm_num)
    have hP : pushRight 0 = 0 := by rw [pushRight, step_eq_one (by norm_num) (by norm_num)]; ring
    have hL : liftRow 3 = 2 := by rw [liftRow, step_eq_one (by norm_num) (by norm_num)]; ring
    have hN : tiltRow 2 = 0 := by simp [tiltRow]
    have hD : dropRow 3 = 2 := by rw [dropRow, step_eq_one (by norm_num) (by norm_num)]; ring
    norm_num [pushPoint_one, base, squeezePoint, bentPoint, slotBend, boxPoint, hF, hP, hL, hN,
      hD, rankMap_three, clamp_zero]
  · have hP : pushRight (-(7 / 3)) = 2 := by
      rw [pushRight, step_eq_zero (by norm_num) (by norm_num)]; ring
    have hL : liftRow 4 = 13 / 3 := by
      rw [liftRow, step_eq_one (by norm_num) (by norm_num)]; ring
    have hN : tiltRow 2 = 0 := by simp [tiltRow]
    have hD : dropRow 4 = 2 := by rw [dropRow, step_eq_one (by norm_num) (by norm_num)]; ring
    norm_num [pushPoint_one, base, squeezePoint, bentPoint, slotBend, boxPoint, flatten_two, hP,
      hL, hN, hD, rankMap_four, clamp_zero]

/-! ### The tracks -/

/-- The middle point of the straightened finger. -/
abbrev fingerPoints : Fin 3 → ℝ → ℝ × ℝ := middlePoint fingerLoop

/-- Near both ends of the time the finger points rest at the base points. -/
theorem fingerPoints_rest (q : Fin 3) {t : ℝ} (h : t ≤ 1 / 10 ∨ 9 / 10 ≤ t) :
    fingerPoints q t = base q :=
  Canon.YGraphModel.middlePoint_rest (Canon.YGraphModel.fingerLoop_of_rest h) q

/-- At each time the three finger points are distinct. -/
theorem injective_fingerPoints (t : ℝ) : Injective fun q => fingerPoints q t :=
  Canon.YGraphModel.injective_middlePoint (Canon.YGraphModel.isApart_fingerLoop t)

/-- The motion of a slot is the finger loop, with the last two positions exchanged, pushed to the
end of the way. -/
theorem slotMotion_eq (q : Fin 3) (t : ℝ) :
    slotMotion q t = pushPoint 1 (fingerPoints (Equiv.swap (1 : Fin 3) 2 q) t) := by
  rw [pushPoint_one]
  obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  all_goals simp [slotMotion, lineOfRank, Equiv.swap_apply_of_ne_of_ne]

/-- The positions carried from the bend and squeeze back to the row. -/
def backTrack : Track 3 where
  perm := Equiv.swap (1 : Fin 3) 2
  len := 1
  point q t := pushPoint (1 - smoothTransition t) (base (Equiv.swap (1 : Fin 3) 2 q))
  len_nonneg := zero_le_one
  contDiff q := contDiff_pushPoint.comp (f := fun t : ℝ =>
    (1 - smoothTransition t, base (n := 3) (Equiv.swap (1 : Fin 3) 2 q))) (by fun_prop)
  injective t := (injective_pushPoint
    ⟨sub_nonneg.2 (smoothTransition.le_one t), sub_le_self _ (smoothTransition.nonneg t)⟩).comp
      (Canon.StrandSystem.base_injective.comp (Equiv.injective _))
  before q t h := by simp [smoothTransition.zero_of_nonpos h, pushPoint_one_base]
  after q t h := by simp [smoothTransition.one_of_one_le h, pushPoint_zero]

/-- The positions carried from the row to the bend and squeeze. -/
def forthTrack : Track 3 where
  perm := Equiv.swap (1 : Fin 3) 2
  len := 1
  point q t := pushPoint (smoothTransition t) (base q)
  len_nonneg := zero_le_one
  contDiff q := contDiff_pushPoint.comp (f := fun t : ℝ =>
    (smoothTransition t, base (n := 3) q)) (by fun_prop)
  injective t := (injective_pushPoint
    ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩).comp Canon.StrandSystem.base_injective
  before q t h := by simp [smoothTransition.zero_of_nonpos h, pushPoint_zero]
  after q t h := by
    rw [smoothTransition.one_of_one_le h]
    simpa using pushPoint_one_base (Equiv.swap (1 : Fin 3) 2 q)

/-- The middle position passes below the other two. -/
theorem pushPoint_depth {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p q : Fin 3} (hne : p ≠ q)
    (hx : (pushPoint s (base p)).1 = (pushPoint s (base q)).1) :
    0 < ((pushPoint s (base p)).2 - (pushPoint s (base q)).2) *
      ((![2, 0, 1] p : ℝ) - ![2, 0, 1] q) := by
  have b₀ : base (0 : Fin 3) = (1, 0) := by simp [base]
  have b₁ : base (1 : Fin 3) = (2, 0) := by norm_num [base]
  have b₂ : base (2 : Fin 3) = (3, 0) := by norm_num [base]
  have hy : (pushPoint s (base p)).2 ≠ (pushPoint s (base q)).2 := fun e =>
    hne (Canon.StrandSystem.base_injective (injective_pushPoint hs (Prod.ext hx e)))
  have h₁ := pushPoint_base_one_snd hs
  have h₂ := pushPoint_base_two_snd hs
  obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  all_goals obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  all_goals first
    | exact absurd rfl hne
    | (simp only [b₀, b₂, pushPoint_base_zero, h₂] at hy; exact absurd rfl hy)
    | (simp only [b₀, b₁, b₂, pushPoint_base_zero, h₂] at hy ⊢
       have h : (pushPoint s (2, 0)).2 < 0 := by
         rcases h₁.lt_or_eq with h | h
         · exact h
         · exact absurd (by simp [h]) hy
       simp
       linarith)

/-- A word whose track deforms to the way back, and the same backwards. -/
theorem exists_word_backTrack : ∃ w : Canon.BraidWord 3,
    (track w).Deforms backTrack ∧ (track (invWord w)).Deforms forthTrack := by
  obtain ⟨b, hb⟩ := Canon.exists_toPerm_apply le_rfl (Equiv.swap (1 : Fin 3) 2)
    (Equiv.injective _)
  obtain ⟨b, rfl⟩ := Canon.BraidGroup.ofWord_surjective b
  obtain ⟨w, hw, hwp⟩ := Canon.BraidWord.exists_frontOrdered b
    (r := fun q : Fin 3 => -(![2, 1, 0] q : ℤ)) (by decide)
  have hperm : toPerm (ofWord w) = Equiv.swap (1 : Fin 3) 2 := Equiv.ext fun q => by
    rw [hwp]; exact (congrArg _ (Fin.ext rfl)).trans (hb q)
  have hr : ∀ q : Fin 3, ((![2, 1, 0] : Fin 3 → ℤ) (Equiv.swap (1 : Fin 3) 2 q) : ℝ) =
      (![2, 0, 1] : Fin 3 → ℝ) q := fun q => by
    obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    all_goals simp [Equiv.swap_apply_of_ne_of_ne]
  refine ⟨w, Track.deforms_of_isDepthOrdered (r := ![2, 1, 0]) (by decide) ?_ ?_ ?_,
    Track.deforms_of_isDepthOrdered
      (r := fun q => (![2, 1, 0] : Fin 3 → ℤ) (Equiv.swap (1 : Fin 3) 2 q))
      (by decide) ?_ ?_ ?_⟩
  · simpa using Canon.BraidWord.isDepthOrdered_track hw
  · intro t p q hne hx
    have h := pushPoint_depth (s := 1 - smoothTransition t)
      ⟨sub_nonneg.2 (smoothTransition.le_one t), sub_le_self _ (smoothTransition.nonneg t)⟩
      ((Equiv.injective _).ne hne) hx
    simpa [backTrack, ← hr] using h
  · simp [backTrack, track, hperm, Equiv.swap_inv]
  · simpa [comp_def, hperm] using Canon.BraidWord.isDepthOrdered_track hw.invWord
  · intro t p q hne hx
    simp only [hr]
    exact pushPoint_depth ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩ hne hx
  · simp [forthTrack, track, Canon.BraidWord.ofWord_invWord_eq_inv, hperm, Equiv.swap_inv]

/-- Each finger point moves smoothly. -/
theorem contDiff_fingerPoints (q : Fin 3) : ContDiff ℝ ∞ (fingerPoints q) := by
  obtain ⟨L, hL, hL₀, -⟩ := Canon.YGraphModel.exists_family_circleLoop
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => fingerLoop x.2 := by
    simpa [← hL₀, comp_def] using hL.1.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd)
  have h := (Canon.YGraphModel.contDiff_middlePoint (γ := fun _ => fingerLoop) hc q).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  exact h

/-- The motion of the slot is one of triples. -/
theorem isTripleMotion_slotMotion : IsTripleMotion slotMotion where
  contDiff q := by
    rw [show slotMotion q = fun t => pushPoint 1 (fingerPoints (Equiv.swap (1 : Fin 3) 2 q) t)
      from funext (slotMotion_eq q)]
    exact contDiff_pushPoint.comp (contDiff_const.prodMk (contDiff_fingerPoints _))
  rest q t h := by rw [slotMotion_eq, fingerPoints_rest _ h, pushPoint_one_base]
  injective t p q h := (Equiv.swap (1 : Fin 3) 2).injective (injective_fingerPoints t
    (injective_pushPoint (right_mem_Icc.2 zero_le_one) (by simpa [slotMotion_eq] using h)))
  snd_lt q t := (squeezePoint_snd_lt _).trans (by norm_num)

/-- A word of a conjugate of the Borromean braid or of its inverse whose track deforms to the
motion of the slot. -/
theorem exists_word_slotMotion_forth : ∃ W : Canon.BraidWord 3,
    (∃ g : Canon.BraidGroup 3, ofWord W = g * borromeanBraid 3 * g⁻¹ ∨
      ofWord W = g * (borromeanBraid 3)⁻¹ * g⁻¹) ∧
    toPerm (ofWord W) = 1 ∧
    ∃ H : ℝ → Fin 3 → ℝ → ℝ × ℝ, (∀ q, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 q x.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ q t, t ≤ 0 ∨ 1 ≤ t → H u q t = base q) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun q => H u q t) ∧
      (∀ q t, H 0 q t = (track W).point q (t * W.length)) ∧
      ∀ q t, H 1 q t = slotMotion q t := by
  obtain ⟨J, H, ⟨g, hg⟩, cH, rH, iH, H₀, H₁⟩ := Canon.YGraphModel.exists_family_squeezed
    (f := id) (g := id) strictMono_id strictMono_id contDiff_id contDiff_id (fun _ _ => rfl) rfl
  have hJ : toPerm (ofWord J) = 1 :=
    Canon.BraidGroup.pureSeries_le_pure 3 1
      (Canon.BraidGroup.exists_sign_conj_borromeanBraid_mem ⟨g, hg⟩).1
  obtain ⟨w, hw, hw'⟩ := exists_word_backTrack
  set W := w ++ J ++ invWord w with hW
  have hWe : ofWord W = ofWord w * ofWord J * (ofWord w)⁻¹ := by
    rw [hW, Canon.BraidGroup.ofWord_append, Canon.BraidGroup.ofWord_append,
      Canon.BraidWord.ofWord_invWord_eq_inv]
  have hWp : toPerm (ofWord W) = 1 := by simp [hWe, hJ]
  have hWl : 0 < (W.length : ℝ) := by
    have : w ≠ [] := fun e => by
      have := congrArg (fun e : Equiv.Perm (Fin 3) => e 1) hw.1
      simp [e, track, backTrack, ofWord] at this
    have := List.length_pos_of_ne_nil this
    exact_mod_cast (show 0 < W.length by simp [hW]; omega)
  refine ⟨W, ⟨ofWord w * g, ?_⟩, hWp, ?_⟩
  · rcases hg with hg | hg
    · left; simp [hWe, hg, mul_assoc]
    · right; simp [hWe, hg, mul_assoc]
  -- the track of the finger
  have hH1 : ∀ q t, H 1 q t = fingerPoints q t := fun q t => H₁ q t
  let M : Track 3 :=
    { perm := 1
      len := 1
      point := fingerPoints
      len_nonneg := zero_le_one
      contDiff := fun q => by
        simpa [hH1, comp_def] using (cH q).comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)
      injective := injective_fingerPoints
      before := fun q t h => fingerPoints_rest q (.inl (by linarith))
      after := fun q t h => by simpa using fingerPoints_rest q (.inr (by linarith : 9 / 10 ≤ t)) }
  have hJM : (track J).Deforms M := by
    rcases Nat.eq_zero_or_pos J.length with h | h
    · obtain rfl : J = [] := List.length_eq_zero_iff.1 h
      exact Track.deforms_of_family (by simp [track, M, ofWord]) 1 H cH
        (fun u hu p t ht => rH u hu p t (.inl ht))
        (fun u hu p t ht => by simpa [track, ofWord] using rH u hu p t (.inr ht)) iH
        (fun p t => by simpa [track, Canon.BraidWord.strandX, Canon.BraidWord.strandY] using H₀ p t)
        hH1
    · have hl : (0 : ℝ) < J.length := by exact_mod_cast h
      refine (Track.deforms_of_rescale (T := track J) (S := (track J).speedUp _ hl) rfl hl
        fun p t => rfl).trans ?_
      exact Track.deforms_of_family (by simp [track, M, Track.speedUp, hJ]) 1 H cH
        (fun u hu p t ht => rH u hu p t (.inl ht))
        (fun u hu p t ht => by simpa [track, Track.speedUp, hJ] using rH u hu p t (.inr ht)) iH
        (fun p t => by rw [H₀, mul_comm]; rfl) hH1
  -- the whole word
  have hd₁ : backTrack.len ≤ 1 := le_rfl
  have hd₂ : (backTrack.appendAt M 1 hd₁).len ≤ 2 := by
    simp [Track.appendAt, backTrack, M]; norm_num
  set R := (backTrack.appendAt M 1 hd₁).appendAt forthTrack 2 hd₂
  have dW : (track W).Deforms R := by
    refine (Track.deforms_of_point_eq ?_
        fun p t => (Canon.BraidWord.track_append_point _ _ p t).symm).trans
      (Track.Deforms.appendAt ((Track.deforms_of_point_eq ?_
        fun p t => (Canon.BraidWord.track_append_point w J p t).symm).trans
          (hw.appendAt hJM le_rfl hd₁)) hw' le_rfl hd₂)
    · rw [Canon.BraidWord.track_append_perm]
      simp [Canon.BraidWord.track_append_perm, Track.appendAt]
    · simp [Canon.BraidWord.track_append_perm, Track.appendAt]
  let F : Track 3 :=
    { perm := 1
      len := 1
      point := slotMotion
      len_nonneg := zero_le_one
      contDiff := isTripleMotion_slotMotion.contDiff
      injective := isTripleMotion_slotMotion.injective
      before := fun q t h => isTripleMotion_slotMotion.rest q t (.inl (by linarith))
      after := fun q t h => by
        simpa using isTripleMotion_slotMotion.rest q t (.inr (by linarith : 9 / 10 ≤ t)) }
  let σ := Equiv.swap (1 : Fin 3) 2
  have hσ : ∀ q, σ (σ q) = q := Equiv.swap_apply_self _ _
  let α : ℝ → ℝ := fun t => 1 - smoothTransition t + smoothTransition (t - 2)
  have hα : ∀ t, α t ∈ Icc (0 : ℝ) 1 := fun t => by
    rcases le_or_gt t 2 with h | h
    · simp only [α, smoothTransition.zero_of_nonpos (sub_nonpos.2 h), add_zero]
      exact ⟨sub_nonneg.2 (smoothTransition.le_one t), sub_le_self _ (smoothTransition.nonneg t)⟩
    · simp only [α, smoothTransition.one_of_one_le (show 1 ≤ t by linarith), sub_self, zero_add]
      exact Track.smoothTransition_mem _
  have hR : ∀ q t, R.point q t = pushPoint (α t) (fingerPoints (σ q) (t - 1)) := fun q t => by
    rcases le_or_gt t 1 with h | h
    · rw [Track.appendAt_point_of_le _ _ hd₂ (by linarith),
        Track.appendAt_point_of_le _ _ hd₁ h, fingerPoints_rest _ (.inl (by linarith))]
      simp [α, σ, backTrack, smoothTransition.zero_of_nonpos (show t - 2 ≤ 0 by linarith)]
    rcases le_or_gt t 2 with h' | h'
    · rw [Track.appendAt_point_of_le _ _ hd₂ h', Track.appendAt_point_of_ge _ _ hd₁ h.le]
      simp [α, σ, M, backTrack, smoothTransition.one_of_one_le h.le,
        smoothTransition.zero_of_nonpos (show t - 2 ≤ 0 by linarith), pushPoint_zero]
    · rw [Track.appendAt_point_of_ge _ _ hd₂ h'.le, fingerPoints_rest _ (.inr (by linarith))]
      simp [α, σ, Track.appendAt, M, backTrack, forthTrack,
        smoothTransition.one_of_one_le (show 1 ≤ t by linarith)]
  have hperm : R.perm = 1 := by
    simp [R, Track.appendAt, backTrack, M, forthTrack]
  have hpush : ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) => pushPoint x.1 x.2 := contDiff_pushPoint
  have dR : R.Deforms F := by
    refine Track.deforms_of_family hperm 3
      (fun u q t => pushPoint ((1 - u) * α t + u) (fingerPoints (σ q) (t - (1 - u))))
      (fun q => ?_) (fun u hu q t ht => ?_) (fun u hu q t ht => ?_) (fun u hu t => ?_)
      (fun q t => by simp [hR]) fun q t => by simp [F, slotMotion_eq, σ]
    · have h := (cH (σ q)).comp (f := fun x : ℝ × ℝ => ((1 : ℝ), x.2 - (1 - x.1))) (by fun_prop)
      simp only [comp_def, hH1] at h
      exact hpush.comp (ContDiff.prodMk (by fun_prop) h)
    · have e : α t = 1 := by
        simp [α, smoothTransition.zero_of_nonpos ht,
          smoothTransition.zero_of_nonpos (show t - 2 ≤ 0 by linarith)]
      rw [fingerPoints_rest _ (.inl (by linarith [hu.1, hu.2])), e,
        show (1 - u) * 1 + u = 1 by ring]
      exact pushPoint_one_base q
    · have e : α t = 1 := by
        simp [α, smoothTransition.one_of_one_le (show 1 ≤ t by linarith),
          smoothTransition.one_of_one_le (show 1 ≤ t - 2 by linarith)]
      rw [fingerPoints_rest _ (.inr (by linarith [hu.1, hu.2])), e,
        show (1 - u) * 1 + u = 1 by ring, hperm]
      exact pushPoint_one_base q
    · obtain ⟨a₀, a₁⟩ := hα t
      exact ((injective_pushPoint ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩).comp
        (injective_fingerPoints _)).comp σ.injective
  set T := (track W).speedUp _ hWl
  have dT : T.Deforms F := ((Track.deforms_of_rescale (T := track W) (S := T) rfl hWl
    fun p t => rfl).symm.trans dW).trans dR
  obtain ⟨G, cG, rG, iG, G₀, G₁⟩ := dT.exists_family_unit (by simp [T, Track.speedUp, track, hWp])
    (by simp [T, Track.speedUp, track, div_self hWl.ne']) le_rfl
  exact ⟨G, cG, rG, iG, fun q t => by rw [G₀, mul_comm]; rfl, G₁⟩

end Manifold3.GraphLink
