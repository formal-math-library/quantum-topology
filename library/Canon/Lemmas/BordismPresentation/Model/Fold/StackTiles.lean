/-
The three pieces of a fold with a cell stacked on the seam of its target.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.StackPlanar
import Canon.Lemmas.BordismPresentation.Model.Fold.Tiles
import Canon.Lemmas.BordismPresentation.Model.Fold.UnitEdge
import Canon.Lemmas.BordismPresentation.Model.ShapeGlue

/-!
# The pieces of a stacked fold

A fold of `S` and the two cylinders over the halves of its target are mapped into `[0, 1] × S`:
their union is all of it, and they meet as in the vertical composite of the fold with the cell
which inserts a cylinder into the seam of the target by the left unit isomorphism.  The part of
the fold where the cylinder is inserted lands on the middle half of the segments over the
outgoing end.

## Main definitions

* `BordismPresentation.Fold.stackLeft`, `stackFold`, `stackRight`: the three pieces.
* `BordismPresentation.Fold.IsSqueeze T U`: the profile `T` describes the squeeze `U`.

## Main results

* the seams of the pieces (`stackFold_eq_iff`, `stackFold_eq_left_iff`, …) and their covering.
* `BordismPresentation.Fold.exists_isSqueeze`: the left unit isomorphism is such a squeeze.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Fold

/-- The left cylinder near the incoming end. -/
def stackLeftInMap : BandMap where
  toFun := stackLeftIn
  continuous_toFun := continuous_stackLeftIn
  mapsTo _ hp := (stackIn_mem hp).1
  band σ := (1 - σ) / 4
  map_top σ _ := Prod.ext (by simp only [stackLeftIn]; ring) rfl
  snd_eq_one _ _ h := h

/-- The fold near the incoming end. -/
def stackFoldInMap : BandMap where
  toFun := stackFoldIn
  continuous_toFun := continuous_stackFoldIn
  mapsTo _ hp := (stackIn_mem hp).2.1
  band σ := 1 / 4 + σ / 2
  map_top σ _ := Prod.ext (by simp only [stackFoldIn]; ring) rfl
  snd_eq_one _ _ h := h

/-- The right cylinder near the incoming end. -/
def stackRightInMap : BandMap where
  toFun := stackRightIn
  continuous_toFun := continuous_stackRightIn
  mapsTo _ hp := (stackIn_mem hp).2.2
  band σ := (3 + σ) / 4
  map_top σ _ := Prod.ext (by simp only [stackRightIn]; ring) rfl
  snd_eq_one _ _ h := h

/-- The left cylinder near the seam. -/
def stackLeftOutMap (T : SqueezeProfile) : BandMap where
  toFun := stackLeftOut T
  continuous_toFun := continuous_stackLeftOut T
  mapsTo _ hp := (stackOut_mem hp).1
  band σ := (1 - σ) / 4
  map_top _ _ := Prod.ext rfl T.isProfile.map_one
  snd_eq_one _ hp h := (T.eq_one_iff hp.2).1 h

/-- The fold near the seam. -/
def stackFoldOutMap (T : SqueezeProfile) : BandMap where
  toFun := stackFoldOut T
  continuous_toFun := continuous_stackFoldOut T
  mapsTo _ hp := (stackOut_mem hp).2.1
  band σ := 1 / 4 + σ / 2
  map_top σ _ := by
    simp only [stackFoldOut, T.isProfile.map_one, sub_self,
      min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
      min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), mul_zero, sub_zero, Prod.mk.injEq, and_true]
    ring
  snd_eq_one _ hp h := stackFoldOut_snd_eq_one hp h

/-- The right cylinder near the seam. -/
def stackRightOutMap : BandMap where
  toFun := stackRightOut
  continuous_toFun := continuous_stackRightOut
  mapsTo _ hp := ⟨⟨by simp only [stackRightOut]; linarith [hp.1.1],
    by simp only [stackRightOut]; linarith [hp.1.2]⟩, hp.2⟩
  band σ := (3 + σ) / 4
  map_top _ _ := rfl
  snd_eq_one _ _ h := h

/-- Near the two ends the left cylinder has one band. -/
theorem stackLeft_band (T : SqueezeProfile) (σ : Icc (0 : ℝ) 1) :
    stackLeftInMap.bandIcc σ = (stackLeftOutMap T).bandIcc σ := rfl

/-- Near the two ends the fold has one band. -/
theorem stackFold_band (T : SqueezeProfile) (σ : Icc (0 : ℝ) 1) :
    stackFoldInMap.bandIcc σ = (stackFoldOutMap T).bandIcc σ := rfl

/-- Near the two ends the right cylinder has one band. -/
theorem stackRight_band (σ : Icc (0 : ℝ) 1) :
    stackRightInMap.bandIcc σ = stackRightOutMap.bandIcc σ := rfl

variable {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N) (T : SqueezeProfile)

/-- The piece of the cylinder over the first half of the target. -/
def stackLeft : Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier :=
  collarLift S stackLeftInMap (stackLeftOutMap T) (stackLeft_band T)

/-- The piece of the fold. -/
def stackFold : Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier :=
  collarLift S stackFoldInMap (stackFoldOutMap T) (stackFold_band T)

/-- The piece of the cylinder over the second half of the target, its points read on `S`. -/
def stackRight : Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier :=
  collarLift S stackRightInMap stackRightOutMap stackRight_band

/-- The profile `T` describes the squeeze `U` of a bordism along its incoming collar, which makes
room for a cylinder: below the height `1 / 2` of the profile is the cylinder, above it the
collar of height one, and the rest is fixed. -/
def IsSqueeze {S' : BordismB N M} (T : SqueezeProfile)
    (U : S'.carrier → (glue (BordismB.cylinder N) S').carrier) : Prop :=
  (∀ (t u : Icc (0 : ℝ) 1) (y : N.carrier), 2 * T.toFun t = u →
      U (colIn S' (t, y)) = glueL _ S' ((cylinderDiffeomorph N).symm (u, y))) ∧
  (∀ (t t' : Icc (0 : ℝ) 1) (y : N.carrier), 2 * T.toFun t = 1 + t' →
      U (colIn S' (t, y)) = glueR _ S' (colIn S' (t', y))) ∧
  ∀ p, p ∉ S'.inCollar '' {q | halfLineCoord q.1 < 1} → U p = glueR _ S' p

/-- Every profile has an inverse profile. -/
theorem IsProfile.exists_inverse {f : ℝ → ℝ} (hf : IsProfile f) :
    ∃ g, IsProfile g ∧ ∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1 ∧ f (g x) = x := by
  let F : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun x => ⟨f x, hf.mem x.2⟩
  let e := StrictMono.orderIsoOfSurjective F (fun a b h => hf.strictMonoOn a.2 b.2 h) fun y => by
    obtain ⟨x, hx, he⟩ := hf.exists_eq y.2
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  refine ⟨fun x => e.symm (projIcc 0 1 zero_le_one x), ⟨continuous_subtype_val.comp
    (e.symm.toHomeomorph.continuous.comp continuous_projIcc), fun a ha b hb hab => ?_, ?_, ?_⟩,
    fun x hx => ⟨(e.symm _).2, ?_⟩⟩
  · refine e.symm.strictMono ?_
    rw [projIcc_of_mem _ ha, projIcc_of_mem _ hb]
    exact hab
  · rw [projIcc_left]
    exact congrArg Subtype.val e.symm.map_bot
  · rw [projIcc_right]
    exact congrArg Subtype.val e.symm.map_top
  · have h : f (e.symm (projIcc 0 1 zero_le_one x) : ℝ) = projIcc 0 1 zero_le_one x :=
      congrArg Subtype.val (e.apply_symm_apply (projIcc 0 1 zero_le_one x))
    simp only
    rw [h, projIcc_of_mem _ hx]

/-- The left unit isomorphism is a squeeze described by a profile: the inverse of its profile,
with the times of the cylinder and of the line changed to halves. -/
theorem exists_isSqueeze (S' : BordismB N M) :
    ∃ T : SqueezeProfile, IsSqueeze T (leftUnitDiffeo S' 1 one_pos).symm := by
  obtain ⟨ψ, hψ, hL, hR, hcore, hout⟩ := exists_leftUnit_profile S'
  obtain ⟨g, hg, hψg⟩ := hψ.exists_inverse
  have hρm : StrictMono fun x : ℝ => min (2 * x) ((2 * x + 1) / 3) := fun a b h =>
    lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt (by linarith))
  refine ⟨⟨fun t => min (2 * g t) ((2 * g t + 1) / 3), ⟨(continuous_const.mul hg.continuous).min
      (((continuous_const.mul hg.continuous).add continuous_const).div_const _),
      fun a ha b hb h => hρm (hg.strictMonoOn ha hb h), by simp [hg.map_zero],
      by norm_num [hg.map_one]⟩⟩, fun t u y ht => ?_, fun t v y ht => ?_, fun p hp => ?_⟩
  all_goals refine (show ∀ x z, x = leftUnitDiffeo S' 1 one_pos z →
      (leftUnitDiffeo S' 1 one_pos).symm x = z from fun _ _ e => by
    rw [e, CollarDiffeo.symm_apply_apply]) _ _ ?_
  · simp only at ht
    obtain ⟨-, he⟩ := hψg t t.2
    have hgt : g t = (u : ℝ) / 4 := by
      rcases min_cases (2 * g t) ((2 * g t + 1) / 3) with ⟨e, -⟩ | ⟨e, h⟩ <;> rw [e] at ht <;>
        linarith [u.2.2]
    rw [hL, ← hgt, he]
    rfl
  · simp only at ht
    obtain ⟨-, he⟩ := hψg t t.2
    have hgt : g t = 1 / 4 + 3 * (v : ℝ) / 4 := by
      rcases min_cases (2 * g t) ((2 * g t + 1) / 3) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] at ht <;>
        linarith [v.2.1]
    rw [hR, ← hgt, he]
    rfl
  · rcases exists_colIn_or S' p with ⟨t, x, ht, rfl⟩ | ⟨t, x, -, rfl⟩ | h
    · exact absurd ⟨(halfLineMk t, x), by simpa [max_eq_left t.2.1] using ht, rfl⟩ hp
    · exact (hout _).symm
    · exact (hcore _ h).symm

variable {S T}

/-- The pieces are continuous. -/
theorem continuous_stack :
    Continuous (stackLeft S T) ∧ Continuous (stackFold S T) ∧ Continuous (stackRight S) :=
  ⟨continuous_collarLift, continuous_collarLift, continuous_collarLift⟩

/-- Equal parameters in coordinates. -/
theorem eq_of_coe_eq {σ σ' t t' : Icc (0 : ℝ) 1}
    (h : ((σ : ℝ), (t : ℝ)) = ((σ' : ℝ), (t' : ℝ))) : σ = σ' ∧ t = t' :=
  ⟨Subtype.ext (congrArg Prod.fst h :), Subtype.ext (congrArg Prod.snd h :)⟩

/-- The left cylinder is embedded. -/
theorem injective_stackLeft : Injective (stackLeft S T) := fun a b h => by
  rcases (collarLift_eq_iff a b).1 h with ⟨-, hp, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
    ⟨t, t', y, ha, hb, he⟩
  · refine Prod.ext (Subtype.ext ?_) hp.symm
    have := congrArg Subtype.val hσ
    simp only [BandMap.bandIcc, stackLeftInMap] at this
    linarith
  · obtain ⟨hs, rfl⟩ := eq_of_coe_eq ((stackLeftIn_eq_iff mem_square).1 (square_eq_iff.1 he))
    exact Prod.ext hs (ha.trans hb.symm)
  · obtain ⟨hs, rfl⟩ :=
      eq_of_coe_eq ((stackLeftOut_eq_iff mem_square mem_square).1 (square_eq_iff.1 he))
    exact Prod.ext hs (ha.trans hb.symm)

/-- The right cylinder is embedded. -/
theorem injective_stackRight : Injective (stackRight S) := fun a b h => by
  rcases (collarLift_eq_iff a b).1 h with ⟨-, hp, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
    ⟨t, t', y, ha, hb, he⟩
  · refine Prod.ext (Subtype.ext ?_) hp.symm
    have := congrArg Subtype.val hσ
    simp only [BandMap.bandIcc, stackRightInMap] at this
    linarith
  · obtain ⟨hs, rfl⟩ := eq_of_coe_eq ((stackRightIn_eq_iff mem_square).1 (square_eq_iff.1 he))
    exact Prod.ext hs (ha.trans hb.symm)
  · obtain ⟨hs, rfl⟩ := eq_of_coe_eq (stackRightOut_eq_iff.1 (square_eq_iff.1 he))
    exact Prod.ext hs (ha.trans hb.symm)

/-- The piece of the fold has the collapse of a fold. -/
theorem stackFold_eq_iff (a b : Icc (0 : ℝ) 1 × S.carrier) :
    stackFold S T a = stackFold S T b ↔
      a = b ∨ ∃ y, a.2 = S.outCollar (halfLineMk 0, y) ∧
        b.2 = S.outCollar (halfLineMk 0, y) := by
  constructor
  · intro h
    rcases (collarLift_eq_iff a b).1 h with ⟨-, hp, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
      ⟨t, t', y, ha, hb, he⟩
    · refine .inl (Prod.ext (Subtype.ext ?_) hp.symm)
      have := congrArg Subtype.val hσ
      simp only [BandMap.bandIcc, stackFoldInMap] at this
      linarith
    · obtain ⟨hs, rfl⟩ :=
        eq_of_coe_eq ((stackFoldIn_eq_iff mem_square).1 (square_eq_iff.1 he))
      exact .inl (Prod.ext hs (ha.trans hb.symm))
    · rcases (stackFoldOut_eq_iff mem_square mem_square).1 (square_eq_iff.1 he) with
        h' | ⟨h₁, h₂⟩
      · obtain ⟨hs, rfl⟩ := eq_of_coe_eq h'
        exact .inl (Prod.ext hs (ha.trans hb.symm))
      · exact .inr ⟨y, by rw [ha, show t = left from Subtype.ext h₁, colOut_zero],
          by rw [hb, show t' = left from Subtype.ext h₂, colOut_zero]⟩
  · rintro (rfl | ⟨y, ha, hb⟩)
    · rfl
    · exact (collarLift_eq_iff a b).2 (.inr (.inr ⟨left, left, y, ha, hb,
        square_eq_iff.2 ((stackFoldOut_eq_iff mem_square mem_square).2 (.inr ⟨rfl, rfl⟩))⟩))

/-- The two cylinders do not meet. -/
theorem stackLeft_ne_stackRight (a b : Icc (0 : ℝ) 1 × S.carrier) :
    stackLeft S T a ≠ stackRight S b := fun h => by
  rcases (collarLift_eq_iff a b).1 h with ⟨-, -, hσ⟩ | ⟨t, t', x, -, -, he⟩ |
    ⟨t, t', y, -, -, he⟩
  · have := congrArg Subtype.val hσ
    simp only [BandMap.bandIcc, stackLeftInMap, stackRightInMap] at this
    linarith [a.1.2.1, b.1.2.1]
  · exact stackLeftIn_ne_right mem_square mem_square (square_eq_iff.1 he)
  · exact stackLeftOut_ne_right mem_square mem_square (square_eq_iff.1 he)

/-- The fold and the left cylinder meet exactly along the first half of the target. -/
theorem stackFold_eq_left_iff (a b : Icc (0 : ℝ) 1 × S.carrier) :
    stackFold S T a = stackLeft S T b ↔
      ∃ p, stackFold S T a = stackFold S T (left, p) ∧ b = (left, p) := by
  have seam : ∀ p, stackFold S T (left, p) = stackLeft S T (left, p) := fun p => by
    rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
    · exact (collarLift_eq_iff _ _).2 (.inr (.inl ⟨t, t, x, rfl, rfl,
        square_eq_iff.2
          ((stackLeftIn_eq_fold_iff mem_square mem_square).2 ⟨rfl, rfl, rfl⟩).symm⟩))
    · exact (collarLift_eq_iff _ _).2 (.inr (.inr ⟨t, t, y, rfl, rfl, square_eq_iff.2
        ((stackLeftOut_eq_fold_iff mem_square mem_square).2 ⟨rfl, rfl, .inl rfl⟩).symm⟩))
    · exact (collarLift_eq_iff _ _).2 (.inl ⟨hp, rfl,
        Subtype.ext (by simp [BandMap.bandIcc, stackFoldInMap, stackLeftInMap])⟩)
  refine ⟨fun h => ⟨b.2, ?_⟩, fun ⟨p, ha, hb⟩ => ha.trans (hb ▸ seam p)⟩
  rw [stackFold_eq_iff]
  rcases (collarLift_eq_iff a b).1 h with ⟨-, hp, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
    ⟨t, t', y, ha, hb, he⟩
  · have := congrArg Subtype.val hσ
    simp only [BandMap.bandIcc, stackFoldInMap, stackLeftInMap] at this
    exact ⟨.inl (Prod.ext (Subtype.ext (by show _ = (0 : ℝ); linarith [a.1.2.1, b.1.2.1]))
        hp.symm),
      Prod.ext (Subtype.ext (by show _ = (0 : ℝ); linarith [a.1.2.1, b.1.2.1])) rfl⟩
  · obtain ⟨h₁, h₂, h₃⟩ :=
      (stackLeftIn_eq_fold_iff mem_square mem_square).1 (square_eq_iff.1 he).symm
    obtain rfl : t' = t := Subtype.ext h₃
    exact ⟨.inl (Prod.ext (Subtype.ext h₂) (ha.trans hb.symm)),
      Prod.ext (Subtype.ext h₁) rfl⟩
  · obtain ⟨h₁, h₂, h₃⟩ :=
      (stackLeftOut_eq_fold_iff mem_square mem_square).1 (square_eq_iff.1 he).symm
    obtain rfl : t' = t := Subtype.ext h₂
    refine ⟨?_, Prod.ext (Subtype.ext h₁) rfl⟩
    rcases h₃ with h₃ | h₃
    · exact .inl (Prod.ext (Subtype.ext h₃) (ha.trans hb.symm))
    · exact .inr ⟨y, by rw [ha, show t' = left from Subtype.ext h₃, colOut_zero],
        by rw [hb, show t' = left from Subtype.ext h₃, colOut_zero]⟩

/-- The side of the left cylinder over the seam is the first quarter, run backwards. -/
theorem stackLeft_out (u : Icc (0 : ℝ) 1) (y : N.carrier) :
    stackLeft S T (u, S.outCollar (halfLineMk 0, y)) =
      (downArm u, S.outCollar (halfLineMk 0, y)) := by
  have e : (stackLeftOutMap T).square (u, left) = (downArm u, left) :=
    Prod.ext (Subtype.ext rfl) (Subtype.ext T.isProfile.map_zero)
  rw [← colOut_zero, stackLeft, collarLift_colOut, e]

/-- The side of the right cylinder over the seam is the last quarter. -/
theorem stackRight_out (u : Icc (0 : ℝ) 1) (y : N.carrier) :
    stackRight S (u, S.outCollar (halfLineMk 0, y)) =
      (upArm u, S.outCollar (halfLineMk 0, y)) := by
  have e : stackRightOutMap.square (u, left) = (upArm u, left) :=
    Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  rw [← colOut_zero, stackRight, collarLift_colOut, e]

/-- A piece whose map near the seam reaches the height zero only from it meets the segments over
the outgoing end only in its own. -/
theorem snd_eq_out_of_stack {b b' : BandMap} {hb : ∀ σ, b.bandIcc σ = b'.bandIcc σ}
    (h0 : ∀ q ∈ unitSquare, (b'.toFun q).2 = 0 → q.2 = 0) {a : Icc (0 : ℝ) 1 × S.carrier}
    {y : N.carrier} (h : (collarLift S b b' hb a).2 = S.outCollar (halfLineMk 0, y)) :
    a.2 = S.outCollar (halfLineMk 0, y) := by
  obtain ⟨σ, p⟩ := a
  rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y', -, rfl⟩ | hp
  · rw [collarLift_colIn] at h
    exact (colIn_ne_colOut S _ (left, y) h).elim
  · rw [collarLift_colOut] at h
    obtain ⟨ht, rfl⟩ := Prod.mk.inj (injective_colOut S (h.trans (colOut_zero y).symm))
    obtain rfl : t = left :=
      Subtype.ext (h0 ((σ : ℝ), (t : ℝ)) mem_square (congrArg Subtype.val ht :))
    rfl
  · rw [collarLift_core σ hp] at h
    exact h

section Squeeze

variable {S' : BordismB N M} {r : S.carrier ≃ₜ S'.carrier}
  {U : S'.carrier → (glue (BordismB.cylinder N) S').carrier}

/-- A point of the cylinder and a point of the squeezed bordism are one point of the gluing only
on the seam. -/
theorem eq_one_of_glueL_eq_glueR {u : Icc (0 : ℝ) 1} {y : N.carrier} {w : S'.carrier}
    (h : glueL (BordismB.cylinder N) S' ((cylinderDiffeomorph N).symm (u, y)) =
      glueR (BordismB.cylinder N) S' w) : u = right ∧ w = S'.inCollar (halfLineMk 0, y) := by
  obtain ⟨z, hz, hw⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1 h
  have := congrArg (cylinderDiffeomorph N) hz
  rw [Diffeomorph.apply_symm_apply, BordismB.cylinderDiffeomorph_outCollar_zero] at this
  obtain ⟨hu, rfl⟩ := Prod.mk.inj this
  exact ⟨Subtype.ext (congrArg Subtype.val hu), hw⟩

/-- The seam of the fold and the right cylinder at the middle of the upper leg. -/
theorem stackRight_out_left (y : N.carrier) :
    stackRight S (left, S.outCollar (halfLineMk 0, y)) =
      (bottomArm right, S.outCollar (halfLineMk 0, y)) := by
  rw [stackRight_out]
  exact Prod.ext (Subtype.ext (by simp [upArm, bottomArm]; norm_num)) rfl

/-- A point of the second half of the target either stays in the right cylinder or is filled by
the cylinder of the squeeze, and the fold places it accordingly. -/
theorem stackFold_right_cases (hr : ∀ t y, r (S.outCollar (t, y)) = S'.inCollar (t, y))
    (hU : IsSqueeze T U) (p : S.carrier) :
    (∃ p', U (r p) = glueR _ S' (r p') ∧ stackFold S T (right, p) = stackRight S (left, p')) ∨
      ∃ u y, U (r p) = glueL _ S' ((cylinderDiffeomorph N).symm (u, y)) ∧
        stackFold S T (right, p) = (bottomArm u, S.outCollar (halfLineMk 0, y)) := by
  have hrc : ∀ (t : Icc (0 : ℝ) 1) y, r (colOut S (t, y)) = colIn S' (t, y) := fun t y => hr _ y
  have hfix : p ∉ S.outCollar '' {q | halfLineCoord q.1 < 1} → U (r p) = glueR _ S' (r p) :=
    fun h => hU.2.2 _ fun ⟨q, hq, he⟩ => h ⟨q, hq, r.injective ((hr q.1 q.2).trans he)⟩
  rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
  · refine .inl ⟨_, hfix fun ⟨q, _, he⟩ =>
      disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ ⟨q, he⟩, ?_⟩
    exact (collarLift_eq_iff _ _).2 (.inr (.inl ⟨t, t, x, rfl, rfl,
      square_eq_iff.2 ((stackFoldIn_eq_right_iff mem_square mem_square).2 ⟨rfl, rfl, rfl⟩)⟩))
  · obtain ⟨h0, h1⟩ := T.isProfile.mem t.2
    rcases le_total (2 * T.toFun t) 1 with hle | hle
    · refine .inr ⟨⟨2 * T.toFun t, by linarith, hle⟩, y,
        by rw [hrc]; exact hU.1 t _ y rfl, ?_⟩
      have e : (stackFoldOutMap T).square (right, t) =
          (bottomArm ⟨2 * T.toFun t, by linarith, hle⟩, left) := by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show 1 / 4 + 1 * min (T.toFun t) (1 / 2) = 1 / 4 + 2 * T.toFun t / 2
          rw [min_eq_left (by linarith)]
          ring
        · show T.toFun t - 1 * min (T.toFun t) (1 - T.toFun t) = 0
          rw [min_eq_left (by linarith)]
          ring
      rw [stackFold, collarLift_colOut, e, colOut_zero]
    · refine .inl ⟨colOut S (⟨2 * T.toFun t - 1, by linarith, by linarith⟩, y), ?_, ?_⟩
      · rw [hrc, hrc]
        exact hU.2.1 t _ y (by simp)
      · refine (collarLift_eq_iff _ _).2 (.inr (.inr ⟨t, _, y, rfl, rfl, square_eq_iff.2
          ((stackFoldOut_eq_right_iff mem_square mem_square).2 ⟨rfl, rfl, ?_⟩)⟩))
        show 2 * T.toFun t = 1 + (2 * T.toFun t - 1)
        ring
  · refine .inl ⟨p, hfix fun h => ?_, ?_⟩
    · exact hp (.inr h)
    · exact (collarLift_eq_iff _ _).2 (.inl ⟨hp, rfl, Subtype.ext (by
        simp [BandMap.bandIcc, stackFoldInMap, stackRightInMap]; norm_num)⟩)

/-- The part of the second half of the target which the squeeze fills with the cylinder lands on
the middle half of the segments over the outgoing end. -/
theorem stackFold_of_squeezed (hr : ∀ t y, r (S.outCollar (t, y)) = S'.inCollar (t, y))
    (hU : IsSqueeze T U) {p : S.carrier} {u : Icc (0 : ℝ) 1} {y : N.carrier}
    (h : U (r p) = glueL _ S' ((cylinderDiffeomorph N).symm (u, y))) :
    stackFold S T (right, p) = (bottomArm u, S.outCollar (halfLineMk 0, y)) := by
  rcases stackFold_right_cases hr hU p with ⟨p', hp', hF⟩ | ⟨u', y', hp', hF⟩
  · obtain ⟨rfl, hw⟩ := eq_one_of_glueL_eq_glueR (h.symm.trans hp')
    obtain rfl := r.injective (hw.trans (hr _ y).symm)
    rw [hF, stackRight_out_left]
  · have := (isGluing_glueL_glueR _ _).injective_left (h.symm.trans hp')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((cylinderDiffeomorph N).symm.injective this)
    exact hF

/-- The fold and the right cylinder meet exactly along the part of the second half of the target
which the squeeze does not fill. -/
theorem stackFold_eq_right_iff (hr : ∀ t y, r (S.outCollar (t, y)) = S'.inCollar (t, y))
    (hU : IsSqueeze T U) (a b : Icc (0 : ℝ) 1 × S.carrier) :
    stackFold S T a = stackRight S b ↔
      ∃ p p', U (r p) = glueR _ S' (r p') ∧ stackFold S T a = stackFold S T (right, p) ∧
        b = (left, p') := by
  constructor
  · intro h
    have hb1 : b.1 = left ∧ a.1 = right := by
      rcases (collarLift_eq_iff a b).1 h with ⟨-, -, hσ⟩ | ⟨t, t', x, -, -, he⟩ |
        ⟨t, t', y, -, -, he⟩
      · have := congrArg Subtype.val hσ
        simp only [BandMap.bandIcc, stackFoldInMap, stackRightInMap] at this
        exact ⟨Subtype.ext (by show _ = (0 : ℝ); linarith [a.1.2.2, b.1.2.1]),
          Subtype.ext (by show _ = (1 : ℝ); linarith [a.1.2.2, b.1.2.1])⟩
      · obtain ⟨h₁, h₂, -⟩ :=
          (stackFoldIn_eq_right_iff mem_square mem_square).1 (square_eq_iff.1 he)
        exact ⟨Subtype.ext h₂, Subtype.ext h₁⟩
      · obtain ⟨h₁, h₂, -⟩ :=
          (stackFoldOut_eq_right_iff mem_square mem_square).1 (square_eq_iff.1 he)
        exact ⟨Subtype.ext h₂, Subtype.ext h₁⟩
    obtain ⟨σ, p⟩ := a
    obtain ⟨σ', p'⟩ := b
    obtain ⟨rfl, rfl⟩ := hb1
    rcases stackFold_right_cases hr hU p with ⟨p'', hp, hF⟩ | ⟨u, y, hp, hF⟩
    · exact ⟨p, p'', hp, rfl, injective_stackRight (h.symm.trans hF)⟩
    · -- only the top of the filled part meets the right cylinder
      have h2 : (stackRight S (left, p')).2 = S.outCollar (halfLineMk 0, y) := by
        rw [← h, hF]
      have h1 : ((stackRight S (left, p')).1 : ℝ) = 1 / 4 + (u : ℝ) / 2 := by
        rw [← h, hF]; rfl
      obtain rfl : p' = S.outCollar (halfLineMk 0, y) :=
        snd_eq_out_of_stack (b := stackRightInMap) (b' := stackRightOutMap)
          (fun q _ hq => hq) h2
      rw [stackRight_out_left] at h1
      obtain rfl : u = right := Subtype.ext (by
        show (u : ℝ) = 1
        simp only [bottomArm] at h1
        linarith)
      refine ⟨p, _, hp.trans ?_, rfl, rfl⟩
      rw [hr]
      refine ((isGluing_glueL_glueR _ _).eq_iff _ _).2
        ⟨y, (cylinderDiffeomorph N).injective ?_, rfl⟩
      refine ((cylinderDiffeomorph N).apply_symm_apply _).trans ?_
      exact (BordismB.cylinderDiffeomorph_outCollar_zero y).symm
  · rintro ⟨p, p', hp, hF, rfl⟩
    rw [hF]
    rcases stackFold_right_cases hr hU p with ⟨p'', hp', hF'⟩ | ⟨u, y, hp', hF'⟩
    · rw [hF', r.injective ((isGluing_glueL_glueR _ _).injective_right (hp'.symm.trans hp))]
    · obtain ⟨rfl, hw⟩ := eq_one_of_glueL_eq_glueR (hp'.symm.trans hp)
      obtain rfl := r.injective (hw.trans (hr _ y).symm)
      rw [hF', stackRight_out_left]

/-- The points of the fold over the outgoing end come from that part of the target. -/
theorem exists_of_stackFold_eq_out (hr : ∀ t y, r (S.outCollar (t, y)) = S'.inCollar (t, y))
    (hU : IsSqueeze T U) {a : Icc (0 : ℝ) 1 × S.carrier} {y : N.carrier}
    (h : (stackFold S T a).2 = S.outCollar (halfLineMk 0, y)) :
    ∃ p u, U (r p) = glueL _ S' ((cylinderDiffeomorph N).symm (u, y)) ∧
      stackFold S T a = stackFold S T (right, p) := by
  obtain ⟨σ, p⟩ := a
  rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y', -, rfl⟩ | hp
  · rw [stackFold, collarLift_colIn] at h
    exact (colIn_ne_colOut S _ (left, y) h).elim
  · rw [stackFold, collarLift_colOut] at h
    obtain ⟨ht, rfl⟩ := Prod.mk.inj (injective_colOut S (h.trans (colOut_zero y).symm))
    have h2 : (stackFoldOut T ((σ : ℝ), (t : ℝ))).2 = 0 := congrArg Subtype.val ht
    rcases (stackFoldOut_snd_eq_zero_iff mem_square).1 h2 with h0 | ⟨h1, hle⟩
    · obtain rfl : t = left := Subtype.ext h0
      refine ⟨colOut S (left, y'), left, ?_, ?_⟩
      · rw [colOut_zero, hr]
        exact hU.1 left left y' (by simp [T.isProfile.map_zero])
      · exact (stackFold_eq_iff _ _).2 (.inr ⟨y', rfl, rfl⟩)
    · obtain rfl : σ = right := Subtype.ext h1
      obtain ⟨h0, -⟩ := T.isProfile.mem t.2
      refine ⟨_, ⟨2 * T.toFun t, by linarith, by simp only at hle; linarith⟩, ?_, rfl⟩
      rw [colOut, hr]
      exact hU.1 t _ y' rfl
  · rw [stackFold, collarLift_core _ hp] at h
    have := (colOut_mem_core_iff S (left, y)).1 ((colOut_zero (S := S) y).symm ▸ h ▸ hp)
    exact (zero_ne_one this).elim

end Squeeze

/-- The outer sides of the cylinders are the upper halves of the outer quarters. -/
theorem stackLeft_in (u : Icc (0 : ℝ) 1) (x : M.carrier) :
    stackLeft S T (u, S.inCollar (halfLineMk 0, x)) =
      (downArm (Model.upperHalf u), S.inCollar (halfLineMk 0, x)) := by
  have e : stackLeftInMap.square (u, left) = (downArm (Model.upperHalf u), left) :=
    Prod.ext (Subtype.ext (by
      show (1 - (u : ℝ)) * (1 + 0) / 8 = (1 - ((u : ℝ) + 1) / 2) / 4
      ring)) (Subtype.ext rfl)
  rw [← colIn_zero, stackLeft, collarLift_colIn, e]

/-- The outer side of the right cylinder is the upper half of the last quarter. -/
theorem stackRight_in (u : Icc (0 : ℝ) 1) (x : M.carrier) :
    stackRight S (u, S.inCollar (halfLineMk 0, x)) =
      (upArm (Model.upperHalf u), S.inCollar (halfLineMk 0, x)) := by
  have e : stackRightInMap.square (u, left) = (upArm (Model.upperHalf u), left) :=
    Prod.ext (Subtype.ext (by
      show 1 - (1 - (u : ℝ)) * (1 + 0) / 8 = (3 + ((u : ℝ) + 1) / 2) / 4
      ring)) (Subtype.ext rfl)
  rw [← colIn_zero, stackRight, collarLift_colIn, e]

/-- The arms of the fold are the lower halves of the outer quarters and the middle half. -/
theorem stackFold_arms (u : Icc (0 : ℝ) 1) (x : M.carrier) :
    stackFold S T (downArm u, S.inCollar (halfLineMk 0, x)) =
        (downArm (Model.lowerHalf u), S.inCollar (halfLineMk 0, x)) ∧
      stackFold S T (bottomArm u, S.inCollar (halfLineMk 0, x)) =
        (bottomArm u, S.inCollar (halfLineMk 0, x)) ∧
      stackFold S T (upArm u, S.inCollar (halfLineMk 0, x)) =
        (upArm (Model.lowerHalf u), S.inCollar (halfLineMk 0, x)) := by
  have e : ∀ s s' : Icc (0 : ℝ) 1, stackArm s = s' →
      stackFold S T (s, S.inCollar (halfLineMk 0, x)) = (s', S.inCollar (halfLineMk 0, x)) :=
    fun s s' h => by
      have : stackFoldInMap.square (s, left) = (s', left) :=
        Prod.ext (Subtype.ext (by
          show (1 - (0 : ℝ)) * stackArm s + 0 * (1 / 4 + (s : ℝ) / 2) = s'
          rw [h]; ring)) (Subtype.ext rfl)
      rw [← colIn_zero, stackFold, collarLift_colIn, this]
  obtain ⟨h0, h1⟩ := u.2
  refine ⟨e _ _ ?_, e _ _ ?_, e _ _ ?_⟩ <;>
    simp only [downArm, bottomArm, upArm, Model.lowerHalf]
  · rw [stackArm_of_le (by linarith)]; ring
  · exact stackArm_of_mem (by linarith) (by linarith)
  · rw [stackArm_of_ge (by linarith)]; ring

/-- The left cylinder meets the segments over the outgoing end in its side. -/
theorem stackLeft_snd_eq_out_iff (a : Icc (0 : ℝ) 1 × S.carrier) (y : N.carrier) :
    (stackLeft S T a).2 = S.outCollar (halfLineMk 0, y) ↔
      a.2 = S.outCollar (halfLineMk 0, y) :=
  ⟨fun h => snd_eq_out_of_stack (b := stackLeftInMap) (b' := stackLeftOutMap T)
    (fun _ hq hq' => (T.eq_zero_iff hq.2).1 hq') (a := a) h, fun h => by
    rw [show a = (a.1, S.outCollar (halfLineMk 0, y)) from Prod.ext rfl h, stackLeft_out]⟩

/-- The right cylinder meets the segments over the outgoing end in its side. -/
theorem stackRight_snd_eq_out_iff (a : Icc (0 : ℝ) 1 × S.carrier) (y : N.carrier) :
    (stackRight S a).2 = S.outCollar (halfLineMk 0, y) ↔
      a.2 = S.outCollar (halfLineMk 0, y) :=
  ⟨fun h => snd_eq_out_of_stack (b := stackRightInMap) (b' := stackRightOutMap)
    (fun _ _ hq => hq) (a := a) h, fun h => by
    rw [show a = (a.1, S.outCollar (halfLineMk 0, y)) from Prod.ext rfl h, stackRight_out]⟩

/-- The pieces cover `[0, 1] × S`. -/
theorem stack_cover (c : Icc (0 : ℝ) 1 × S.carrier) :
    c ∈ range (stackLeft S T) ∪ range (stackFold S T) ∪ range (stackRight S) := by
  obtain ⟨s, p⟩ := c
  rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
  · have key : ∀ {b b' : BandMap} {h} {q : ℝ × ℝ}, q ∈ unitSquare →
        b.toFun q = ((s : ℝ), (t : ℝ)) →
        (s, colIn S (t, x)) ∈ range (collarLift S b b' h) := fun {b b' h q} hq he => by
      refine ⟨(⟨q.1, hq.1⟩, colIn S (⟨q.2, hq.2⟩, x)), ?_⟩
      have e : b.square (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩) = (s, t) :=
        Prod.ext (Subtype.ext (congrArg Prod.fst he :)) (Subtype.ext (congrArg Prod.snd he :))
      rw [collarLift_colIn, e]
    rcases exists_stackIn_eq (p := ((s : ℝ), (t : ℝ))) mem_square with
      ⟨q, hq, he⟩ | ⟨q, hq, he⟩ | ⟨q, hq, he⟩
    exacts [.inl (.inl (key hq he)), .inl (.inr (key hq he)), .inr (key hq he)]
  · have key : ∀ {b b' : BandMap} {h} {q : ℝ × ℝ}, q ∈ unitSquare →
        b'.toFun q = ((s : ℝ), (t : ℝ)) →
        (s, colOut S (t, y)) ∈ range (collarLift S b b' h) := fun {b b' h q} hq he => by
      refine ⟨(⟨q.1, hq.1⟩, colOut S (⟨q.2, hq.2⟩, y)), ?_⟩
      have e : b'.square (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩) = (s, t) :=
        Prod.ext (Subtype.ext (congrArg Prod.fst he :)) (Subtype.ext (congrArg Prod.snd he :))
      rw [collarLift_colOut, e]
    rcases exists_stackOut_eq (T := T) (p := ((s : ℝ), (t : ℝ))) mem_square with
      ⟨q, hq, he⟩ | ⟨q, hq, he⟩ | ⟨q, hq, he⟩
    exacts [.inl (.inl (key hq he)), .inl (.inr (key hq he)), .inr (key hq he)]
  · have hs₀ : (0 : ℝ) ≤ s := s.2.1
    have hs₁ : (s : ℝ) ≤ 1 := s.2.2
    rcases le_total (s : ℝ) (1 / 4) with h | h
    · refine .inl (.inl ⟨(⟨1 - 4 * s, by constructor <;> linarith⟩, p), ?_⟩)
      exact (collarLift_core _ hp).trans
        (Prod.ext (Subtype.ext (by simp [BandMap.bandIcc, stackLeftInMap])) rfl)
    rcases le_total (s : ℝ) (3 / 4) with h' | h'
    · refine .inl (.inr ⟨(⟨2 * s - 1 / 2, by constructor <;> linarith⟩, p), ?_⟩)
      exact (collarLift_core _ hp).trans
        (Prod.ext (Subtype.ext (by simp [BandMap.bandIcc, stackFoldInMap]; ring)) rfl)
    · refine .inr ⟨(⟨4 * s - 3, by constructor <;> linarith⟩, p), ?_⟩
      exact (collarLift_core _ hp).trans
        (Prod.ext (Subtype.ext (by simp [BandMap.bandIcc, stackRightInMap])) rfl)

end BordismPresentation.Fold
