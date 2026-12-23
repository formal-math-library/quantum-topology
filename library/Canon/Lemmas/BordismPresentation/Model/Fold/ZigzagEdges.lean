/-
The boundary of the zigzag of a fold inside the product of the segment and the surface.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.Tiles
import Canon.Lemmas.BordismPresentation.Model.Fold.UnitEdge
import Canon.Lemmas.BordismPresentation.Model.ShapeGlue

/-!
# The edges of a zigzag and their straightening

The four tiles of the zigzag of a fold of `S` put the source, the target and the two sides of the
composite on the boundary of `[0, 1] × S`: the source and the target over the two ends, squeezed
into the collars, and the two sides stacked.  A homeomorphism of `[0, 1] × S` straightens the
sides and turns the source and the target into the two unit isomorphisms of the gluing.

## Main definitions

* `BordismPresentation.Fold.sideIn`, `sideOut`: the heights of the two sides.

## Main results

* `BordismPresentation.Fold.exists_straighten`: the homeomorphism.
-/

open scoped Manifold ContDiff
open Set Function BordismB
open BordismPresentation.Model (lowerHalf upperHalf)
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Fold

/-- The height of the side over the incoming end: the first half of the parameters fills three
quarters of the segment. -/
def sideIn (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨min (3 * (u : ℝ) / 2) ((1 + u) / 2),
    le_min (by linarith [u.2.1]) (by linarith [u.2.1]),
    (min_le_right _ _).trans (by linarith [u.2.2])⟩

/-- The height of the side over the outgoing end: the first half of the parameters fills a
quarter of the segment. -/
def sideOut (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨max ((u : ℝ) / 2) ((3 * u - 1) / 2), le_max_of_le_left (by linarith [u.2.1]),
    max_le (by linarith [u.2.2]) (by linarith [u.2.2])⟩

/-- The inverse of the height of the side over the incoming end. -/
theorem isProfile_sideIn_inverse : IsProfile fun s => max (2 * s / 3) (2 * s - 1) := by
  refine ⟨by fun_prop, fun x _ y _ h => ?_, by norm_num, by norm_num⟩
  rw [max_lt_iff]
  exact ⟨lt_max_of_lt_left (by linarith), lt_max_of_lt_right (by linarith)⟩

/-- The inverse of the height of the side over the outgoing end. -/
theorem isProfile_sideOut_inverse : IsProfile fun s => min (2 * s) ((2 * s + 1) / 3) := by
  refine ⟨by fun_prop, fun x _ y _ h => ?_, by norm_num, by norm_num⟩
  rw [lt_min_iff]
  exact ⟨min_lt_of_left_lt (by linarith), min_lt_of_right_lt (by linarith)⟩

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N}

section Points

variable {b b' : BandMap} {h : ∀ σ, b.bandIcc σ = b'.bandIcc σ} {σ t s r : Icc (0 : ℝ) 1}

/-- A band map in coordinates. -/
theorem square_eq (he : b.toFun ((σ : ℝ), (t : ℝ)) = ((s : ℝ), (r : ℝ))) :
    b.square (σ, t) = (s, r) :=
  Prod.ext (Subtype.ext (congrArg Prod.fst he :)) (Subtype.ext (congrArg Prod.snd he :))

/-- A value on the incoming collar, in coordinates. -/
theorem collarLift_colIn_eq (x : M.carrier)
    (he : b.toFun ((σ : ℝ), (t : ℝ)) = ((s : ℝ), (r : ℝ))) :
    collarLift S b b' h (σ, colIn S (t, x)) = (s, colIn S (r, x)) := by
  rw [collarLift_colIn, square_eq he]

/-- A value on the outgoing collar, in coordinates. -/
theorem collarLift_colOut_eq (y : N.carrier)
    (he : b'.toFun ((σ : ℝ), (t : ℝ)) = ((s : ℝ), (r : ℝ))) :
    collarLift S b b' h (σ, colOut S (t, y)) = (s, colOut S (r, y)) := by
  rw [collarLift_colOut, square_eq he]

end Points

variable (S) in
/-- **Straightening.**  A homeomorphism of `[0, 1] × S` carries the edges of the zigzag to the
edges of the product read through the two unit isomorphisms of the gluing. -/
theorem exists_straighten :
    ∃ G : Icc (0 : ℝ) 1 × S.carrier ≃ₜ Icc (0 : ℝ) 1 × S.carrier,
      (∀ u x, G (tileFold S (bottomArm u, colIn S (left, x))) = (left, leftUnitDiffeo S 1 one_pos
        (glueL (cylinder M) S ((cylinderDiffeomorph M).symm (u, x))))) ∧
      (∀ p, G (tileBottom S (left, p)) =
        (left, leftUnitDiffeo S 1 one_pos (glueR (cylinder M) S p))) ∧
      (∀ p, G (tileTop S (right, p)) =
        (right, rightUnitDiffeo S 1 one_pos (glueL S (cylinder N) p))) ∧
      (∀ u y, G (tileCofold S (bottomArm u, colOut S (left, y))) = (right, rightUnitDiffeo S 1
        one_pos (glueR S (cylinder N) ((cylinderDiffeomorph N).symm (u, y))))) ∧
      (∀ u x, G (tileFold S (downArm u, colIn S (left, x))) = (lowerHalf u, colIn S (left, x))) ∧
      (∀ u x, G (tileTop S (u, colIn S (left, x))) = (upperHalf u, colIn S (left, x))) ∧
      (∀ u y, G (tileBottom S (u, colOut S (left, y))) = (lowerHalf u, colOut S (left, y))) ∧
      ∀ u y, G (tileCofold S (highArm u, colOut S (left, y))) =
        (upperHalf u, colOut S (left, y)) := by
  obtain ⟨ψ, hψ, hψc, hψi, hψcore, hψo⟩ := exists_leftUnit_profile S
  obtain ⟨χ, hχ, hχc, hχo, hχcore, hχi⟩ := exists_rightUnit_profile S
  obtain ⟨G, hGi, hGo, hGc⟩ := exists_endsHomeomorph isProfile_sideIn_inverse hψ IsProfile.id S
    isProfile_sideOut_inverse IsProfile.id hχ
  have gIn : ∀ {σ t s r : Icc (0 : ℝ) 1} (x : M.carrier),
      (endMap isProfile_sideIn_inverse hψ IsProfile.id).toFun ((σ : ℝ), (t : ℝ)) =
        ((s : ℝ), (r : ℝ)) → G (σ, colIn S (t, x)) = (s, colIn S (r, x)) :=
    fun {σ t s r} x he => by rw [hGi, square_eq he]
  have gOut : ∀ {σ t s r : Icc (0 : ℝ) 1} (y : N.carrier),
      (endMap isProfile_sideOut_inverse IsProfile.id hχ).toFun ((σ : ℝ), (t : ℝ)) =
        ((s : ℝ), (r : ℝ)) → G (σ, colOut S (t, y)) = (s, colOut S (r, y)) :=
    fun {σ t s r} y he => by rw [hGo, square_eq he]
  refine ⟨G, fun u x => ?_, fun p => ?_, fun p => ?_, fun u y => ?_, fun u x => ?_, fun u x => ?_,
    fun u y => ?_, fun u y => ?_⟩
  · rw [hψc]
    have h4 : (u : ℝ) / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
    rw [show tileFold S (bottomArm u, colIn S (left, x)) = (left, colIn S (⟨_, h4⟩, x)) from
      collarLift_colIn_eq x (by
        show zigzagFold (1 / 4 + (u : ℝ) / 2, 0) = (0, (u : ℝ) / 4)
        rw [zigzagFold_source ⟨by linarith [u.2.1], by linarith [u.2.2]⟩]
        ring_nf)]
    exact gIn (r := ⟨ψ ((u : ℝ) / 4), hψ.mem h4⟩) x (by simp [endMap])
  · rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
    · have h4 : 1 / 4 + 3 * (t : ℝ) / 4 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      rw [hψi, show tileBottom S (left, colIn S (t, x)) = (left, colIn S (⟨_, h4⟩, x)) from
        collarLift_colIn_eq x (by
          simp only [bottomBand, zigzagBottom, Prod.mk.injEq]
          constructor <;> ring)]
      exact gIn (r := ⟨ψ (1 / 4 + 3 * (t : ℝ) / 4), hψ.mem h4⟩) x (by simp [endMap])
    · rw [hψo, show tileBottom S (left, colOut S (t, y)) = (left, colOut S (t, y)) from
        collarLift_colOut_eq y (by simp [BandMap.mirror, topBand, zigzagTop]; norm_num)]
      exact gOut y (by simp [endMap])
    · rw [hψcore p hp, show tileBottom S (left, p) = (left, p) from
        (collarLift_core _ hp).trans (Prod.ext (Subtype.ext
          (by simp [BandMap.bandIcc, bottomBand])) rfl), hGc _ _ hp]
  · rcases exists_colIn_or S p with ⟨t, x, -, rfl⟩ | ⟨t, y, -, rfl⟩ | hp
    · rw [hχi, show tileTop S (right, colIn S (t, x)) = (right, colIn S (t, x)) from
        collarLift_colIn_eq x (by simp [topBand, zigzagTop]; norm_num)]
      exact gIn x (by simp [endMap]; norm_num)
    · have h4 : 1 / 4 + 3 * (t : ℝ) / 4 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      rw [hχo, show tileTop S (right, colOut S (t, y)) = (right, colOut S (⟨_, h4⟩, y)) from
        collarLift_colOut_eq y (by
          simp only [BandMap.mirror, bottomBand, zigzagBottom, Prod.mk.injEq]
          constructor <;> ring)]
      exact gOut (r := ⟨χ (1 / 4 + 3 * (t : ℝ) / 4), hχ.mem h4⟩) y (by simp [endMap]; norm_num)
    · rw [hχcore p hp, show tileTop S (right, p) = (right, p) from
        (collarLift_core _ hp).trans (Prod.ext (Subtype.ext
          (by simp [BandMap.bandIcc, topBand]; norm_num)) rfl), hGc _ _ hp]
  · rw [hχc]
    have h4 : (1 - (u : ℝ)) / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [u.2.2], by linarith [u.2.1]⟩
    rw [show tileCofold S (bottomArm u, colOut S (left, y)) = (right, colOut S (⟨_, h4⟩, y)) from
      collarLift_colOut_eq y (by
        show (1 - (zigzagFold (1 - (1 / 4 + (u : ℝ) / 2), 0)).1,
          (zigzagFold (1 - (1 / 4 + (u : ℝ) / 2), 0)).2) = (1, (1 - (u : ℝ)) / 4)
        rw [zigzagFold_source ⟨by linarith [u.2.2], by linarith [u.2.1]⟩]
        ring_nf)]
    exact gOut (r := ⟨χ ((1 - (u : ℝ)) / 4), hχ.mem h4⟩) y (by simp [endMap]; norm_num)
  · rw [show tileFold S (downArm u, colIn S (left, x)) = (sideIn (lowerHalf u), colIn S (left, x))
      from collarLift_colIn_eq x (by
        show zigzagFold ((1 - (u : ℝ)) / 4, 0) = ((sideIn (lowerHalf u) : ℝ), 0)
        rw [zigzagFold_end ⟨by linarith [u.2.2], by linarith [u.2.1]⟩]
        simp only [sideIn, lowerHalf, Prod.mk.injEq, and_true]
        rw [min_eq_left (by linarith [u.2.2])]
        ring)]
    refine gIn x ?_
    simp only [endMap, hψ.map_zero, id, lowerHalf, sideIn, Prod.mk.injEq]
    constructor
    · grind
    · simp
  · rw [show tileTop S (u, colIn S (left, x)) = (sideIn (upperHalf u), colIn S (left, x))
      from collarLift_colIn_eq x (by
        show zigzagTop ((u : ℝ), 0) = ((sideIn (upperHalf u) : ℝ), 0)
        simp only [zigzagTop, sideIn, upperHalf, Prod.mk.injEq, and_true]
        rw [min_eq_right (by linarith [u.2.1])]
        ring)]
    refine gIn x ?_
    simp only [endMap, hψ.map_zero, id, upperHalf, sideIn, Prod.mk.injEq]
    constructor
    · grind
    · simp
  · rw [show tileBottom S (u, colOut S (left, y)) = (sideOut (lowerHalf u), colOut S (left, y))
      from collarLift_colOut_eq y (by
        show (1 - (zigzagTop (1 - (u : ℝ), 0)).1, (0 : ℝ)) = ((sideOut (lowerHalf u) : ℝ), 0)
        simp only [zigzagTop, sideOut, lowerHalf, Prod.mk.injEq, and_true]
        rw [max_eq_left (by linarith [u.2.2])]
        ring)]
    refine gOut y ?_
    simp only [endMap, hχ.map_zero, id, lowerHalf, sideOut, Prod.mk.injEq]
    constructor
    · grind
    · simp
  · rw [show tileCofold S (highArm u, colOut S (left, y)) =
        (sideOut (upperHalf u), colOut S (left, y))
      from collarLift_colOut_eq y (by
        show (1 - (zigzagFold (1 - (1 - (u : ℝ) / 4), 0)).1,
          (zigzagFold (1 - (1 - (u : ℝ) / 4), 0)).2) = ((sideOut (upperHalf u) : ℝ), 0)
        rw [zigzagFold_end ⟨by linarith [u.2.1], by linarith [u.2.2]⟩]
        simp only [sideOut, upperHalf, Prod.mk.injEq, and_true]
        rw [max_eq_right (by linarith [u.2.1])]
        ring)]
    refine gOut y ?_
    simp only [endMap, hχ.map_zero, id, upperHalf, sideOut, Prod.mk.injEq]
    constructor
    · grind
    · simp

end BordismPresentation.Fold
