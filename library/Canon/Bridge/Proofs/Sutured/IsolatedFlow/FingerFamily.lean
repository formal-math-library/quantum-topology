/-
Families of signs on the edge of a piece that push sutures over the rim of a sheet.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut

/-!
# Finger families

Along a finger family the sutures move in the edge of a piece and may cross the rim of a sheet, but
only in the handedness of a finger: where a suture touches the rim, the sign grows with `Im φ`
along the edge.  A true crossing allows both.  So the sutures of the rounded cuts never touch.

## Main definitions

* `Canon.Sutured.Piece.IsCrossingSign`: a sign transverse to the edge and to the rim.
* `Canon.Sutured.Piece.IsFingerFamily`

## Main results

* `Canon.Sutured.Piece.IsCrossingSign.isFingerFamily_const`
* `Canon.Sutured.Piece.IsFingerFamily.exists_trans`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  (P : Piece N) (φ : N → ℂ)

/-- A sign whose zeros on the edge are cut out transversally and cross the rim transversally. -/
structure IsCrossingSign (s : N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s
  transverse : ∀ x, P.height x = 0 → s x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, s y)) x)
  crossing : ∀ x ∈ P.rim φ, s x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, s y, (φ y).im)) x)

/-- A family of signs, constant outside the unit interval, transverse to the edge throughout, in
which at a zero on the rim some direction along the edge raises the sign and `Im φ`. -/
structure IsFingerFamily (S : ℝ → N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2
  eq_zero : ∀ t ≤ 0, S t = S 0
  eq_one : ∀ t, 1 ≤ t → S t = S 1
  transverse : ∀ t x, P.height x = 0 → S t x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, S t y)) x)
  allowed : ∀ t, ∀ x ∈ P.rim φ, S t x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v = (0 : ℝ) ∧
      (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v ∧
      (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (S t) x v

variable {P φ}

/-- Every member of a finger family is smooth. -/
theorem IsFingerFamily.contMDiff_apply {S : ℝ → N → ℝ} (hS : P.IsFingerFamily φ S) (t : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S t) :=
  hS.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- A finger family is one for every piece with the same height. -/
theorem IsFingerFamily.congr_height {Q : Piece N} {S : ℝ → N → ℝ} (hS : Q.IsFingerFamily φ S)
    (h : Q.height = P.height) : P.IsFingerFamily φ S where
  contMDiff := hS.contMDiff
  eq_zero := hS.eq_zero
  eq_one := hS.eq_one
  transverse t x hx := h ▸ hS.transverse t x (by rwa [h])
  allowed t x hx hz := by
    have hx' : x ∈ Q.rim φ := by simpa [Piece.rim, h] using hx
    exact h ▸ hS.allowed t x hx' hz

/-- At a true crossing some direction along the edge raises the sign and `Im φ`. -/
theorem IsCrossingSign.exists_allowed {s : N → ℝ} (hs : P.IsCrossingSign φ s)
    (hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im) {x : N} (hx : x ∈ P.rim φ)
    (h0 : s x = 0) : ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v = (0 : ℝ) ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x v := by
  obtain ⟨v, hv⟩ := hs.crossing x hx h0 ((0 : ℝ), (1 : ℝ), (1 : ℝ))
  set G : N → ℝ × ℝ × ℝ := fun y => (P.height y, s y, (φ y).im)
  have hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) G x :=
    ((P.isCompactSide.contMDiff.prodMk_space (hs.contMDiff.prodMk_space hI)) x).mdifferentiableAt
      (by simp)
  have hd : ∀ L : ℝ × ℝ × ℝ →L[ℝ] ℝ,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => L (G y)) x v = L ((0 : ℝ), (1 : ℝ), (1 : ℝ)) := fun L =>
    (DFunLike.congr_fun (L.hasMFDerivAt.comp x hG.hasMFDerivAt).mfderiv v).trans
      (congrArg L hv)
  exact ⟨v, hd (.fst ℝ ℝ (ℝ × ℝ)),
    lt_of_lt_of_eq one_pos (hd ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ)))).symm,
    lt_of_lt_of_eq one_pos (hd ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ)))).symm⟩

/-- A sign that crosses is a finger family that does not move. -/
theorem IsCrossingSign.isFingerFamily_const {s : N → ℝ} (hs : P.IsCrossingSign φ s)
    (hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im) :
    P.IsFingerFamily φ fun _ => s where
  contMDiff := hs.contMDiff.comp contMDiff_snd
  eq_zero _ _ := rfl
  eq_one _ _ := rfl
  transverse _ := hs.transverse
  allowed _ _ hx h0 := hs.exists_allowed hI hx h0

/-- Two finger families that meet make one from the start of the first to the end of the second. -/
theorem IsFingerFamily.exists_trans {S T : ℝ → N → ℝ} (hS : P.IsFingerFamily φ S)
    (hT : P.IsFingerFamily φ T) (h : S 1 = T 0) :
    ∃ U, P.IsFingerFamily φ U ∧ U 0 = S 0 ∧ U 1 = T 1 := by
  let U : ℝ → N → ℝ := fun t => if t ≤ 1 / 2 then S (3 * t) else T (3 * t - 2)
  have hl : ∀ t, t < 2 / 3 → U t = S (3 * t) := fun t ht => by
    by_cases h2 : t ≤ 1 / 2
    · simp only [U, if_pos h2]
    · simp only [U, if_neg h2]
      rw [hS.eq_one _ (by linarith), hT.eq_zero _ (by linarith), h]
  have hr : ∀ t, 1 / 3 < t → U t = T (3 * t - 2) := fun t ht => by
    by_cases h2 : t ≤ 1 / 2
    · simp only [U, if_pos h2]
      rw [hS.eq_one _ (by linarith), hT.eq_zero _ (by linarith), h]
    · simp only [U, if_neg h2]
  have hcase : ∀ t, (t < 2 / 3 ∧ U t = S (3 * t)) ∨ (1 / 3 < t ∧ U t = T (3 * t - 2)) :=
    fun t => (lt_or_ge t (2 / 3)).imp (fun ht => ⟨ht, hl t ht⟩)
      fun ht => ⟨by linarith, hr t (by linarith)⟩
  refine ⟨U, ⟨fun p => ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun t => ?_⟩, ?_, ?_⟩
  · rcases lt_or_ge p.1 (2 / 3) with hp | hp
    · refine ((hS.contMDiff.comp (((contDiff_const (c := (3 : ℝ))).mul contDiff_id).contMDiff.comp
        contMDiff_fst |>.prodMk contMDiff_snd)) p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hp] with q hq
      exact congrFun (hl q.1 hq) q.2
    · refine ((hT.contMDiff.comp (((((contDiff_const (c := (3 : ℝ))).mul contDiff_id).sub
        (contDiff_const (c := (2 : ℝ)))).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
          p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
        (show (1 : ℝ) / 3 < p.1 by linarith)] with q hq
      exact congrFun (hr q.1 hq) q.2
  · rw [hl t (by linarith), hl 0 (by norm_num), hS.eq_zero _ (by linarith), mul_zero]
  · rw [hr t (by linarith), hr 1 (by norm_num), hT.eq_one _ (by linarith)]
    norm_num
  · rcases hcase t with ⟨_, e⟩ | ⟨_, e⟩
    · rw [e]; exact hS.transverse _
    · rw [e]; exact hT.transverse _
  · rcases hcase t with ⟨_, e⟩ | ⟨_, e⟩
    · rw [e]; exact hS.allowed _
    · rw [e]; exact hT.allowed _
  · rw [hl 0 (by norm_num), mul_zero]
  · rw [hr 1 (by norm_num)]
    norm_num

end Canon.Sutured.Piece
