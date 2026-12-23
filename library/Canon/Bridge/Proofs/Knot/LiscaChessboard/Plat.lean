/-
The edge of the swept surface is the plat of a twist word.
-/
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Model
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Move

/-!
# The edge of the swept surface

Undoing a twist word band after band, while the height moves up through the slabs of the swept
surface, carries the plat of the word onto the edge of the surface.  So a link on the plat is
isotopic to a link on the edge.

## Main results

* `Knot.SliceRibbon.Lisca.Chessboard.image_platSet`: the diffeomorphism of space.
* `Knot.SliceRibbon.Lisca.Chessboard.exists_isIsotopic_image_eq_edge`: the isotopy.
-/

open scoped ContDiff Manifold Topology
open Set Filter Real Finset
open Canon.PlatModel (twistTurn bandCentre bandPower bandBottom bandPhase bandAngle wordMotion
  wordMotionInv baseTurn twistWord endPoints platSet)

noncomputable section

namespace Knot.SliceRibbon.Lisca.Chessboard

variable {n : ℕ} {c : Fin n → ℤ}

/-! ### The points over which a twist word runs -/

/-- Below all the bands the motion is the first map. -/
theorem wordMotion_of_le : ∀ (h : Bool) (L : List ℤ) {z : ℝ}, z ≤ bandBottom 0 →
    ∀ p, wordMotion h L z p = baseTurn (h == decide (Even L.length)) p
  | h, [], _, _, p => by simp [wordMotion]
  | h, a :: L, z, hz, p => by
    rw [wordMotion, bandAngle, Canon.PlatModel.bandPhase_of_le
      (hz.trans (Canon.PlatModel.monotone_bandBottom (Nat.zero_le _))), mul_zero,
      Canon.PlatModel.twistTurn_zero, wordMotion_of_le (!h) L hz p]
    congr 2
    cases h <;> by_cases he : Even L.length <;> simp [he, Nat.even_add_one]

theorem wordMotion_image_of_ge (h : Bool) (L : List ℤ) {z : ℝ} (hz : bandBottom L.length ≤ z) :
    wordMotion h L z '' endPoints = endPoints := by
  rw [funext (Canon.PlatModel.wordMotion_of_ge h L hz), Canon.PlatModel.twistWord_image]

theorem wordMotion_image_of_le (h : Bool) (L : List ℤ) {z : ℝ} (hz : z ≤ bandBottom 0) :
    wordMotion h L z '' endPoints = endPoints := by
  rw [funext (wordMotion_of_le h L hz), Canon.PlatModel.baseTurn_image]

/-- In a band of heights the points over which the word runs are the four points turned in that
band. -/
theorem wordMotion_image_band : ∀ (h : Bool) (L : List ℤ) {j : ℕ} (_ : j < L.length) {z : ℝ},
    z ∈ Set.Icc (bandBottom j) (bandBottom (j + 1)) →
      wordMotion h L z '' endPoints =
        twistTurn (bandCentre (h == decide (Even (L.length - 1 - j))))
          (bandAngle (h == decide (Even (L.length - 1 - j))) (L.getD (L.length - 1 - j) 0) j z) ''
            endPoints
  | h, [], _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | h, a :: L, j, hj, z, hz => by
    rw [show wordMotion h (a :: L) z =
      twistTurn (bandCentre h) (bandAngle h a L.length z) ∘ wordMotion (!h) L z from rfl,
      image_comp]
    rw [List.length_cons] at hj
    rcases Nat.lt_or_ge j L.length with hj' | hj'
    · rw [show bandAngle h a L.length z = 0 by
        rw [bandAngle, Canon.PlatModel.bandPhase_of_le
          (hz.2.trans (Canon.PlatModel.monotone_bandBottom hj')), mul_zero],
        wordMotion_image_band (!h) L hj' hz,
        show (a :: L).length - 1 - j = L.length - 1 - j + 1 by simp; omega,
        List.getD_cons_succ]
      rw [show twistTurn (bandCentre h) 0 = id from
        funext (Canon.PlatModel.twistTurn_zero _), image_id]
      have e : (h == decide (Even (L.length - 1 - j + 1))) =
          ((!h) == decide (Even (L.length - 1 - j))) := by
        cases h <;> by_cases he : Even (L.length - 1 - j) <;> simp [he, Nat.even_add_one]
      rw [e]
    · obtain rfl : j = L.length := by omega
      rw [wordMotion_image_of_ge (!h) L hz.1]
      simp

/-- The motion of a word keeps the four points where the whole numbers of half turns have been
made. -/
theorem twistTurn_image_of_int (h : Bool) (k : ℤ) :
    twistTurn (bandCentre h) (k * π) '' endPoints = endPoints :=
  Canon.PlatModel.planeTwist_band_image h k

/-! ### The word of the surface and its height scale -/

/-- The entries of the word of the surface: a trivial top band over the half turns, alternately
signed. -/
def surfaceWord (n : ℕ) (c : Fin n → ℤ) : List ℤ :=
  0 :: (List.range n).map fun j => bandPower (decide (Even (j + 1))) (turns c (n - 1 - j))

theorem length_surfaceWord : (surfaceWord n c).length = n + 1 := by simp [surfaceWord]

theorem bandPower_surfaceWord {i : ℕ} (hi : i ≤ n) :
    bandPower (bandSide n i) ((surfaceWord n c).getD (n - i) 0) = turns c i := by
  rcases hi.eq_or_lt with rfl | hi
  · simp [surfaceWord, turns_of_le, bandPower]
  · obtain ⟨j, hj⟩ : ∃ j, n - i = j + 1 := ⟨n - i - 1, by omega⟩
    have hjn : j < n := by omega
    rw [bandSide, hj, surfaceWord, List.getD_cons_succ, List.getD_eq_getElem?_getD]
    simp only [List.getElem?_map, List.getElem?_range hjn, Option.map_some, Option.getD_some,
      show n - 1 - j = i by omega]
    by_cases he : Even (j + 1) <;> simp [bandPower, he]

/-- The height at which the word has made the turns of the surface below a height. -/
def wordHeight (n : ℕ) (u : ℝ) : ℝ :=
  bandBottom 0 +
    ∑ j ∈ range (n + 1), (bandBottom (j + 1) - bandBottom j) * smoothTransition (3 * (u - j) - 1)

theorem contDiff_wordHeight (n : ℕ) : ContDiff ℝ ∞ (wordHeight n) :=
  contDiff_const.add (ContDiff.sum fun _ _ =>
    contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))

theorem wordHeight_of_le {u : ℝ} (h : u ≤ 1 / 3) : wordHeight n u = bandBottom 0 := by
  rw [wordHeight, Finset.sum_eq_zero fun j _ => ?_, add_zero]
  rw [smoothTransition.zero_of_nonpos
    (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]), mul_zero]

theorem wordHeight_slab {i : ℕ} (hi : i ≤ n) {u : ℝ} (hu : u ∈ Set.Icc (i : ℝ) (i + 1)) :
    wordHeight n u = bandBottom i +
      (bandBottom (i + 1) - bandBottom i) * smoothTransition (3 * (u - i) - 1) := by
  have hlow : ∑ j ∈ range i,
      (bandBottom (j + 1) - bandBottom j) * smoothTransition (3 * (u - j) - 1) =
        bandBottom i - bandBottom 0 := by
    rw [← Finset.sum_range_sub bandBottom i]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast Finset.mem_range.1 hj
    rw [smoothTransition.one_of_one_le (by linarith [hu.1]), mul_one]
  have hsplit : ∑ j ∈ range (n + 1),
      (bandBottom (j + 1) - bandBottom j) * smoothTransition (3 * (u - j) - 1) =
      ∑ j ∈ range (i + 1),
        (bandBottom (j + 1) - bandBottom j) * smoothTransition (3 * (u - j) - 1) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_).symm
    have : (i : ℝ) + 1 ≤ j := by
      rw [Finset.mem_range, not_lt] at hj
      exact_mod_cast hj
    rw [smoothTransition.zero_of_nonpos (by linarith [hu.2]), mul_zero]
  rw [wordHeight, hsplit, Finset.sum_range_succ, hlow]
  ring

theorem wordHeight_of_ge {u : ℝ} (h : (n : ℝ) + 2 / 3 ≤ u) :
    wordHeight n u = bandBottom (n + 1) := by
  have e : ∑ j ∈ range (n + 1),
      (bandBottom (j + 1) - bandBottom j) * smoothTransition (3 * (u - j) - 1) =
        bandBottom (n + 1) - bandBottom 0 := by
    rw [← Finset.sum_range_sub bandBottom (n + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [smoothTransition.one_of_one_le (by linarith), mul_one]
  rw [wordHeight, e]
  ring

theorem wordHeight_mem_band {i : ℕ} (hi : i ≤ n) {u : ℝ} (hu : u ∈ Set.Icc (i : ℝ) (i + 1)) :
    wordHeight n u ∈ Set.Icc (bandBottom i) (bandBottom (i + 1)) ∧
      bandPhase i (wordHeight n u) = phase (u - i) := by
  have hd := sub_pos.2 (Canon.PlatModel.bandBottom_lt_succ i)
  have h0 := smoothTransition.nonneg (3 * (u - i) - 1)
  have h1 := smoothTransition.le_one (3 * (u - i) - 1)
  rw [wordHeight_slab hi hu]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [bandPhase, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne', phase]

/-- The plane points of the edge at a height. -/
theorem untwist_mem_endPoints_iff {u : ℝ} (c : Fin n → ℤ) (x : ℝ × ℝ) :
    twistTurn (bandCentre (bandSide n ⌊u⌋₊)) (-turnAt c u) x ∈ endPoints ↔
      x ∈ wordMotion true (surfaceWord n c) (wordHeight n u) '' endPoints := by
  have hinv : twistTurn (bandCentre (bandSide n ⌊u⌋₊)) (-turnAt c u) x ∈ endPoints ↔
      x ∈ twistTurn (bandCentre (bandSide n ⌊u⌋₊)) (turnAt c u) '' endPoints := by
    constructor
    · exact fun h => ⟨_, h, by simp [Canon.PlatModel.twistTurn_twistTurn]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [Canon.PlatModel.twistTurn_twistTurn] using hy
  rw [hinv]
  suffices h : wordMotion true (surfaceWord n c) (wordHeight n u) '' endPoints =
      twistTurn (bandCentre (bandSide n ⌊u⌋₊)) (turnAt c u) '' endPoints by rw [h]
  have hzero : turnAt c u = 0 →
      twistTurn (bandCentre (bandSide n ⌊u⌋₊)) (turnAt c u) '' endPoints = endPoints :=
    fun h => by rw [h, funext (Canon.PlatModel.twistTurn_zero _), image_id']
  rcases lt_or_ge u 0 with hu | hu
  · rw [wordHeight_of_le (by linarith), wordMotion_image_of_le _ _ le_rfl, hzero]
    have hf : ⌊u⌋₊ = 0 := Nat.floor_of_nonpos hu.le
    exact if_neg fun h => by
      rw [hf, Nat.cast_zero] at h
      linarith [h.1]
  set i := ⌊u⌋₊ with hi
  have hui : u ∈ Set.Icc (i : ℝ) (i + 1) := ⟨Nat.floor_le hu, (Nat.lt_floor_add_one u).le⟩
  rcases Nat.lt_or_ge n i with hn | hn
  · have : (n : ℝ) + 1 ≤ i := by exact_mod_cast hn
    rw [wordHeight_of_ge (by linarith [hui.1]), wordMotion_image_of_ge _ _
      (by rw [length_surfaceWord]), hzero]
    rw [turnAt, ← hi]
    split_ifs
    · simp [bandTurn, turns_of_le hn.le]
    · rfl
  obtain ⟨hmem, hph⟩ := wordHeight_mem_band hn hui
  have e : (true == decide (Even ((surfaceWord n c).length - 1 - i))) = bandSide n i := by
    rw [length_surfaceWord, bandSide]
    simp
  rw [wordMotion_image_band true _ (by rw [length_surfaceWord]; omega) hmem, e,
    show (surfaceWord n c).length - 1 - i = n - i by rw [length_surfaceWord]; omega,
    bandAngle, hph, bandPower_surfaceWord hn]
  rw [turnAt, ← hi]
  split_ifs with hw
  · rfl
  · rw [not_and_or, not_le, not_lt] at hw
    rcases hw with hw | hw
    · rw [phase_of_le hw.le, mul_zero]
    · rw [phase_of_ge (by linarith), mul_one, twistTurn_image_of_int,
        funext (Canon.PlatModel.twistTurn_zero _), image_id']

/-! ### The diffeomorphism from the plat to the edge -/

/-- The change of heights from those of the plat. -/
def sweepHeight (n : ℕ) (z : ℝ) : ℝ := 5 * (n + 2) * z + (n + 1)

theorem platHeight_sweepHeight (z : ℝ) : platHeight n (sweepHeight n z) = z := by
  have : (5 * ((n : ℝ) + 2)) ≠ 0 := by positivity
  rw [platHeight, sweepHeight]
  field_simp
  ring

theorem sweepHeight_platHeight (u : ℝ) : sweepHeight n (platHeight n u) = u := by
  have : (5 * ((n : ℝ) + 2)) ≠ 0 := by positivity
  rw [platHeight, sweepHeight]
  field_simp
  ring

/-- The diffeomorphism of space that carries the plat of the word onto the edge. -/
def edgeMap (n : ℕ) (c : Fin n → ℤ) : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ
    (Fin 3) where
  toFun q :=
    let x := wordMotion true (surfaceWord n c) (wordHeight n (sweepHeight n (q 2)))
      ((twistWord true (surfaceWord n c)).symm (q 0, q 1))
    !₂[x.1, x.2, sweepHeight n (q 2)]
  invFun p :=
    let x := twistWord true (surfaceWord n c)
      (wordMotionInv true (surfaceWord n c) (wordHeight n (p 2)) (p 0, p 1))
    !₂[x.1, x.2, platHeight n (p 2)]
  left_inv q := by
    ext j
    fin_cases j <;>
      simp [Canon.PlatModel.wordMotionInv_wordMotion, platHeight_sweepHeight]
  right_inv p := by
    ext j
    fin_cases j <;>
      simp [Canon.PlatModel.wordMotion_wordMotionInv, sweepHeight_platHeight]
  contMDiff_toFun := by
    have hs : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => sweepHeight n (q 2) := by
      unfold sweepHeight
      fun_prop
    have h : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
        wordMotion true (surfaceWord n c) (wordHeight n (sweepHeight n (q 2)))
          ((twistWord true (surfaceWord n c)).symm (q 0, q 1)) :=
      (Canon.PlatModel.contDiff_wordMotion true (surfaceWord n c)).comp
          (f := fun q : EuclideanSpace ℝ (Fin 3) =>
        (wordHeight n (sweepHeight n (q 2)),
          (twistWord true (surfaceWord n c)).symm (q 0, q 1)))
        (((contDiff_wordHeight n).comp hs).prodMk
          ((twistWord true (surfaceWord n c)).symm.contDiff.comp (by fun_prop)))
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun j => ?_)
    fin_cases j <;> simp
    exacts [h.fst, h.snd, hs]
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => twistWord true (surfaceWord n c)
        (wordMotionInv true (surfaceWord n c) (wordHeight n (p 2)) (p 0, p 1)) :=
      (twistWord true (surfaceWord n c)).contDiff.comp
        ((Canon.PlatModel.contDiff_wordMotionInv true (surfaceWord n c)).comp
          (f := fun p : EuclideanSpace ℝ (Fin 3) => (wordHeight n (p 2), p 0, p 1))
          (((contDiff_wordHeight n).comp (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2)
              (by fun_prop)).prodMk
            (by fun_prop)))
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun j => ?_)
    fin_cases j <;> simp
    exacts [h.fst, h.snd, (contDiff_platHeight n).comp (f := fun p : EuclideanSpace ℝ (Fin 3) => p
        2) (by fun_prop)]

theorem edgeMap_apply (q : EuclideanSpace ℝ (Fin 3)) :
    edgeMap n c q =
      let x := wordMotion true (surfaceWord n c) (wordHeight n (sweepHeight n (q 2)))
        ((twistWord true (surfaceWord n c)).symm (q 0, q 1))
      !₂[x.1, x.2, sweepHeight n (q 2)] := rfl

theorem mem_straighten_cups_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ Canon.PlatModel.straighten '' Canon.PlatModel.cups ↔
      q 0 ^ 2 + cupFall (q 2) = 1 ∧ q 1 ^ 2 = 1 := by
  have hl := (Canon.PlatModel.verticalStretch_pos (q 2)).ne'
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
    simp only [Canon.PlatModel.straighten_apply_one, Canon.PlatModel.straighten_apply_two]
    rw [Canon.PlatModel.straighten_apply, cupFall]
    refine ⟨?_, h2⟩
    simp
    linear_combination Canon.PlatModel.verticalStretch (a 2) ^ 2 * h1
  · rintro ⟨h1, h2⟩
    refine ⟨!₂[(Canon.PlatModel.verticalStretch (q 2))⁻¹ * q 0, q 1, q 2],
      ⟨?_, by simpa using h2⟩, ?_⟩
    · rw [cupFall] at h1
      simp
      field_simp
      linear_combination h1
    · ext j
      fin_cases j <;> simp [Canon.PlatModel.straighten_apply, hl]

theorem mem_lowerMap_cups_iff (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ Canon.PlatModel.lowerMap f '' Canon.PlatModel.cups ↔
      (f.symm (q 0, q 1)).1 ^ 2 + cupFall (q 2) = 1 ∧ (f.symm (q 0, q 1)).2 ^ 2 = 1 := by
  set r : EuclideanSpace ℝ (Fin 3) := !₂[(f.symm (q 0, q 1)).1, (f.symm (q 0, q 1)).2, q 2] with hr
  have hq : Canon.PlatModel.planeLift f r = q := by
    ext j
    fin_cases j <;> simp [Canon.PlatModel.planeLift_apply, hr]
  have h : q ∈ Canon.PlatModel.lowerMap f '' Canon.PlatModel.cups ↔
      r ∈ Canon.PlatModel.straighten '' Canon.PlatModel.cups := by
    constructor
    · rintro ⟨a, ha, e⟩
      refine ⟨a, ha, ?_⟩
      have := congrArg (Canon.PlatModel.planeLift f).symm (e.trans hq.symm)
      rwa [Canon.PlatModel.lowerMap_apply, Diffeomorph.symm_apply_apply,
        Diffeomorph.symm_apply_apply] at this
    · rintro ⟨a, ha, e⟩
      exact ⟨a, ha, by rw [Canon.PlatModel.lowerMap_apply, e, hq]⟩
  rw [h, mem_straighten_cups_iff]
  simp [hr]

/-- The plat of the word goes onto the edge. -/
theorem mem_platSet_iff_edgeMap (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ platSet (twistWord true (surfaceWord n c)) ↔ edgeMap n c q ∈ edge n c := by
  set W := twistWord true (surfaceWord n c) with hW
  have hWe : W '' endPoints = endPoints := Canon.PlatModel.twistWord_image _ _
  set u := sweepHeight n (q 2) with hu
  set y := W.symm (q 0, q 1) with hy
  have hp : edgeMap n c q =
      !₂[(wordMotion true (surfaceWord n c) (wordHeight n u) y).1,
        (wordMotion true (surfaceWord n c) (wordHeight n u) y).2, u] := rfl
  set x := wordMotion true (surfaceWord n c) (wordHeight n u) y with hx
  have hedge : edgeMap n c q ∈ edge n c ↔ untwist n c !₂[x.1, x.2, u] ∈ standardEdge n := by
    rw [hp]
    rfl
  have hd : (0 : ℝ) < 5 * (n + 2) := by positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hedge]
  by_cases hz : |q 2| ≤ 1 / 4
  · have h1 : q ∈ platSet W ↔ y ∈ endPoints := by
      rw [Canon.PlatModel.mem_platSet_iff_of_le hWe ((le_abs_self _).trans hz),
        mem_lowerMap_cups_iff, cupFall_of_abs_le hz, add_zero]
      rfl
    have hinj : Function.Injective (wordMotion true (surfaceWord n c) (wordHeight n u)) :=
      Function.LeftInverse.injective (Canon.PlatModel.wordMotionInv_wordMotion _ _ _)
    rw [h1, ← hinj.mem_set_image, ← hx, ← untwist_mem_endPoints_iff (u := u) c x]
    simp only [standardEdge, Set.mem_ofPred_eq, level, rim, untwist, endPoints,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hu, platHeight_sweepHeight, cupFall_of_abs_le hz, ← hu]
    generalize twistTurn (bandCentre (bandSide n ⌊u⌋₊)) (-turnAt c u) (x.1, x.2) = v
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨by rw [h0, h1]; ring, by rw [h0, h1]; ring⟩
    · rintro ⟨hl, hr⟩
      have hx : v.1 ^ 2 = 1 := by linear_combination -hl + (1 - pattern n u) / 2 * hr
      exact ⟨hx, by linear_combination hr - hx⟩
  rw [not_le, lt_abs] at hz
  have hout : ∀ i < n, u ∉ Set.Ioo ((i : ℝ) + 1 / 3) (i + 2 / 3) := fun i hi hm => by
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hz' := platHeight_le_quarter (n := n) (u := u)
      ⟨by linarith [hm.1], by linarith [hm.2]⟩
    rw [hu, platHeight_sweepHeight, abs_le] at hz'
    rcases hz with hz | hz <;> linarith [hz'.1, hz'.2]
  rw [show (untwist n c !₂[x.1, x.2, u] ∈ standardEdge n) ↔ !₂[x.1, x.2, u] ∈ standardEdge n
    from (mem_surface_iff_of_notMem (c := c) (p := !₂[x.1, x.2, u]) (by simpa using hout)).2]
  simp only [standardEdge, Set.mem_ofPred_eq, level, rim, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [hu, platHeight_sweepHeight, ← hu]
  rcases hz with hz | hz
  · have hu' : (n : ℝ) + 1 ≤ u := by rw [hu, sweepHeight]; nlinarith
    have hM : x = (q 0, q 1) := by
      rw [hx, wordHeight_of_ge (by linarith), Canon.PlatModel.wordMotion_of_ge _ _
        (by rw [length_surfaceWord]), hy, hW]
      exact Diffeomorph.apply_symm_apply _ _
    rw [Canon.PlatModel.mem_platSet_iff_of_nonneg hWe (by linarith), mem_straighten_cups_iff,
      pattern_of_ge (by linarith), hM]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · have hu' : u ≤ -(1 / 4) := by rw [hu, sweepHeight]; nlinarith
    have hM : x = baseTurn (decide (Even (n + 1))) y := by
      rw [hx, wordHeight_of_le (by linarith), wordMotion_of_le _ _ le_rfl, length_surfaceWord]
      simp
    rw [Canon.PlatModel.mem_platSet_iff_of_le hWe (by linarith), mem_lowerMap_cups_iff,
      pattern_of_le hu', hM, ← hy]
    rcases Nat.even_or_odd n with he | he
    · rw [he.neg_one_pow, decide_eq_false (Nat.not_even_iff_odd.2 he.add_one)]
      simp only [baseTurn, Canon.PlatModel.quarterTurn_apply]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · rw [he.neg_one_pow, decide_eq_true he.add_one]
      simp only [baseTurn, Diffeomorph.coe_refl, id_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem image_platSet (n : ℕ) (c : Fin n → ℤ) :
    edgeMap n c '' platSet (twistWord true (surfaceWord n c)) = edge n c := by
  refine Set.Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact (mem_platSet_iff_edgeMap q).1 hq
  · refine ⟨(edgeMap n c).symm p, (mem_platSet_iff_edgeMap _).2 ?_,
      (edgeMap n c).apply_symm_apply p⟩
    rwa [(edgeMap n c).apply_symm_apply]

theorem det_fderiv_edgeMap_pos (n : ℕ) (c : Fin n → ℤ) :
    0 < (fderiv ℝ (edgeMap n c) (0 : EuclideanSpace ℝ (Fin 3))).det := by
  set d : ℝ := 5 * (n + 2) with hd
  have hpos : 0 < d := by positivity
  set B := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.diagonal ![1, 1, d]) with hB
  have hloc : (edgeMap n c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᶠ[𝓝
      (0 : EuclideanSpace ℝ (Fin 3))]
      fun q => B q + !₂[0, 0, (n : ℝ) + 1] := by
    filter_upwards [(isOpen_lt continuous_const (by unfold sweepHeight; fun_prop :
      Continuous fun q : EuclideanSpace ℝ (Fin 3) => sweepHeight n (q 2))).mem_nhds
        (show (n : ℝ) + 2 / 3 < sweepHeight n ((0 : EuclideanSpace ℝ (Fin 3)) 2) by
            simp [sweepHeight]; norm_num)]
      with q hq
    have hu : (n : ℝ) + 2 / 3 ≤ sweepHeight n (q 2) := le_of_lt hq
    rw [edgeMap_apply, wordHeight_of_ge hu, Canon.PlatModel.wordMotion_of_ge _ _
      (by rw [length_surfaceWord]), Diffeomorph.apply_symm_apply]
    ext j
    fin_cases j <;>
      simp [hB, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, sweepHeight, hd]
  rw [hloc.fderiv_eq, fderiv_add_const, ContinuousLinearMap.fderiv, hB, ContinuousLinearMap.det,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin,
    LinearMap.det_toLin, Matrix.det_diagonal, Fin.prod_univ_three]
  simpa using hpos

/-- A link on the plat of the word is isotopic to a link on the edge. -/
theorem exists_isIsotopic_image_eq_edge {L : Canon.Link}
    (hL : L.image = platSet (twistWord true (surfaceWord n c))) :
    ∃ L' : Canon.Link, L.IsIsotopic L' ∧ L'.image = edge n c := by
  set Φ := edgeMap n c
  obtain ⟨ψ, hψ⟩ := Canon.AmbientIsotopy.exists_eq_of_det_pos Φ.contDiff Φ.symm.contDiff
    Φ.symm_apply_apply Φ.apply_symm_apply (det_fderiv_edgeMap_pos n c)
  refine ⟨L.move ψ, L.isIsotopic_move ψ, ?_⟩
  rw [← image_platSet, ← hL, Canon.Link.image, Canon.Link.image, Set.image_iUnion]
  refine Set.iUnion_congr fun i => ?_
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun t => hψ _)

end Knot.SliceRibbon.Lisca.Chessboard
