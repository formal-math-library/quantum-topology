/-
The cores at the node of a graph clasper form Borromean rings: none of them shrinks in the
complement of the other two.
-/
import Canon.Lemmas.Clasper.IcosahedralNodeParallel
import Mathlib.GroupTheory.Perm.Basic

/-!
# The three cores at a node form Borromean rings

The core of slot `1` at a node passes over the core of slot `2`.  So the set of the points
straight above the first core and the set of the points straight below the second are disjoint,
and crossing them gives a cocycle on the complement of the two cores with two free letters.
Along the core of slot `0`, which passes over the core of slot `1` and under that of slot `2`,
the two walls are met alternately, and the value is the commutator of the letters.  With two
transpositions of three letters it is not `1`, so the core of slot `0` does not shrink to a
point in the complement of the other two.

## Main results

* `Clasper.exists_isCocycleOn_twoCores`: the cocycle on the complement of two cores at a node.
* `VanKampen.IsCocycleOn.segOn_eq_one_of_family`: a cocycle that is trivial on a closed curve is
  trivial on a freely homotopic one.
* `Clasper.not_exists_shrinking_core`: the core of slot `0` does not shrink in the complement of
  the cores of the slots `1` and `2`.
-/

open Set Filter Topology
open scoped Real

noncomputable section

/-- If a family of closed curves of period `P`, continuous in both variables, stays in `U`, and
a cocycle inside `U` is trivial on a period of the curve at `u = 1`, then it is trivial on a
period of the curve at `u = 0`. -/
theorem VanKampen.IsCocycleOn.segOn_eq_one_of_family {X : Type*} [TopologicalSpace X] {H : Type*}
    [Group H] {U : Set X} {Ψ : ∀ a b : X, Path a b → H} (hΨ : VanKampen.IsCocycleOn U Ψ)
    {G : ℝ × ℝ → X} (hG : Continuous G) {P : ℝ} (hper : ∀ u t, G (u, t + P) = G (u, t))
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, G (u, t) ∈ U)
    (h1 : VanKampen.segOn Ψ (fun t => G (1, t)) 0 P = 1) :
    VanKampen.segOn Ψ (fun t => G (0, t)) 0 P = 1 := by
  have hK : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := (convex_Icc 0 1).prod convex_univ
  have hGU : MapsTo G (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) U := fun p hp => hU p.1 hp.1 p.2
  have hline : ∀ y : ℝ, MapsTo (fun u => ((u, y) : ℝ × ℝ)) (uIcc 0 1)
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun y u hu =>
    ⟨by rwa [uIcc_of_le zero_le_one] at hu, trivial⟩
  have hvert : ∀ x ∈ Icc (0 : ℝ) 1, MapsTo (fun t => ((x, t) : ℝ × ℝ)) (uIcc 0 P)
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun x hx t _ => ⟨hx, trivial⟩
  have hdiag : MapsTo (fun t => ((t, t * P) : ℝ × ℝ)) (uIcc 0 1)
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun t ht =>
    ⟨by rwa [uIcc_of_le zero_le_one] at ht, trivial⟩
  have cA : ∀ y : ℝ, ContinuousOn (fun u => ((u, y) : ℝ × ℝ)) (uIcc 0 1) := fun y =>
    (continuous_id.prodMk continuous_const).continuousOn
  have cV : ∀ x : ℝ, ContinuousOn (fun t => ((x, t) : ℝ × ℝ)) (uIcc 0 P) := fun x =>
    (continuous_const.prodMk continuous_id).continuousOn
  have cD : ContinuousOn (fun t => ((t, t * P) : ℝ × ℝ)) (uIcc 0 1) :=
    (continuous_id.prodMk (continuous_id.mul continuous_const)).continuousOn
  -- both ways around the rectangle give the value on the diagonal
  have e1 : VanKampen.segOn Ψ (fun u => G (u, 0)) 0 1 *
      VanKampen.segOn Ψ (fun t => G (1, t)) 0 P = VanKampen.segOn Ψ (fun t => G (t, t * P)) 0 1 :=
    hΨ.segOn_comp_mul_segOn_comp hK hG.continuousOn hGU (cA 0) (cV 1) cD (hline 0)
      (hvert 1 ⟨zero_le_one, le_rfl⟩) hdiag rfl (by simp) (by simp)
  have e2 : VanKampen.segOn Ψ (fun t => G (0, t)) 0 P *
      VanKampen.segOn Ψ (fun u => G (u, P)) 0 1 = VanKampen.segOn Ψ (fun t => G (t, t * P)) 0 1 :=
    hΨ.segOn_comp_mul_segOn_comp hK hG.continuousOn hGU (cV 0) (cA P) cD
      (hvert 0 ⟨le_rfl, zero_le_one⟩) (hline P) hdiag rfl (by simp) (by simp)
  have e3 : (fun u => G (u, P)) = fun u => G (u, 0) := by
    funext u
    rw [← hper u 0, zero_add]
  rw [h1, mul_one] at e1
  rw [e3, ← e1] at e2
  exact mul_eq_right.1 e2

namespace Clasper

/-! ### The two walls and their cocycle -/

/-- A point is on the upper wall if it is straight above the core of slot `1` or on it. -/
def OnUpperWall (p : ℝ × ℂ) : Prop :=
  (wallLevel (1, false) p).re = 0 ∧ 0 ≤ (wallLevel (1, false) p).im

/-- A point is not straight below the core of slot `1` and not on it. -/
def IsOverFirst (p : ℝ × ℂ) : Prop :=
  (wallLevel (1, false) p).re ≠ 0 ∨ 0 < (wallLevel (1, false) p).im

/-- The upper wall of the core of slot `1` and the lower wall of the core of slot `2` are
disjoint: the first core passes over the second. -/
theorem not_onWall_of_onUpperWall {p : ℝ × ℂ} (h : OnUpperWall p) :
    ¬ OnWall (2, false) p := fun h' => by
  have h1 := im_wallLevel_lt_of_re_eq_zero (k := (1 : Fin 3)) h.1 h'.1
  have h2 : (wallLevel (1 + 1, false) p).im ≤ 0 := h'.2
  linarith [h.2]

/-- The complement of the cores of the slots `1` and `2` at a node. -/
def twoCoreComplement : Set (ℝ × ℂ) :=
  {p | wallLevel (1, false) p ≠ 0 ∧ wallLevel (2, false) p ≠ 0}

/-- The three regions: off both walls, about the upper wall, about the lower wall. -/
def twoWallSet : Fin 3 → Set (ℝ × ℂ) :=
  ![{p | ¬ OnUpperWall p ∧ ¬ OnWall (2, false) p}, {p | IsOverFirst p ∧ ¬ OnWall (2, false) p},
    {p | IsUnder (2, false) p ∧ ¬ OnUpperWall p}]

/-- The functions of the three regions: inside the circle of a wall the value is its letter. -/
def twoWallValue : Fin 3 → ℝ × ℂ → Equiv.Perm (Fin 3) :=
  ![fun _ => 1, fun p => bif side (1, false) p then Equiv.swap 0 1 else 1,
    fun p => bif side (2, false) p then Equiv.swap 1 2 else 1]

/-- The three regions are open. -/
theorem isOpen_twoWallSet (i : Fin 3) : IsOpen (twoWallSet i) := by
  have hre : ∀ x, Continuous fun p => (wallLevel x p).re := fun x =>
    Complex.continuous_re.comp (continuous_wallLevel x)
  have him : ∀ x, Continuous fun p => (wallLevel x p).im := fun x =>
    Complex.continuous_im.comp (continuous_wallLevel x)
  have hA : IsOpen {p | ¬ OnUpperWall p} :=
    ((isClosed_eq (hre _) continuous_const).inter
      (isClosed_le continuous_const (him _))).isOpen_compl
  have hB : IsOpen {p | ¬ OnWall (2, false) p} :=
    ((isClosed_eq (hre _) continuous_const).inter
      (isClosed_le (him _) continuous_const)).isOpen_compl
  have hO : IsOpen {p | IsOverFirst p} :=
    (isOpen_ne_fun (hre _) continuous_const).union (isOpen_lt continuous_const (him _))
  have hU : IsOpen {p | IsUnder (2, false) p} :=
    (isOpen_ne_fun (hre _) continuous_const).union (isOpen_lt (him _) continuous_const)
  fin_cases i
  exacts [hA.inter hB, hO.inter hB, hU.inter hA]

/-- Off the walls the functions of the regions are locally constant. -/
theorem eventually_twoWallValue_eq {i : Fin 3} {p : ℝ × ℂ} (hi : p ∈ twoWallSet i)
    (hA : ¬ OnUpperWall p) (hB : ¬ OnWall (2, false) p) :
    ∀ᶠ q in 𝓝 p, twoWallValue i q = twoWallValue i p := by
  fin_cases i
  · exact Eventually.of_forall fun _ => rfl
  · have hre : (wallLevel (1, false) p).re ≠ 0 :=
      (hi.1 : IsOverFirst p).elim id fun h h0 => hA ⟨h0, h.le⟩
    filter_upwards [eventually_side_eq hre] with q hq
    simp [twoWallValue, hq]
  · have hre : (wallLevel (2, false) p).re ≠ 0 :=
      (hi.1 : IsUnder (2, false) p).elim id fun h h0 => hB ⟨h0, h.le⟩
    filter_upwards [eventually_side_eq hre] with q hq
    simp [twoWallValue, hq]

/-- **The cocycle of two cores at a node**: on a path inside a region it is the increment of the
function of the region. -/
theorem exists_isCocycleOn_twoCores :
    ∃ Ψ : ∀ a b : ℝ × ℂ, Path a b → Equiv.Perm (Fin 3),
      VanKampen.IsCocycleOn twoCoreComplement Ψ ∧
        ∀ i {a b : ℝ × ℂ} (γ : Path a b), (∀ t, γ t ∈ twoWallSet i) →
          Ψ _ _ γ = (twoWallValue i a)⁻¹ * twoWallValue i b := by
  obtain ⟨Ψ, h1, h2⟩ := VanKampen.exists_isCocycleOn_iUnion isOpen_twoWallSet twoWallValue
    (fun i j p hp => by
      rcases eq_or_ne i j with rfl | hij
      · exact Eventually.of_forall fun q => by simp
      · have hA : ¬ OnUpperWall p := by
          obtain ⟨hi, hj⟩ := hp
          fin_cases i <;> fin_cases j
          exacts [absurd rfl hij, hi.1, hi.1, hj.1, absurd rfl hij, hj.2, hi.2, hi.2,
            absurd rfl hij]
        have hB : ¬ OnWall (2, false) p := by
          obtain ⟨hi, hj⟩ := hp
          fin_cases i <;> fin_cases j
          exacts [absurd rfl hij, hi.2, hi.2, hi.2, absurd rfl hij, hi.2, hj.2, hj.2,
            absurd rfl hij]
        filter_upwards [eventually_twoWallValue_eq hp.1 hA hB,
          eventually_twoWallValue_eq hp.2 hA hB] with q h h'
        rw [h, h'])
  refine ⟨Ψ, h1.mono fun p hp => ?_, h2⟩
  rw [mem_iUnion]
  by_cases hA : OnUpperWall p
  · exact ⟨1, Or.inr (lt_of_le_of_ne hA.2 fun h => hp.1 (Complex.ext hA.1 h.symm)),
      not_onWall_of_onUpperWall hA⟩
  by_cases hB : OnWall (2, false) p
  · exact ⟨2, Or.inr (lt_of_le_of_ne hB.2 fun h => hp.2 (Complex.ext hB.1 h)), hA⟩
  exact ⟨0, hA, hB⟩

/-! ### The core of the third slot -/

/-- A point of the solid torus of radius `2` at the slot `0` is off the cores of the slots `1`
and `2`. -/
theorem stdTube_mem_twoCoreComplement (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    stdTube (t, w) ∈ twoCoreComplement := by
  constructor <;>
  · intro h
    obtain ⟨s, hs⟩ := (wallLevel_false_eq_zero_iff _ _).1 h
    rw [← slotRot_zero (stdTube (t, w))] at hs
    exact slotRot_stdTube_ne_of_ne (by decide) s t (by simp) hw hs

/-- **The value on the parallel of the core of slot `0`** is the commutator of the two letters. -/
theorem segOn_parallel_ne_one {Ψ : ∀ a b : ℝ × ℂ, Path a b → Equiv.Perm (Fin 3)}
    (hΨ : VanKampen.IsCocycleOn twoCoreComplement Ψ)
    (hP : ∀ i {a b : ℝ × ℂ} (γ : Path a b), (∀ t, γ t ∈ twoWallSet i) →
      Ψ _ _ γ = (twoWallValue i a)⁻¹ * twoWallValue i b) :
    VanKampen.segOn Ψ (fun t => stdTube (t, 1)) 0 (2 * π) ≠ 1 := by
  have hp := Real.pi_pos
  set F : ℝ → ℝ × ℂ := fun t => stdTube (t, 1) with hFdef
  have hF : Continuous F := contDiff_stdTube.continuous.comp' (by fun_prop)
  have hFU : ∀ t, F t ∈ twoCoreComplement := fun t =>
    stdTube_mem_twoCoreComplement t (by simp)
  have hch : ∀ x y z, VanKampen.segOn Ψ F x y * VanKampen.segOn Ψ F y z =
      VanKampen.segOn Ψ F x z := fun x y z =>
    hΨ.segOn_mul_segOn ordConnected_univ hF.continuousOn (fun t _ => hFU t) trivial trivial
      trivial
  have hseg : ∀ i {a b : ℝ}, MapsTo F (uIcc a b) (twoWallSet i) →
      VanKampen.segOn Ψ F a b = (twoWallValue i (F a))⁻¹ * twoWallValue i (F b) :=
    fun i a b h => VanKampen.segOn_eq_increment (fun γ h => hP i γ h) hF.continuousOn h
  have notA : ∀ {t}, (wallLevel (1, false) (F t)).re ≠ 0 → ¬ OnUpperWall (F t) :=
    fun h h' => h h'.1
  have hover : ∀ {t}, ((|Real.cos t| ≤ 1 / 2 ∧ 0 ≤ Real.sin t) ∨
      (Real.cos t ≤ -(1 / 2) ∧ Real.sin t ≤ 0)) → IsOverFirst (F t) := fun {t} h =>
    (eq_or_ne (wallLevel (1, false) (F t)).re 0).elim
      (fun he => Or.inr (im_levelNext_pos h he)) Or.inl
  obtain ⟨a2, a2'⟩ := cos_sin_arc_two (t := π / 3) ⟨le_rfl, by linarith⟩
  obtain ⟨b2, b2'⟩ := cos_sin_arc_three (t := 2 * π / 3) ⟨le_rfl, by linarith⟩
  obtain ⟨c2, c2'⟩ := cos_sin_arc_two (t := 2 * π / 3) ⟨by linarith, le_rfl⟩
  obtain ⟨d4, d4'⟩ := cos_sin_arc_four (t := 4 * π / 3) ⟨by linarith, le_rfl⟩
  obtain ⟨d5, d5'⟩ := cos_sin_arc_five (t := 4 * π / 3) ⟨le_rfl, by linarith⟩
  obtain ⟨e5, e5'⟩ := cos_sin_arc_five (t := 5 * π / 3) ⟨by linarith, le_rfl⟩
  have hpi : Real.cos π ≤ -(1 / 2) := by rw [Real.cos_pi]; norm_num
  have v1 : VanKampen.segOn Ψ F 0 (π / 3) = 1 := by
    rw [hseg 0 fun t ht => ?_]
    · simp [twoWallValue]
    · rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, -⟩ := cos_sin_arc_one ht
      exact ⟨notA (re_levelNext_pos (Or.inr hc)).ne',
        not_onWall_of_re_ne_zero (re_levelPrev_pos (Or.inr hc)).ne'⟩
  have v2 : VanKampen.segOn Ψ F (π / 3) (2 * π / 3) = Equiv.swap 0 1 := by
    rw [hseg 1 fun t ht => ?_]
    · have s0 : side (1, false) (F (π / 3)) = false :=
        side_of_nonneg (re_levelNext_pos (Or.inr (Real.cos_pi_div_three).ge)).le
      have s1 : side (1, false) (F (2 * π / 3)) = true := side_of_neg (re_levelNext_neg b2 b2')
      simp [twoWallValue, s0, s1]
    · rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, hs⟩ := cos_sin_arc_two ht
      exact ⟨hover (Or.inl ⟨hc, hs⟩),
        not_onWall_of_re_ne_zero (re_levelPrev_pos (Or.inl ⟨hs, (abs_le.1 hc).1⟩)).ne'⟩
  have v3 : VanKampen.segOn Ψ F (2 * π / 3) π = Equiv.swap 1 2 := by
    rw [hseg 2 fun t ht => ?_]
    · have s0 : side (2, false) (F (2 * π / 3)) = false :=
        side_of_nonneg (re_levelPrev_pos (Or.inl ⟨c2', (abs_le.1 c2).1⟩)).le
      have s1 : side (2, false) (F π) = true :=
        side_of_neg (re_levelPrev_neg hpi Real.sin_pi.le)
      simp [twoWallValue, s0, s1]
    · rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, hs⟩ := cos_sin_arc_three ht
      exact ⟨isUnder_of_im_neg (im_levelPrev_neg (Or.inr ⟨hc, hs⟩)),
        notA (re_levelNext_neg hc hs).ne⟩
  have v4 : VanKampen.segOn Ψ F π (4 * π / 3) = (Equiv.swap 0 1)⁻¹ := by
    rw [hseg 1 fun t ht => ?_]
    · have s0 : side (1, false) (F π) = true :=
        side_of_neg (re_levelNext_neg hpi Real.sin_pi.ge)
      have s1 : side (1, false) (F (4 * π / 3)) = false :=
        side_of_nonneg (re_levelNext_pos (Or.inl ⟨d5', (abs_le.1 d5).1⟩)).le
      simp [twoWallValue, s0, s1]
    · rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, hs⟩ := cos_sin_arc_four ht
      exact ⟨hover (Or.inr ⟨hc, hs⟩), not_onWall_of_re_ne_zero (re_levelPrev_neg hc hs).ne⟩
  have v5 : VanKampen.segOn Ψ F (4 * π / 3) (5 * π / 3) = (Equiv.swap 1 2)⁻¹ := by
    rw [hseg 2 fun t ht => ?_]
    · have s0 : side (2, false) (F (4 * π / 3)) = true :=
        side_of_neg (re_levelPrev_neg d4 d4')
      have hc6 := (cos_sin_arc_six (t := 5 * π / 3) ⟨le_rfl, by linarith⟩).1
      have s1 : side (2, false) (F (5 * π / 3)) = false :=
        side_of_nonneg (re_levelPrev_pos (Or.inr hc6)).le
      simp [twoWallValue, s0, s1]
    · rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, hs⟩ := cos_sin_arc_five ht
      exact ⟨isUnder_of_im_neg (im_levelPrev_neg (Or.inl ⟨hc, hs⟩)),
        notA (re_levelNext_pos (Or.inl ⟨hs, (abs_le.1 hc).1⟩)).ne'⟩
  have v6 : VanKampen.segOn Ψ F (5 * π / 3) (2 * π) = 1 := by
    rw [hseg 0 fun t ht => ?_]
    · simp [twoWallValue]
    · rw [uIcc_of_le (by linarith)] at ht
      obtain ⟨hc, -⟩ := cos_sin_arc_six ht
      exact ⟨notA (re_levelNext_pos (Or.inr hc)).ne',
        not_onWall_of_re_ne_zero (re_levelPrev_pos (Or.inr hc)).ne'⟩
  rw [← hch 0 (5 * π / 3) (2 * π), ← hch 0 (4 * π / 3) (5 * π / 3), ← hch 0 π (4 * π / 3),
    ← hch 0 (2 * π / 3) π, ← hch 0 (π / 3) (2 * π / 3), v1, v2, v3, v4, v5, v6]
  decide

/-- **The three cores at a node form Borromean rings.**  The core of slot `0`, traversed from
any starting point, does not shrink to a point in the complement of the cores of the slots `1`
and `2`. -/
theorem not_exists_shrinking_core (c : ℝ) :
    ¬ ∃ G : ℝ × ℝ → ℝ × ℂ, Continuous G ∧ (∀ u t, G (u, t + 2 * π) = G (u, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, G (u, t) ∈ twoCoreComplement) ∧
      (∀ t, G (0, t) = stdTube (t + c, 0)) ∧ ∀ t, G (1, t) = G (1, 0) := by
  rintro ⟨G, hG, hper, hU, h0, h1⟩
  obtain ⟨Ψ, hΨ, hP⟩ := exists_isCocycleOn_twoCores
  refine segOn_parallel_ne_one hΨ hP ?_
  have hconst : VanKampen.segOn Ψ (fun t => G (1, t)) 0 (2 * π) = 1 := by
    have hU1 : G (1, 0) ∈ twoCoreComplement := hU 1 ⟨zero_le_one, le_rfl⟩ 0
    rw [VanKampen.segOn_eq Ψ (hG.comp' (by fun_prop)).continuousOn]
    exact hΨ.of_forall_eq_const hU1 _ fun t => h1 _
  have hcore := hΨ.segOn_eq_one_of_family hG hper hU hconst
  simp only [h0] at hcore
  have hH : Continuous fun p : ℝ × ℝ => stdTube (p.2 + p.1 * c, ((1 - p.1 : ℝ) : ℂ)) :=
    contDiff_stdTube.continuous.comp' (by fun_prop)
  have hpar := hΨ.segOn_eq_one_of_family hH (P := 2 * π) (fun u t => ?_) (fun u hu t => ?_)
    (by simpa using hcore)
  · simpa using hpar
  · show stdTube (t + 2 * π + u * c, _) = stdTube (t + u * c, _)
    rw [show t + 2 * π + u * c = t + u * c + 2 * π by ring, stdTube_add_two_pi]
  · refine stdTube_mem_twoCoreComplement _ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hu.1, hu.2]

end Clasper
