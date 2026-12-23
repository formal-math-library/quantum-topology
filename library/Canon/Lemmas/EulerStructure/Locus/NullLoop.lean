/-
Loops of non-zero vectors of space are null homotopic.
-/
import Canon.Lemmas.Topology.PuncturedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Loops of non-zero vectors

A closed path of non-zero vectors of `ℝ³` is deformed to any non-zero constant through closed
paths of non-zero vectors.  The same holds for paths which come back as their image under an
involution that fixes the constant.

## Main results

* `SmoothEulerStructure.Locus.exists_twisted_homotopy_const`: paths in a simply connected space
  which come back as their image under an involution.
* `SmoothEulerStructure.Locus.exists_periodic_homotopy_const`: closed paths of non-zero vectors.
-/

open Set
open scoped unitInterval

noncomputable section

namespace SmoothEulerStructure.Locus

/-- The non-zero vectors of a three-dimensional space are simply connected. -/
theorem simplyConnectedSpace_ne_zero_of_finrank {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = 3) :
    SimplyConnectedSpace {v : F // v ≠ 0} := by
  have := simplyConnectedSpace_pi_ne_zero (n := 2) le_rfl
  let L : F ≃L[ℝ] Fin 3 → ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [hF])
  let e : {v : F // v ≠ 0} ≃ₜ {v : Fin 3 → ℝ // v ≠ 0} :=
    L.toHomeomorph.subtype fun v => L.map_ne_zero_iff.symm
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- The non-zero vectors of space are simply connected. -/
theorem simplyConnectedSpace_ne_zero :
    SimplyConnectedSpace {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0} :=
  simplyConnectedSpace_ne_zero_of_finrank finrank_euclideanSpace_fin

/-- In a simply connected space a path which leads from its start to the image of that under `T` is
deformed to a fixed point of `T` through such paths. -/
theorem exists_homotopy_const {S : Type*} [TopologicalSpace S] [SimplyConnectedSpace S] {T : S → S}
    (hT : Continuous T) {p : S} (hTp : T p = p) {c : ℝ → S} (hc : Continuous c)
    (hc1 : c 1 = T (c 0)) :
    ∃ h : ℝ × I → S, Continuous h ∧ (∀ s, h (s, 1) = T (h (s, 0))) ∧
      (∀ s ≤ 0, ∀ u, h (s, u) = c u) ∧ ∀ s, 1 ≤ s → ∀ u, h (s, u) = p := by
  let γ : Path (c 0) (T (c 0)) :=
    { toFun := fun t => c t
      continuous_toFun := hc.comp continuous_subtype_val
      source' := rfl
      target' := hc1 }
  let δ : Path (c 0) p := PathConnectedSpace.somePath _ _
  let δ' : Path (T (c 0)) p := (δ.map hT).cast rfl hTp.symm
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic γ (δ.trans δ'.symm)
  -- first to the path along `δ` and back along `T δ`, then the ends are moved along these paths
  refine ⟨fun q => if q.1 ≤ 1 / 2 then F (projIcc 0 1 zero_le_one (2 * q.1), q.2)
    else if (q.2 : ℝ) ≤ 1 / 2 then δ.extend (max (2 * q.1 - 1) (2 * q.2))
    else T (δ.extend (max (2 * q.1 - 1) (2 - 2 * q.2))), ?_, fun s => ?_, fun s hs u => ?_,
    fun s hs u => ?_⟩
  · refine Continuous.if_le (F.continuous.comp (by fun_prop)) (Continuous.if_le
      (δ.continuous_extend.comp (by fun_prop)) (hT.comp (δ.continuous_extend.comp (by fun_prop)))
      (by fun_prop) continuous_const fun q hq => ?_) continuous_fst continuous_const fun q hq => ?_
    · rw [δ.extend_of_one_le (le_max_of_le_right (by rw [hq]; norm_num)),
        δ.extend_of_one_le (le_max_of_le_right (by rw [hq]; norm_num)), hTp]
    · have h0 : 2 * q.1 = 1 := by rw [hq]; norm_num
      rw [h0, projIcc_right, sub_self, max_eq_right (by linarith [q.2.2.1]),
        max_eq_right (by linarith [q.2.2.2])]
      refine (F.apply_one q.2).trans ((Path.trans_apply _ _ _).trans ?_)
      split_ifs with h
      · exact (δ.extend_apply ⟨by linarith [q.2.2.1], by linarith⟩).symm
      · refine congrArg T (Eq.trans ?_ (δ.extend_apply ⟨by linarith [q.2.2.2], by linarith⟩).symm)
        exact congrArg δ (Subtype.ext (by simp; ring))
  · by_cases h : s ≤ 1 / 2
    · simp only [if_pos h]
      exact (F.target _).trans (congrArg T (F.source _)).symm
    · simp only [if_neg h, Icc.coe_zero, Icc.coe_one]
      norm_num
  · simp only [if_pos (show s ≤ 1 / 2 by linarith),
      projIcc_of_le_left _ (show 2 * s ≤ 0 by linarith)]
    exact F.apply_zero u
  · simp only [if_neg (show ¬ s ≤ 1 / 2 by linarith)]
    rw [δ.extend_of_one_le (le_max_of_le_left (by linarith)),
      δ.extend_of_one_le (le_max_of_le_left (by linarith)), hTp, ite_self]

/-- **A twisted loop in a simply connected space is deformed to a constant.**  Each curve of the
deformation returns as its image under the involution `T` after the time `2π`. -/
theorem exists_twisted_homotopy_const {S : Type*} [TopologicalSpace S] [SimplyConnectedSpace S]
    {T : S → S} (hT : Continuous T) (hTT : ∀ x, T (T x) = x) {p : S} (hTp : T p = p) {c : ℝ → S}
    (hc : Continuous c) (hper : ∀ t, c (t + 2 * Real.pi) = T (c t)) :
    ∃ H : ℝ × ℝ → S, Continuous H ∧ (∀ s t, H (s, t + 2 * Real.pi) = T (H (s, t))) ∧
      (∀ s t, s ≤ 0 → H (s, t) = c t) ∧ ∀ s t, 1 ≤ s → H (s, t) = p := by
  have hπ := Real.pi_pos
  obtain ⟨h, hh, hends, h0, h1⟩ := exists_homotopy_const hT hTp
    (c := fun u => c (2 * Real.pi * u)) (by fun_prop) (by simpa using hper 0)
  -- two turns, which form a loop
  let f : ℝ → ℝ → S := fun s u => if u ≤ 1 / 2 then h (s, projIcc 0 1 zero_le_one (2 * u))
    else T (h (s, projIcc 0 1 zero_le_one (2 * u - 1)))
  have hf : Continuous fun q : ℝ × ℝ => f q.1 q.2 := by
    refine Continuous.if_le (hh.comp (by fun_prop)) (hT.comp (hh.comp (by fun_prop)))
      continuous_snd continuous_const fun q hq => ?_
    rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, projIcc_right, projIcc_left]
    exact hends q.1
  have hf1 : ∀ s, f s 0 = f s 1 := fun s => by
    simp only [f, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      if_neg (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num)]
    rw [mul_zero, projIcc_left, show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
    exact ((congrArg T (hends s)).trans (hTT _)).symm
  have hmid : ∀ s, f s (1 / 2) = T (f s 0) := fun s => by
    simp only [f, if_pos le_rfl, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    rw [mul_zero, projIcc_left, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
    exact hends s
  refine ⟨fun q => f q.1 (Int.fract (q.2 / (4 * Real.pi))), ?_, fun s t => ?_, fun s t hs => ?_,
    fun s t hs => ?_⟩
  · exact (ContinuousOn.comp_fract' (f := f) hf.continuousOn hf1).comp
      (continuous_fst.prodMk (continuous_snd.div_const _))
  · have e : (t + 2 * Real.pi) / (4 * Real.pi) = t / (4 * Real.pi) + 1 / 2 := by
      field_simp
      ring
    simp only [e]
    generalize t / (4 * Real.pi) = x
    have hx := Int.self_sub_floor x
    rcases lt_or_ge (Int.fract x) (1 / 2) with ha | ha
    · rw [show Int.fract (x + 1 / 2) = Int.fract x + 1 / 2 from Int.fract_eq_iff.2
        ⟨by linarith [Int.fract_nonneg x], by linarith, ⌊x⌋, by linarith⟩]
      rcases (Int.fract_nonneg x).eq_or_lt with h | h
      · rw [← h, zero_add, hmid]
      · simp only [f, if_pos ha.le, if_neg (show ¬ Int.fract x + 1 / 2 ≤ 1 / 2 by linarith)]
        rw [show 2 * (Int.fract x + 1 / 2) - 1 = 2 * Int.fract x by ring]
    · rw [show Int.fract (x + 1 / 2) = Int.fract x - 1 / 2 from Int.fract_eq_iff.2
        ⟨by linarith, by linarith [Int.fract_lt_one x], ⌊x⌋ + 1, by push_cast; linarith⟩]
      rcases ha.eq_or_lt with h | h
      · rw [← h, sub_self, hmid, hTT]
      · simp only [f, if_neg (not_le.2 h), hTT,
          if_pos (show Int.fract x - 1 / 2 ≤ 1 / 2 by linarith [Int.fract_lt_one x])]
        rw [show 2 * (Int.fract x - 1 / 2) = 2 * Int.fract x - 1 by ring]
  · have hper' : Function.Periodic c (4 * Real.pi) := fun t => by
      rw [show t + 4 * Real.pi = t + 2 * Real.pi + 2 * Real.pi by ring, hper, hper, hTT]
    have hf0 : ∀ a ∈ Icc (0 : ℝ) 1, f s a = c (4 * Real.pi * a) := fun a ha => by
      simp only [f]
      split_ifs with h
      · rw [h0 s hs, projIcc_of_mem _ ⟨by linarith [ha.1], by linarith⟩]
        congr 1
        ring
      · rw [h0 s hs, projIcc_of_mem _ ⟨by linarith, by linarith [ha.2]⟩, ← hper]
        congr 1
        ring
    refine (hf0 _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).trans ?_
    rw [← hper'.sub_int_mul_eq (x := t) ⌊t / (4 * Real.pi)⌋, Int.fract]
    congr 1
    field_simp
  · simp only [f, h1 s hs, hTp, ite_self]

/-- **A loop of non-zero vectors is deformed to a constant.** -/
theorem exists_periodic_homotopy_const {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c)
    (hper : ∀ t, c (t + 2 * Real.pi) = c t) (h0 : ∀ t, c t ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ≠ 0) :
    ∃ H : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), Continuous H ∧ (∀ q, H q ≠ 0) ∧
      (∀ s t, H (s, t + 2 * Real.pi) = H (s, t)) ∧ (∀ s t, s ≤ 0 → H (s, t) = c t) ∧
      ∀ s t, 1 ≤ s → H (s, t) = p := by
  have := simplyConnectedSpace_ne_zero
  obtain ⟨H, hH, hHp, hH0, hH1⟩ := exists_twisted_homotopy_const
    (S := {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}) continuous_id (fun _ => rfl) (p := ⟨p, hp⟩) rfl
    (hc.subtype_mk h0) fun t => Subtype.ext (hper t)
  exact ⟨fun q => H q, continuous_subtype_val.comp hH, fun q => (H q).2,
    fun s t => congrArg Subtype.val (hHp s t), fun s t hs => congrArg Subtype.val (hH0 s t hs),
    fun s t hs => congrArg Subtype.val (hH1 s t hs)⟩

end SmoothEulerStructure.Locus
