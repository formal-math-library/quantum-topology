/-
The signs of the Z-paths for a family of planar fields.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.HandleSlide.Signs
import Canon.Lemmas.ComplementaryLemmas.ZPath.SlideComplex.Forms

/-!
# The signs

The descending manifold of `p` and the ascending manifold of `q` meet only over `0`, in the segment
between both points. The choices behind the signs of Z-paths, for which this intersection is
positive.

## Main results

* `ComplementaryLemmas.ZPath.SlideComplex.isIIPoint_iff`: where both manifolds meet.
* `ComplementaryLemmas.ZPath.SlideComplex.exists_coorientation`: the sign is `1`.
* `ComplementaryLemmas.ZPath.SlideComplex.signData`: the choices behind the signs.
-/

open Set Filter Bundle Manifold
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.SlideComplex

open HandleSlide (Tot α or2 or3 detForm_id)

/-- The descending manifold of `p` and the ascending one of `q` meet only over `0`. -/
theorem eq_zero_of_downP_of_upQ {b : ℝ} {w : Fin 2 → ℝ} (hP : downP b w = 0) (hQ : upQ b w = 0)
    (hq : w 0 ^ 2 * w 1 ^ 2 < 1) : b = 0 ∧ w 1 = 0 := by
  rw [downP] at hP
  rw [upQ] at hQ
  have h1 : b * (1 - w 0 ^ 2 * w 1 ^ 2) = 0 := by linear_combination (1 - w 0) * hQ - w 0 * hP
  have hb : b = 0 := (mul_eq_zero.1 h1).resolve_right (by linarith)
  subst hb
  exact ⟨rfl, by linear_combination (hP + hQ) / 3⟩

/-- The points of the `i/i`-intersections: the segment from `p` to `q` over `0`. -/
theorem isIIPoint_iff {t : ℝ} {w : Fin 2 → ℝ} {S T : Set Tot} {i : ℕ} :
    IsIIPoint f ξ α t w S T i ↔
      t = 0 ∧ w 0 ∈ Ioo 0 1 ∧ w 1 = 0 ∧ S = locus (crit 0) ∧ T = locus (crit 1) ∧ i = 1 := by
  constructor
  · rintro ⟨-, hS, hT, hSi, hTi, ⟨hD, hA⟩, hcrit⟩
    obtain ⟨j, rfl⟩ := isCriticalLocus_iff.1 hS
    obtain ⟨l, rfl⟩ := isCriticalLocus_iff.1 hT
    have hj : codimA j = i := (morseIndex_fiberRep 0 j).symm.trans (hSi ⟨0, crit j⟩ rfl)
    have hl : codimA l = i := (morseIndex_fiberRep 0 l).symm.trans (hTi ⟨0, crit l⟩ rfl)
    have hcrit : w ∉ range crit := fun h ↦ hcrit ((mem_fiberwiseCriticalSet_iff _).2 h)
    change (⟨t, w⟩ : Tot) ∈ descendingManifold ξ (locus (crit j)) at hD
    change (⟨t, w⟩ : Tot) ∈ ascendingManifold ξ (locus (crit l)) at hA
    match j, l with
    | 0, 0 =>
      have h1 := (of_mem_descendingManifold_p le_rfl hD).1
      have h4 := of_mem_ascendingManifold_p le_rfl hA
      rw [downP, h4] at h1
      exact absurd ⟨0, (eq_of_coords h4 (by linarith)).symm⟩ hcrit
    | 0, 1 =>
      obtain ⟨h1, h2, h3⟩ := of_mem_descendingManifold_p le_rfl hD
      obtain ⟨h4, h5, -⟩ := of_mem_ascendingManifold_q le_rfl hA
      obtain ⟨rfl, h6⟩ := eq_zero_of_downP_of_upQ h1 h4 h3
      exact ⟨rfl, ⟨h5, h2⟩, h6, rfl, rfl, hj.symm⟩
    | 1, 0 =>
      have h1 := (of_mem_descendingManifold_q le_rfl hD).1
      exact absurd (h1.symm.trans (of_mem_ascendingManifold_p le_rfl hA)) one_ne_zero
    | 1, 1 =>
      have h1 := (of_mem_descendingManifold_q le_rfl hD).1
      have h4 := (of_mem_ascendingManifold_q le_rfl hA).1
      rw [upQ, h1] at h4
      exact absurd ⟨1, (eq_of_coords h1 (by linarith)).symm⟩ hcrit
    | 0, 2 | 0, 3 | 1, 2 | 1, 3 => exact absurd (hj.trans hl.symm) (by decide)
    | 2, _ => exact absurd ⟨2, (of_mem_descendingManifold_min (by norm_num) le_rfl hD).symm⟩ hcrit
    | 3, _ => exact absurd ⟨3, (of_mem_descendingManifold_min (by norm_num) le_rfl hD).symm⟩ hcrit
  · rintro ⟨rfl, hx, hy, rfl, rfl, rfl⟩
    refine ⟨by norm_num [α], isCriticalLocus_iff.2 ⟨_, rfl⟩, isCriticalLocus_iff.2 ⟨_, rfl⟩, ?_, ?_,
      ⟨mem_descendingManifold_p rfl hx (by simp [hy]) (by simp [downP, α, hy]),
        mem_ascendingManifold_q rfl hx (by simp [hy]) (by simp [upQ, α, hy])⟩, fun h ↦ ?_⟩
    · rintro ⟨b, w⟩ (rfl : w = crit 0)
      exact morseIndex_fiberRep b 0
    · rintro ⟨b, w⟩ (rfl : w = crit 1)
      exact morseIndex_fiberRep b 1
    · obtain ⟨i, hi⟩ := (mem_fiberwiseCriticalSet_iff _).1 h
      have h1 : crit i 0 = w 0 := congrFun hi 0
      have h2 := hx.1.ne
      have h3 := hx.2.ne'
      fin_cases i <;> simp [crit, ← h1] at h2 h3

/-- The region `0 < x < 1`, `x² y² < 1`. -/
def region : Set (Fin 2 → ℝ) := {w | w 0 ∈ Ioo (0 : ℝ) 1 ∧ w 0 ^ 2 * w 1 ^ 2 < 1}

theorem isOpen_region : IsOpen region :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_lt (f := fun w : Fin 2 → ℝ ↦ w 0 ^ 2 * w 1 ^ 2) (by fun_prop) continuous_const)

/-- The descending manifold of `p` in the region. -/
theorem mem_descendingManifold_p_iff {b : ℝ} {w : Fin 2 → ℝ} {S : Set Tot} (hS : S ⊆ locus (crit 0))
    (hb : (⟨b, crit 0⟩ : Tot) ∈ S) (hw : w ∈ region) :
    (⟨b, w⟩ : Tot) ∈ descendingManifold ξ S ↔ downP b w = 0 :=
  ⟨fun h ↦ (of_mem_descendingManifold_p hS h).1, mem_descendingManifold_p hb hw.1 hw.2⟩

/-- The ascending manifold of `q` in the region. -/
theorem mem_ascendingManifold_q_iff {b : ℝ} {w : Fin 2 → ℝ} {S : Set Tot} (hS : S ⊆ locus (crit 1))
    (hb : (⟨b, crit 1⟩ : Tot) ∈ S) (hw : w ∈ region) :
    (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ S ↔ upQ b w = 0 :=
  ⟨fun h ↦ (of_mem_ascendingManifold_q hS h).1, mem_ascendingManifold_q hb hw.1 hw.2⟩

/-- The four critical points are different. -/
theorem crit_injective : Function.Injective crit := fun i j h ↦ by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [crit] at h0; done) |
    norm_num [crit] at h1

/-- The number of a critical point. -/
def num : (Fin 2 → ℝ) → Fin 4 := Function.invFun crit

theorem num_crit (i : Fin 4) : num (crit i) = i := Function.leftInverse_invFun crit_injective i

/-- The number of the critical point on a critical locus. -/
def idx : Set Tot → Fin 4 := Function.invFun fun i ↦ locus (crit i)

/-- The number of a critical locus. -/
theorem idx_locus (i : Fin 4) : idx (locus (crit i)) = i :=
  Function.leftInverse_invFun (f := fun i ↦ locus (crit i)) (fun i j h ↦ crit_injective
    (show (⟨0, crit i⟩ : Tot) ∈ locus (crit j) from h.le rfl)) i

/-- The codimensions of both manifolds of a critical point add up to that of a point. -/
theorem codim_add (i : Fin 4) : codimD i + codimA i = Module.finrank ℝ (Fin 2 → ℝ) := by
  fin_cases i <;> simp [codimD, codimA]

/-- Tangent vectors of a set in a coordinate line. -/
theorem apply_eq_zero_of_mem_span {S : Set (Fin 2 → ℝ)} {c v : Fin 2 → ℝ} {i : Fin 2}
    (hS : ∀ w ∈ S, w i = c i) (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ S c)) : v i = 0 :=
  (Submodule.span_le (p := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).ker)).2
    (fun _ hz ↦ apply_eq_zero_of_mem_tangentCone (g := fun w ↦ w i - c i)
      ((hasFDerivAt_apply (𝕜 := ℝ) i c).sub_const (c i)).hasFDerivWithinAt
      (fun w hw ↦ sub_eq_zero.2 (hS w hw)) (sub_self _) hz) hv

/-- The coorientations are normalised: normal frames of the descending and of the ascending manifold
of a critical point give a positive frame of the fibre. -/
theorem pos_append {σ : ℝ} {S : Set Tot} {c : Fin 2 → ℝ} {i : Fin 4} (hc : c = crit i)
    (hS : S ⊆ locus c)
    (e : Module.finrank ℝ (Fin 2 → ℝ) = codimD i + codimA i) (u : Fin (codimD i) → Fin 2 → ℝ)
    (v : Fin (codimA i) → Fin 2 → ℝ)
    (hu : ∀ j, u j ∈ Submodule.span ℝ
      (tangentConeAt ℝ {w | (⟨σ, w⟩ : Tot) ∈ ascendingManifold ξ S} c))
    (hv : ∀ j, v j ∈ Submodule.span ℝ
      (tangentConeAt ℝ {w | (⟨σ, w⟩ : Tot) ∈ descendingManifold ξ S} c))
    (hD : 0 < detForm (eqD i (σ, c) ∘L inr) u) (hA : 0 < detForm (eqA i (σ, c) ∘L inr) v) :
    0 < or2.someVector (Fin.append u v ∘ Fin.cast e) := by
  subst hc
  rw [← sign_eq_one_iff, or2, sign_orient, sign_eq_one_iff, detForm_id]
  match i with
  | 0 =>
    have hu0 : u (0 : Fin 1) 0 = 0 := apply_eq_zero_of_mem_span
      (fun w hw ↦ of_mem_ascendingManifold_p hS hw) (hu (0 : Fin 1))
    replace hD := hD.trans_eq (detForm_row (dP (σ, crit 0) ∘L inr) u)
    replace hA := hA.trans_eq (detForm_row (-dx ∘L inr) v)
    change 0 < u (0 : Fin 1) 0 * v (0 : Fin 1) 1 - u (0 : Fin 1) 1 * v (0 : Fin 1) 0
    simp [dP, db, dx, dy, hu0, crit] at hD hA ⊢
    nlinarith
  | 1 =>
    have hv0 : v (0 : Fin 1) 0 = 0 := apply_eq_zero_of_mem_span
      (fun w hw ↦ (of_mem_descendingManifold_q hS hw).1) (hv (0 : Fin 1))
    replace hD := hD.trans_eq (detForm_row (dx ∘L inr) u)
    replace hA := hA.trans_eq (detForm_row (dQ (σ, crit 1) ∘L inr) v)
    change 0 < u (0 : Fin 1) 0 * v (0 : Fin 1) 1 - u (0 : Fin 1) 1 * v (0 : Fin 1) 0
    simp [dQ, db, dx, dy, hv0, crit] at hD hA ⊢
    nlinarith
  | 2 | 3 => exact hD.trans_eq (Matrix.det_fin_two _)

section Slide

variable {x : ℝ}

/-- Points over numbers near `0` lie over `α`. -/
theorem eventually_mem_strip {z : Vec} (hz : z.1 = 0) :
    ∀ᶠ y in 𝓝 z, y ∈ Icc α.lo α.hi ×ˢ (univ : Set (Fin 2 → ℝ)) :=
  prod_mem_nhds (Icc_mem_nhds (by norm_num [α, hz]) (by norm_num [α, hz])) univ_mem

theorem slide_mem (hx : x ∈ Ioo (0 : ℝ) 1) : ![x, 0] ∈ region := ⟨hx, by simp⟩

/-- The derivative of `downP` on the segment from `p` to `q` over `0`. -/
theorem dP_slide (v : Vec) :
    dP (0, ![x, 0]) v = -(x * (3 - 2 * x)) * v.1 + 3 * (1 - x) * v.2 1 := by
  simp [dP, db, dx, dy]

/-- The derivative of `upQ` on the segment from `p` to `q` over `0`. -/
theorem dQ_slide (v : Vec) :
    dQ (0, ![x, 0]) v = (1 - x) * (1 + 2 * x) * v.1 + 3 * x * v.2 1 := by
  simp [dQ, db, dx, dy]

/-- The velocity on the segment from `p` to `q` over `0`. -/
theorem neg_ξ_slide : -ξ (pullbackChart α.toFun 0 (0, ![x, 0])) = ![x * (1 - x), 0] := by
  refine (neg_neg (vel 0 ![x, 0])).trans (eq_of_coords ?_ ?_)
  · simp [vel_zero]
    ring
  · simp [vel_one]

/-- Normal frames on the segment from `p` to `q` over `0`, with positive sign. -/
theorem exists_iiCoorientation (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ c : IICoorientation ξ α 0 ![x, 0]
    (locus (crit 0)) (locus (crit 1)) (detForm (eqD 0 (0, ![x, 0]))) (detForm (eqA 1 (0, ![x, 0]))),
      c.sign or3 = 1 := by
  have h0 := hx.1
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have h3 : 0 < 3 - 2 * x := by linarith
  have hu : 0 < detForm (row (dP (0, ![x, 0]))) fun _ ↦ (-3 * x, ![0, (1 - x) * (1 + 2 * x)]) := by
    rw [detForm_row, dP_slide]
    simp
    positivity
  have hv : 0 < detForm (row (dQ (0, ![x, 0]))) fun _ ↦ (3 * (1 - x), ![0, x * (3 - 2 * x)]) := by
    rw [detForm_row, dQ_slide]
    simp
    positivity
  refine ⟨iiCoorientation (L := row (dP (0, ![x, 0]))) (M := row (dQ (0, ![x, 0])))
    (fun _ ↦ (-3 * x, ![0, (1 - x) * (1 + 2 * x)])) (fun _ ↦ (3 * (1 - x), ![0, x * (3 - 2 * x)]))
    (isIIPoint_iff.2 ⟨rfl, hx, rfl, rfl, rfl, rfl⟩).2.2.2.2.2.1
    (span_tangentConeAt_eq_ker (hasStrictFDerivAt_funD 0 (0, ![x, 0])) hu.ne' ?_)
    (span_tangentConeAt_eq_ker (hasStrictFDerivAt_funA 1 (0, ![x, 0])) hv.ne' ?_) hu hv
    (fun _ ↦ funext fun _ ↦ (dQ_slide _).trans ?_) (fun _ ↦ funext fun _ ↦ (dP_slide _).trans ?_)
    (by simp) (fun h ↦ ?_) (funext fun _ ↦ (dP_slide _).trans ?_)
    (funext fun _ ↦ (dQ_slide _).trans ?_), ?_⟩
  · filter_upwards [eventually_mem_strip rfl,
      (isOpen_region.preimage continuous_snd).mem_nhds (slide_mem hx)] with y hy hy'
    have h := mem_descendingManifold_p_iff (b := y.1) le_rfl rfl hy'
    have e : downP 0 ![x, 0] = 0 := by simp [downP]
    exact ⟨fun h' ↦ funext fun _ ↦ (h.1 h'.1).trans e.symm,
      fun h' ↦ ⟨h.2 ((congrFun h' (0 : Fin 1)).trans e), hy⟩⟩
  · filter_upwards [eventually_mem_strip rfl,
      (isOpen_region.preimage continuous_snd).mem_nhds (slide_mem hx)] with y hy hy'
    have h := mem_ascendingManifold_q_iff (b := y.1) le_rfl rfl hy'
    have e : upQ 0 ![x, 0] = 0 := by simp [upQ]
    exact ⟨fun h' ↦ funext fun _ ↦ (h.1 h'.1).trans e.symm,
      fun h' ↦ ⟨h.2 ((congrFun h' (0 : Fin 1)).trans e), hy⟩⟩
  · simp
    ring
  · simp
    ring
  · have := congrFun (congrArg Prod.snd h) 0
    rw [neg_ξ_slide] at this
    exact (mul_pos h0 h1).ne' this
  · rw [neg_ξ_slide]
    simp
  · rw [neg_ξ_slide]
    simp
  · refine congrArg SignType.cast (?_ : SignType.sign (or3.someVector _) = 1)
    rw [or3, sign_orient, HandleSlide.detForm_coords]
    refine sign_pos ?_
    change 0 < 0 * (0 * (x * (3 - 2 * x)) - (1 - x) * (1 + 2 * x) * 0) -
      (-ξ (pullbackChart α.toFun 0 (0, ![x, 0]))) 0 * (-3 * x * (x * (3 - 2 * x)) -
        (1 - x) * (1 + 2 * x) * (3 * (1 - x))) +
      (-ξ (pullbackChart α.toFun 0 (0, ![x, 0]))) 1 * (-3 * x * 0 - 0 * (3 * (1 - x)))
    rw [neg_ξ_slide]
    have h4 : 0 < x * (1 - x) * (3 * x * (x * (3 - 2 * x)) +
      (1 - x) * (1 + 2 * x) * (3 * (1 - x))) := by positivity
    simp
    linarith

end Slide

/-- The choices behind the signs of the Z-paths over `α`. -/
theorem exists_coorientation {t : ℝ} {w : Fin 2 → ℝ} {S T : Set Tot} {i : ℕ}
    (h : IsIIPoint f ξ α t w S T i) : ∃ c : IICoorientation ξ α t w S T
      (detForm (eqD (idx S) (t, w))) (detForm (eqA (idx T) (t, w))), c.sign or3 = 1 := by
  obtain ⟨rfl, hx, hy, rfl, rfl, -⟩ := isIIPoint_iff.1 h
  rw [idx_locus, idx_locus, eq_of_coords rfl hy]
  exact exists_iiCoorientation hx

/-- The choices behind the signs of the Z-paths over `α`. -/
def signData : IISignData f ξ α where
  fibreOrientation _ := or2
  orientation _ := or3
  isOrientation _ _ v hv := eventually_mem_nhdsWithin.mono fun _ hz ↦ by
    rwa [fderivWithin_pullbackTransition (by norm_num [α]) _ _ hz]
  orientation_iff _ _ := HandleSlide.pos_parameterFrame
  codimD S := codimD (idx S)
  codimA S := codimA (idx S)
  codimD_eq S i hS hi := by
    obtain ⟨j, rfl⟩ := isCriticalLocus_iff.1 hS
    rw [idx_locus, ← (morseIndex_fiberRep 0 j).symm.trans (hi ⟨0, crit j⟩ rfl)]
    fin_cases j <;> simp [codimD, codimA]
  codimA_eq S i hS hi := by
    obtain ⟨j, rfl⟩ := isCriticalLocus_iff.1 hS
    rw [idx_locus, ← (morseIndex_fiberRep 0 j).symm.trans (hi ⟨0, crit j⟩ rfl)]
  coD S z := detForm (eqD (idx S) z)
  coA S z := detForm (eqA (idx S) z)
  isCoorientationD S hS := by
    obtain ⟨j, rfl⟩ := isCriticalLocus_iff.1 hS
    rw [idx_locus]
    exact isCoorientation_eqD j
  isCoorientationA S hS := by
    obtain ⟨j, rfl⟩ := isCriticalLocus_iff.1 hS
    rw [idx_locus]
    exact isCoorientation_eqA j
  normalised t _ S hS w hw e u v hu hv hD hA := by
    obtain ⟨i, rfl⟩ := isCriticalLocus_iff.1 hS
    exact pos_append (c := w) (Eq.trans hw (congrArg crit (idx_locus i).symm))
      (fun z hz ↦ Eq.trans hz (Eq.symm hw)) e.symm u v hu hv hD hA
  coorientation _ _ _ _ _ h := (exists_coorientation h).choose
  sign _ := 1
  sign_eq _ _ _ _ _ _ _ _ _ h _ := (exists_coorientation h).choose_spec.symm
  sign_eq_one _ _ _ := rfl

end ComplementaryLemmas.ZPath.SlideComplex
