/-
The surface of the standard gluing pattern has the genus and the boundary it is named for.
-/
import Canon.Lemmas.DefectTQFT.AGS.StandardModelEmbedding
import Canon.Lemmas.FactorizationHomology.GluedDisc.Surface
import Canon.Lemmas.FurtherTheory.AGS.MarkedPattern
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.LoneBandModel

/-!
# The surface of the standard pattern

The standard pattern of genus `g` with `m` annuli glues `2 g` crossed handles and `m` lone handles
to a disc.  With the intervals of the rim at the right arcs, what is glued is the disc with crossed
and lone bands `Surface.BandModel.loneCarrier g m`: a surface of genus `g` with `m + 1` boundary
circles.  The surface `Σ(P)` of the pattern is the same without the boundary, so it has genus `g`
and `m + 1` punctures.

## Main results

* `DefectTQFT.AGS.exists_isOfType_gluedDisc`: the disc with the handles of the pattern.
* `DefectTQFT.AGS.isOfType_standardPattern`: the surface of the pattern.
-/

universe u

open Set Function Metric Topology GluingPattern GluingPattern.GluedDisc
open scoped unitInterval

noncomputable section

namespace DefectTQFT.AGS

open Surface Surface.BandModel

variable {g m : ℕ}

/-- The feet of the standard pattern. -/
theorem foot_standardPattern (g m : ℕ) (i : Fin (2 * g + m)) :
    ((standardPattern g m).foot (.inl i) : ℕ) =
        (if i.val < 2 * g then 4 * (i.val / 2) + i.val % 2 else 2 * i.val) ∧
      ((standardPattern g m).foot (.inr i) : ℕ) =
        if i.val < 2 * g then 4 * (i.val / 2) + i.val % 2 + 2 else 2 * i.val + 1 := by
  have h : ∀ m, _root_.AGS.graphPattern g m = standardPattern g m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (·.sum GluingPattern.annulus) ih
  exact h m ▸ FurtherTheory.AGS.foot_graphPattern g m i

namespace StandardPatternType

/-- The handles of the standard pattern, in the order of the bands of the model. -/
def handleIndex (g m : ℕ) : (Fin g ⊕ Fin g) ⊕ Fin m → Fin (2 * g + m) :=
  Sum.elim (Sum.elim (fun j => ⟨2 * j + 1, by omega⟩) fun j => ⟨2 * j, by omega⟩)
    fun j => ⟨2 * g + j, by omega⟩

/-- Each handle of the pattern is a band of the model. -/
theorem bijective_handleIndex (g m : ℕ) : Bijective (handleIndex g m) := by
  refine ⟨?_, fun i => ?_⟩
  · rintro ((j | j) | j) ((k | k) | k) h <;> have h' := congrArg Fin.val h <;>
      simp only [handleIndex, Sum.elim_inl, Sum.elim_inr] at h'
    all_goals first | omega | rw [Fin.ext (show (j : ℕ) = k by omega)]
  · rcases Nat.lt_or_ge i (2 * g) with hi | hi
    · rcases Nat.mod_two_eq_zero_or_one i with h | h
      · exact ⟨.inl (.inr ⟨i / 2, by omega⟩), Fin.ext (show 2 * (i / 2 : ℕ) = i by omega)⟩
      · exact ⟨.inl (.inl ⟨i / 2, by omega⟩), Fin.ext (show 2 * (i / 2 : ℕ) + 1 = i by omega)⟩
    · exact ⟨.inr ⟨i - 2 * g, by omega⟩, Fin.ext (show 2 * g + (i - 2 * g : ℕ) = i by omega)⟩

/-- The handles of the pattern and the bands of the model. -/
def handleEquiv (g m : ℕ) : (Fin g ⊕ Fin g) ⊕ Fin m ≃ Fin (2 * g + m) :=
  Equiv.ofBijective _ (bijective_handleIndex g m)

/-- The arc of the unit circle, one of `8 (g + m)`, to which the interval `k + 1` of the rim
corresponds. -/
def arcNumber (g k : ℕ) : ℕ := 2 * k + 2 * (k - 4 * g)

/-- The intervals of the rim at the arcs of the model where its bands end. -/
def intervals (hG : 0 < g + m) : RimIntervals (2 * g + m) where
  angle := Fin.cases (fun t => step (g + m) * ((t : ℝ) / 2 - 3 / 4)) fun k t =>
    step (g + m) * (arcNumber g k + t)
  continuous_angle := fun k => by
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cases_zero]
      fun_prop
    · simp only [Fin.cases_succ]
      fun_prop
  strictMono_angle := fun k s t h => by
    have h' : (s : ℝ) < t := h
    revert k
    refine Fin.cases ?_ fun k => ?_
    · simp only [Fin.cases_zero]
      exact mul_lt_mul_of_pos_left (by linarith) (step_pos hG)
    · simp only [Fin.cases_succ]
      exact mul_lt_mul_of_pos_left (by linarith) (step_pos hG)
  angle_lt_angle := fun k l h => by
    revert l
    refine Fin.cases (fun h => absurd h (Fin.not_lt_zero k)) (fun l => ?_)
    revert k
    refine Fin.cases (fun _ => ?_) fun k h => ?_
    · simp only [Fin.cases_zero, Fin.cases_succ]
      refine mul_lt_mul_of_pos_left ?_ (step_pos hG)
      simp only [Icc.coe_one, Icc.coe_zero]
      have : (0 : ℝ) ≤ (arcNumber g l : ℕ) := Nat.cast_nonneg _
      linarith
    · simp only [Fin.cases_succ]
      refine mul_lt_mul_of_pos_left ?_ (step_pos hG)
      simp only [Icc.coe_one, Icc.coe_zero, add_zero]
      have h' : (k : ℕ) < l := Fin.succ_lt_succ_iff.1 h
      exact_mod_cast (show arcNumber g k + 1 < arcNumber g l by unfold arcNumber; omega)
  angle_lt_add := fun k => by
    rw [← step_mul hG]
    revert k
    refine Fin.cases ?_ fun k => ?_
    · simp only [Fin.cases_zero]
      rw [← mul_add]
      refine mul_lt_mul_of_pos_left ?_ (step_pos hG)
      have : (1 : ℝ) ≤ ((g + m : ℕ) : ℝ) := by exact_mod_cast hG
      simp only [Icc.coe_one, Icc.coe_zero]
      linarith
    · simp only [Fin.cases_zero, Fin.cases_succ]
      rw [← mul_add]
      refine mul_lt_mul_of_pos_left ?_ (step_pos hG)
      have h : (arcNumber g k : ℝ) + 2 ≤ 8 * ((g + m : ℕ) : ℝ) := by
        have := k.2
        exact_mod_cast (show arcNumber g k + 2 ≤ 8 * (g + m) by unfold arcNumber; omega)
      simp only [Icc.coe_one, Icc.coe_zero]
      linarith

/-- The point of an interval of the rim is a point of an arc of the model. -/
theorem disc_point (hG : 0 < g + m) (k : Fin (2 * (2 * g + m))) (t : I) (i : Fin (g + m)) (r : ℕ)
    (h : arcNumber g k = 8 * i + r) : disc ((intervals hG).point k.succ t) = arc (g + m) i r t := by
  rw [arc_apply]
  refine Prod.ext ?_ rfl
  have h' : (arcNumber g k : ℝ) = 8 * (i : ℕ) + r := by exact_mod_cast h
  show Complex.exp (((intervals hG).angle k.succ t : ℝ) * Complex.I) = _
  rw [Circle.coe_exp, ← h']
  rfl

/-- The ends of the bands of the model are the intervals of the rim that the pattern tells. -/
theorem loneBand_ends (hG : 0 < g + m) (x : (Fin g ⊕ Fin g) ⊕ Fin m) (t : I) :
    loneBand g m x (σ t, 0) = disc ((intervals hG).point
        ((standardPattern g m).foot (.inl (handleEquiv g m x))).succ t) ∧
      loneBand g m x (σ t, 1) = disc ((intervals hG).point
        ((standardPattern g m).foot (.inr (handleEquiv g m x))).succ (σ t)) := by
  have hH (i : Fin (g + m)) : bandH (g + m) i (σ t, 0) = arc (g + m) i 0 t ∧
      bandH (g + m) i (σ t, 1) = arc (g + m) i 4 (σ t) := by
    refine ⟨(DFunLike.congr_fun (bandH_comp_squareBottom _ i) (σ t)).trans ?_,
      DFunLike.congr_fun (bandH_comp_squareTop _ i) t⟩
    rw [reverseArc_apply, unitInterval.symm_symm]
  have hV (i : Fin (g + m)) : bandV (g + m) i (σ t, 0) = arc (g + m) i 2 t ∧
      bandV (g + m) i (σ t, 1) = arc (g + m) i 6 (σ t) := by
    refine ⟨(DFunLike.congr_fun (bandV_comp_squareBottom _ i) (σ t)).trans ?_,
      DFunLike.congr_fun (bandV_comp_squareTop _ i) t⟩
    rw [reverseArc_apply, unitInterval.symm_symm]
  obtain ⟨h1, h2⟩ := foot_standardPattern g m (handleEquiv g m x)
  rcases x with (j | j) | j
  · have hj : ((handleEquiv g m (.inl (.inl j)) : Fin _) : ℕ) = 2 * j + 1 := rfl
    rw [hj] at h1 h2
    constructor
    · refine (hV _).1.trans (disc_point hG _ t (Fin.castAdd m j) 2 ?_).symm
      rw [h1, arcNumber, Fin.val_castAdd]
      split_ifs <;> omega
    · refine (hV _).2.trans (disc_point hG _ _ (Fin.castAdd m j) 6 ?_).symm
      rw [h2, arcNumber, Fin.val_castAdd]
      split_ifs <;> omega
  · have hj : ((handleEquiv g m (.inl (.inr j)) : Fin _) : ℕ) = 2 * j := rfl
    rw [hj] at h1 h2
    constructor
    · refine (hH _).1.trans (disc_point hG _ t (Fin.castAdd m j) 0 ?_).symm
      rw [h1, arcNumber, Fin.val_castAdd]
      split_ifs <;> omega
    · refine (hH _).2.trans (disc_point hG _ _ (Fin.castAdd m j) 4 ?_).symm
      rw [h2, arcNumber, Fin.val_castAdd]
      split_ifs <;> omega
  · have hj : ((handleEquiv g m (.inr j) : Fin _) : ℕ) = 2 * g + j := rfl
    rw [hj] at h1 h2
    constructor
    · refine (hH _).1.trans (disc_point hG _ t (Fin.natAdd g j) 0 ?_).symm
      rw [h1, arcNumber, Fin.val_natAdd]
      split_ifs <;> omega
    · refine (hH _).2.trans (disc_point hG _ _ (Fin.natAdd g j) 4 ?_).symm
      rw [h2, arcNumber, Fin.val_natAdd]
      split_ifs <;> omega

/-- The disc and the handles are mapped to the model. -/
def pieceMap (g m : ℕ) : Pieces (2 * g + m) → ℂ × ℝ :=
  Sum.elim disc fun h => loneBand g m ((handleEquiv g m).symm h.1) (σ h.2.2, h.2.1)

/-- Glued points have the same place in the model. -/
theorem pieceMap_eq (hG : 0 < g + m) {x y : Pieces (2 * g + m)}
    (h : IsGluedTo (standardPattern g m) (intervals hG) x y) : pieceMap g m x = pieceMap g m y := by
  obtain ⟨i, t⟩ | ⟨i, t⟩ := h <;> obtain ⟨x, rfl⟩ := (handleEquiv g m).surjective i
  · exact (congrArg (loneBand g m · _) ((handleEquiv g m).symm_apply_apply x)).trans
      (loneBand_ends hG x t).1
  · exact (congrArg (loneBand g m · _) ((handleEquiv g m).symm_apply_apply x)).trans
      (loneBand_ends hG x t).2

/-- A point of a handle on the disc is glued to the disc. -/
theorem mk_inr_eq (hG : 0 < g + m) {h : Fin (2 * g + m) × I × I} {z : closedBall (0 : ℂ) 1}
    (e : pieceMap g m (.inr h) = disc z) :
    (Quot.mk _ (.inr h) : GluedDisc (standardPattern g m) (intervals hG)) = Quot.mk _ (.inl z) := by
  obtain ⟨i, u, v⟩ := h
  have h1 : pieceMap g m (.inr (i, u, v)) ∈
      range (loneBand g m ((handleEquiv g m).symm i)) ∩ range disc := ⟨⟨_, rfl⟩, z, e.symm⟩
  rw [range_loneBand_inter_range_disc] at h1
  obtain ⟨p, hp, hp'⟩ := h1
  obtain rfl := injective_loneBand g m _ hp'
  obtain rfl | rfl := hp
  · have h2 := IsGluedTo.first (P := standardPattern g m) (A := intervals hG) i v
    rw [Quot.sound h2, injective_disc ((pieceMap_eq hG h2).symm.trans e)]
  · have h2 := IsGluedTo.second (P := standardPattern g m) (A := intervals hG) i v
    rw [Quot.sound h2, injective_disc ((pieceMap_eq hG h2).symm.trans e)]

/-- The disc with handles is mapped to the model. -/
def toModel (hG : 0 < g + m) : GluedDisc (standardPattern g m) (intervals hG) → ℂ × ℝ :=
  Quot.lift (pieceMap g m) fun _ _ => pieceMap_eq hG

/-- The disc with handles is embedded. -/
theorem injective_toModel (hG : 0 < g + m) : Injective (toModel hG) := by
  rintro ⟨z | ⟨i, u, v⟩⟩ ⟨w | ⟨j, u', v'⟩⟩ h
  · exact congrArg (Quot.mk _ ∘ Sum.inl) (injective_disc h)
  · exact (mk_inr_eq hG h.symm).symm
  · exact mk_inr_eq hG h
  · have hij : i = j := by
      by_contra hij
      exact disjoint_left.1 (disjoint_range_loneBand g m
        ((handleEquiv g m).symm.injective.ne hij)) ⟨_, rfl⟩ ⟨_, h.symm⟩
    subst hij
    obtain ⟨h1, h2⟩ := Prod.mk.inj (injective_loneBand g m _ h)
    obtain rfl : u = u' := h2
    obtain rfl : v = v' := unitInterval.symm_bijective.injective h1
    rfl

/-- The disc with handles covers the model. -/
theorem range_toModel (hG : 0 < g + m) : range (toModel hG) = loneCarrier g m := by
  have h : range (toModel hG) = range (pieceMap g m) :=
    (Quot.mk_surjective.range_comp (toModel hG)).symm
  rw [h, pieceMap, Sum.elim_range, loneCarrier]
  congr 1
  ext y
  simp only [mem_iUnion, mem_range, Prod.exists]
  constructor
  · rintro ⟨i, u, v, rfl⟩
    exact ⟨_, _, _, rfl⟩
  · rintro ⟨x, s, t, rfl⟩
    exact ⟨handleEquiv g m x, t, σ s, by simp⟩

/-- The disc with handles is mapped continuously. -/
theorem continuous_toModel (hG : 0 < g + m) : Continuous (toModel hG) := by
  refine continuous_quot_lift _ (disc.continuous.sumElim ?_)
  exact continuous_prod_of_discrete_left.2 fun i =>
    (loneBand g m ((handleEquiv g m).symm i)).continuous.comp
      ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst)

/-- **The model.** The disc with the handles of the standard pattern is the disc with crossed and
lone bands. -/
def modelHomeomorph (hG : 0 < g + m) :
    GluedDisc (standardPattern g m) (intervals hG) ≃ₜ loneCarrier g m :=
  have : CompactSpace (GluedDisc (standardPattern g m) (intervals hG)) :=
    inferInstanceAs (CompactSpace (Quot _))
  ((continuous_toModel hG).isClosedEmbedding (injective_toModel hG)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_toModel hG))

/-- A point of the unit circle is on one of the `8 (g + m)` arcs. -/
theorem exists_arc_eq (hG : 0 < g + m) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    ∃ (i : Fin (g + m)) (r : ℕ) (t : I), r < 8 ∧ disc z = arc (g + m) i r t := by
  have hs := step_pos hG
  obtain ⟨u, hu, hz'⟩ : ∃ u ∈ Ico (0 : ℝ) (8 * (g + m : ℕ)),
      (Circle.exp (step (g + m) * u) : ℂ) = z := by
    obtain ⟨θ, hθ⟩ : ∃ θ, Circle.exp θ = ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ :=
      ⟨_, Circle.exp_arg _⟩
    refine ⟨toIcoMod Real.two_pi_pos 0 θ / step (g + m), ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
      refine ⟨div_nonneg h1 hs.le, (div_lt_iff₀ hs).2 ?_⟩
      linarith [step_mul hG]
    · rw [mul_div_cancel₀ _ hs.ne', toIcoMod, zsmul_eq_mul]
      refine congrArg Subtype.val (Eq.trans ?_ hθ)
      exact Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 θ, by push_cast; ring⟩
  have h1 := Nat.floor_le hu.1
  have h2 := Nat.lt_floor_add_one u
  set a := ⌊u⌋₊
  have h3 : a < 8 * (g + m) := by exact_mod_cast h1.trans_lt hu.2
  refine ⟨⟨a / 8, by omega⟩, a % 8, ⟨u - a, by linarith, by linarith⟩, Nat.mod_lt _ (by simp), ?_⟩
  rw [arc_apply]
  refine Prod.ext (hz'.symm.trans ?_) rfl
  have h4 : 8 * ((a / 8 : ℕ) : ℝ) + ((a % 8 : ℕ) : ℝ) = a := by exact_mod_cast Nat.div_add_mod a 8
  show (Circle.exp _ : ℂ) = Circle.exp _
  rw [h4, add_sub_cancel]

/-- The free edge of the disc is on the unit circle. -/
theorem norm_eq_one_of_mem_freeEdge {n : ℕ} {A : RimIntervals n} {z : closedBall (0 : ℂ) 1}
    (hz : .inl z ∈ freeEdge A) : ‖(z : ℂ)‖ = 1 :=
  (mem_closedBall_zero_iff.1 z.2).eq_of_not_lt fun h =>
    (inl_notMem_freeEdge_iff _).2 (Or.inl h) hz

/-- The points of the boundary circles of the model. -/
def circles (g m : ℕ) : Set (ℂ × ℝ) :=
  (⋃ c ∈ outerChain g m, range c) ∪ ⋃ j, ⋃ c ∈ holeChain (g + m) (Fin.natAdd g j), range c

/-- The model is not planar at the points of its boundary circles. -/
theorem not_isPlanarAt_of_mem_circles (hG : 0 < g + m) {a : loneCarrier g m}
    (ha : (a : ℂ × ℝ) ∈ circles g m) : ¬ IsPlanarAt a := by
  rcases ha with ha | ha
  · exact (isMarked_loneCarrier_outerChain hG).not_isPlanarAt a ha
  · obtain ⟨j, hj⟩ := mem_iUnion.1 ha
    exact (isMarked_loneCarrier_holeChain j).not_isPlanarAt a hj

/-- The free sides of the bands are on the boundary circles. -/
theorem loneBand_mem_circles (x : (Fin g ⊕ Fin g) ⊕ Fin m) {s : I} (hs : s = 0 ∨ s = 1) (t : I) :
    loneBand g m x (s, t) ∈ circles g m := by
  have h0 (b : C(I × I, ℂ × ℝ)) : b (0, t) ∈ range (b.comp squareLeft) :=
    ⟨σ t, congrArg (fun t => b (0, t)) (unitInterval.symm_symm t)⟩
  have h1 (b : C(I × I, ℂ × ℝ)) : b (1, t) ∈ range (b.comp squareRight) := ⟨t, rfl⟩
  have hfull {c : C(I, ℂ × ℝ)} (j : Fin g) (hc : c ∈ handleChain (g + m) (Fin.castAdd m j)) :
      range c ⊆ circles g m := fun y hy => Or.inl (mem_biUnion (List.mem_append_left _
        (List.mem_flatMap.2 ⟨j, List.mem_finRange j, hc⟩)) hy)
  rcases x with (j | j) | j <;> obtain rfl | rfl := hs
  · exact hfull j (by simp [handleChain]) (h0 (bandV (g + m) (Fin.castAdd m j)))
  · exact hfull j (by simp [handleChain]) (h1 (bandV (g + m) (Fin.castAdd m j)))
  · exact hfull j (by simp [handleChain]) (h0 (bandH (g + m) (Fin.castAdd m j)))
  · exact hfull j (by simp [handleChain]) (h1 (bandH (g + m) (Fin.castAdd m j)))
  · exact Or.inr (mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨_, by simp [holeChain],
      h0 (bandH (g + m) (Fin.natAdd g j))⟩⟩)
  · exact Or.inl (mem_biUnion (List.mem_append_right _ (List.mem_flatMap.2
      ⟨j, List.mem_finRange j, by simp [loneChain]⟩)) (h1 (bandH (g + m) (Fin.natAdd g j))))

/-- The points of the circle outside the intervals of the rim are on the boundary circles. -/
theorem arc_cases (i : Fin (g + m)) {r : ℕ} (hr : r < 8) :
    range (arc (g + m) i r) ⊆ circles g m ∨
      ∃ k : Fin (2 * (2 * g + m)), arcNumber g k = 8 * i + r := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hfull (hc : arc (g + m) (Fin.castAdd m j) r ∈ handleChain (g + m) (Fin.castAdd m j)) :
        range (arc (g + m) (Fin.castAdd m j) r) ⊆ circles g m := fun y hy =>
      Or.inl (mem_biUnion (List.mem_append_left _
        (List.mem_flatMap.2 ⟨j, List.mem_finRange j, hc⟩)) hy)
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · exact Or.inr ⟨⟨4 * j + r / 2, by omega⟩, by
        simp only [arcNumber, Fin.val_castAdd]
        omega⟩
    · refine Or.inl (hfull ?_)
      obtain rfl | rfl | rfl | rfl : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
      all_goals simp [handleChain]
  · by_cases h : r % 4 = 0
    · exact Or.inr ⟨⟨4 * g + 2 * j + r / 4, by omega⟩, by
        simp only [arcNumber, Fin.val_natAdd]
        omega⟩
    · refine Or.inl fun y hy => ?_
      rcases Nat.lt_or_ge r 4 with h4 | h4
      · refine Or.inr (mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨_, ?_, hy⟩⟩)
        obtain rfl | rfl | rfl : r = 1 ∨ r = 2 ∨ r = 3 := by omega
        all_goals simp [holeChain]
      · refine Or.inl (mem_iUnion₂.2 ⟨_, List.mem_append_right _ (List.mem_flatMap.2
          ⟨j, List.mem_finRange j, ?_⟩), hy⟩)
        obtain rfl | rfl | rfl : r = 5 ∨ r = 6 ∨ r = 7 := by omega
        all_goals simp [loneChain]

/-- The free edge goes to the boundary circles. -/
theorem pieceMap_mem_circles (hG : 0 < g + m) {x : Pieces (2 * g + m)}
    (hx : x ∈ freeEdge (intervals hG)) : pieceMap g m x ∈ circles g m := by
  have hinr {h : Fin (2 * g + m) × I × I} (hx : .inr h ∈ freeEdge (intervals hG)) :
      pieceMap g m (.inr h) ∈ circles g m := by
    obtain ⟨i, u, v⟩ := h
    have h : v = 0 ∨ v = 1 := by simpa [freeEdge] using hx
    exact loneBand_mem_circles _ (by rwa [unitInterval.symm_eq_zero, unitInterval.symm_eq_one,
      or_comm]) u
  rcases x with z | h
  · obtain ⟨i, r, t, hr, hz⟩ := exists_arc_eq hG (norm_eq_one_of_mem_freeEdge hx)
    rcases arc_cases i hr with h | ⟨k, hk⟩
    · exact h ⟨t, hz.symm⟩
    · obtain rfl := injective_disc (hz.trans (disc_point hG k t i r hk).symm)
      obtain ⟨e | e, rfl⟩ := (standardPattern g m).foot.surjective k
      · have h1 := IsGluedTo.first (P := standardPattern g m) (A := intervals hG) e t
        exact pieceMap_eq hG h1 ▸ hinr ((mem_freeEdge_iff_of_isGluedTo _ _ h1).2 hx)
      · have h1 := IsGluedTo.second (P := standardPattern g m) (A := intervals hG) e (σ t)
        rw [unitInterval.symm_symm] at h1
        exact pieceMap_eq hG h1 ▸ hinr ((mem_freeEdge_iff_of_isGluedTo _ _ h1).2 hx)
  · exact hinr hx

/-- The boundary of the disc with handles is on the boundary circles. -/
theorem notMem_boundary_of_isPlanarAt (hG : 0 < g + m)
    {x : GluedDisc (standardPattern g m) (intervals hG)} (h : IsPlanarAt x) :
    x ∉ boundary (standardPattern g m) (intervals hG) := by
  rintro ⟨y, hy, rfl⟩
  exact not_isPlanarAt_of_mem_circles hG (a := modelHomeomorph hG (Quot.mk _ y))
    (pieceMap_mem_circles hG hy) ((isPlanarAt_homeomorph_iff (modelHomeomorph hG)).2 h)

/-- Without handles the disc stays a disc. -/
def nullHomeomorph (P : Surface.GluingPattern 0) (A : RimIntervals 0) :
    closedBall (0 : ℂ) 1 ≃ₜ GluedDisc P A where
  toFun z := Quot.mk _ (.inl z)
  invFun := Quot.lift (Sum.elim id fun h => h.1.elim0) fun _ _ h => by
    obtain ⟨i, -⟩ | ⟨i, -⟩ := h <;> exact i.elim0
  left_inv _ := rfl
  right_inv := by
    rintro ⟨z | h⟩
    exacts [rfl, h.1.elim0]
  continuous_toFun := continuous_quot_mk.comp continuous_inl
  continuous_invFun := continuous_quot_lift _ (continuous_id.sumElim
    (continuous_prod_of_discrete_left.2 fun i => i.elim0))

/-- The disc with the handles of the standard pattern, for suitable intervals on the rim. -/
theorem exists_intervals (g m : ℕ) : ∃ A : RimIntervals (2 * g + m),
    IsOfType (GluedDisc (standardPattern g m) A) g (m + 1) 0 ∧
      ∀ x, IsPlanarAt x → x ∉ boundary (standardPattern g m) A := by
  rcases Nat.eq_zero_or_pos (g + m) with h | hG
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h
    refine ⟨default, isOfType_closedBall_complex.of_homeomorph (nullHomeomorph _ _), ?_⟩
    rintro _ hx ⟨z | h, hz, rfl⟩
    · exact (not_isPlanarAt_closedBall_iff z).2 (norm_eq_one_of_mem_freeEdge hz)
        ((isPlanarAt_homeomorph_iff (nullHomeomorph (standardPattern 0 0) default)).1 hx)
    · exact h.1.elim0
  · exact ⟨intervals hG, (isMarked_loneCarrier_outerChain hG).isOfType.of_homeomorph
      (modelHomeomorph hG).symm, fun x => notMem_boundary_of_isPlanarAt hG⟩

end StandardPatternType

/-- **The standard pattern glues a surface of genus `g` with `m + 1` boundary circles.**  For
suitable disjoint intervals `0, …, 2 n` on the rim of the closed disc, `n = 2 g + m`, the disc with
`n` handles glued to it as the standard pattern tells is a compact orientable surface of genus `g`
with `m + 1` boundary circles. -/
theorem exists_isOfType_gluedDisc (g m : ℕ) : ∃ A : RimIntervals (2 * g + m),
    IsOfType (GluedDisc (standardPattern g m) A) g (m + 1) 0 :=
  (StandardPatternType.exists_intervals g m).imp fun _ h => h.1

/-- **The surface `Σ(P)` of the standard pattern has genus `g` and `m + 1` punctures.**  It is the
surface of genus `g` with `m + 1` boundary circles without its boundary. -/
theorem isOfType_standardPattern (g m : ℕ) :
    IsOfType (GluingPattern.Carrier.{u} (standardPattern g m)) g 0 (m + 1) := by
  obtain ⟨A, hA, hb⟩ := StandardPatternType.exists_intervals g m
  obtain ⟨Φ, -⟩ := exists_homeomorph_gluedDisc.{u} (standardPattern g m) A
  obtain ⟨Ψ, -⟩ := exists_homeomorph_gluedDisc.{0} (standardPattern g m) A
  have ho : IsOpen (boundary (standardPattern g m) A)ᶜ := by
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    have h : Quot.mk (IsGluedTo (standardPattern g m) A) ⁻¹'
        (boundary (standardPattern g m) A)ᶜ = (freeEdge A)ᶜ :=
      ext fun x => (mk_mem_boundary_iff _ _).not
    exact h ▸ (isClosed_freeEdge _).isOpen_compl
  refine hA.setOf_isPlanarAt.of_homeomorph (((Homeomorph.refl _).subtype fun x => ?_).trans Φ)
  exact ⟨hb x, fun h => (isPlanarAt_subtype_iff ho (x := ⟨x, h⟩)).2
    ((isPlanarAt_homeomorph_iff Ψ).1 (isPlanarAt_carrier _ _))⟩

end DefectTQFT.AGS

end
