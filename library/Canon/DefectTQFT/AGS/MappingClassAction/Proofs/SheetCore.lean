import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.SheetAnnulus
import Canon.Lemmas.DefectTQFT.AGS.HandleTwists
import Canon.Other.Proofs.Skein.LoopClass

/-!
# The core of the annulus round the hole of a band

The core runs counterclockwise round the rectangle that a band encloses, as the loop of the band
does, so it represents the class of this loop: both are cut at points of the two legs into four
pieces, each in a convex part of the sheet.

## Main definitions

* `DefectTQFT.AGS.sheetMap e i`: the map of the plane to the surface along a sheet.
* `DefectTQFT.AGS.sheetPath`: the path in the surface over a plane path.
* `DefectTQFT.AGS.loopClass e i`: the class of the loop of a handle in the surface.

## Main result

* `DefectTQFT.AGS.loopRepresents_sheetAnnulus`.
-/

open Set Function FactorizationHomology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DefectTQFT.AGS

open BandCoordinates

variable {S : Type} [TopologicalSpace S] {g : ℕ}
  (e : C(GluingPattern.Carrier.{0} (standardPattern g), S)) (i : Fin (2 * g))

/-- The sheet of a loop in the surface. -/
def sheetMap (q : EuclideanSpace ℝ (Fin 2)) : S :=
  e (sheetExt i q)

/-- The path in the surface over a path in the sheet. -/
def sheetPath {a b : EuclideanSpace ℝ (Fin 2)} (p : Path a b)
    (h : ∀ t, p t ∈ sheetSet (standardPattern g) i) : Path (sheetMap e i a) (sheetMap e i b) where
  toFun t := sheetMap e i (p t)
  continuous_toFun := e.continuous.comp ((continuousOn_sheetExt i).comp_continuous p.continuous h)
  source' := by rw [p.source]
  target' := by rw [p.target]

@[simp]
theorem sheetPath_apply {a b : EuclideanSpace ℝ (Fin 2)} (p : Path a b)
    (h : ∀ t, p t ∈ sheetSet (standardPattern g) i) (t : I) :
    sheetPath e i p h t = sheetMap e i (p t) :=
  rfl

theorem trans_mem {a b c : EuclideanSpace ℝ (Fin 2)} {p : Path a b} {q : Path b c}
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hp : ∀ t, p t ∈ C) (hq : ∀ t, q t ∈ C) (t : I) :
    p.trans q t ∈ C := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

theorem sheetPath_trans {a b c : EuclideanSpace ℝ (Fin 2)} (p : Path a b) (q : Path b c)
    (hp : ∀ t, p t ∈ sheetSet (standardPattern g) i)
    (hq : ∀ t, q t ∈ sheetSet (standardPattern g) i) :
    sheetPath e i (p.trans q) (trans_mem hp hq) =
      (sheetPath e i p hp).trans (sheetPath e i q hq) :=
  Path.ext <| funext fun t => by
    simp only [sheetPath_apply, Path.trans_apply]
    split_ifs <;> rfl

theorem sheetPath_symm {a b : EuclideanSpace ℝ (Fin 2)} (p : Path a b)
    (h : ∀ t, p t ∈ sheetSet (standardPattern g) i) :
    (sheetPath e i p h).symm = sheetPath e i p.symm fun t => h (σ t) :=
  Path.ext (funext fun _ => rfl)

theorem segment_mem {a b : EuclideanSpace ℝ (Fin 2)} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) (ha : a ∈ C) (hb : b ∈ C) (t : I) : Path.segment a b t ∈ C := by
  refine hC.segment_subset ha hb ?_
  rw [← Path.range_segment]
  exact mem_range_self t

/-- Paths in a convex part of the sheet with the same ends have homotopic images. -/
theorem sheetPath_homotopic {a b : EuclideanSpace ℝ (Fin 2)} {p q : Path a b}
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (hCs : C ⊆ sheetSet (standardPattern g) i) (hp : ∀ t, p t ∈ C) (hq : ∀ t, q t ∈ C) :
    Path.Homotopic.Quotient.mk (sheetPath e i p fun t => hCs (hp t)) =
      Path.Homotopic.Quotient.mk (sheetPath e i q fun t => hCs (hq t)) := by
  have hmem : ∀ x : I × I, (1 - (x.1 : ℝ)) • p x.2 + (x.1 : ℝ) • q x.2 ∈ C := fun x =>
    hC (hp _) (hq _) (by linarith [x.1.2.2]) x.1.2.1 (by ring)
  refine Quotient.sound ⟨⟨⟨⟨fun x => sheetMap e i ((1 - (x.1 : ℝ)) • p x.2 + (x.1 : ℝ) • q x.2),
    e.continuous.comp
      ((continuousOn_sheetExt i).comp_continuous (by fun_prop) fun x => hCs (hmem x))⟩,
    fun t => by simp, fun t => by simp⟩, fun s t ht => ?_⟩⟩
  rcases ht with rfl | rfl
  · simp [← add_smul]
  · simp [← add_smul]

/-- Two broken paths with the same ends in a convex part of the sheet. -/
theorem sheetPath_trans_homotopic {a b b' c : EuclideanSpace ℝ (Fin 2)} {p : Path a b}
    {q : Path b c} {p' : Path a b'} {q' : Path b' c} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : Convex ℝ C) (hCs : C ⊆ sheetSet (standardPattern g) i) (hp : ∀ t, p t ∈ C)
    (hq : ∀ t, q t ∈ C) (hp' : ∀ t, p' t ∈ C) (hq' : ∀ t, q' t ∈ C) :
    (Path.Homotopic.Quotient.mk (sheetPath e i p fun t => hCs (hp t))).trans
        (.mk (sheetPath e i q fun t => hCs (hq t))) =
      (Path.Homotopic.Quotient.mk (sheetPath e i p' fun t => hCs (hp' t))).trans
        (.mk (sheetPath e i q' fun t => hCs (hq' t))) := by
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans, ← sheetPath_trans,
    ← sheetPath_trans]
  exact sheetPath_homotopic e i hC hCs (trans_mem hp hq) (trans_mem hp' hq')

/-- A broken path of two and one of three pieces. -/
theorem sheetPath_trans_homotopic₃ {a b b' b'' c : EuclideanSpace ℝ (Fin 2)} {p : Path a b}
    {q : Path b c} {p' : Path a b'} {q' : Path b' b''} {r' : Path b'' c}
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (hCs : C ⊆ sheetSet (standardPattern g) i) (hp : ∀ t, p t ∈ C) (hq : ∀ t, q t ∈ C)
    (hp' : ∀ t, p' t ∈ C) (hq' : ∀ t, q' t ∈ C) (hr' : ∀ t, r' t ∈ C) :
    (Path.Homotopic.Quotient.mk (sheetPath e i p fun t => hCs (hp t))).trans
        (.mk (sheetPath e i q fun t => hCs (hq t))) =
      ((Path.Homotopic.Quotient.mk (sheetPath e i p' fun t => hCs (hp' t))).trans
        (.mk (sheetPath e i q' fun t => hCs (hq' t)))).trans
        (.mk (sheetPath e i r' fun t => hCs (hr' t))) := by
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, ← sheetPath_trans, ← sheetPath_trans, ← sheetPath_trans]
  exact sheetPath_homotopic e i hC hCs (trans_mem hp hq) (trans_mem (trans_mem hp' hq') hr')

/-- The region of the strip. -/
def stripRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | 0 < q 1 ∧ q 1 < 1}

/-- The region of the left leg. -/
def leftRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | -2 < q 1 ∧ q 1 < 1 ∧ handleMid i - 5 / 4 < q 0 ∧ q 0 < handleMid i - 3 / 4}

/-- The region of the right leg. -/
def rightRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | -2 < q 1 ∧ q 1 < 1 ∧ handleMid i + 3 / 4 < q 0 ∧ q 0 < handleMid i + 5 / 4}

/-- The region of the bar. -/
def barRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | -2 < q 1 ∧ q 1 < -1 ∧ handleMid i - 5 / 4 < q 0 ∧ q 0 < handleMid i + 5 / 4}

private theorem isLinearMap_coord (j : Fin 2) :
    IsLinearMap ℝ fun q : EuclideanSpace ℝ (Fin 2) => q j :=
  IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl

theorem regions_convex :
    Convex ℝ stripRegion ∧ Convex ℝ (leftRegion i) ∧ Convex ℝ (rightRegion i) ∧
      Convex ℝ (barRegion i) :=
  have lt := fun j (r : ℝ) => convex_halfSpace_lt (isLinearMap_coord j) r
  have gt := fun j (r : ℝ) => convex_halfSpace_gt (isLinearMap_coord j) r
  ⟨(gt 1 0).inter (lt 1 1), (gt 1 _).inter ((lt 1 _).inter ((gt 0 _).inter (lt 0 _))),
    (gt 1 _).inter ((lt 1 _).inter ((gt 0 _).inter (lt 0 _))),
    (gt 1 _).inter ((lt 1 _).inter ((gt 0 _).inter (lt 0 _)))⟩

theorem stripRegion_subset : stripRegion ⊆ sheetSet (standardPattern g) i := fun _ h => Or.inl h

theorem leftRegion_subset : leftRegion i ⊆ sheetSet (standardPattern g) i :=
  fun q ⟨h1, h2, h3, h4⟩ => mem_sheetSet i h1 h2 (abs_lt.2 ⟨by linarith, by linarith⟩)
    (Or.inr (Or.inl (lt_of_lt_of_le (show 3 / 4 < -(q 0 - handleMid i) by linarith)
      (neg_le_abs _))))

theorem rightRegion_subset : rightRegion i ⊆ sheetSet (standardPattern g) i :=
  fun q ⟨h1, h2, h3, h4⟩ => mem_sheetSet i h1 h2 (abs_lt.2 ⟨by linarith, by linarith⟩)
    (Or.inr (Or.inl (lt_of_lt_of_le (show 3 / 4 < q 0 - handleMid i by linarith) (le_abs_self _))))

theorem barRegion_subset : barRegion i ⊆ sheetSet (standardPattern g) i :=
  fun q ⟨h1, h2, h3, h4⟩ => mem_sheetSet i h1 (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)
    (Or.inr (Or.inr h2))

/-- The two feet of the loop in the plane. -/
theorem foot_coords (y : ℝ) :
    footVec ((standardPattern g).toEquiv (.inl i)) y = !₂[handleMid i - 1, y] ∧
      footVec ((standardPattern g).toEquiv (.inr i)) y = !₂[handleMid i + 1, y] := by
  obtain ⟨h1, h2⟩ := handleMid_eq i
  have h2' : ((((standardPattern g).toEquiv (.inr i) : ℕ)) : ℝ) =
      (((standardPattern g).toEquiv (.inl i) : ℕ) : ℝ) + 2 := by exact_mod_cast h2
  constructor <;> simp only [footVec] <;> congr 2 <;> linarith

/-- The class of the loop of a handle in the surface. -/
def loopClass : FundamentalGroup S (e (basePoint (standardPattern g))) :=
  FundamentalGroup.fromPath (.mk ((handleLoop (standardPattern g) i).map e.continuous))

theorem graphMarking_of : graphMarking e (FreeGroup.of i) = (loopClass e i)⁻¹ := by
  rw [graphMarking_apply, graphClassHom, FreeGroup.lift_apply_of]
  exact congrArg Inv.inv (FundamentalGroup.mapOfEq_rfl_apply e _)

/-- The point of the core at a number of turns. -/
def corePoint (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ovalPoint i (39 / 40) (Circle.exp (2 * Real.pi * u))

theorem continuous_corePoint : Continuous (corePoint i) := by
  unfold corePoint ovalPoint
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  fin_cases k <;> simp <;> fun_prop

theorem corePoint_coords (u : ℝ) :
    corePoint i u 0 = handleMid i + 39 / 40 * (23 / 20) * Real.cos (2 * Real.pi * u) ∧
      corePoint i u 1 = -1 / 2 + 39 / 40 * (13 / 10) * Real.sin (2 * Real.pi * u) := by
  have h1 : (Circle.exp (2 * Real.pi * u) : ℂ).re = Real.cos (2 * Real.pi * u) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have h2 : (Circle.exp (2 * Real.pi * u) : ℂ).im = Real.sin (2 * Real.pi * u) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  simp only [corePoint, ovalPoint, h1, h2]
  constructor <;> simp

private theorem half_le_cos {x : ℝ} (h : |x| ≤ Real.pi / 3) : 1 / 2 ≤ Real.cos x := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos]) h

private theorem four_fifths_le_cos {x : ℝ} (h : |x| ≤ Real.pi / 6) : 4 / 5 ≤ Real.cos x := by
  have h1 : Real.cos (Real.pi / 6) ≤ Real.cos x := by
    rw [← Real.cos_abs x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos]) h
  rw [Real.cos_pi_div_six] at h1
  nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem corePoint_mem_strip {u : ℝ} (h : 1 / 12 ≤ u) (h' : u ≤ 5 / 12) :
    corePoint i u ∈ stripRegion := by
  obtain ⟨-, hy⟩ := corePoint_coords i u
  have hs : 1 / 2 ≤ Real.sin (2 * Real.pi * u) := by
    rw [← Real.cos_sub_pi_div_two]
    exact half_le_cos (abs_le.2 ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  exact ⟨by rw [hy]; linarith, by rw [hy]; linarith [Real.sin_le_one (2 * Real.pi * u)]⟩

theorem corePoint_mem_bar {u : ℝ} (h : 7 / 12 ≤ u) (h' : u ≤ 11 / 12) :
    corePoint i u ∈ barRegion i := by
  obtain ⟨hx, hy⟩ := corePoint_coords i u
  have hs : 1 / 2 ≤ -Real.sin (2 * Real.pi * u) := by
    rw [show -Real.sin (2 * Real.pi * u) = Real.cos (2 * Real.pi * u - 3 * Real.pi / 2) by
      rw [show 2 * Real.pi * u - 3 * Real.pi / 2 = 2 * Real.pi * u - Real.pi - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two, Real.sin_sub_pi]]
    exact half_le_cos (abs_le.2 ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hx, hy] <;>
    linarith [Real.neg_one_le_sin (2 * Real.pi * u), Real.cos_le_one (2 * Real.pi * u),
      Real.neg_one_le_cos (2 * Real.pi * u)]

theorem corePoint_mem_left {u : ℝ} (h : 5 / 12 ≤ u) (h' : u ≤ 7 / 12) :
    corePoint i u ∈ leftRegion i := by
  obtain ⟨hx, hy⟩ := corePoint_coords i u
  have hc : 4 / 5 ≤ -Real.cos (2 * Real.pi * u) := by
    rw [← Real.cos_sub_pi]
    exact four_fifths_le_cos (abs_le.2 ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hx, hy] <;>
    nlinarith [Real.cos_le_one (2 * Real.pi * u), Real.neg_one_le_cos (2 * Real.pi * u)]

theorem corePoint_mem_right {u : ℝ} (n : ℤ) (h : -1 / 12 ≤ u - n) (h' : u - n ≤ 1 / 12) :
    corePoint i u ∈ rightRegion i := by
  obtain ⟨hx, hy⟩ := corePoint_coords i u
  have hc : 4 / 5 ≤ Real.cos (2 * Real.pi * u) := by
    rw [show Real.cos (2 * Real.pi * u) = Real.cos (2 * Real.pi * (u - n)) by
      rw [show 2 * Real.pi * (u - n) = 2 * Real.pi * u - n * (2 * Real.pi) by ring,
        Real.cos_sub_int_mul_two_pi]]
    exact four_fifths_le_cos (abs_le.2 ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hx, hy] <;>
    nlinarith [Real.cos_le_one (2 * Real.pi * u)]

/-- The arc of the core between two numbers of turns. -/
def coreArc (a b : ℝ) : Path (corePoint i a) (corePoint i b) :=
  (Path.segment a b).map (continuous_corePoint i)

theorem coreArc_mem {a b : ℝ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hab : a ≤ b)
    (h : ∀ u, a ≤ u → u ≤ b → corePoint i u ∈ C) (t : I) : coreArc i a b t ∈ C := by
  have ht : Path.segment a b t ∈ Icc a b := by
    rw [← segment_eq_Icc hab, ← Path.range_segment]
    exact mem_range_self t
  exact h _ ht.1 ht.2

theorem coreArc_mem_sheetSet (a b : ℝ) (t : I) :
    coreArc i a b t ∈ sheetSet (standardPattern g) i :=
  ovalPoint_mem i (by norm_num) (by norm_num) _

/-- The class of an arc of the core in the surface. -/
def arcClass (a b : ℝ) :
    Path.Homotopic.Quotient (sheetMap e i (corePoint i a)) (sheetMap e i (corePoint i b)) :=
  .mk (sheetPath e i (coreArc i a b) (coreArc_mem_sheetSet i a b))

theorem arcClass_trans (a b c : ℝ) :
    (arcClass e i a b).trans (arcClass e i b c) = arcClass e i a c := by
  let f : C(ℝ, S) := ⟨fun u => sheetMap e i (corePoint i u), e.continuous.comp
    ((continuousOn_sheetExt i).comp_continuous (continuous_corePoint i) fun u =>
      ovalPoint_mem i (by norm_num) (by norm_num) _)⟩
  have h : ((Path.segment a b).trans (Path.segment b c)).Homotopic (Path.segment a c) :=
    SimplyConnectedSpace.paths_homotopic _ _
  rw [arcClass, arcClass, arcClass, ← Path.Homotopic.Quotient.mk_trans]
  refine Quotient.sound ?_
  have h' := h.map f
  rw [Path.map_trans] at h'
  exact h'

/-- A piece of the core in a convex part of the sheet against two segments. -/
theorem arc_piece {a b : ℝ} (hab : a ≤ b) {A B : EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (hCs : C ⊆ sheetSet (standardPattern g) i) (hA : A ∈ C) (hB : B ∈ C)
    (h : ∀ u, a ≤ u → u ≤ b → corePoint i u ∈ C)
    (m₁ : ∀ t, Path.segment A (corePoint i a) t ∈ sheetSet (standardPattern g) i)
    (m₂ : ∀ t, Path.segment A B t ∈ sheetSet (standardPattern g) i)
    (m₃ : ∀ t, Path.segment B (corePoint i b) t ∈ sheetSet (standardPattern g) i) :
    (Path.Homotopic.Quotient.mk (sheetPath e i (Path.segment A (corePoint i a)) m₁)).trans
        (arcClass e i a b) =
      (Path.Homotopic.Quotient.mk (sheetPath e i (Path.segment A B) m₂)).trans
        (.mk (sheetPath e i (Path.segment B (corePoint i b)) m₃)) :=
  sheetPath_trans_homotopic e i hC hCs (segment_mem hC hA (h a le_rfl hab)) (coreArc_mem i hab h)
    (segment_mem hC hA hB) (segment_mem hC hB (h b hab le_rfl))

/-- A piece of the core in a convex part of the sheet against three segments. -/
theorem arc_piece₃ {a b : ℝ} (hab : a ≤ b) {A M B : EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (hCs : C ⊆ sheetSet (standardPattern g) i) (hA : A ∈ C) (hM : M ∈ C) (hB : B ∈ C)
    (h : ∀ u, a ≤ u → u ≤ b → corePoint i u ∈ C)
    (m₁ : ∀ t, Path.segment A (corePoint i a) t ∈ sheetSet (standardPattern g) i)
    (m₂ : ∀ t, Path.segment A M t ∈ sheetSet (standardPattern g) i)
    (m₂' : ∀ t, Path.segment M B t ∈ sheetSet (standardPattern g) i)
    (m₃ : ∀ t, Path.segment B (corePoint i b) t ∈ sheetSet (standardPattern g) i) :
    (Path.Homotopic.Quotient.mk (sheetPath e i (Path.segment A (corePoint i a)) m₁)).trans
        (arcClass e i a b) =
      ((Path.Homotopic.Quotient.mk (sheetPath e i (Path.segment A M) m₂)).trans
        (.mk (sheetPath e i (Path.segment M B) m₂'))).trans
        (.mk (sheetPath e i (Path.segment B (corePoint i b)) m₃)) :=
  sheetPath_trans_homotopic₃ e i hC hCs (segment_mem hC hA (h a le_rfl hab))
    (coreArc_mem i hab h) (segment_mem hC hA hM) (segment_mem hC hM hB)
    (segment_mem hC hB (h b hab le_rfl))

private theorem assemble {X : Type} [TopologicalSpace X] {b v x0 x1 x2 x3 x4 Lt Lb Rb Rt : X}
    (hv : v = b) {s1 : Path.Homotopic.Quotient b Lt} {s2 : Path.Homotopic.Quotient Lt Lb}
    {s3 : Path.Homotopic.Quotient Lb Rb} {s4 : Path.Homotopic.Quotient Rb Rt}
    {s5 : Path.Homotopic.Quotient Rt b} {h1 : Path.Homotopic.Quotient Lt x1}
    {h2 : Path.Homotopic.Quotient Lb x2} {h3 : Path.Homotopic.Quotient Rb x3}
    {h4 : Path.Homotopic.Quotient Rt x4} {a0 : Path.Homotopic.Quotient x0 x4}
    {a1 : Path.Homotopic.Quotient x4 x1} {a2 : Path.Homotopic.Quotient x1 x2}
    {a3 : Path.Homotopic.Quotient x2 x3} {a4 : Path.Homotopic.Quotient x3 x0}
    (k1 : h4.trans a1 = (s5.trans s1).trans h1) (k2 : h1.trans a2 = s2.trans h2)
    (k3 : h2.trans a3 = s3.trans h3) (k4 : h3.trans a4 = (s4.trans h4).trans a0.symm) :
    ((((s1.trans s2).trans s3).trans s4).trans s5).cast hv hv =
      ((((s5.symm.trans h4).trans a0.symm).cast hv rfl).trans
        ((((a0.trans a1).trans a2).trans a3).trans a4)).trans
        (((s5.symm.trans h4).trans a0.symm).cast hv rfl).symm := by
  subst hv
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
  have c' : ∀ {a b c : X} (x : Path.Homotopic.Quotient b a) (r : Path.Homotopic.Quotient a c),
      x.symm.trans (x.trans r) = r := fun x r => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have hts : ∀ {a b c : X} (x : Path.Homotopic.Quotient a b) (y : Path.Homotopic.Quotient b c),
      (x.trans y).symm = y.symm.trans x.symm := fun x y => by
    induction x using Path.Homotopic.Quotient.ind with | mk x => ?_
    induction y using Path.Homotopic.Quotient.ind with | mk y => ?_
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm]
  have hss : ∀ {a b : X} (x : Path.Homotopic.Quotient a b), x.symm.symm = x := fun x => by
    induction x using Path.Homotopic.Quotient.ind with | mk x => ?_
    simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  calc _ = (((s5.symm.trans ((s5.trans s1).trans h1)).trans h1.symm).trans
        ((((h1.trans a2).trans h2.symm).trans (((h2.trans a3).trans h3.symm))).trans
          (((h3.trans a4).trans a0).trans h4.symm))).trans s5 := by
        rw [k2, k3, k4]
        simp [Path.Homotopic.Quotient.trans_assoc, c']
    _ = _ := by
        rw [← k1]
        simp [Path.Homotopic.Quotient.trans_assoc, c', hts, hss]

/-- The points where the loop of a band turns. -/
def turnPoint (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  ![!₂[handleMid i - 1, 1 / 2], !₂[handleMid i - 1, -3 / 2], !₂[handleMid i + 1, -3 / 2],
    !₂[handleMid i + 1, 1 / 2]] k

theorem turnPoint_mem :
    (baseVec ∈ stripRegion ∧ turnPoint i 0 ∈ stripRegion ∧ turnPoint i 3 ∈ stripRegion) ∧
      (turnPoint i 0 ∈ leftRegion i ∧ turnPoint i 1 ∈ leftRegion i) ∧
      (turnPoint i 1 ∈ barRegion i ∧ turnPoint i 2 ∈ barRegion i) ∧
      (turnPoint i 2 ∈ rightRegion i ∧ turnPoint i 3 ∈ rightRegion i) := by
  have h2 : turnPoint i 2 = !₂[handleMid i + 1, -3 / 2] := rfl
  have h3 : turnPoint i 3 = !₂[handleMid i + 1, 1 / 2] := rfl
  rw [h2, h3]
  norm_num [stripRegion, leftRegion, barRegion, rightRegion, baseVec, turnPoint]
  repeat' constructor
  all_goals linarith

/-- The segment of the sheet between two points of a convex part of it. -/
def regionPath {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (hCs : C ⊆ sheetSet (standardPattern g) i) {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ C)
    (hb : b ∈ C) : Path.Homotopic.Quotient (sheetMap e i a) (sheetMap e i b) :=
  .mk (sheetPath e i (Path.segment a b) fun t => hCs (segment_mem hC ha hb t))

/-- The loop of a band in pieces. -/
theorem loopClass_eq_pieces (hv : e (basePoint (standardPattern g)) = sheetMap e i baseVec) :
    loopClass e i = FundamentalGroup.fromPath ((((((regionPath e i (regions_convex i).1
      (stripRegion_subset i) (turnPoint_mem i).1.1 (turnPoint_mem i).1.2.1).trans
      (regionPath e i (regions_convex i).2.1 (leftRegion_subset i) (turnPoint_mem i).2.1.1
        (turnPoint_mem i).2.1.2)).trans
      (regionPath e i (regions_convex i).2.2.2 (barRegion_subset i) (turnPoint_mem i).2.2.1.1
        (turnPoint_mem i).2.2.1.2)).trans
      (regionPath e i (regions_convex i).2.2.1 (rightRegion_subset i) (turnPoint_mem i).2.2.2.1
        (turnPoint_mem i).2.2.2.2)).trans
      (regionPath e i (regions_convex i).1 (stripRegion_subset i) (turnPoint_mem i).1.2.2
        (turnPoint_mem i).1.1)).cast hv hv) := by
  simp only [regionPath, ← Path.Homotopic.Quotient.mk_trans, ← sheetPath_trans,
    ← Path.Homotopic.Quotient.mk_cast]
  refine congrArg (fun r => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r))
    (Path.ext (funext fun t => ?_))
  obtain ⟨h1, h4⟩ := foot_coords i (1 / 2)
  obtain ⟨h2, h3⟩ := foot_coords i (-3 / 2)
  show e (sheet _ i ⟨planeLoop _ i t, planeLoop_mem _ i t⟩) = sheetMap e i _
  rw [sheetMap, sheetExt_of_mem i (trans_mem (trans_mem (trans_mem (trans_mem
    (fun t => stripRegion_subset i (segment_mem (regions_convex i).1 (turnPoint_mem i).1.1
      (turnPoint_mem i).1.2.1 t))
    (fun t => leftRegion_subset i (segment_mem (regions_convex i).2.1 (turnPoint_mem i).2.1.1
      (turnPoint_mem i).2.1.2 t)))
    (fun t => barRegion_subset i (segment_mem (regions_convex i).2.2.2 (turnPoint_mem i).2.2.1.1
      (turnPoint_mem i).2.2.1.2 t)))
    (fun t => rightRegion_subset i (segment_mem (regions_convex i).2.2.1 (turnPoint_mem i).2.2.2.1
      (turnPoint_mem i).2.2.2.2 t)))
    (fun t => stripRegion_subset i (segment_mem (regions_convex i).1 (turnPoint_mem i).1.2.2
      (turnPoint_mem i).1.1 t)) t)]
  refine congrArg (fun q => e (sheet _ i q)) (Subtype.ext ?_)
  show planeLoop _ i t = _
  simp only [planeLoop, Path.trans_apply, Path.segment_apply, turnPoint, h1, h2, h3, h4]
  rfl

theorem corePoint_one : corePoint i 0 = corePoint i 1 := by
  simp [corePoint]

/-- The last arc of the core, back to the start. -/
def lastArc :
    Path.Homotopic.Quotient (sheetMap e i (corePoint i (11 / 12))) (sheetMap e i (corePoint i 0)) :=
  .mk (sheetPath e i ((coreArc i (11 / 12) 1).cast rfl (corePoint_one i)) fun t =>
    coreArc_mem_sheetSet i _ _ t)

theorem right_piece :
    (regionPath e i (regions_convex i).2.2.1 (rightRegion_subset i) (turnPoint_mem i).2.2.2.1
        (corePoint_mem_right i (u := 11 / 12) 1 (by norm_num) (by norm_num))).trans
        (lastArc e i) =
      ((regionPath e i (regions_convex i).2.2.1 (rightRegion_subset i) (turnPoint_mem i).2.2.2.1
          (turnPoint_mem i).2.2.2.2).trans
        (regionPath e i (regions_convex i).2.2.1 (rightRegion_subset i) (turnPoint_mem i).2.2.2.2
          (corePoint_mem_right i (u := 1 / 12) 0 (by norm_num) (by norm_num)))).trans
        (arcClass e i 0 (1 / 12)).symm := by
  rw [lastArc, regionPath, regionPath, regionPath, arcClass, ← Path.Homotopic.Quotient.mk_symm,
    sheetPath_symm]
  obtain ⟨-, -, -, h2, h3⟩ := turnPoint_mem i
  have m4 : ∀ t, ((coreArc i (11 / 12) 1).cast rfl (corePoint_one i)) t ∈ rightRegion i :=
    fun t => coreArc_mem (C := rightRegion i) (a := 11 / 12) (b := 1) i (by norm_num) (fun u h h' =>
      corePoint_mem_right i 1 (by push_cast; linarith) (by push_cast; linarith)) t
  have m0 : ∀ t, (coreArc i 0 (1 / 12)).symm t ∈ rightRegion i := fun t => by
    rw [Path.symm_apply, comp_apply]
    exact coreArc_mem (C := rightRegion i) (a := 0) (b := 1 / 12) i (by norm_num) (fun u h h' =>
      corePoint_mem_right i 0 (by push_cast; linarith) (by push_cast; linarith)) (σ t)
  exact sheetPath_trans_homotopic₃ e i (regions_convex i).2.2.1 (rightRegion_subset i)
    (segment_mem (regions_convex i).2.2.1 h2
      (corePoint_mem_right i (u := 11 / 12) 1 (by norm_num) (by norm_num)))
    m4 (segment_mem (regions_convex i).2.2.1 h2 h3)
    (segment_mem (regions_convex i).2.2.1 h3
      (corePoint_mem_right i (u := 1 / 12) 0 (by norm_num) (by norm_num)))
    m0

theorem core_split :
    (arcClass e i 0 1).cast rfl (congrArg (sheetMap e i) (corePoint_one i)) =
      ((((arcClass e i 0 (1 / 12)).trans (arcClass e i (1 / 12) (5 / 12))).trans
        (arcClass e i (5 / 12) (7 / 12))).trans (arcClass e i (7 / 12) (11 / 12))).trans
        (lastArc e i) := by
  have hl : lastArc e i = (arcClass e i (11 / 12) 1).cast rfl
      (congrArg (sheetMap e i) (corePoint_one i)) := by
    rw [lastArc, arcClass, ← Path.Homotopic.Quotient.mk_cast]
    rfl
  rw [hl, arcClass_trans, arcClass_trans, arcClass_trans, ← arcClass_trans e i 0 (11 / 12) 1]
  generalize arcClass e i 0 (11 / 12) = x
  generalize arcClass e i (11 / 12) 1 = y
  generalize congrArg (sheetMap e i) (corePoint_one i) = h
  revert h y
  generalize sheetMap e i (corePoint i 1) = z
  rintro y rfl
  simp

theorem basePoint_eq : e (basePoint (standardPattern g)) = sheetMap e i baseVec := by
  rw [sheetMap, sheetExt_of_mem i (stripRegion_subset i (turnPoint_mem i).1.1)]
  refine (congrArg e ?_).symm
  refine ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_))
  show _ * min (baseVec 1) 0 = (0 : ℝ)
  norm_num [baseVec]

theorem loopRepresents_sheetAnnulus :
    Canon.LoopRepresents (fun t : ℝ => sheetMap e i (corePoint i t)) (loopClass e i) := by
  obtain ⟨hS, hL, hR, hB⟩ := regions_convex i
  obtain ⟨⟨qS, ltS, rtS⟩, ⟨ltL, lbL⟩, ⟨lbB, rbB⟩, -, rtR⟩ := turnPoint_mem i
  let p₀ : Path (sheetMap e i baseVec) (sheetMap e i (corePoint i 0)) :=
    ((sheetPath e i (Path.segment (turnPoint i 3) baseVec) fun t =>
      stripRegion_subset i (segment_mem hS rtS qS t)).symm.trans
      (sheetPath e i (Path.segment (turnPoint i 3) (corePoint i (1 / 12))) fun t =>
        rightRegion_subset i (segment_mem hR rtR
          (corePoint_mem_right i 0 (by norm_num) (by norm_num)) t))).trans
      (sheetPath e i (coreArc i 0 (1 / 12)) (coreArc_mem_sheetSet i _ _)).symm
  refine ⟨(sheetPath e i (coreArc i 0 1) (coreArc_mem_sheetSet i 0 1)).cast rfl
    (congrArg (sheetMap e i) (corePoint_one i)), p₀.cast (basePoint_eq e i) rfl, fun t => ?_, ?_⟩
  · show sheetMap e i (corePoint i (Path.segment (0 : ℝ) 1 t)) = sheetMap e i (corePoint i t)
    simp [AffineMap.lineMap_apply]
  rw [loopClass_eq_pieces e i (basePoint_eq e i)]
  refine congrArg FundamentalGroup.fromPath ?_
  simp only [p₀, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_cast]
  refine (assemble (basePoint_eq e i)
    (arc_piece₃ e i (by norm_num) hS (stripRegion_subset i) rtS qS ltS
      (fun u h h' => corePoint_mem_strip i h h')
      (fun t => stripRegion_subset i (segment_mem hS rtS
        (corePoint_mem_strip i le_rfl (by norm_num)) t)) _ _
      (fun t => stripRegion_subset i (segment_mem hS ltS
        (corePoint_mem_strip i (by norm_num) le_rfl) t)))
    (arc_piece e i (by norm_num) hL (leftRegion_subset i) ltL lbL
      (fun u h h' => corePoint_mem_left i h h') _ _
      (fun t => leftRegion_subset i (segment_mem hL lbL
        (corePoint_mem_left i (by norm_num) le_rfl) t)))
    (arc_piece e i (by norm_num) hB (barRegion_subset i) lbB rbB
      (fun u h h' => corePoint_mem_bar i h h') _ _
      (fun t => barRegion_subset i (segment_mem hB rbB
        (corePoint_mem_bar i (by norm_num) le_rfl) t)))
    (right_piece e i)).trans ?_
  rw [← core_split]
  rfl

end DefectTQFT.AGS
