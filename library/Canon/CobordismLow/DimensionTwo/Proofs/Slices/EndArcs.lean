import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapHalves

/-!
# The ends of the cap, moved to points

An end of the upper elbow is an arc of the circle on one side of the axis, over the middle
interval.  Flattening the arc onto the axis while the interval goes to the unit interval joins it,
with its framing and its colour, to the point with the standard framing or its reverse, coloured
by the direction of the second axis on its side.

## Main definitions

* `CobordismLow.Slices.sideColour β`: the colour at which an end arrives.
* `CobordismLow.Slices.endArc β w`: the stages of an end over a simplex of the interval.

## Main results

* `CobordismLow.Slices.endArc_map`: the stages are natural in the parameters.
* `CobordismLow.Slices.π₀_mk_endArc`: the first and the last stage lie in one component.
* `CobordismLow.Slices.capEndVertex_eq`: the labels of the ends of the cap are last stages.
* `CobordismLow.Slices.endVertex_zero_zero`, `endVertex_one_zero`: the first stages are the points
  of the two signs.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismLow.Slices

variable {l : ℕ} {a b : SimplexCategory}

/-- The directions in both halves. -/
abbrev SideDirections : Type := (lowerDirections ∩ upperDirections : Set Directions)

/-- The sign of a side is a square root of one. -/
theorem poleSign_mul_self (β : Fin 2) : poleSign β * poleSign β = 1 := by
  fin_cases β <;> simp [poleSign]

/-- The time of the stage `c` seen from the middle of its interval. -/
def arcOffset (c t : ℝ) : ℝ := t - (1 - c) / 2

/-- The height of the circle over the time of a stage. -/
def arcRoot (c t : ℝ) : ℝ := √(1 - arcOffset c t ^ 2)

/-- The slope of the flattened circle. -/
def arcSlope (c t : ℝ) : ℝ := -(c * arcOffset c t / arcRoot c t)

/-- The speed along the flattened circle. -/
def arcRate (c t : ℝ) : ℝ := c * arcRoot c t + (1 - c)

/-- The intervals of the stages, from the middle interval to the unit interval. -/
def arcGrid (w : C(TopologicalSimplex l, I)) : IntervalGrid (fun _ : Fin 1 ↦ 0) l := fun _ ↦
  { lo := fun _ s ↦ -(w s : ℝ) / 2
    hi := fun _ s ↦ 1 - (w s : ℝ) / 2
    continuous_lo := fun _ ↦ by fun_prop
    continuous_hi := fun _ ↦ by fun_prop
    lo_lt_hi := fun _ s ↦ by linarith
    monotone_lo := fun _ _ _ _ ↦ le_rfl
    monotone_hi := fun _ _ _ _ ↦ le_rfl }

/-- The stages of the end on one side. -/
def arcPart (β : Fin 2) (w : C(TopologicalSimplex l, I)) : Set (Point 1 l) :=
  {p | timeParam p ∈ (arcGrid w).box ∧ (∀ j, 1 ≤ j → p.1.1 j = 0) ∧
    p.1.1 0 = poleSign β * ((w p.2 : ℝ) * arcRoot (w p.2) (p.1.2 0))}

variable {β : Fin 2} {w : C(TopologicalSimplex l, I)}

/-- Over the intervals the time is within a half of their middle. -/
theorem abs_arcOffset_lt {t : ℝ} {s : TopologicalSimplex l}
    (h : t ∈ Ioo (-(w s : ℝ) / 2) (1 - (w s : ℝ) / 2)) : |arcOffset (w s) t| < 1 / 2 :=
  abs_lt.2 ⟨by linarith [h.1, show arcOffset (w s) t = t - (1 - (w s : ℝ)) / 2 from rfl],
    by linarith [h.2, show arcOffset (w s) t = t - (1 - (w s : ℝ)) / 2 from rfl]⟩

/-- Within a half of the middle the height is positive. -/
theorem one_sub_sq_arcOffset_pos {c t : ℝ} (h : |arcOffset c t| < 1 / 2) :
    0 < 1 - arcOffset c t ^ 2 := by
  nlinarith [abs_lt.1 h]

/-- The time of a point of a stage lies in its interval. -/
theorem mem_Ioo_of_mem_box {p : Point 1 l} (h : timeParam p ∈ (arcGrid w).box) :
    p.1.2 0 ∈ Ioo (-(w p.2 : ℝ) / 2) (1 - (w p.2 : ℝ) / 2) :=
  h 0

/-- A stage is bounded by one in the first coordinate. -/
theorem abs_le_of_mem_arcPart {p : Point 1 l} (hp : p ∈ arcPart β w) : |p.1.1 0| ≤ 1 := by
  have h₁ : arcRoot (w p.2) (p.1.2 0) ≤ 1 :=
    Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (arcOffset (w p.2) (p.1.2 0))])
  have h₂ := (w p.2).2
  have h₃ : 0 ≤ arcRoot (w p.2) (p.1.2 0) := Real.sqrt_nonneg _
  rw [hp.2.2, abs_mul, show |poleSign β| = 1 from by fin_cases β <;> simp [poleSign], one_mul,
    abs_mul, abs_of_nonneg h₂.1, abs_of_nonneg h₃]
  calc (w p.2 : ℝ) * arcRoot (w p.2) (p.1.2 0) ≤ 1 * 1 :=
        mul_le_mul h₂.2 h₁ h₃ zero_le_one
    _ = 1 := one_mul _

/-- The tangent of a flattened arc, of time speed one. -/
def arcTangent (β : Fin 2) (c t : ℝ) : Ambient 1 :=
  (Pi.single 0 (poleSign β * arcSlope c t), fun _ ↦ 1)

/-- A stage is a fibrewise submanifold, and the tangent is tangent. -/
theorem exists_chart_arcPart (β : Fin 2) (w : C(TopologicalSimplex l, I)) :
    IsFibrewiseSubmanifold 1 (inclPoint 1 ⁻¹' arcPart β w) ∧
      ∀ p ∈ arcPart β w,
        arcTangent β (w p.2) (p.1.2 0) ∈ verticalTangent (arcPart β w) p := by
  let g : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ → ℝ :=
    fun z ↦ z.1.1 0 - poleSign β * (z.2 * arcRoot z.2 (z.1.2 0))
  let O : Set (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ) := {z | 0 < 1 - arcOffset z.2 (z.1.2 0) ^ 2}
  have hO : IsOpen O := isOpen_lt continuous_const (by unfold arcOffset; fun_prop)
  have hg : ContDiffOn ℝ ∞ g O := by
    have hr : ContDiffOn ℝ ∞ (fun z : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × ℝ ↦
        arcRoot z.2 (z.1.2 0)) O := by
      unfold arcRoot
      refine ContDiffOn.sqrt ?_ fun z hz ↦ ne_of_gt hz
      unfold arcOffset
      fun_prop
    exact (contDiff_fst.fst.contDiffOn.continuousLinearMap_comp
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))).sub
        (contDiffOn_const.mul (contDiff_snd.contDiffOn.mul hr))
  let V : Set (((Fin 1 → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l) :=
    inclPoint 1 ⁻¹' (timeParam ⁻¹' (arcGrid w).box)
  have hV : IsOpen V :=
    ((arcGrid w).isOpen_box.preimage continuous_timeParam).preimage (continuous_inclPoint 1)
  have hVO : ∀ q ∈ V, (q.1, (w q.2 : ℝ)) ∈ O := fun q hq ↦
    one_sub_sq_arcOffset_pos (abs_arcOffset_lt (t := q.1.2 0) (hq 0))
  let Ψ : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) × TopologicalSimplex l → ℝ := fun q ↦ g (q.1, (w q.2 : ℝ))
  have hΨ : IsSmoothAlongFibres Ψ V :=
    ((IsSmoothAlongFibres.of_contDiffOn_prod hO hg).pullback
      (continuous_subtype_val.comp w.continuous)).mono hVO
  let S : Set (ℝ × TopologicalSimplex l) := {q | q.1 = 0}
  have hS : IsFibrewiseSubmanifold 0 S := fun q hq ↦
    ⟨OpenPartialHomeomorph.refl _, ⊥, trivial, finrank_bot ℝ ℝ, fun _ _ ↦ rfl,
      IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id,
      IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id,
      fun x _ ↦ (Submodule.mem_bot ℝ).symm⟩
  have hd : ∀ q ∈ V, ∀ v, fibreDeriv Ψ q v =
      v.1 0 - poleSign β * arcSlope (w q.2) (q.1.2 0) * v.2 0 := fun q hq v ↦ by
    let A : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
    let B : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
    have hr := (((B.hasFDerivAt (x := q.1)).sub_const ((1 - (w q.2 : ℝ)) / 2)).pow 2).const_sub
      (1 : ℝ) |>.sqrt (ne_of_gt (hVO q hq))
    have h := (A.hasFDerivAt (x := q.1)).sub ((hr.const_mul (w q.2 : ℝ)).const_mul (poleSign β))
    have e : fibreDeriv Ψ q = _ := h.fderiv
    rw [e]
    have hpos : arcRoot (w q.2) (q.1.2 0) ≠ 0 := (Real.sqrt_pos.2 (hVO q hq)).ne'
    simp [A, B, arcSlope, arcRoot, arcOffset]
    field_simp
  have hset : inclPoint 1 ⁻¹' arcPart β w = V ∩ (fun q ↦ (Ψ q, id q.2)) ⁻¹' S := by
    ext q
    simp only [arcPart, inclPoint, mem_preimage, mem_ofPred_eq, mem_inter_iff, Ψ, S, g, V,
      sub_eq_zero]
    exact ⟨fun h ↦ ⟨h.1, by simpa using h.2.2⟩, fun h ↦
      ⟨h.1, fun j hj ↦ dif_neg (by omega), by simpa using h.2⟩⟩
  obtain ⟨hsub, htan⟩ := hS.preimage_transverse (d' := 1) (Ψ := Ψ) continuous_id hV hΨ
    (by simp) fun q hqV _ ↦ eq_top_iff.2 fun u _ ↦ Submodule.mem_sup_left
      ⟨((fun _ ↦ u), 0), by show fibreDeriv Ψ q _ = u; simp [hd q hqV]⟩
  refine ⟨hset ▸ hsub, fun p hp ↦ ?_⟩
  obtain ⟨q, rfl⟩ := exists_inclPoint hp.2.1
  rw [verticalTangent_inclPoint fun p hp ↦ hp.2.1]
  refine ⟨(fun _ ↦ poleSign β * arcSlope (w q.2) (q.1.2 0), fun _ ↦ 1), ?_, ?_⟩
  · show _ ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ inclPoint 1 ⁻¹' arcPart β w} q.1)
    have hq : q ∈ V ∩ (fun q ↦ (Ψ q, id q.2)) ⁻¹' S := hset ▸ hp
    rw [hset, htan q hq]
    show fibreDeriv Ψ q _ ∈ Submodule.span ℝ _
    have : fibreDeriv Ψ q ((fun _ ↦ poleSign β * arcSlope (w q.2) (q.1.2 0)), fun _ ↦ 1) = 0 := by
      rw [hd q hq.1]
      ring
    rw [this]
    exact Submodule.zero_mem _
  · refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · rcases j with _ | j <;> simp [inclLinear, arcTangent, inclPoint]
    · simp [inclLinear, arcTangent, inclPoint]

/-- A stage is closed over its intervals. -/
theorem isClosed_arcPart {p : Point 1 l} (hp : p ∈ closure (arcPart β w))
    (hbox : timeParam p ∈ (arcGrid w).box) : p ∈ arcPart β w := by
  have hc : IsClosed ((⋂ (j : ℕ) (_ : 1 ≤ j), (fun p : Point 1 l ↦ p.1.1 j) ⁻¹' {0}) ∩
      {p | (p : Point 1 l).1.1 0 = poleSign β * ((w p.2 : ℝ) * arcRoot (w p.2) (p.1.2 0))}) :=
    (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by unfold arcRoot arcOffset; fun_prop))
  have hs : arcPart β w ⊆ _ ∩ _ := fun q hq ↦
    mem_inter (mem_iInter₂.2 fun j hj ↦ hq.2.1 j hj) hq.2.2
  obtain ⟨h₁, h₂⟩ := closure_minimal hs hc hp
  exact ⟨hbox, fun j hj ↦ mem_iInter₂.1 h₁ j hj, h₂⟩

/-- A stage is bounded. -/
theorem isBounded_arcPart (β : Fin 2) (w : C(TopologicalSimplex l, I)) :
    Bornology.IsBounded ((fun p : Point 1 l ↦ p.1.1) '' arcPart β w) := by
  refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
  refine (Metric.isBounded_Icc (-1 : ℝ) 1).subset ?_
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  rcases j with _ | j
  · exact abs_le.1 (abs_le_of_mem_arcPart hp)
  · simp [hp.2.1 (j + 1) (Nat.le_add_left 1 j)]

/-- The stages are bordisms over their intervals. -/
theorem isBordismFamily_arcPart (β : Fin 2) (w : C(TopologicalSimplex l, I)) :
    IsBordismFamily (arcGrid w) (arcPart β w) where
  mem_box _ hp := hp.1
  exists_chart := ⟨1, fun _ hp ↦ hp.2.1, (exists_chart_arcPart β w).1⟩
  isClosed _ hp hbox := isClosed_arcPart hp hbox
  proper K hK hKbox :=
    isCompact_of_isClosed_of_bounded (fun _ hp hb ↦ isClosed_arcPart hp hb)
      (isBounded_arcPart β w) hK hKbox
  bounded := isBounded_arcPart β w
  submersive p hp i _ _ := by
    intro v
    refine ⟨v 0 • arcTangent β (w p.2) (p.1.2 0),
      Submodule.smul_mem _ _ ((exists_chart_arcPart β w).2 p hp), fun j _ ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [arcTangent]

/-- The stages of an end, as a family of one curve. -/
def arcCurve (β : Fin 2) (w : C(TopologicalSimplex l, I)) :
    BordismFamily 1 1 (fun _ ↦ 0) l where
  intervals := arcGrid w
  part _ := arcPart β w
  isBordismFamily _ := isBordismFamily_arcPart β w
  disjoint x y h := absurd (Subsingleton.elim x y) h

/-- The curve is the stages. -/
theorem total_arcCurve : (arcCurve β w).total = arcPart β w :=
  iUnion_const _

/-- The speed is positive. -/
theorem arcRate_pos {p : Point 1 l} (hp : p ∈ arcPart β w) :
    0 < arcRate (w p.2) (p.1.2 0) := by
  have h := Real.sqrt_pos.2
    (one_sub_sq_arcOffset_pos (abs_arcOffset_lt (mem_Ioo_of_mem_box hp.1)))
  have hw := (w p.2).2
  rcases hw.1.eq_or_lt with h0 | h0
  · simp [arcRate, ← h0]
  · exact add_pos_of_pos_of_nonneg (mul_pos h0 h) (sub_nonneg.2 hw.2)

/-- The colour of a stage. -/
def arcColour (p : (arcCurve β w).total) : SideDirections :=
  have h : poleSign β * arcRate (w p.1.2) (p.1.1.2 0) ≠ 0 :=
    mul_ne_zero (by fin_cases β <;> simp [poleSign]) (arcRate_pos (total_arcCurve.le p.2)).ne'
  ⟨⟨![(w p.1.2 : ℝ) * arcOffset (w p.1.2) (p.1.1.2 0),
      poleSign β * arcRate (w p.1.2) (p.1.1.2 0)], fun e ↦ h (congrFun e 1)⟩,
    Or.inr h, Or.inr h⟩

/-- The framing and the colour of a stage: anticlockwise along the flattened circle. -/
def endField (β : Fin 2) (w : C(TopologicalSimplex a.len, I)) :
    TangentField (colouredFrameType SideDirections) (arcCurve β w).total where
  value p := (fun _ ↦ (poleSign β * arcRate (w p.1.2) (p.1.1.2 0)) •
    arcTangent β (w p.1.2) (p.1.1.2 0), arcColour p)
  continuous_value := by
    have hr : Continuous fun p : (arcCurve β w).total ↦ arcRoot (w p.1.2) (p.1.1.2 0) := by
      unfold arcRoot arcOffset
      fun_prop
    have hw : Continuous fun p : (arcCurve β w).total ↦ (w p.1.2 : ℝ) := by fun_prop
    have hc : Continuous fun p : (arcCurve β w).total ↦
        poleSign β * arcRate (w p.1.2) (p.1.1.2 0) := by
      unfold arcRate
      fun_prop
    have hs : Continuous fun p : (arcCurve β w).total ↦
        arcSlope (w p.1.2) (p.1.1.2 0) := by
      unfold arcSlope
      exact ((hw.mul (by unfold arcOffset; fun_prop)).div hr fun p ↦
        (Real.sqrt_pos.2 (one_sub_sq_arcOffset_pos
          (abs_arcOffset_lt (mem_Ioo_of_mem_box (total_arcCurve.le p.2).1)))).ne').neg
    refine (continuous_pi fun _ ↦ hc.smul (Continuous.prodMk ?_ continuous_const)).prodMk
      (Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi
        (Fin.forall_fin_two.2 ⟨hw.mul (by unfold arcOffset; fun_prop), hc⟩)) _) _)
    exact (continuous_single (A := fun _ : ℕ ↦ ℝ) 0).comp (continuous_const.mul hs)
  isAdmissible p := by
    have hp := total_arcCurve.le p.2
    refine ⟨⟨linearIndependent_unique_iff.2 fun h0 ↦ ?_, fun _ ↦ ?_⟩, trivial⟩
    · have h := congrFun (congrArg Prod.snd h0) 0
      simp [arcTangent, (arcRate_pos hp).ne'] at h
      fin_cases β <;> simp [poleSign] at h
    · refine Submodule.smul_mem _ _ ?_
      exact (congrArg (fun T ↦ verticalTangent T p.1) total_arcCurve).ge
        ((exists_chart_arcPart β w).2 p.1 hp)

/-- The stages of an end, with their framings and colours. -/
def endArc (β : Fin 2) (w : C(TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure (colouredFrameType SideDirections)) 1 (fun _ ↦ 0) a :=
  ⟨arcCurve β w, endField β w⟩

/-- **The stages are natural in the parameters.** -/
theorem endArc_map (β : Fin 2) (w : C(TopologicalSimplex b.len, I)) (f : a ⟶ b) :
    (endArc β w).reindex some (fun _ ↦ OrderHom.id) f =
      endArc β (w.comp (TopologicalSimplex.map f)) := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun γ ↦ Set.ext fun p ↦ ?_))
    fun _ _ _ ↦ rfl
  refine (BordismFamily.mem_reindex_part _ _ _).trans ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact (isBordismFamily_arcPart β (w.comp (TopologicalSimplex.map f))).mem_box p h

/-- A stage over a point, as a vertex. -/
abbrev endVertex (β : Fin 2) (c : I) :
    ((Opens.fieldBord (colouredFrameType SideDirections)).obj (DimensionOne.Index.mk 1 0)) _⦋0⦌ :=
  endArc β (a := ⦋0⦌) (ContinuousMap.const _ c)

/-- The ends of the edge of stages. -/
theorem map_endArc (β : Fin 2) (j : Fin 2) :
    ((Opens.fieldBord (colouredFrameType SideDirections)).obj (DimensionOne.Index.mk 1 0)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op (endArc β (a := ⦋1⦌) collarParam) =
      endVertex β (![0, 1] j) := by
  refine Eq.trans ?_ (congrArg (endArc β (a := ⦋0⦌)) (collarParam_comp_const j))
  exact endArc_map β collarParam _

/-- **The first and the last stage of an end lie in one component.** -/
theorem π₀_mk_endArc (β : Fin 2) :
    SSet.π₀.mk (endVertex β 0) = SSet.π₀.mk (endVertex β 1) := by
  refine SSet.π₀.sound (SSet.Edge.mk (endArc β (a := ⦋1⦌) collarParam) ?_ ?_)
  · exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ ((Opens.fieldBord (colouredFrameType SideDirections)).obj
      (DimensionOne.Index.mk 1 0)).map f.op (endArc β (a := ⦋1⦌) collarParam))
        (show SimplexCategory.δ 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)).trans
      (map_endArc β 0)
  · exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ ((Opens.fieldBord (colouredFrameType SideDirections)).obj
      (DimensionOne.Index.mk 1 0)).map f.op (endArc β (a := ⦋1⦌) collarParam))
        (show SimplexCategory.δ 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)).trans
      (map_endArc β 1)

/-- At the last stage the end is on the circle, over the middle interval. -/
theorem mem_arcPart_one {γ : Fin 2} {p : Point 1 l} :
    p ∈ arcPart γ (ContinuousMap.const _ 1) ↔ (∀ j, 1 ≤ j → p.1.1 j = 0) ∧
      p.1.2 0 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧ p.1.1 0 ^ 2 + p.1.2 0 ^ 2 = 1 ∧
        0 < poleSign γ * p.1.1 0 := by
  have hsq : poleSign γ ^ 2 = 1 := by rw [sq, poleSign_mul_self]
  constructor
  · rintro ⟨hbox, hz, hx⟩
    have ht : p.1.2 0 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
      have h := mem_Ioo_of_mem_box hbox
      norm_num at h ⊢
      exact h
    have hr : 0 < 1 - p.1.2 0 ^ 2 := by nlinarith [ht.1, ht.2]
    have hx' : p.1.1 0 = poleSign γ * √(1 - p.1.2 0 ^ 2) := by
      simpa [arcRoot, arcOffset] using hx
    refine ⟨hz, ht, ?_, ?_⟩
    · rw [hx', mul_pow, hsq, one_mul, Real.sq_sqrt hr.le, sub_add_cancel]
    · rw [hx', ← mul_assoc, poleSign_mul_self, one_mul]
      exact Real.sqrt_pos.2 hr
  · rintro ⟨hz, ht, hc, hpos⟩
    refine ⟨fun i ↦ ?_, hz, ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      norm_num [arcGrid, timeParam] at ht ⊢
      exact ht
    · have hr : √(1 - p.1.2 0 ^ 2) = poleSign γ * p.1.1 0 := by
        rw [← Real.sqrt_sq hpos.le]
        congr 1
        linear_combination (norm := ring) -hc - p.1.1 0 ^ 2 * hsq
      simp [arcRoot, arcOffset, hr, ← mul_assoc, poleSign_mul_self]

/-- **The parts of the ends of the cap are the last stages.** -/
theorem mem_part_capEnds {γ : Fin 2} {p : Point 1 (⦋0⦌ : SimplexCategory).len} :
    p ∈ (restrictColour capEndsFamily capEndsFamily_mem).family.part γ ↔
      p ∈ arcPart γ (ContinuousMap.const _ 1) := by
  rw [mem_arcPart_one]
  constructor
  · rintro ⟨δ, hm, hlab⟩
    have hne := ne_zero_of_mem_lineMiddle (lineMiddle.family.mem_total_of_mem_part hm)
    have hsign : cond (decide (0 < p.1.1 0)) (0 : Fin 2) 1 = γ := Option.some.inj hlab
    obtain ⟨hbox, ε, -, hε⟩ := hm
    obtain ⟨-, ζ, -, hc⟩ := hε
    simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply] at hc
    have ht := hbox 0
    change p.1.2 0 ∈ Ioo (5 / 2 * ((1 + 0 : ℕ) : ℝ) - 3) (5 / 2 * ((1 + 0 : ℕ) : ℝ) - 2) at ht
    refine ⟨hc.1, by norm_num at ht ⊢; exact ht, hc.2, ?_⟩
    subst hsign
    by_cases hx : 0 < p.1.1 0
    · simp [hx, poleSign]
    · simp [hx, poleSign]
      exact lt_of_le_of_ne (not_lt.1 hx) hne
  · rintro ⟨hz, hb, hc, hpos⟩
    have hm : p ∈ lineMiddle.family.part 0 := by
      refine ⟨fun i ↦ ?_, 0, rfl, ?_⟩
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        show p.1.2 0 ∈ Ioo (5 / 2 * ((1 + 0 : ℕ) : ℝ) - 3) (5 / 2 * ((1 + 0 : ℕ) : ℝ) - 2)
        norm_num at hb ⊢
        exact hb
      · refine ⟨fun i ↦ ?_, 0, rfl, ?_⟩
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          show p.1.2 0 ∈ Ioo (5 / 2 * ((1 + 0 : ℕ) : ℝ) - 3) (5 / 2 * ((1 + 1 : ℕ) : ℝ) - 2)
          norm_num at hb ⊢
          exact ⟨hb.1, by linarith [hb.2]⟩
        · simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply]
          exact ⟨hz, hc⟩
    refine ⟨0, hm, congrArg some ?_⟩
    show cond (decide (0 < p.1.1 0)) (0 : Fin 2) 1 = γ
    fin_cases γ
    · simp [poleSign] at hpos
      simp [hpos]
    · simp [poleSign] at hpos
      simp [not_lt.2 hpos.le]

/-- A label of the ends of the cap, as a vertex. -/
def capEndVertex (β : Fin 2) :
    ((Opens.fieldBord (colouredFrameType SideDirections)).obj (DimensionOne.Index.mk 1 0)) _⦋0⦌ :=
  ((Opens.fieldBord (colouredFrameType SideDirections)).map
    (DimensionOne.segalIndex 2 0 β)).app (op ⦋0⦌)
      (restrictColour capEndsFamily capEndsFamily_mem)

/-- **A label of the ends of the cap is the last stage on its side.** -/
theorem capEndVertex_eq (β : Fin 2) : capEndVertex β = endVertex β 1 := by
  refine (Opens.fieldBord_map_apply (DimensionOne.segalIndex 2 0 β) _).trans ?_
  have hT : ∀ γ : Fin 2, (Bridge.toCanonGamma.map (DimensionOne.segalIndex 2 0 β).1).toFun γ =
      some (0 : Fin 1) ↔ γ = β := fun γ ↦ by
    rw [DimensionOne.segalIndex, Local.segalIndex, Bridge.toCanonGamma_map_segalMorphism]
    show (if γ = β then some 0 else none) = some (0 : Fin 1) ↔ γ = β
    split <;> simp_all
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext ?_ (funext fun δ ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ ?_
  · funext i
    refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
    all_goals
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    · show 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 3 = -((1 : I) : ℝ) / 2
      norm_num
    · show 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 2 = 1 - ((1 : I) : ℝ) / 2
      norm_num
  · obtain rfl : δ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    show (timeParam p ∈ _ ∧ ∃ γ, _) ↔ _
    simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply]
    refine ⟨fun ⟨_, γ, hγ, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain rfl := (hT γ).1 hγ
      exact mem_part_capEnds.1 h
    · exact ⟨((restrictColour capEndsFamily capEndsFamily_mem).family.isBordismFamily β).mem_box p
        (mem_part_capEnds.2 h), β, (hT β).2 rfl, mem_part_capEnds.2 h⟩
  · have hp₀ : p ∈ arcPart β (ContinuousMap.const _ 1) := (iUnion_const (ι := Fin 1) _).le hp'
    obtain ⟨-, hb, hc, -⟩ := mem_arcPart_one.1 hp₀
    have hne : 1 - poleSign 1 * p.1.2 0 ≠ 0 := by
      simp [poleSign]
      linarith [hb.1]
    have hx : p.1.1 0 = poleSign β * arcRoot 1 (p.1.2 0) := by simpa using hp₀.2.2
    have hroot : arcRoot 1 (p.1.2 0) ≠ 0 := fun h ↦ by
      rw [hx, h] at hc
      nlinarith [hb.1, hb.2]
    refine Prod.ext (funext fun _ ↦ ?_) (Subtype.ext (Subtype.ext ?_))
    · show circleTangent p = (poleSign β * arcRate 1 (p.1.2 0)) • arcTangent β 1 (p.1.2 0)
      refine Prod.ext ?_ (funext fun _ ↦ ?_)
      · simp only [circleTangent, arcTangent, arcRate, arcSlope, Prod.smul_mk, ← Pi.single_smul,
          smul_eq_mul, one_mul, sub_self, add_zero]
        refine congrArg (Pi.single 0) ?_
        have hoff : arcOffset 1 (p.1.2 0) = p.1.2 0 := by simp [arcOffset]
        rw [hoff]
        have hh := poleSign_mul_self β
        field_simp
        linear_combination p.1.2 0 * hh
      · simp [circleTangent, arcTangent, arcRate, hx]
    · show (capColour (circlePoint 1 (p.1.1 0 / (1 - poleSign 1 * p.1.2 0)))).1 =
        ![((1 : I) : ℝ) * arcOffset 1 (p.1.2 0), poleSign β * arcRate 1 (p.1.2 0)]
      rw [circlePoint_div hc hne]
      show ![p.1.2 0, p.1.1 0] = _
      simp [arcOffset, arcRate, hx]

/-- The colour at which an end arrives: the second axis on its side. -/
def sideColour (β : Fin 2) : SideDirections :=
  have h : poleSign β ≠ 0 := by fin_cases β <;> simp [poleSign]
  ⟨⟨![0, poleSign β], fun e ↦ h (congrFun e 1)⟩, Or.inr h, Or.inr h⟩

/-- The first stage of an end has the grid and the curve of the point. -/
theorem arcCurve_zero (β : Fin 2) :
    arcCurve β (ContinuousMap.const (TopologicalSimplex l) 0) = BordismFamily.point 1 l := by
  refine BordismFamily.ext ?_ (funext fun δ ↦ Set.ext fun p ↦ ?_)
  · funext i
    refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_)
    · show -((0 : I) : ℝ) / 2 = 0
      simp
    · show 1 - ((0 : I) : ℝ) / 2 = 1
      simp
  · refine ⟨fun h ↦ ⟨funext fun j ↦ ?_, fun i ↦ ?_⟩, fun h ↦ ⟨fun i ↦ ?_, fun j _ ↦ congrFun h.1 j,
      (congrFun h.1 0).trans (by simp)⟩⟩
    · rcases j with _ | j
      · exact h.2.2.trans (by simp)
      · exact h.2.1 _ (Nat.le_add_left 1 j)
    · have := h.1 i
      simpa [arcGrid, timeParam] using this
    · have := h.2 i
      simpa [arcGrid, timeParam] using this

/-- The framing and the colour of the first stage. -/
theorem value_endVertex_zero (β : Fin 2) (p : (endVertex β 0).family.total) :
    Opens.value (D := colouredFrameType SideDirections) (endVertex β 0) p =
      ((fun i ↦ poleSign β • ((0, Pi.single i 1) : Ambient 1)), sideColour β) := by
  refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext (Subtype.ext ?_))
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    show (poleSign β * arcRate ((0 : I) : ℝ) (p.1.1.2 0)) •
      arcTangent β ((0 : I) : ℝ) (p.1.1.2 0) = _
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp [arcRate, arcTangent, arcSlope]
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [arcRate, arcTangent]
  · show ![((0 : I) : ℝ) * arcOffset (0 : I) (p.1.1.2 0),
      poleSign β * arcRate ((0 : I) : ℝ) (p.1.1.2 0)] = ![0, poleSign β]
    simp [arcRate]

/-- The vertex of the positive point of a colour. -/
def fieldPointVertex {X : Type} [TopologicalSpace X] (x : X) :
    ((Opens.fieldBord (colouredFrameType X)).obj (objectIndex 1)) _⦋0⦌ :=
  ((colouredPairing X).app (objectIndex 1)).app (op ⦋0⦌)
    (HigherBord.PBordFrGamma.point 1, colourVertex x)

/-- The family of the vertex of a point is the point. -/
theorem family_fieldPointVertex {X : Type} [TopologicalSpace X] (x : X) :
    (fieldPointVertex x).family = BordismFamily.point 1 0 :=
  congrArg (fun S : StructuredFamily (framingStructure 1) _ _ _ ↦ S.family)
    (HigherBord.toOfDim_point 1)

/-- The vertex of a point has the standard framing and its colour. -/
theorem value_fieldPointVertex {X : Type} [TopologicalSpace X] (x : X)
    (p : (fieldPointVertex x).family.total) :
    Opens.value (D := colouredFrameType X) (fieldPointVertex x) p =
      ((fun i ↦ ((0, Pi.single i 1) : Ambient 1)), x) := by
  refine (value_colouredPairing X (objectIndex 1) (op ⦋0⦌) _ _ p).trans (Prod.ext ?_ rfl)
  have hv : ∀ (S T : StructuredFamily (framingStructure 1) 1 (fun _ : Fin 1 ↦ 0) ⦋0⦌)
      (_ : S = T) (hs : p.1 ∈ S.family.total) (ht : p.1 ∈ T.family.total),
      (S.str : Framing _).vec ⟨p.1, hs⟩ = (T.str : Framing _).vec ⟨p.1, ht⟩ := by
    rintro S T rfl hs ht
    rfl
  exact hv _ _ (HigherBord.toOfDim_point 1) p.2
    ((congrArg BordismFamily.total (family_fieldPointVertex x)).le p.2)

/-- **The positive side arrives at the positive point.** -/
theorem endVertex_zero_zero : endVertex 0 0 = fieldPointVertex (sideColour 0) :=
  StructuredFamily.eq_of_value_eq ((arcCurve_zero 0).trans (family_fieldPointVertex _).symm)
    fun p hp hp' ↦ (value_endVertex_zero 0 ⟨p, hp⟩).trans
      (Eq.trans (b := ((fun i ↦ ((0, Pi.single i 1) : Ambient 1)), sideColour 0))
        (Prod.ext (funext fun i ↦ by simp [poleSign]) rfl)
        (value_fieldPointVertex (sideColour 0) ⟨p, hp'⟩).symm)

/-- **The negative side arrives at the negative point.** -/
theorem endVertex_one_zero : endVertex 1 0 =
    ((reverseFrames SideDirections).app (objectIndex 1)).app (op ⦋0⦌)
      (fieldPointVertex (sideColour 1)) :=
  StructuredFamily.eq_of_value_eq ((arcCurve_zero 1).trans (family_fieldPointVertex _).symm)
    fun p hp hp' ↦ (value_endVertex_zero 1 ⟨p, hp⟩).trans
      (Eq.trans (b := negateValue SideDirections
        ((fun i ↦ ((0, Pi.single i 1) : Ambient 1)), sideColour 1))
        (Prod.ext (funext fun i ↦ by
          show poleSign 1 • _ = -_
          simp [poleSign]) rfl)
        (congrArg (negateValue SideDirections)
          (value_fieldPointVertex (sideColour 1) ⟨p, hp'⟩)).symm)

end CobordismLow.Slices
