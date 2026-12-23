import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.ValleyTurn

/-!
# The arm pulled back to the disc

The arm opening to the right, pulled back along the time of the valley over the intervals of the
disc, which reach below the lowest point of the valley.  At the end of the deformation the time is
linear near the valley and the pullback is the paraboloid.

## Main definitions

* `FieldTheoryResults.TVRT.discBands`: the intervals of the disc.
* `FieldTheoryResults.TVRT.discFamily`: the pulled back arm.

## Main results

* `FieldTheoryResults.TVRT.mem_discFamily_iff`, `FieldTheoryResults.TVRT.vec_discFamily`
-/

open CategoryTheory Bundle Simplicial Opposite Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.TVRT

open HigherFusion HigherFusion.Arm HigherBord CobordismProgram CobordismProgram.Fold Canon
  Canon.Bordism

variable {a : SimplexCategory}

variable (a) in
/-- The intervals of the disc, constant in the parameters. -/
def discBands : IntervalGrid (fun i : Fin 3 ↦ (discLevel i).len) a.len := fun i ↦
  { lo := fun p _ ↦ (discIntervals i).a p (ExtSimplex.vertex 0)
    hi := fun p _ ↦ (discIntervals i).b p (ExtSimplex.vertex 0)
    continuous_lo := fun _ ↦ continuous_const
    continuous_hi := fun _ ↦ continuous_const
    lo_lt_hi := fun p _ ↦ (discIntervals i).lt p _
    monotone_lo := fun _ p q h ↦ (discIntervals i).a_mono p q h _
    monotone_hi := fun _ p q h ↦ (discIntervals i).b_mono p q h _ }

/-- The box of the disc. -/
theorem mem_box_discBands_iff {q : (Fin 3 → ℝ) × TopologicalSimplex a.len} :
    q ∈ (discBands a).box ↔
      q.1 0 ∈ Ioo (0 : ℝ) 1 ∧ q.1 1 ∈ Ioo (-2 : ℝ) 1 ∧ q.1 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun h i ↦ by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2⟩

variable {u : C(TopologicalSimplex a.len, unitInterval)}

/-- The height above the valley of a point which the new time carries into the arm. -/
theorem depth_mem {p : Point 3 a.len}
    (hp : p ∈ Bordism.timePullback (valleyTurn u).timeMap
      (discBands a) (arcConst a).family.total) :
    valleyDepth (timeParam p) ∈ Ico (0 : ℝ) (3 / 2) := by
  have hb := mem_box_discBands_iff.1 hp.1
  have hhalf : 1 / 2 ≤ valleyTime (u p.2) (valleyDepth (timeParam p)) := by
    have h : (1 : ℝ) / 2 ≤ (valleyTurn u).timeMap (timeParam p) (planarFst 0 1) :=
      half_le_of_mem_arcFamily (mem_arcConst hp.2)
    rwa [PlanarTurn.timeMap_planarFst, time_valleyTurn] at h
  have hlt : valleyDepth (timeParam p) < 3 / 2 := by
    have h₁ : p.1.2 (planarSnd 0 1) < 1 := hb.2.1.2
    show p.1.2 (planarSnd 0 1) - roundHeight (p.1.2 (planarFst 0 1)) < 3 / 2
    unfold roundHeight
    nlinarith [sq_nonneg (p.1.2 (planarFst 0 1) - 1 / 2)]
  refine ⟨?_, hlt⟩
  by_contra hneg
  linarith [valleyTime_lt_half (u p.2).2 (not_le.1 hneg)]

section pullback

variable {p : Point 3 a.len}
  (hp : p ∈ Bordism.timePullback (valleyTurn u).timeMap (discBands a)
    (arcConst a).family.total)

include hp in
theorem depth_mem_Ioo : valleyDepth (timeParam p) ∈ Ioo (-2 : ℝ) 2 :=
  ⟨by linarith [(depth_mem hp).1], by linarith [(depth_mem hp).2]⟩

include hp in
theorem det_ne_zero_of_mem_disc : (valleyTurn u).det (timeParam p) ≠ 0 :=
  (det_valleyTurn_pos (depth_mem_Ioo hp)).ne'

include hp in
/-- The turn of a vector differs from the derivative of the new time by a tangent of the arm. -/
theorem turn_sub_mem (v : Ambient 3) :
    (valleyTurn u).turnEquiv (timeParam p) (det_ne_zero_of_mem_disc hp) v -
        (v.1, fibreDeriv (valleyTurn u).timeMap (timeParam p) v.2) ∈
      verticalTangent (arcConst a).family.total (timePoint (valleyTurn u).timeMap p) := by
  set e := (valleyTurn u).turnEquiv (timeParam p) (det_ne_zero_of_mem_disc hp)
  rw [show e v - (v.1, fibreDeriv (valleyTurn u).timeMap (timeParam p) v.2) =
      (0, (e v).2 - fibreDeriv (valleyTurn u).timeMap (timeParam p) v.2) from
    Prod.ext (sub_self _) rfl]
  refine isNormalCell_arcConst.time_mem_verticalTangent hp.2 fun m ↦ ?_
  rcases Nat.eq_zero_or_pos (m : ℕ) with h | h
  · obtain rfl : m = planarFst 0 1 := Fin.ext h
    by_cases hM : valleyTime (u p.2) (valleyDepth (timeParam p)) ∈ Ioo (1 / 3 : ℝ) (2 / 3)
    · left
      rw [Pi.sub_apply, PlanarTurn.fibreDeriv_timeMap_apply]
      simp [e, PlanarTurn.turnEquiv, PlanarTurn.entryFst, PlanarTurn.entrySnd, planarFst,
        show (valleyTurn u).weight (timeParam p) = 1 from
          middleWeight_eq_one hM.1.le hM.2.le]
    · refine Or.inr (Or.inr ⟨planarFst 0 1, le_rfl, Nat.zero_lt_one, ?_⟩)
      show (valleyTurn u).timeMap (timeParam p) (planarFst 0 1) ≤ 1 / 3 ∨
        2 / 3 ≤ (valleyTurn u).timeMap (timeParam p) (planarFst 0 1)
      rw [PlanarTurn.timeMap_planarFst, time_valleyTurn]
      rwa [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hM
  · exact Or.inr (Or.inl h)

end pullback

/-- The new time of the valley is a change of time for the arm. -/
theorem isTimeChange_disc :
    IsTimeChange (valleyTurn u).timeMap (arcConst a).family.intervals (discBands a)
      (arcConst a).family.total where
  smooth := (valleyTurn u).isSmoothAlongFibres_timeMap
  mapsTo x _ := by
    rw [isNormalCell_arcConst.intervals_eq, mem_box_bandGrid_iff]
    exact fun i ↦ PlanarTurn.timeMap_mem_Ioo i
  transverse p hp w := by
    set e := (valleyTurn u).turnEquiv (timeParam p) (det_ne_zero_of_mem_disc hp)
    refine ⟨_, turn_sub_mem hp (e.symm (0, w)), (e.symm (0, w)).2, ?_⟩
    simp [e]
  submersive p hp i j hi w := by
    obtain ⟨hd₀, -⟩ := depth_mem hp
    obtain ⟨hF, hS⟩ := slopes_valleyTurn (u := u) (depth_mem_Ioo hp)
    have hb := mem_box_discBands_iff.1 hp.1
    have hD : ∀ v : Fin 3 → ℝ, fibreDeriv (valleyTurn u).timeMap (timeParam p) v =
        Pi.single 0 ((valleyTurn u).slopeFst (timeParam p) * v 0 +
          (valleyTurn u).slopeSnd (timeParam p) * v 1) := fun v ↦ funext fun m ↦ by
      rw [PlanarTurn.fibreDeriv_timeMap_apply]
      fin_cases m <;> simp [planarFst, planarSnd]
    have key : ∀ v : Fin 3 → ℝ, (valleyTurn u).slopeFst (timeParam p) * v 0 +
        (valleyTurn u).slopeSnd (timeParam p) * v 1 = 0 →
        ((0, v) : Ambient 3) ∈ pullTangent (valleyTurn u).timeMap (arcConst a).family.total p := by
      intro v hv
      show (((0 : ℕ → ℝ), fibreDeriv (valleyTurn u).timeMap (timeParam p) v) : Ambient 3) ∈
        verticalTangent (arcConst a).family.total (timePoint (valleyTurn u).timeMap p)
      rw [hD, hv, Pi.single_zero]
      exact zero_mem _
    fin_cases i
    · exfalso
      have ht : p.1.2 0 ≤ 1 / 4 ∨ 3 / 4 ≤ p.1.2 0 := by
        fin_cases j
        · exact Or.inl hi.2
        · exact Or.inr hi.1
      have h₁ : p.1.2 1 < 1 := hb.2.1.2
      have h₂ : 0 ≤ p.1.2 1 - roundHeight (p.1.2 0) := hd₀
      unfold roundHeight at h₂
      rcases ht with ht | ht <;> nlinarith
    · by_cases h0 : (valleyTurn u).slopeFst (timeParam p) = 0
      · have hne : valleyTime (u p.2) (valleyDepth (timeParam p)) ≠ 1 / 2 := by
          intro he
          have hd : valleyDepth (timeParam p) = 0 := by
            by_contra hne
            linarith [half_lt_valleyTime (u p.2).2 (lt_of_le_of_ne hd₀ (Ne.symm hne))]
          rw [hF, hd] at h0
          have ht : p.1.2 0 - 1 / 2 = 0 := by
            simpa [(valleyRate_zero_pos (u p.2).2).ne', timeParam, planarFst] using h0
          have h₂ : p.1.2 1 - roundHeight (p.1.2 0) = 0 := hd
          unfold roundHeight at h₂
          rw [ht] at h₂
          fin_cases j
          · have h₃ : p.1.2 1 ≤ -1 := hi.2
            linarith
          · have h₃ : 0 ≤ p.1.2 1 := hi.1
            linarith
        obtain ⟨b, hb'⟩ := exists_mem_verticalTangent_arcConst hp.2 (by
          show (valleyTurn u).timeMap (timeParam p) (planarFst 0 1) ≠ 1 / 2
          rwa [PlanarTurn.timeMap_planarFst, time_valleyTurn])
        refine ⟨(((valleyTurn u).slopeSnd (timeParam p) * w 1) • b, ![0, w 1, w 2]), ?_,
          fun m hm ↦ ?_⟩
        · show ((((valleyTurn u).slopeSnd (timeParam p) * w 1) • b,
              fibreDeriv (valleyTurn u).timeMap (timeParam p) ![0, w 1, w 2]) : Ambient 3) ∈
            verticalTangent (arcConst a).family.total (timePoint (valleyTurn u).timeMap p)
          rw [hD]
          convert Submodule.smul_mem _ ((valleyTurn u).slopeSnd (timeParam p) * w 1) hb' using 1
          simp [← Pi.single_smul]
        · fin_cases m <;> simp at hm ⊢
      · refine ⟨(0, ![-((valleyTurn u).slopeSnd (timeParam p) * w 1) /
          (valleyTurn u).slopeFst (timeParam p), w 1, w 2]), key _ ?_, fun m hm ↦ ?_⟩
        · simp
          field_simp
          ring
        · fin_cases m <;> simp at hm ⊢
    · refine ⟨(0, ![0, 0, w 2]), key _ (by simp), fun m hm ↦ ?_⟩
      fin_cases m <;> simp at hm ⊢

variable (u)

/-- The points over the valley. -/
theorem timePoint_mem_of_disc
    (p : ((arcConst a).family.timePullback (valleyTurn u).timeMap (discBands a)
      isTimeChange_disc).total) :
    p.1 ∈ Bordism.timePullback (valleyTurn u).timeMap (discBands a)
      (arcConst a).family.total :=
  ((arcConst a).family.total_timePullback isTimeChange_disc).le p.2

/-- The arm pulled back to the disc, with its frame stretched. -/
def discFamily : StructuredFamily (framingStructure 3) 1 (fun i ↦ (discLevel i).len) a :=
  ⟨(arcConst a).family.timePullback (valleyTurn u).timeMap (discBands a)
      isTimeChange_disc,
    ({ vec := fun p i ↦ valleyStretch u (timePoint (valleyTurn u).timeMap p.1) i •
         (valleyTurn u).unturn (timeParam p.1) (((arcConst a).str : Framing _).vec
           ⟨_, (timePoint_mem_of_disc u p).2⟩ i)
       continuous_vec := by
         set σ' := (arcConst a).family.timePullback (valleyTurn u).timeMap (discBands a)
           isTimeChange_disc
         set T := valleyTurn u
         have hx : Continuous fun p : σ'.total ↦ timeParam p.1 :=
           continuous_timeParam.comp continuous_subtype_val
         have hq : Continuous fun p : σ'.total ↦ timePoint T.timeMap p.1 :=
           (continuous_timePoint T.isSmoothAlongFibres_timeMap).comp continuous_subtype_val
         refine continuous_pi fun i ↦ ((continuous_valleyStretch u i).comp hq).smul ?_
         have hv : Continuous fun p : σ'.total ↦
             ((arcConst a).str : Framing _).vec ⟨_, (timePoint_mem_of_disc u p).2⟩ i :=
           (continuous_apply i).comp
             (((arcConst a).str : Framing _).continuous_vec.comp (hq.subtype_mk _))
         have hv' : ∀ m, Continuous fun p : σ'.total ↦
             (((arcConst a).str : Framing _).vec ⟨_, (timePoint_mem_of_disc u p).2⟩ i).2 m :=
           fun m ↦ (continuous_apply m).comp hv.snd
         refine hv.fst.prodMk (continuous_pi fun m ↦ ?_)
         show Continuous fun p : σ'.total ↦ ite _ _ _
         have hne : ∀ p : σ'.total, T.det (timeParam p.1) ≠ 0 := fun p ↦
           det_ne_zero_of_mem_disc (timePoint_mem_of_disc u p)
         have hdet := T.continuous_det.comp hx
         split_ifs
         · exact ((((Real.continuous_cos.comp T.continuous_angle).comp hx).mul (hv' _)).sub
             ((T.continuous_entrySnd.comp hx).mul (hv' _))).div hdet hne
         · exact ((((Real.continuous_sin.comp T.continuous_angle).comp hx).mul (hv' _)).add
             ((T.continuous_entryFst.comp hx).mul (hv' _))).div hdet hne
         · exact hv' m
       linearIndependent := fun p ↦ by
         have hp := timePoint_mem_of_disc u p
         exact LinearIndependent.units_smul (((arcConst a).str : Framing _).linearIndependent
           ⟨_, hp.2⟩ |>.map' ((valleyTurn u).turnEquiv (timeParam p.1)
             (det_ne_zero_of_mem_disc hp)).symm.toLinearMap (LinearEquiv.ker _))
           fun i ↦ Units.mk0 _ (valleyStretch_pos u (timePoint (valleyTurn u).timeMap p.1) i).ne'
       span_eq := fun p ↦ by
         have hp := timePoint_mem_of_disc u p
         obtain ⟨p, hp'⟩ := p
         refine Eq.trans ?_ ((congrArg (verticalTangent · p)
           ((arcConst a).family.total_timePullback (isTimeChange_disc (u := u)))).trans
           ((arcConst a).family.isBordismFamily_total.verticalTangent_timePullback
             (isTimeChange_disc (u := u)) hp)).symm
         set e := (valleyTurn u).turnEquiv (timeParam p) (det_ne_zero_of_mem_disc hp)
         set c := valleyStretch u (timePoint (valleyTurn u).timeMap p)
         refine Eq.trans (b := Submodule.span ℝ (range fun i ↦ e.symm (((arcConst a).str :
           Framing _).vec ⟨_, hp.2⟩ i))) ?_ ?_
         · refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
           · rintro _ ⟨i, rfl⟩
             exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
           · rintro _ ⟨i, rfl⟩
             have := Submodule.smul_mem _ (c i)⁻¹ (Submodule.subset_span (R := ℝ)
               (mem_range_self (f := fun i ↦ c i • e.symm (((arcConst a).str :
                 Framing _).vec ⟨_, hp.2⟩ i)) i))
             rw [smul_smul, inv_mul_cancel₀ (valleyStretch_pos u _ i).ne', one_smul] at this
             exact this
         rw [range_comp' e.symm, ← LinearEquiv.coe_toLinearMap, Submodule.span_image,
           ((arcConst a).str : Framing _).span_eq]
         ext v
         rw [Submodule.mem_map_equiv, e.symm_symm]
         have h := turn_sub_mem hp v
         constructor
         · intro h'
           have h'' := Submodule.sub_mem _ h' h
           rw [sub_sub_cancel] at h''
           exact h''
         · intro h'
           have h'' := Submodule.add_mem _ h h'
           erw [sub_add_cancel] at h''
           exact h'' } :
      Framing ((arcConst a).family.timePullback (valleyTurn u).timeMap (discBands a)
        isTimeChange_disc).total)⟩

theorem intervals_discFamily : (discFamily u).family.intervals = discBands a :=
  rfl

/-- The points of the pulled back arm. -/
theorem mem_discFamily_iff (p : Point 3 a.len) :
    p ∈ (discFamily u).family.total ↔
      (p.1.2 0 ∈ Ioo (0 : ℝ) 1 ∧ p.1.2 1 ∈ Ioo (-2 : ℝ) 1 ∧ p.1.2 2 ∈ Ioo (0 : ℝ) 1) ∧
      (∀ m, 1 ≤ m → p.1.1 m = 0) ∧
      p.1.1 0 ^ 2 * denom (valleyTime (u p.2) (valleyDepth (timeParam p))) =
        valleyTime (u p.2) (valleyDepth (timeParam p)) - 1 / 2 := by
  have e : timePoint (valleyTurn u).timeMap p ∈ (arcConst a).family.total ↔
      (∀ m, 1 ≤ m → p.1.1 m = 0) ∧
      p.1.1 0 ^ 2 * denom (valleyTime (u p.2) (valleyDepth (timeParam p))) =
        valleyTime (u p.2) (valleyDepth (timeParam p)) - 1 / 2 :=
    (mem_arcConst_iff _).trans (and_iff_right fun i ↦
      (PlanarTurn.timeMap_mem_Ioo (T := valleyTurn u) (x := timeParam p) i))
  show p ∈ ((arcConst a).family.timePullback (valleyTurn u).timeMap (discBands a)
    isTimeChange_disc).total ↔ _
  rw [BordismFamily.total_timePullback]
  exact and_congr (mem_box_discBands_iff (q := timeParam p)) e

/-- The vectors of the pulled back arm. -/
theorem vec_discFamily (p : (discFamily u).family.total) (i : Fin 3) :
    ((discFamily u).str : Framing _).vec p i =
      valleyStretch u (timePoint (valleyTurn u).timeMap p.1) i •
        (valleyTurn u).unturn (timeParam p.1) (((arcConst a).str : Framing _).vec
          ⟨_, (timePoint_mem_of_disc u p).2⟩ i) :=
  rfl

end FieldTheoryResults.TVRT

end
