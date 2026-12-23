import Canon.AlgebraicTopology.CellularHomology.Basic
import Mathlib.Tactic.Linarith

open Set unitInterval Topology

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.CellularHomology.Basic

/-- The endpoints `S⁰ = {0, 1} ⊆ I` (the 0-skeleton of the interval). -/
def endpoints : Set I := {0, 1}

/-- The endpoint `0`. -/
def e₀ : endpoints := ⟨0, Or.inl rfl⟩

/-- The endpoint `1`. -/
def e₁ : endpoints := ⟨1, Or.inr rfl⟩

/-- The target `Σ(S⁰/∅) = Σ(S⁰₊)`, a wedge of two circles. -/
abbrev Target : Type :=
  ReducedSuspension (PointedQuotient endpoints (∅ : Set endpoints)) (PointedQuotient.base _ _)

/-- The point `[[a], u]` of `Σ(S⁰₊)`. -/
def susp (a : endpoints) (u : I) : Target := Quot.mk _ (Quot.mk _ (.inl a), u)

lemma continuous_susp : Continuous fun p : endpoints × I ↦ susp p.1 p.2 :=
  continuous_quot_mk.comp ((continuous_quot_mk.comp (continuous_inl.comp continuous_fst)).prodMk
    continuous_snd)

lemma susp_zero (a : endpoints) : susp a 0 = ReducedSuspension.base _ _ :=
  Quot.sound ⟨.inr (.inl rfl), .inr (.inl rfl)⟩

lemma susp_one (a : endpoints) : susp a 1 = ReducedSuspension.base _ _ :=
  Quot.sound ⟨.inr (.inr rfl), .inr (.inl rfl)⟩

/-- Clamping `ℝ → I`. -/
def clampI (x : ℝ) : I := projIcc 0 1 zero_le_one x

lemma clampI_of_eq {x : ℝ} (u : I) (h : x = u) : clampI x = u := by
  subst h; exact projIcc_val zero_le_one u

lemma continuous_clampI : Continuous clampI := continuous_projIcc (h := zero_le_one)

/-- The homotopy on the interval piece of `Ci`: at time `s`, the point `t` goes to
`[[0], (1-s)(1-2t)]` for `t ≤ 1/2` and to `[[1], (1-s)(2t-1)]` for `t ≥ 1/2`. -/
def intervalPart (p : I × I) : Target :=
  if (p.2 : ℝ) ≤ 1 / 2 then susp e₀ (clampI ((1 - p.1) * (1 - 2 * p.2)))
  else susp e₁ (clampI ((1 - p.1) * (2 * p.2 - 1)))

lemma continuous_intervalPart : Continuous intervalPart := by
  refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
  · exact continuous_susp.comp (continuous_const.prodMk
      (continuous_clampI.comp (by fun_prop)))
  · exact continuous_susp.comp (continuous_const.prodMk
      (continuous_clampI.comp (by fun_prop)))
  · intro p hp
    rw [clampI_of_eq 0 (by simp [hp]), clampI_of_eq 0 (by simp [hp]), susp_zero, susp_zero]

lemma intervalPart_zero (s : I) : intervalPart (s, 0) = susp e₀ (clampI (1 - s)) := by
  simp [intervalPart]

lemma intervalPart_one (s : I) : intervalPart (s, 1) = susp e₁ (clampI (1 - s)) := by
  simp [intervalPart]; norm_num

lemma intervalPart_time_one (t : I) : intervalPart (1, t) = ReducedSuspension.base _ _ := by
  unfold intervalPart
  split_ifs <;> rw [clampI_of_eq 0 (by simp), susp_zero]

lemma intervalPart_endpoint (a : endpoints) :
    intervalPart (0, a) = ReducedSuspension.base _ _ := by
  rcases a with ⟨a, rfl | rfl⟩
  · rw [intervalPart_zero, clampI_of_eq 1 (by simp), susp_one]
  · rw [intervalPart_one, clampI_of_eq 1 (by simp), susp_one]

/-- The homotopy on a cone segment `{a} × I` of `Ci`: at time `s`, `(a, u) ↦ [[a], 1 - s(1-u)]`. -/
def conePart (p : I × (endpoints × I)) : Target :=
  susp p.2.1 (clampI (1 - p.1 * (1 - p.2.2)))

lemma continuous_conePart : Continuous conePart :=
  continuous_susp.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_clampI.comp (by fun_prop)))

/-- The boundary map `∂ : I/S⁰ → Σ(S⁰₊)`, `[t] ↦ [[0], 1-2t]` (`t ≤ 1/2`), `[[1], 2t-1]`
(`t ≥ 1/2`), sending the basepoint to the basepoint. -/
def boundaryMap : C(PointedQuotient I endpoints, Target) where
  toFun := Quot.lift (Sum.elim (fun t ↦ intervalPart (0, t)) fun _ ↦ ReducedSuspension.base _ _)
    (by
      have key : ∀ p : I ⊕ Unit, Sum.elim (· ∈ endpoints) (fun _ ↦ True) p →
          Sum.elim (fun t ↦ intervalPart (0, t)) (fun _ ↦ ReducedSuspension.base _ _) p =
            ReducedSuspension.base _ _ := by
        rintro (t | _) h
        · exact intervalPart_endpoint ⟨t, h⟩
        · rfl
      rintro p q ⟨hp, hq⟩
      exact (key p hp).trans (key q hq).symm)
  continuous_toFun := continuous_quot_lift _
    ((continuous_intervalPart.comp (continuous_const.prodMk continuous_id)).sumElim
      continuous_const)

/-- The homotopy `∂ ∘ ψ ≃ Σρ ∘ π` on `Ci`, curried: a point of `Ci` goes to its path in time. -/
def homotopyCurried : C(InclusionCofiber I endpoints, C(I, Target)) where
  toFun := Quot.lift (Sum.elim (Sum.elim
      (fun t ↦ ⟨fun s ↦ intervalPart (s, t), continuous_intervalPart.comp (by fun_prop)⟩)
      fun q ↦ ⟨fun s ↦ conePart (s, q), continuous_conePart.comp (by fun_prop)⟩)
      fun _ ↦ .const _ (ReducedSuspension.base _ _)) (by
    rintro _ _ (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩) <;> ext s
    · rcases a with ⟨a, rfl | rfl⟩
      · simp only [Sum.elim_inl, ContinuousMap.coe_mk, intervalPart_zero, conePart]
        congr 2; simp
      · simp only [Sum.elim_inl, ContinuousMap.coe_mk, intervalPart_one, conePart]
        congr 2; simp
    · simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.coe_mk, conePart,
        ContinuousMap.const_apply]
      rw [clampI_of_eq 1 (by simp), susp_one])
  continuous_toFun := continuous_quot_lift _ (by
    refine Continuous.sumElim (Continuous.sumElim ?_ ?_) continuous_const
    · exact (ContinuousMap.curry ⟨fun p : I × I ↦ intervalPart (p.2, p.1),
        continuous_intervalPart.comp continuous_swap⟩).continuous
    · exact (ContinuousMap.curry ⟨fun p : (endpoints × I) × I ↦ conePart (p.2, p.1),
        continuous_conePart.comp continuous_swap⟩).continuous)

/-- The ramp `g(x) = clamp(2x - 1/2, 0, 1)` on the reals. -/
def ramp (x : ℝ) : ℝ := max 0 (min 1 (2 * x - 1 / 2))

/-- The ramp is nonnegative. -/
lemma ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _

/-- The ramp is at most `1`. -/
lemma ramp_le_one (x : ℝ) : ramp x ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- The ramp is continuous. -/
lemma continuous_ramp : Continuous ramp := by unfold ramp; fun_prop

/-- `(I, {0, 1})` as an NDR-pair: `u(x) = min(1, 4x, 4(1 - x))` and
`h(t, x) = (1 - t) x + t · clamp(2x - 1/2, 0, 1)`. -/
def boundaryNDR : ContinuousMap.NDRPair ({0, 1} : Set I) where
  u := ⟨fun x ↦ ⟨min 1 (min (4 * (x : ℝ)) (4 * (1 - x))),
      le_min zero_le_one (le_min (by linarith [x.2.1]) (by linarith [x.2.2])),
      min_le_left _ _⟩,
    (by fun_prop : Continuous fun x : I ↦ min 1 (min (4 * (x : ℝ)) (4 * (1 - x)))).subtype_mk _⟩
  h := ⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) * p.2 + p.1 * ramp p.2,
      add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2) p.2.2.1) (mul_nonneg p.1.2.1 (ramp_nonneg _)),
      by nlinarith [p.1.2.1, p.1.2.2, p.2.2.2, ramp_le_one p.2]⟩,
    (by
      have := continuous_ramp
      fun_prop : Continuous fun p : I × I ↦ (1 - (p.1 : ℝ)) * p.2 + p.1 * ramp p.2).subtype_mk _⟩
  preimage_u_zero := by
    ext x
    simp only [Set.mem_preimage, ContinuousMap.coe_mk, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · intro hx
      have hx' := congrArg Subtype.val hx
      simp only [Set.Icc.coe_zero] at hx'
      rcases le_total (4 * (x : ℝ)) (4 * (1 - x)) with h | h
      · left; apply Subtype.ext
        rw [min_eq_left h] at hx'
        rcases le_total 1 (4 * (x : ℝ)) with h' | h'
        · rw [min_eq_left h'] at hx'; norm_num at hx'
        · rw [min_eq_right h'] at hx'; simp only [Set.Icc.coe_zero]; linarith
      · right; apply Subtype.ext
        rw [min_eq_right h] at hx'
        rcases le_total 1 (4 * (1 - (x : ℝ))) with h' | h'
        · rw [min_eq_left h'] at hx'; norm_num at hx'
        · rw [min_eq_right h'] at hx'; simp only [Set.Icc.coe_one]; linarith
    · rintro (rfl | rfl) <;> exact Subtype.ext (by norm_num)
  h_zero x := Subtype.ext (by simp)
  h_of_mem t a ha := by
    rcases ha with rfl | rfl <;> apply Subtype.ext <;> norm_num [ramp]
  h_one_mem x hx := by
    have hx' : min 1 (min (4 * (x : ℝ)) (4 * (1 - x))) < 1 := hx
    rcases lt_or_ge (4 * (x : ℝ)) 1 with h | h
    · left; apply Subtype.ext
      simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add,
        Set.Icc.coe_zero, ramp]
      exact max_eq_left (min_le_of_right_le (by linarith))
    · have h2 : 4 * (1 - (x : ℝ)) < 1 := by
        by_contra h2
        exact absurd hx' (not_lt.2 (le_min le_rfl (le_min h (not_lt.1 h2))))
      right; apply Subtype.ext
      simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, ramp]
      rw [min_eq_left (by linarith)]; exact max_eq_right zero_le_one

/-- The topological boundary map of the triple `(I, {0, 1}, ∅)` — `∂₁ : X¹/X⁰ → Σ(X⁰₊)` for the
interval with its CW structure of two 0-cells and one 1-cell — with its defining homotopy
`∂ ∘ ψ ≃ Σρ ∘ π` relative to the cone point. -/
def intervalBoundaryMap : TripleBoundaryMap I endpoints ∅ where
  toContinuousMap := boundaryMap
  homotopicRel := ⟨{
    toFun := fun p ↦ homotopyCurried p.2 p.1
    continuous_toFun := (ContinuousMap.uncurry homotopyCurried).continuous.comp continuous_swap
    map_zero_left := by
      rintro ⟨(t | ⟨a, u⟩) | _⟩
      · rfl
      · change conePart (0, (a, u)) = ReducedSuspension.base _ _
        rw [conePart, clampI_of_eq 1 (by simp), susp_one]
      · rfl
    map_one_left := by
      rintro ⟨(t | ⟨a, u⟩) | _⟩
      · exact (intervalPart_time_one t).trans (Quot.sound ⟨.inr (.inl rfl), .inr (.inl rfl)⟩)
      · change conePart (1, (a, u)) = susp a u
        rw [conePart, clampI_of_eq u (by simp)]
      · exact Quot.sound ⟨.inr (.inl rfl), .inr (.inl rfl)⟩
    prop' := by
      rintro s _ rfl
      rfl }⟩
  isNDR := ⟨boundaryNDR⟩

/-- The point `1/4` of the interval. -/
def quarterI : I := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The point `1/2` of the interval. -/
def halfPt : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Non-degeneracy: `∂` is not the constant map at the basepoint — it sends `[1/4] ∈ I/S⁰` to
`[[0], 1/2]`, a point off the basepoint of `Σ(S⁰₊)` (the target is not a point, `B = ∅` is the
CW convention `X⁻¹ = ∅`). -/
theorem intervalBoundaryMap_ne_const :
    intervalBoundaryMap.toContinuousMap ≠ ContinuousMap.const _ (ReducedSuspension.base _ _) := by
  intro h
  have h1 := DFunLike.congr_fun h (Quot.mk _ (.inl quarterI))
  change intervalPart (0, quarterI) = ReducedSuspension.base _ _ at h1
  rw [intervalPart, if_pos (by norm_num [quarterI]),
    clampI_of_eq halfPt (by norm_num [quarterI, halfPt])] at h1
  have hne : (Quot.mk _ (.inl e₀) : PointedQuotient endpoints (∅ : Set endpoints)) ≠
      PointedQuotient.base _ _ := by
    intro e
    have := congrArg (Quot.lift (Sum.elim (fun _ ↦ True) fun _ ↦ False) fun p q ⟨hp, hq⟩ ↦ by
      cases p <;> cases q <;> simp_all) e
    simp [PointedQuotient.base] at this
  have := congrArg (Quot.lift (fun p : PointedQuotient endpoints (∅ : Set endpoints) × I ↦
      ¬(p.1 = PointedQuotient.base _ _ ∨ p.2 = 0 ∨ p.2 = 1))
    fun p q ⟨hp, hq⟩ ↦ by simp only [hp, hq]) h1
  have h0 : halfPt ≠ 0 := fun e ↦ by
    have := congrArg Subtype.val e; norm_num [halfPt] at this
  have h1' : halfPt ≠ 1 := fun e ↦ by
    have := congrArg Subtype.val e; norm_num [halfPt] at this
  simp [susp, ReducedSuspension.base, hne, h0, h1'] at this

end HT.Witnesses.AlgebraicTopology.CellularHomology.Basic

