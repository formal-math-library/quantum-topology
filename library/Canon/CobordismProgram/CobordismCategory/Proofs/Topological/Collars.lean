import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Basic
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.PullTime
import Canon.Lemmas.CobordismProgram.LongManifold.CutFunction

/-!
# Collars at the cuts

Pulling a long manifold with regular cuts back along the function that flattens the time at the
cuts makes it a product near the cuts and beyond the outer ones, continuously in the parameter, and
keeps what is a product there already.  So the collared families model all families with cuts, and
the straight ones model the collared ones.

## Main definitions

* `CobordismProgram.Topological.flattenCuts u`: the flattening at the stage `u`.

## Main results

* `CobordismProgram.Topological.isWeakEquivalence_collared`,
  `CobordismProgram.Topological.isWeakEquivalence_straight`.
-/

open Set Filter CobordismProgram.Submanifolds CobordismProgram.CutsResolution
open CobordismProgram.LongManifold
open Canon (TopologicalSimplex)
open scoped Topology ContDiff unitInterval

noncomputable section

namespace CobordismProgram.Topological

variable {N d p : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (N + 1)))} {P : Type}
  [TopologicalSpace P] {v : P → (Fin (p + 1) → ℝ) × Member D} {a : Fin (p + 1) → ℝ} {μ : Member D}
  {ε ε₀ u x : ℝ}

/-- The long manifold with cuts flattened at the cuts to the stage `u`. -/
def flattenCuts (u : ℝ) (z : (Fin (p + 1) → ℝ) × Member D) : (Fin (p + 1) → ℝ) × Member D :=
  (z.1, pullTime (cutPath u z.1) z.2)

/-- The number `ε` is at most a third of each non-zero gap between neighbouring cuts. -/
def FitsGaps (a : Fin (p + 1) → ℝ) (ε : ℝ) : Prop :=
  ∀ i : Fin p, a i.succ ≠ a i.castSucc → 3 * ε ≤ a i.succ - a i.castSucc

/-- Locally one positive number fits all gaps. -/
theorem exists_fitsGaps (hc : Continuous fun s ↦ (v s).1)
    (ho : ∀ i j, IsOpen {s | (v s).1 i = (v s).1 j}) (hm : ∀ s, Monotone (v s).1) (s₀ : P) :
    ∃ ε > 0, ∀ᶠ s in 𝓝 s₀, FitsGaps (v s).1 ε := by
  have h : ∀ i : Fin p, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝 s₀,
      (v s).1 i.succ ≠ (v s).1 i.castSucc → 3 * ε ≤ (v s).1 i.succ - (v s).1 i.castSucc := by
    intro i
    rcases (hm s₀ (Fin.castSucc_lt_succ (i := i)).le).eq_or_lt with he | hlt
    · exact Eventually.of_forall fun ε ↦ eventually_of_mem ((ho _ _).mem_nhds he.symm)
        fun s hs hne ↦ absurd hs hne
    · have hg : Continuous fun s ↦ (v s).1 i.succ - (v s).1 i.castSucc :=
        ((continuous_apply i.succ).comp hc).sub ((continuous_apply i.castSucc).comp hc)
      have h3 : Tendsto (fun ε : ℝ ↦ 3 * ε) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const_mul (3 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
      filter_upwards [h3.eventually_lt_const (sub_pos.2 hlt)] with ε hε
      exact (hg.continuousAt.eventually_const_lt hε).mono fun s hs _ ↦ hs.le
  obtain ⟨ε, hε, hε0⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨ε, hε0, eventually_all.2 hε⟩

/-- Within a fitting distance of a cut the flattening is that cut. -/
theorem cutFun_eq_of_fitsGaps (ha : Monotone a) (hε : FitsGaps a ε) {j : Fin (p + 1)}
    (hx : |x - a j| < ε) : cutFun a x = a j :=
  cutFun_eq_of_abs_sub_le ha j fun i hi ↦ (by linarith [hε i hi] : 3 * |x - a j| ≤ _)

/-- Before the first cut and within a fitting distance of it the flattening is that cut. -/
theorem cutFun_eq_of_lt (ha : Monotone a) (hε : FitsGaps a ε) (hx : x < a 0 + ε) :
    cutFun a x = a 0 := by
  rcases le_total x (a 0) with h | h
  · exact cutFun_of_le ha h
  · exact cutFun_eq_of_fitsGaps ha hε (by rw [abs_of_nonneg (sub_nonneg.2 h)]; linarith)

/-- After the last cut and within a fitting distance of it the flattening is that cut. -/
theorem cutFun_eq_of_gt (ha : Monotone a) (hε : FitsGaps a ε) (hx : a (Fin.last p) - ε < x) :
    cutFun a x = a (Fin.last p) := by
  rcases le_total (a (Fin.last p)) x with h | h
  · exact cutFun_of_ge ha h
  · exact cutFun_eq_of_fitsGaps ha hε (by rw [abs_of_nonpos (sub_nonpos.2 h)]; linarith)

/-- The interpolation is continuous in the time. -/
theorem continuous_cutPath (u : ℝ) (a : Fin (p + 1) → ℝ) : Continuous (cutPath u a) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_cutPath u a x).continuousAt

/-- The levels of the cuts stay regular. -/
theorem hasRegularLevel_flattenCuts (ha : Monotone a) (j : Fin (p + 1))
    (hμ : HasRegularLevel (a j) μ) : HasRegularLevel (a j) (pullTime (cutPath u a) μ) := by
  obtain ⟨ε, hε, hev⟩ := exists_fitsGaps (P := Unit) (v := fun _ ↦ (a, μ)) continuous_const
    (fun _ _ ↦ isOpen_discrete _) (fun _ ↦ ha) ()
  have hfit : FitsGaps a ε := hev.self_of_nhds
  by_cases hu : u = 1
  · subst hu
    rw [cutPath_one]
    refine hasRegularLevel_of_invariantIn Metric.isOpen_ball (Metric.mem_ball_self hε)
      (invariantIn_pullTime Metric.isOpen_ball (b := a j) fun x hx ↦ ?_)
    exact cutFun_eq_of_fitsGaps ha hfit (by rwa [Metric.mem_ball, Real.dist_eq] at hx)
  · refine hasRegularLevel_pullTime (c := 1 - u) (sub_ne_zero.2 (Ne.symm hu)) ?_ hμ
    filter_upwards [Metric.ball_mem_nhds (a j) hε] with x hx
    rw [cutPath, cutFun_eq_of_fitsGaps ha hfit (by rwa [Metric.mem_ball, Real.dist_eq] at hx)]
    ring

/-- The flattened families with cuts are such families. -/
theorem isMember_flattenCuts
    (hv : (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember v) :
    (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember
      fun z : P × I ↦ flattenCuts z.2 (v z.1) := by
  obtain ⟨hc, ho, hm, hf⟩ := hv
  refine ⟨hc.comp continuous_fst, fun i j ↦ (ho i j).preimage continuous_fst,
    fun z ↦ ⟨(hm z.1).1, fun j ↦ hasRegularLevel_flattenCuts (hm z.1).1 j ((hm z.1).2 j)⟩, ?_⟩
  let Q := (Fin (p + 1) → ℝ) × (Fin p → ℝ) × ℝ
  let ρ : ℝ × Q → ℝ := fun q ↦ (1 - q.2.2.2) * q.1 + q.2.2.2 * (q.2.1 0 +
    ∑ i : Fin p, (q.2.1 i.succ - q.2.1 i.castSucc) *
      middleStep ((q.1 - q.2.1 i.castSucc) * q.2.2.1 i))
  have ha : ∀ j, ContDiff ℝ ∞ fun q : ℝ × Q ↦ q.2.1 j := fun j ↦
    (contDiff_apply ℝ ℝ j).comp (contDiff_fst.comp contDiff_snd)
  have hr : ∀ i, ContDiff ℝ ∞ fun q : ℝ × Q ↦ q.2.2.1 i := fun i ↦
    (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hu : ContDiff ℝ ∞ fun q : ℝ × Q ↦ q.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hρ : ContDiff ℝ ∞ ρ := ((contDiff_const.sub hu).mul contDiff_fst).add (hu.mul
    ((ha 0).add (ContDiff.sum fun i _ ↦ ((ha _).sub (ha _)).mul
      (contDiff_middleStep.comp ((contDiff_fst.sub (ha _)).mul (hr i))))))
  let φ : P × I → Q := fun z ↦
    ((v z.1).1, fun i ↦ ((v z.1).1 i.succ - (v z.1).1 i.castSucc)⁻¹, z.2)
  have hφ : Continuous φ := by
    refine (hc.comp continuous_fst).prodMk (Continuous.prodMk (continuous_pi fun i ↦ ?_)
      (continuous_subtype_val.comp continuous_snd))
    refine Continuous.comp (g := fun s ↦ ((v s).1 i.succ - (v s).1 i.castSucc)⁻¹) ?_ continuous_fst
    refine continuous_iff_continuousAt.2 fun s ↦ ?_
    by_cases h : (v s).1 i.succ = (v s).1 i.castSucc
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(ho _ _).mem_nhds h] with s' hs'
      rw [show (v s').1 i.succ = (v s').1 i.castSucc from hs', sub_self, inv_zero]
    · exact (((continuous_apply i.succ).comp hc).sub
        ((continuous_apply i.castSucc).comp hc)).continuousAt.inv₀ (sub_ne_zero.2 h)
  have hρφ : ∀ z : P × I, (fun x ↦ ρ (x, φ z)) = cutPath z.2 (v z.1).1 := fun z ↦ by
    funext x
    simp only [ρ, φ, cutPath, cutFun, gapTerm, div_eq_mul_inv]
  have h := isMember_pullTime (f := fun z : P × I ↦ z.1) (ρ' := fun z ↦ cutPathSlope z.2 (v z.1).1)
    hf continuous_fst hρ hφ (fun z x ↦ ?_) (fun z x ↦ cutPathSlope_nonneg z.2.2.1 z.2.2.2 _ _)
    fun z x h0 ↦ ?_
  · simp only [hρφ] at h
    exact h
  · rw [hρφ]
    exact hasDerivAt_cutPath _ _ _
  · obtain ⟨j, hj⟩ := exists_cutPath_eq_of_slope_eq_zero (hm z.1).1 z.2.2.1 z.2.2.2 h0
    rw [congrFun (hρφ z) x, hj]
    exact (hm z.1).2 j

variable {z : (Fin (p + 1) → ℝ) × Member D}

/-- At the stage `0` nothing is changed. -/
theorem flattenCuts_zero (hz : ∀ e (h : e ∈ carrier z.2),
    D.IsAdmissible (tangentSpan (carrier z.2) e) ((z.2 e).get h)) : flattenCuts 0 z = z := by
  rw [flattenCuts, cutPath_zero]
  exact Prod.ext rfl (funext fun e ↦ pullTime_id (hz e))

/-- At the stage `1` the member is collared. -/
theorem isCollared_flattenCuts_one (ha : Monotone z.1) (hε : FitsGaps z.1 ε) :
    IsCollared ε (flattenCuts 1 z) := fun j e c h₁ h₂ ↦ by
  rw [flattenCuts, cutPath_one]
  refine invariantIn_pullTime Metric.isOpen_ball (b := z.1 j) (fun x hx ↦ ?_) e c
    (Metric.mem_ball.2 h₁) (Metric.mem_ball.2 h₂)
  exact cutFun_eq_of_fitsGaps ha hε (by rwa [Metric.mem_ball, Real.dist_eq] at hx)

/-- At the stage `1` the member is straight beyond the outer cuts. -/
theorem isStraight_flattenCuts_one (ha : Monotone z.1) (hε0 : 0 < ε) (hε : FitsGaps z.1 ε) :
    IsStraight (flattenCuts 1 z) := fun e c h ↦ by
  rw [flattenCuts, cutPath_one]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact invariantIn_pullTime isOpen_Iio (fun x hx ↦ cutFun_eq_of_lt ha hε hx) e c
      (h₁.trans_lt (lt_add_of_pos_right _ hε0)) (h₂.trans_lt (lt_add_of_pos_right _ hε0))
  · exact invariantIn_pullTime isOpen_Ioi (fun x hx ↦ cutFun_eq_of_gt ha hε hx) e c
      ((sub_lt_self _ hε0).trans_le h₁) ((sub_lt_self _ hε0).trans_le h₂)

/-- Flattening changes nothing in the collars of a collared member. -/
theorem flattenCuts_eq_of_isCollared (hz : ∀ e (h : e ∈ carrier z.2),
    D.IsAdmissible (tangentSpan (carrier z.2) e) ((z.2 e).get h)) (ha : Monotone z.1)
    (h : IsCollared ε z) (hε : FitsGaps z.1 ε) (u : I) {j : Fin (p + 1)}
    {e : EuclideanSpace ℝ (Fin (N + 1))} (he : |e 0 - z.1 j| < ε) :
    (flattenCuts u z).2 e = z.2 e := by
  refine pullTime_eq_self (hz e) (Metric.isOpen_ball (x := z.1 j) (ε := ε)) (fun e c h₁ h₂ ↦
    h j e c (Metric.mem_ball.1 h₁) (Metric.mem_ball.1 h₂)) (continuous_cutPath _ _).continuousAt
    (Metric.mem_ball.2 he) ?_
  rw [Metric.mem_ball, Real.dist_eq, cutPath, cutFun_eq_of_fitsGaps ha hε he,
    show (1 - (u : ℝ)) * e 0 + u * z.1 j - z.1 j = (1 - u) * (e 0 - z.1 j) by ring, abs_mul,
    abs_of_nonneg (sub_nonneg.2 u.2.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ u.2.1)).trans_lt he

/-- Collared members stay collared. -/
theorem IsCollared.flattenCuts (hz : ∀ e (h : e ∈ carrier z.2),
    D.IsAdmissible (tangentSpan (carrier z.2) e) ((z.2 e).get h)) (ha : Monotone z.1)
    (h : IsCollared ε z) (hε : FitsGaps z.1 ε) (u : I) :
    IsCollared ε (Topological.flattenCuts u z) := fun j e c h₁ h₂ ↦ by
  rw [flattenCuts_eq_of_isCollared hz ha h hε u (j := j) h₁,
    flattenCuts_eq_of_isCollared hz ha h hε u (j := j)
      (by simpa using (show |e 0 + c - z.1 j| < ε from h₂))]
  exact h j e c h₁ h₂

/-- A collared and straight member is invariant before the first cut and a little beyond. -/
theorem IsStraight.invariantIn_Iio (hs : IsStraight z) (h : IsCollared ε z) (hε : 0 < ε) :
    InvariantIn (Iio (z.1 0 + ε)) z.2 := by
  have key : ∀ e : EuclideanSpace ℝ (Fin (N + 1)), e 0 < z.1 0 + ε →
      z.2 (e + EuclideanSpace.single 0 (z.1 0 - e 0)) = z.2 e := fun e he ↦ by
    rcases le_total (e 0) (z.1 0) with h₀ | h₀
    · exact hs e _ (.inl ⟨h₀, by linarith⟩)
    · exact h 0 e _ (by rw [abs_of_nonneg (sub_nonneg.2 h₀)]; linarith) (by simpa using hε)
  intro e c h₁ h₂
  rw [← key e h₁, ← key (e + EuclideanSpace.single 0 c) (by simpa using h₂)]
  refine congrArg z.2 ?_
  ext i
  by_cases hi : i = 0 <;> simp [hi]

/-- A collared and straight member is invariant after the last cut and a little before. -/
theorem IsStraight.invariantIn_Ioi (hs : IsStraight z) (h : IsCollared ε z) (hε : 0 < ε) :
    InvariantIn (Ioi (z.1 (Fin.last p) - ε)) z.2 := by
  have key : ∀ e : EuclideanSpace ℝ (Fin (N + 1)), z.1 (Fin.last p) - ε < e 0 →
      z.2 (e + EuclideanSpace.single 0 (z.1 (Fin.last p) - e 0)) = z.2 e := fun e he ↦ by
    rcases le_total (z.1 (Fin.last p)) (e 0) with h₀ | h₀
    · exact hs e _ (.inr ⟨h₀, by linarith⟩)
    · exact h (Fin.last p) e _ (by rw [abs_of_nonpos (sub_nonpos.2 h₀)]; linarith)
        (by simpa using hε)
  intro e c h₁ h₂
  rw [← key e h₁, ← key (e + EuclideanSpace.single 0 c) (by simpa using h₂)]
  refine congrArg z.2 ?_
  ext i
  by_cases hi : i = 0 <;> simp [hi]

/-- Straight members stay straight. -/
theorem IsStraight.flattenCuts (hz : ∀ e (h : e ∈ carrier z.2),
    D.IsAdmissible (tangentSpan (carrier z.2) e) ((z.2 e).get h)) (ha : Monotone z.1)
    (hs : IsStraight z) (h : IsCollared ε z) (hε : 0 < ε) (u : I) :
    IsStraight (Topological.flattenCuts u z) := by
  have hu₁ := u.2.1
  have hu₂ := u.2.2
  have key₁ : ∀ e : EuclideanSpace ℝ (Fin (N + 1)), e 0 ≤ z.1 0 →
      (Topological.flattenCuts u z).2 e = z.2 e := fun e he ↦ by
    refine pullTime_eq_self (hz e) isOpen_Iio (hs.invariantIn_Iio h hε)
      (continuous_cutPath _ _).continuousAt (he.trans_lt (lt_add_of_pos_right _ hε)) ?_
    rw [mem_Iio, cutPath, cutFun_of_le ha he]
    nlinarith
  have key₂ : ∀ e : EuclideanSpace ℝ (Fin (N + 1)), z.1 (Fin.last p) ≤ e 0 →
      (Topological.flattenCuts u z).2 e = z.2 e := fun e he ↦ by
    refine pullTime_eq_self (hz e) isOpen_Ioi (hs.invariantIn_Ioi h hε)
      (continuous_cutPath _ _).continuousAt ((sub_lt_self _ hε).trans_le he) ?_
    rw [mem_Ioi, cutPath, cutFun_of_ge ha he]
    nlinarith
  intro e c hec
  rcases hec with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [key₁ e h₁, key₁ _ (by simpa using (show e 0 + c ≤ z.1 0 from h₂))]
    exact hs e c (.inl ⟨h₁, h₂⟩)
  · rw [key₂ e h₁, key₂ _ (by simpa using (show z.1 (Fin.last p) ≤ e 0 + c from h₂))]
    exact hs e c (.inr ⟨h₁, h₂⟩)

/-- The members of a family with cuts are admissible. -/
theorem isAdmissible_of_isMember
    (hv : (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember v) (s : P)
    (e : EuclideanSpace ℝ (Fin (N + 1))) (h : e ∈ carrier (v s).2) :
    D.IsAdmissible (tangentSpan (carrier (v s).2) e) (((v s).2 e).get h) :=
  hv.2.2.2.1.isAdmissible ⟨(e, s), h⟩

/-- Flattened collared families are collared. -/
theorem isMember_flattenCuts_collared (hv : (collaredClass D d p).IsMember v) :
    (collaredClass D d p).IsMember fun z : P × I ↦ flattenCuts z.2 (v z.1) := by
  refine ⟨isMember_flattenCuts hv.1, fun z₀ ↦ ?_⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := hv.2 z₀.1
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_fitsGaps hv.1.1 hv.1.2.1 (fun s ↦ (hv.1.2.2.1 s).1) z₀.1
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually (h₁.and h₂)] with z hz
  exact (hz.1.anti (min_le_left _ _)).flattenCuts (isAdmissible_of_isMember hv.1 z.1)
    (hv.1.2.2.1 z.1).1 (fun i hi ↦ (by linarith [hz.2 i hi, min_le_right ε₁ ε₂])) z.2

/-- At the stage `1` the families are collared and straight. -/
theorem isMember_flattenCuts_one
    (hv : (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember v) :
    (straightClass D d p).IsMember fun s ↦ flattenCuts 1 (v s) := by
  have hfit := exists_fitsGaps hv.1 hv.2.1 fun s ↦ (hv.2.2.1 s).1
  refine ⟨⟨(cutsClass _ _ p).comp (isMember_flattenCuts hv) ⟨fun s ↦ (s, 1),
    continuous_id.prodMk continuous_const⟩, fun s₀ ↦ ?_⟩, fun s ↦ ?_⟩
  · obtain ⟨ε, hε, h⟩ := hfit s₀
    exact ⟨ε, hε, h.mono fun s hs ↦ isCollared_flattenCuts_one (hv.2.2.1 s).1 hs⟩
  · obtain ⟨ε, hε, h⟩ := hfit s
    exact isStraight_flattenCuts_one (hv.2.2.1 s).1 hε h.self_of_nhds

variable (D d p)

/-- **Collared long manifolds with cuts model all long manifolds with cuts.** -/
theorem isWeakEquivalence_collared : Canon.IsWeakEquivalence (FamilyClass.inclHom
    (F := collaredClass D d p) (G := cutsClass (confinedClass D d 1) HasRegularLevel p)
      fun _ h ↦ h.1) := by
  refine FamilyClass.isWeakEquivalence_inclHom_of_deformation _ fun l v hv hb ↦
    ⟨fun z ↦ flattenCuts z.2 (v z.1), isMember_flattenCuts hv, fun s ↦ ?_,
      (isMember_flattenCuts_one hv).1, isMember_flattenCuts_collared hb⟩
  exact flattenCuts_zero (isAdmissible_of_isMember hv s)

/-- **Straight collared long manifolds with cuts model the collared ones.** -/
theorem isWeakEquivalence_straight : Canon.IsWeakEquivalence (FamilyClass.inclHom
    (F := straightClass D d p) (G := collaredClass D d p) fun _ h ↦ h.1) := by
  refine FamilyClass.isWeakEquivalence_inclHom_of_deformation _ fun l v hv hb ↦
    ⟨fun z ↦ flattenCuts z.2 (v z.1), isMember_flattenCuts_collared hv, fun s ↦ ?_,
      isMember_flattenCuts_one hv.1, isMember_flattenCuts_collared hb.1, fun z ↦ ?_⟩
  · exact flattenCuts_zero (isAdmissible_of_isMember hv.1 s)
  · obtain ⟨ε, hε, h⟩ := hb.1.2 z.1
    exact (hb.2 z.1).flattenCuts (isAdmissible_of_isMember hv.1 z.1.1)
      (hv.1.2.2.1 z.1.1).1 h.self_of_nhds hε z.2

end CobordismProgram.Topological
