import Canon.CobordismLow.DimensionOne.Proofs.Open.Crossings
import Canon.CobordismLow.DimensionOne.Proofs.Open.Member
import Canon.CobordismLow.DimensionOne.Proofs.Open.TimeCurve
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The time along an arc of a member

An arc of a member which follows the framing and is proper, parametrised by the whole line, has a
time curve: over each interval its time increases exactly at the positive points.

## Main results

* `CobordismLow.DimensionOne.exists_strictMono_range_eq`: an open interval is an increasing image
  of the line.
* `CobordismLow.DimensionOne.isTimeCurve_arc`: the time along an arc is a time curve.
* `CobordismLow.DimensionOne.increasesAt_arc_iff`: it increases exactly at the positive points.
-/

open Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

/-- An open nonempty interval of the line is the image of the line under an increasing continuous
map. -/
theorem exists_strictMono_range_eq {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I)
    (hne : I.Nonempty) : ∃ θ : ℝ → ℝ, StrictMono θ ∧ Continuous θ ∧ range θ = I := by
  have hπ := Real.pi_pos
  have hlow : BddBelow (Real.arctan '' I) :=
    ⟨-(Real.pi / 2), forall_mem_image.2 fun x _ => (Real.neg_pi_div_two_lt_arctan x).le⟩
  have hupp : BddAbove (Real.arctan '' I) :=
    ⟨Real.pi / 2, forall_mem_image.2 fun x _ => (Real.arctan_lt_pi_div_two x).le⟩
  set a := sInf (Real.arctan '' I)
  set b := sSup (Real.arctan '' I)
  have hmem : ∀ x ∈ I, a < Real.arctan x ∧ Real.arctan x < b := fun x hx => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI x hx
    have h₁ : x - ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h₂ : x + ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    exact ⟨(csInf_le hlow (mem_image_of_mem _ h₁)).trans_lt
        (Real.arctan_strictMono (by linarith)),
      (Real.arctan_strictMono (by linarith)).trans_le (le_csSup hupp (mem_image_of_mem _ h₂))⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hab : a < b := (hmem x₀ hx₀).1.trans (hmem x₀ hx₀).2
  have ha : -(Real.pi / 2) ≤ a :=
    le_csInf ⟨_, mem_image_of_mem _ hx₀⟩
      (forall_mem_image.2 fun x _ => (Real.neg_pi_div_two_lt_arctan x).le)
  have hb : b ≤ Real.pi / 2 :=
    csSup_le ⟨_, mem_image_of_mem _ hx₀⟩
      (forall_mem_image.2 fun x _ => (Real.arctan_lt_pi_div_two x).le)
  let A : ℝ → ℝ := fun x => a + (b - a) * (Real.arctan x / Real.pi + 1 / 2)
  have hAI : ∀ x, A x ∈ Ioo a b := fun x => by
    have h₁ : 0 < Real.arctan x / Real.pi + 1 / 2 := by
      have := Real.neg_pi_div_two_lt_arctan x
      have e : Real.arctan x / Real.pi + 1 / 2 = (Real.arctan x + Real.pi / 2) / Real.pi := by
        field_simp
      rw [e]
      exact div_pos (by linarith) hπ
    have h₂ : Real.arctan x / Real.pi + 1 / 2 < 1 := by
      have := Real.arctan_lt_pi_div_two x
      have e : Real.arctan x / Real.pi < 1 / 2 := by
        rw [div_lt_iff₀ hπ]; linarith
      linarith
    constructor <;> simp only [A] <;> nlinarith
  have hAmem : ∀ x, A x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun x =>
    ⟨ha.trans_lt (hAI x).1, (hAI x).2.trans_le hb⟩
  refine ⟨fun x => Real.tan (A x), fun x y hxy => ?_, ?_, ?_⟩
  · refine Real.strictMonoOn_tan (hAmem x) (hAmem y) ?_
    have := Real.arctan_strictMono hxy
    have : Real.arctan x / Real.pi < Real.arctan y / Real.pi := by gcongr
    simp only [A]
    nlinarith
  · exact continuous_iff_continuousAt.2 fun x =>
      (Real.continuousOn_tan_Ioo.continuousAt (Ioo_mem_nhds (hAmem x).1 (hAmem x).2)).comp
        (by simp only [A]; fun_prop)
  · refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun y hy => ?_
    · obtain ⟨hA₁, hA₂⟩ := hAI x
      obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hlt₁⟩ :=
        exists_lt_of_csInf_lt ⟨_, mem_image_of_mem _ hx₀⟩ hA₁
      obtain ⟨_, ⟨y₂, hy₂, rfl⟩, hlt₂⟩ :=
        exists_lt_of_lt_csSup ⟨_, mem_image_of_mem _ hx₀⟩ hA₂
      refine hI'.ordConnected.out hy₁ hy₂ ⟨?_, ?_⟩
      · rw [← Real.tan_arctan y₁]
        exact (Real.strictMonoOn_tan
          ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ (hAmem x) hlt₁).le
      · rw [← Real.tan_arctan y₂]
        exact (Real.strictMonoOn_tan (hAmem x)
          ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ hlt₂).le
    · obtain ⟨h₁, h₂⟩ := hmem y hy
      have hu : (Real.arctan y - a) / (b - a) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
      refine ⟨Real.tan (Real.pi * ((Real.arctan y - a) / (b - a) - 1 / 2)), ?_⟩
      have hz : Real.arctan (Real.tan (Real.pi * ((Real.arctan y - a) / (b - a) - 1 / 2))) =
          Real.pi * ((Real.arctan y - a) / (b - a) - 1 / 2) :=
        Real.arctan_tan (by nlinarith [hu.1]) (by nlinarith [hu.2])
      have hba : b - a ≠ 0 := by linarith
      simp only [A, hz]
      rw [show a + (b - a) * (Real.pi * ((Real.arctan y - a) / (b - a) - 1 / 2) / Real.pi + 1 / 2)
          = Real.arctan y by field_simp; ring, Real.tan_arctan]

variable {f θ : ℝ → ℝ} {x d : ℝ}

/-- A function with a positive derivative increases at the point. -/
theorem increasesAt_of_hasDerivAt (h : HasDerivAt f d x) (hd : 0 < d) : IncreasesAt f x := by
  have := (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at this
  refine this.mono fun y hy => ⟨fun hlt => ?_, fun hlt => ?_⟩
  · have := hy hlt.ne
    rw [slope_def_field, div_pos_iff] at this
    rcases this with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith
  · have := hy hlt.ne'
    rw [slope_def_field, div_pos_iff] at this
    rcases this with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith

/-- A function with a negative derivative decreases at the point. -/
theorem decreasesAt_of_hasDerivAt (h : HasDerivAt f d x) (hd : d < 0) : DecreasesAt f x :=
  (increasesAt_of_hasDerivAt h.neg (neg_pos.2 hd)).mono fun _ hy =>
    ⟨fun hlt => neg_lt_neg_iff.1 (hy.1 hlt), fun hlt => neg_lt_neg_iff.1 (hy.2 hlt)⟩

/-- An increasing change of variable keeps increases. -/
theorem IncreasesAt.comp (h : IncreasesAt f (θ x)) (hm : StrictMono θ) (hc : Continuous θ) :
    IncreasesAt (fun y => f (θ y)) x :=
  (hc.continuousAt.eventually h).mono fun _ hy =>
    ⟨fun hlt => hy.1 (hm hlt), fun hlt => hy.2 (hm hlt)⟩

/-- An increasing change of variable keeps decreases. -/
theorem DecreasesAt.comp (h : DecreasesAt f (θ x)) (hm : StrictMono θ) (hc : Continuous θ) :
    DecreasesAt (fun y => f (θ y)) x :=
  (hc.continuousAt.eventually h).mono fun _ hy =>
    ⟨fun hlt => hy.1 (hm hlt), fun hlt => hy.2 (hm hlt)⟩

section Arc

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} (σ : BordismFamily 1 m k a.len)
  (φ : Framing σ.total) (s : Canon.TopologicalSimplex a.len)

variable {I : Set ℝ} {γ : ℝ → Ambient 1}

/-- The time along an arc of a member which follows the framing and is proper, parametrised by
the whole line, is a time curve. -/
theorem isTimeCurve_arc (hm : StrictMono θ) (hc : Continuous θ) (hI : range θ = I)
    (hmem : ∀ y ∈ I, (γ y, s) ∈ σ.total)
    (hderiv : ∀ y (hy : y ∈ I),
      HasDerivAt (fun z => (γ z).2 0) ((φ.vec ⟨(γ y, s), hmem y hy⟩ 0).2 0) y)
    (hproper : ∀ K, K ⊆ fibre σ.total s → IsCompact K → IsCompact (I ∩ γ ⁻¹' K)) :
    IsTimeCurve (fun j => (σ.intervals 0).lo j s) (fun j => (σ.intervals 0).hi j s)
      (fun y => (γ (θ y)).2 0) where
  lo_lt_hi j := (σ.intervals 0).lo_lt_hi j s
  monotone_lo := (σ.intervals 0).monotone_lo s
  monotone_hi := (σ.intervals 0).monotone_hi s
  continuous := continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (g := fun z => (γ z).2 0)
      (hderiv _ (hI ▸ mem_range_self y)).continuousAt hc.continuousAt
  mem_box y := σ.isBordismFamily_total.mem_box _ (hmem _ (hI ▸ mem_range_self y)) 0
  proper α β hα hβ := by
    set C := I ∩ γ ⁻¹' (fibre σ.total s ∩ {e | e.2 0 ∈ Icc α β}) with hC
    have hcomp : IsCompact C := hproper _ inter_subset_left (isCompact_member_window σ hα hβ)
    have hsub : (fun y => (γ (θ y)).2 0) ⁻¹' Icc α β ⊆ θ ⁻¹' C := fun y hy =>
      ⟨hI ▸ mem_range_self y, hmem _ (hI ▸ mem_range_self y), hy⟩
    rcases C.eq_empty_or_nonempty with h0 | hne
    · exact Bornology.isBounded_empty.subset (hsub.trans (by rw [h0, preimage_empty]))
    obtain ⟨c₀, hc₀, hmin⟩ := hcomp.exists_isLeast hne
    obtain ⟨c₁, hc₁, hmax⟩ := hcomp.exists_isGreatest hne
    obtain ⟨y₀, rfl⟩ : c₀ ∈ range θ := hI.symm ▸ hc₀.1
    obtain ⟨y₁, rfl⟩ : c₁ ∈ range θ := hI.symm ▸ hc₁.1
    exact (Metric.isBounded_Icc y₀ y₁).subset fun y hy =>
      ⟨hm.le_iff_le.1 (hmin (hsub hy)), hm.le_iff_le.1 (hmax (hsub hy))⟩
  regular y j hy := by
    have hy' : θ y ∈ I := hI ▸ mem_range_self y
    have hs : ∀ w, ∃ v ∈ verticalTangent σ.total (γ (θ y), s), v.2 = w := fun w => by
      obtain ⟨v, hv, hvw⟩ :=
        σ.isBordismFamily_total.submersive _ (hmem _ hy') 0 j hy w
      exact ⟨v, hv, time_ext (hvw 0 le_rfl)⟩
    rcases (timeComp_ne_zero φ ⟨_, hmem _ hy'⟩ hs).lt_or_gt with hneg | hpos
    · exact Or.inr ((decreasesAt_of_hasDerivAt (hderiv _ hy') hneg).comp hm hc)
    · exact Or.inl ((increasesAt_of_hasDerivAt (hderiv _ hy') hpos).comp hm hc)

/-- Over an interval the time along an arc increases exactly at the positive points. -/
theorem increasesAt_arc_iff (hm : StrictMono θ) (hc : Continuous θ)
    (hmem : ∀ y ∈ I, (γ y, s) ∈ σ.total)
    (hderiv : ∀ y (hy : y ∈ I),
      HasDerivAt (fun z => (γ z).2 0) ((φ.vec ⟨(γ y, s), hmem y hy⟩ 0).2 0) y)
    {y : ℝ} (hy : θ y ∈ I) {j : Fin (k 0 + 1)}
    (hj : (γ (θ y)).2 0 ∈ Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s)) :
    IncreasesAt (fun z => (γ (θ z)).2 0) y ↔ isPositive φ ⟨(γ (θ y), s), hmem _ hy⟩ = true := by
  have hs : ∀ w, ∃ v ∈ verticalTangent σ.total (γ (θ y), s), v.2 = w := fun w => by
    obtain ⟨v, hv, hvw⟩ := σ.isBordismFamily_total.submersive _ (hmem _ hy) 0 j hj w
    exact ⟨v, hv, time_ext (hvw 0 le_rfl)⟩
  simp only [isPositive, decide_eq_true_eq]
  constructor
  · intro h
    rcases (timeComp_ne_zero φ ⟨_, hmem _ hy⟩ hs).lt_or_gt with hneg | hpos
    · exact absurd ((decreasesAt_of_hasDerivAt (hderiv _ hy) hneg).comp hm hc) h.not_decreasesAt
    · exact hpos
  · exact fun h => (increasesAt_of_hasDerivAt (hderiv _ hy) h).comp hm hc

end Arc

end CobordismLow.DimensionOne
