/-
The angles at which a knot carried by a flow crosses the middle surface.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Crossing angles of a carried knot

The angle of a point of the upper arc of a carried knot increases along the flow, so the arc
crosses the middle surface at one angle, below it before and above it afterwards. Mirrored, the
same holds of the lower arc.

## Main results

* `HeegaardFlow.MiddleSurface.exists_angle_upperFoot`: the angle on the upper arc;
* `HeegaardFlow.MiddleSurface.exists_angles_of_carriesKnot`: the angles on both arcs.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : ClosedOrientedManifold 3}

/-- Run through backwards a carried curve is still carried. -/
theorem LinearZeroFlow.CarriesKnot.mirror {H : LinearZeroFlow M} {K : Circle → M.carrier}
    (h : H.CarriesKnot K) : H.CarriesKnot fun z => K z⁻¹ := by
  have hm : (-1 : Circle)⁻¹ = -1 := Circle.ext (by simp)
  refine ⟨h.continuous.comp continuous_inv, h.injective.comp inv_injective, ?_, ?_, fun t z => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · simpa using h.source_mem
  · simpa [hm] using h.sink_mem
  · obtain ⟨w, hw⟩ := h.flow_mem t z⁻¹
    exact ⟨w⁻¹, by simpa using hw⟩
  · rw [inv_one]
    exact h.tendsto_atBot z⁻¹ fun e => hz (by rw [← inv_inv z, e, hm])
  · simp only [hm]
    exact h.tendsto_atTop z⁻¹ fun e => hz (inv_eq_one.1 e)

namespace HeegaardFlow.MiddleSurface

variable {H : HeegaardFlow M} (m : H.MiddleSurface) {K : Circle → M.carrier}
  (h : H.toLinearZeroFlow.CarriesKnot K)
include h

/-- The upper arc crosses the middle surface at one angle, below it up to this angle and above
it from there on. -/
theorem exists_angle_upperFoot :
    ∃ t ∈ Ioo 0 π, K (Circle.exp t) = m.collar (m.upperFoot K, 0) ∧ ∀ θ ∈ Icc (0 : ℝ) π,
      (K (Circle.exp θ) ∈ m.sideBelow 0 ↔ θ ≤ t) ∧
        (K (Circle.exp θ) ∈ m.reverse.sideBelow 0 ↔ t ≤ θ) := by
  have hq : 0 < (Circle.exp (π / 2) : ℂ).im := by simp [Circle.coe_exp]
  have hne1 : Circle.exp (π / 2) ≠ 1 := fun e => by simp [e] at hq
  have hne2 : Circle.exp (π / 2) ≠ -1 := fun e => by simp [e] at hq
  have hi := m.mem_range_collar h hne1 hne2
  have horb : ∀ σ, m.collar (m.upperFoot K, σ) ∈ K '' {w | 0 < (w : ℂ).im} := fun σ => by
    rw [← h.range_flow_eq hq]
    obtain ⟨⟨y, c⟩, e⟩ := hi
    refine ⟨σ - c, ?_⟩
    have hy : m.upperFoot K = y := by rw [upperFoot, foot, ← e, coords_collar]
    change H.flow _ (K (Circle.exp (π / 2))) = _
    rw [← e, m.flow_collar, sub_add_cancel, hy]
  choose γ hγim hγ using horb
  set A : ℝ → ℝ := fun σ => Complex.arg (γ σ)
  have hA : ∀ σ, K (Circle.exp (A σ)) = m.collar (m.upperFoot K, σ) := fun σ => by
    rw [Circle.exp_arg, hγ]
  have hAmem : ∀ σ, A σ ∈ Ioo 0 π := fun σ => by
    have h0 : A σ ≠ 0 := fun e => (hγim σ).ne' (Complex.arg_eq_zero_iff.1 e).2
    have hp : A σ ≠ π := fun e => (hγim σ).ne' (Complex.arg_eq_pi_iff.1 e).2
    exact ⟨(Complex.arg_nonneg_iff.2 (hγim σ).le).lt_of_ne' h0,
      (Complex.arg_le_pi _).lt_of_ne hp⟩
  have hAc : Continuous A := by
    have hγc : Continuous γ :=
      (h.continuous.isClosedEmbedding h.injective).isEmbedding.continuous_iff.2
      (by
        rw [show K ∘ γ = fun σ => m.collar (m.upperFoot K, σ) from funext hγ]
        exact m.isLocalDiffeomorph.contMDiff.continuous.comp
          (continuous_const.prodMk continuous_id))
    exact continuous_iff_continuousAt.2 fun σ =>
      ContinuousAt.comp (g := Complex.arg) (f := fun σ => (γ σ : ℂ))
        (Complex.continuousAt_arg (Or.inr (hγim σ).ne'))
        (continuous_subtype_val.comp hγc).continuousAt
  have hAinj : Injective A := fun σ σ' e =>
    congrArg Prod.snd (m.injective ((hA σ).symm.trans
      ((congrArg (K ∘ Circle.exp) e).trans (hA σ'))))
  have hmono : StrictMono A := by
    refine (hAc.strictMono_of_inj hAinj).resolve_right fun hanti => ?_
    have hclosed : IsClosed ((fun θ => K (Circle.exp θ)) '' Icc (A 0) π) :=
      (isCompact_Icc.image (h.continuous.comp Circle.exp.continuous)).isClosed
    have hlim := (m.mem_comingFrom_of_eq_foot h (Or.inl rfl)).1
    obtain ⟨θ, hθ, e⟩ := hclosed.mem_of_tendsto hlim ((eventually_le_atBot 0).mono fun σ hσ =>
      ⟨A σ, ⟨hanti.antitone hσ, (hAmem σ).2.le⟩, hA σ⟩)
    have h0 : Circle.exp θ = Circle.exp 0 := (h.injective e).trans Circle.exp_zero.symm
    have := Circle.exp_injOn_Ioc (a := -π) (b := π) (by linarith) ?_ ?_ h0
    · linarith [(hAmem 0).1, hθ.1]
    · exact ⟨by linarith [(hAmem 0).1, hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨A 0, hAmem 0, hA 0, fun θ hθ => ?_⟩
  rcases hθ.1.eq_or_lt with rfl | hθ0
  · have hsrc : K (Circle.exp 0) = H.source := by
      rw [Circle.exp_zero]; exact H.mem_zeros_zero_iff.1 h.source_mem
    rw [hsrc]
    refine ⟨iff_of_true (m.source_mem_sideBelow 0) (hAmem 0).1.le,
      iff_of_false (fun h' => ?_) (hAmem 0).1.not_ge⟩
    exact m.source_notMem_range_collar (image_subset_range _ _
      ((m.sideBelow_inter_reverse 0).le ⟨m.source_mem_sideBelow 0, by rwa [neg_zero]⟩))
  rcases hθ.2.eq_or_lt with rfl | hθπ
  · have hsink : K (Circle.exp π) = H.reverse.source := by
      rw [show Circle.exp π = -1 from Circle.ext (by simp [Circle.coe_exp])]
      exact H.reverse.mem_zeros_zero_iff.1
        ((H.toLinearZeroFlow.reverse_zeros (show 0 ≤ 3 by omega)).symm ▸ h.sink_mem)
    rw [hsink]
    refine ⟨iff_of_false (fun h' => ?_) (hAmem 0).2.not_ge,
      iff_of_true (m.reverse.source_mem_sideBelow 0) (hAmem 0).2.le⟩
    refine m.reverse.source_notMem_range_collar ?_
    obtain ⟨⟨p, s⟩, hps, e⟩ := (m.sideBelow_inter_reverse 0).le
      ⟨h', by rw [neg_zero]; exact m.reverse.source_mem_sideBelow 0⟩
    exact ⟨(p, -s), by rw [m.reverse_collar, neg_neg]; exact e⟩
  have him : 0 < (Circle.exp θ : ℂ).im := by
    simpa [Circle.coe_exp] using Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hne : Circle.exp θ ≠ 1 ∧ Circle.exp θ ≠ -1 :=
    ⟨fun e => by simp [e] at him, fun e => by simp [e] at him⟩
  obtain ⟨⟨y, σ⟩, hσ⟩ := m.mem_range_collar h hne.1 hne.2
  obtain rfl : y = m.upperFoot K := by
    rw [← m.foot_eq_upperFoot h him, foot, ← hσ, coords_collar]
  replace hσ := hσ.symm
  have hθA : θ = A σ := Circle.exp_injOn_Ioc (a := -π) (b := π) (by linarith)
    ⟨by linarith [Real.pi_pos], by linarith⟩
    ⟨by linarith [(hAmem σ).1, Real.pi_pos], by linarith [(hAmem σ).2]⟩
    (h.injective (hσ.trans (hA σ).symm))
  rw [hσ, hθA, hmono.le_iff_le, hmono.le_iff_le, m.collar_mem_sideBelow_iff,
    show m.collar (m.upperFoot K, σ) = m.reverse.collar (m.upperFoot K, -σ) by
      rw [m.reverse_collar, neg_neg], m.reverse.collar_mem_sideBelow_iff, neg_nonpos]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- A carried knot crosses the middle surface upwards at one angle on the upper arc and downwards
at one on the lower arc, and runs below it between these angles. -/
theorem exists_angles_of_carriesKnot :
    ∃ s t : ℝ, s ∈ Ioo (-π) 0 ∧ t ∈ Ioo 0 π ∧
      K (Circle.exp s) = m.collar (m.lowerFoot K, 0) ∧
      K (Circle.exp t) = m.collar (m.upperFoot K, 0) ∧
      (fun θ => K (Circle.exp θ)) '' Icc s t = range K ∩ m.sideBelow 0 ∧
      (fun θ => K (Circle.exp θ)) '' Icc t (s + 2 * π) = range K ∩ m.reverse.sideBelow 0 := by
  obtain ⟨t, ht, hKt, hup⟩ := m.exists_angle_upperFoot h
  obtain ⟨t', ht', hKt', hlow⟩ := m.exists_angle_upperFoot h.mirror
  have hfoot : m.upperFoot (fun z => K z⁻¹) = m.lowerFoot K := by
    simp [upperFoot, lowerFoot, Circle.exp_neg]
  rw [hfoot, ← Circle.exp_neg] at hKt'
  have hlow' : ∀ θ ∈ Icc (-π) 0,
      (K (Circle.exp θ) ∈ m.sideBelow 0 ↔ -t' ≤ θ) ∧
        (K (Circle.exp θ) ∈ m.reverse.sideBelow 0 ↔ θ ≤ -t') := fun θ hθ => by
    have := hlow (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    simp only [Circle.exp_neg, inv_inv] at this
    rwa [neg_le, le_neg] at this
  have hper : ∀ θ : ℝ, Circle.exp (θ + 2 * π) = Circle.exp θ := Circle.periodic_exp
  refine ⟨-t', t, ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, ht, hKt', hKt, ?_, ?_⟩
  all_goals refine subset_antisymm ?_ ?_
  · rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    rcases le_total θ 0 with h0 | h0
    · exact (hlow' θ ⟨by linarith [hθ.1, ht'.2], h0⟩).1.2 hθ.1
    · exact (hup θ ⟨h0, by linarith [hθ.2, ht.2]⟩).1.2 hθ.2
  · rintro _ ⟨⟨z, rfl⟩, hz⟩
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioc (-π) π, Circle.exp θ = z :=
      ⟨_, ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, Circle.exp_arg z⟩
    rcases le_total θ 0 with h0 | h0
    · exact ⟨θ, ⟨(hlow' θ ⟨hθ.1.le, h0⟩).1.1 hz, h0.trans ht.1.le⟩, rfl⟩
    · exact ⟨θ, ⟨by linarith [ht'.1], (hup θ ⟨h0, hθ.2⟩).1.1 hz⟩, rfl⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    rcases le_total θ π with h0 | h0
    · exact (hup θ ⟨by linarith [hθ.1, ht.1], h0⟩).2.2 hθ.1
    · have := (hlow' (θ - 2 * π) ⟨by linarith, by linarith [hθ.2, ht'.1]⟩).2.2
        (by linarith [hθ.2])
      rwa [← hper, sub_add_cancel] at this
  · rintro _ ⟨⟨z, rfl⟩, hz⟩
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioc (-π) π, Circle.exp θ = z :=
      ⟨_, ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, Circle.exp_arg z⟩
    rcases le_or_gt θ 0 with h0 | h0
    · exact ⟨θ + 2 * π, ⟨by linarith [ht.2, hθ.1, Real.pi_pos],
        by linarith [(hlow' θ ⟨hθ.1.le, h0⟩).2.1 hz]⟩, congrArg K (hper θ)⟩
    · exact ⟨θ, ⟨(hup θ ⟨h0.le, hθ.2⟩).2.1 hz, by linarith [hθ.2, ht'.2]⟩, rfl⟩

end HeegaardFlow.MiddleSurface

end Canon

end
