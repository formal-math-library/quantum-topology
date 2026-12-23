/-
Bands homotopic to the closed curve of a null pair.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Pieces
import Canon.Bridge.Proofs.Waldhausen.Returns
import Canon.Lemmas.Manifold3.Sweep.SpansIn

/-!
# The closed curve of a null pair

Two paths that make a closed curve bounding a singular disc do so when both are reversed.  A band
whose core is homotopic in the set, as a periodic map, to that closed curve is null in the set.

## Main results

* `WaldhausenSphere.IsNullPair.congr`, `WaldhausenSphere.IsNullPair.reverse`.
* `WaldhausenSphere.Band.isNullIn_of_periodicHomotopic`.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] {A : Set N} {γ β γ' β' : ℝ → N}

/-- Only the values on the unit interval matter. -/
theorem IsNullPair.congr (hn : IsNullPair A γ β) (hγ : EqOn γ γ' (Icc 0 1))
    (hβ : EqOn β β' (Icc 0 1)) : IsNullPair A γ' β' := by
  obtain ⟨F, hF, hFA, hFe⟩ := hn
  exact ⟨F, hF, hFA, fun s hs => ⟨(hFe s hs).1.trans (hγ hs), (hFe s hs).2.trans (hβ hs)⟩⟩

/-- Both paths may be run backwards. -/
theorem IsNullPair.reverse (hn : IsNullPair A γ β) :
    IsNullPair A (fun s => γ (1 - s)) fun s => β (1 - s) := by
  obtain ⟨F, hF, hFA, hFe⟩ := hn
  have hball : MapsTo (fun z : ℂ => -(starRingEnd ℂ) z) (closedBall 0 1) (closedBall 0 1) :=
    fun z hz => by simpa using hz
  refine ⟨fun z => F (-(starRingEnd ℂ) z),
    hF.comp Complex.continuous_conj.neg.continuousOn hball, hFA.comp hball, fun s hs => ?_⟩
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  constructor
  · show F _ = γ (1 - s)
    rw [← (hFe _ hs').1]
    congr 1
    rw [← Complex.exp_conj, show (((1 - s) * π : ℝ) : ℂ) * Complex.I =
      (π : ℂ) * Complex.I + (starRingEnd ℂ) (((s * π : ℝ) : ℂ) * Complex.I) by
        simp
        ring, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  · show F _ = β (1 - s)
    rw [← (hFe _ hs').2]
    congr 1
    rw [← Complex.exp_conj, show (((π + (1 - s) * π : ℝ)) : ℂ) * Complex.I =
      2 * (π : ℂ) * Complex.I + ((π : ℂ) * Complex.I +
        (starRingEnd ℂ) (((π + s * π : ℝ) : ℂ) * Complex.I)) by
        simp
        ring, Complex.exp_add, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I,
      one_mul, neg_one_mul]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- A band with core homotopic in a set to the closed curve of a pair that is null there, the
second path run first, is null there. -/
theorem Band.isNullIn_of_periodicHomotopic (l : Band h) (hn : IsNullPair A γ β)
    (hH : PeriodicHomotopic A (fun t => l.strip (0, t))
      fun t => if Int.fract t ≤ 1 / 2 then β (2 * Int.fract t) else γ (2 * Int.fract t - 1)) :
    l.IsNullIn A := by
  obtain ⟨F, hF, hFA, hFe⟩ := hn
  obtain ⟨H, hH, hper, hHA, h0, h1⟩ := hH
  have hG : ∀ t, H (1, t) = F (-(Circle.exp (2 * π * t) : ℂ)) := fun t => by
    set f := Int.fract t with hf
    have hexp : (Circle.exp (2 * π * t) : ℂ) = Complex.exp (((2 * π * f : ℝ) : ℂ) * Complex.I) := by
      rw [Circle.coe_exp]
      conv_lhs => rw [← Int.fract_add_floor t, ← hf]
      push_cast
      rw [show 2 * (π : ℂ) * ((f : ℂ) + (⌊t⌋ : ℂ)) * Complex.I =
        2 * (π : ℂ) * (f : ℂ) * Complex.I + (⌊t⌋ : ℂ) * (2 * (π : ℂ) * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [h1, ← hf, hexp]
    split_ifs with hle
    · rw [← (hFe (2 * f) ⟨by linarith [Int.fract_nonneg t], by linarith⟩).2]
      congr 1
      rw [show (((π + 2 * f * π : ℝ)) : ℂ) * Complex.I =
        (π : ℂ) * Complex.I + ((2 * π * f : ℝ) : ℂ) * Complex.I by
          push_cast
          ring, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
    · rw [← (hFe (2 * f - 1) ⟨by linarith [not_le.1 hle],
        by linarith [Int.fract_lt_one t]⟩).1]
      congr 1
      rw [show (((2 * f - 1) * π : ℝ) : ℂ) * Complex.I =
        ((2 * π * f : ℝ) : ℂ) * Complex.I - (π : ℂ) * Complex.I by
          push_cast
          ring, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  set K : ℝ × Circle → N := fun p => H (p.1, Complex.arg p.2 / (2 * π))
  have hq : IsOpenQuotientMap (Prod.map id fun t => Circle.exp (2 * π * t) :
      ℝ × ℝ → ℝ × Circle) := by
    refine IsOpenQuotientMap.id.prodMap ?_
    refine (IsOpenQuotientMap.mk (fun z => ⟨_, Circle.exp_arg z⟩) Circle.exp.continuous
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).comp
      (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenQuotientMap
  have hKq : ∀ s t, K (s, Circle.exp (2 * π * t)) = H (s, t) := fun s t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * t)))
    have hp : Function.Periodic (fun u => H (s, u)) 1 := hper s
    show H (s, _) = H (s, t)
    rw [hm, show (2 * π * t + m * (2 * π)) / (2 * π) = t + m by field_simp]
    exact hp.int_mul m t |> fun e => by simpa using e
  have hK : Continuous K := by
    rw [← hq.continuous_comp_iff]
    exact hH.congr fun p => (hKq p.1 p.2).symm
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → (Circle.exp (2 * π * (Complex.arg z / (2 * π))) : ℂ) = z :=
    fun z hz => by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz, Complex.ofReal_one, one_mul, ← Circle.coe_exp] at this
  refine Manifold3.Sweep.SpansIn.of_homotopy (u := fun z => F (-z)) (v := l.toFun)
    (H := fun p : ℝ × ℂ => H (1 - p.1, Complex.arg p.2 / (2 * π))) ?_ ?_ (fun p _ => hHA _)
    (fun z hz => ?_) fun z hz => ?_
  · exact ⟨fun z => F (-z), hF.comp continuous_neg.continuousOn fun z hz => by simpa using hz,
      fun z hz => hFA (by simpa using hz), fun _ _ => rfl⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hK.comp (((continuous_const.sub (continuous_fst.comp continuous_subtype_val))).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk
        fun p : ↥(Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) =>
          Submonoid.unitSphere (𝕜 := ℂ) |>.mem_carrier.1 p.2.2))
  · rw [mem_sphere_zero_iff_norm] at hz
    simp only [sub_zero, hG, hcirc z hz]
  · rw [mem_sphere_zero_iff_norm] at hz
    simp only [sub_self, h0, strip_zero, hcirc z hz]

end WaldhausenSphere
