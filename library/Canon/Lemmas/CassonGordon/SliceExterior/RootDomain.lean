/-
The roots of a function over a compact subset of four-space.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Roots over a compact set

Let `K` be a compact subset of `ℝ⁴` and `G` a function with no zero on `K`.  The pairs of a point
of `K` and an `n`-th root of `G` there form a compact space over `K`, in bijection with the `n`-th
roots of the phase of `G` on `K`.

## Main definitions and results

* `Knot.CassonGordon.rootDomain`, `Knot.CassonGordon.domainProj`: the space and the projection.
* `Knot.CassonGordon.domainPhase`, `Knot.CassonGordon.rootPhase`: the phases of `G` and of the
  root, with `Knot.CassonGordon.bijective_domainProj_rootPhase`.
* `Knot.CassonGordon.isCompact_rootDomain`: compactness.
-/

open Set Metric Topology Function

noncomputable section

namespace Knot.CassonGordon

variable (K : Set (EuclideanSpace ℝ (Fin 4))) (G : EuclideanSpace ℝ (Fin 4) → ℂ) (n : ℕ)

/-- The points of `K` with an `n`-th root of `G`. -/
def rootDomain : Set (EuclideanSpace ℝ (Fin 4) × ℂ) := {q | q.1 ∈ K ∧ q.2 ^ n = G q.1}

/-- The projection to `K`. -/
def domainProj : C(rootDomain K G n, K) :=
  ⟨fun q => ⟨q.1.1, q.2.1⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

variable {K G n} (hG : Continuous G) (hG0 : ∀ x ∈ K, G x ≠ 0)

/-- The phase of `G` on `K`. -/
def domainPhase : C(K, Circle) :=
  ⟨fun x => ⟨G x.1 / (‖G x.1‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hG0 x.1 x.2])⟩,
    ((hG.comp continuous_subtype_val).div₀
      (Complex.continuous_ofReal.comp (hG.comp continuous_subtype_val).norm)
      fun x => by simp [hG0 x.1 x.2]).subtype_mk _⟩

variable [NeZero n]

include hG0 in
/-- The roots do not vanish. -/
theorem snd_ne_zero (q : rootDomain K G n) : q.1.2 ≠ 0 := fun h =>
  hG0 q.1.1 q.2.1 (by rw [← q.2.2, h, zero_pow (NeZero.ne n)])

/-- The phase of the root. -/
def rootPhase : C(rootDomain K G n, Circle) :=
  ⟨fun q => ⟨q.1.2 / (‖q.1.2‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [snd_ne_zero hG0 q])⟩,
    ((continuous_snd.comp continuous_subtype_val).div₀
      (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_subtype_val).norm)
      fun q => by simp [snd_ne_zero hG0 q]).subtype_mk _⟩

/-- The power of the phase of the root is the phase of `G`. -/
theorem rootPhase_pow (q : rootDomain K G n) :
    rootPhase hG0 q ^ n = domainPhase hG hG0 (domainProj K G n q) := by
  refine Subtype.ext ?_
  show (q.1.2 / (‖q.1.2‖ : ℂ)) ^ n = G q.1.1 / (‖G q.1.1‖ : ℂ)
  rw [div_pow, ← Complex.ofReal_pow, ← norm_pow, q.2.2]

/-- **The roots are the cover by the roots of the phase.** -/
theorem bijective_domainProj_rootPhase :
    Bijective fun q : rootDomain K G n =>
      (⟨(domainProj K G n q, rootPhase hG0 q), rootPhase_pow hG hG0 q⟩ :
        {x : K × Circle // x.2 ^ n = domainPhase hG hG0 x.1}) := by
  constructor
  · intro q q' h
    have h1 : q.1.1 = q'.1.1 := congrArg (fun x => (x.1.1 : EuclideanSpace ℝ (Fin 4))) h
    have h2 : q.1.2 / (‖q.1.2‖ : ℂ) = q'.1.2 / (‖q'.1.2‖ : ℂ) :=
      congrArg (fun x => (x.1.2 : ℂ)) h
    have h3 : ‖q.1.2‖ = ‖q'.1.2‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
      (NeZero.ne n)).1 (by rw [← norm_pow, ← norm_pow, q.2.2, q'.2.2, h1])
    rw [h3] at h2
    exact Subtype.ext (Prod.ext h1
      ((div_left_inj' (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (snd_ne_zero hG0 q')))).1 h2))
  · rintro ⟨⟨x, v⟩, hv⟩
    have hpos : 0 < ‖G x.1‖ := norm_pos_iff.2 (hG0 x.1 x.2)
    set s : ℝ := ‖G x.1‖ ^ ((n : ℝ)⁻¹) with hs
    have hs0 : 0 < s := Real.rpow_pos_of_pos hpos _
    have hsn : s ^ n = ‖G x.1‖ := Real.rpow_inv_natCast_pow hpos.le (NeZero.ne n)
    have hv' : (v : ℂ) ^ n = G x.1 / (‖G x.1‖ : ℂ) := congrArg Subtype.val hv
    refine ⟨⟨(x.1, (s : ℂ) * v), x.2, ?_⟩, Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
    · show ((s : ℂ) * v) ^ n = G x.1
      rw [mul_pow, hv', ← Complex.ofReal_pow, hsn,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]
    · show (s : ℂ) * v / (‖(s : ℂ) * v‖ : ℂ) = v
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs0.le,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hs0.ne')]

include hG in
/-- The roots over a compact set form a compact set. -/
theorem isCompact_rootDomain (hK : IsCompact K) : IsCompact (rootDomain K G n) := by
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  refine (hK.prod (isCompact_closedBall (0 : ℂ) (max 1 b))).of_isClosed_subset
    ((hK.isClosed.preimage continuous_fst).inter
      (isClosed_eq (continuous_snd.pow n) (hG.comp continuous_fst))) fun q hq => ?_
  refine ⟨hq.1, mem_closedBall_zero_iff.2 ?_⟩
  rcases le_total ‖q.2‖ 1 with h | h
  · exact h.trans (le_max_left _ _)
  · refine le_trans (le_self_pow₀ h (NeZero.ne n)) (le_trans ?_ (le_max_right _ _))
    rw [← norm_pow, hq.2]
    exact hb _ hq.1

end Knot.CassonGordon

end
