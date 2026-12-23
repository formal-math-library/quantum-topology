/-
Finite kernels and closed ranges from an estimate for seminorms.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.Compact
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Seminorm

/-!
# An estimate for seminorms on smooth sections

Let `p` and `q` be seminorms on `X`, the bounded sets of `p` being precompact for `q`, let `r` be
one on `Y`, and let `D : X → Y` satisfy `p x ≤ C (r (D x) + q x)`.  In the completions `D` is
semi-Fredholm; back on the spaces themselves, the kernel is finite dimensional when `p` is
definite on it, and a Cauchy sequence of images is the image, up to a null sequence, of a Cauchy
sequence.

## Main definitions

* `EllipticFredholm.SeminormSpace`: a module with the topology of a seminorm.

## Main results

* `EllipticFredholm.finiteDimensional_ker_of_seminorm`: the kernel.
* `EllipticFredholm.exists_cauchy_preimage_of_seminorm`: the closed range.
-/

open Filter Topology UniformSpace

noncomputable section

namespace EllipticFredholm

variable {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]

/-- The module `X` with the topology of the seminorm `p`. -/
def SeminormSpace (_p : Seminorm 𝕜 X) : Type _ := X

instance (p : Seminorm 𝕜 X) : AddCommGroup (SeminormSpace p) := inferInstanceAs (AddCommGroup X)

instance (p : Seminorm 𝕜 X) : Module 𝕜 (SeminormSpace p) := inferInstanceAs (Module 𝕜 X)

instance (p : Seminorm 𝕜 X) : SeminormedAddCommGroup (SeminormSpace p) :=
  AddGroupSeminorm.toSeminormedAddCommGroup (E := SeminormSpace p)
    { toFun := p
      map_zero' := map_zero p
      add_le' := map_add_le_add p
      neg' := map_neg_eq_map p }

instance (p : Seminorm 𝕜 X) : NormedSpace 𝕜 (SeminormSpace p) where
  norm_smul_le a x := (map_smul_eq_mul p a x).le

/-- The map of a module into the completion for a seminorm. -/
def toCompletion (p : Seminorm 𝕜 X) : X →ₗ[𝕜] Completion (SeminormSpace p) :=
  (Completion.toComplₗᵢ (𝕜 := 𝕜) (E := SeminormSpace p)).toLinearMap

/-- The norm in the completion is the seminorm. -/
theorem norm_toCompletion (p : Seminorm 𝕜 X) (x : X) : ‖toCompletion p x‖ = p x :=
  Completion.norm_coe (E := SeminormSpace p) x

/-- The image in the completion is dense. -/
theorem denseRange_toCompletion (p : Seminorm 𝕜 X) : DenseRange (toCompletion p) :=
  Completion.denseRange_coe (α := SeminormSpace p)

/-- Sequences are Cauchy for a seminorm exactly when they are in the completion. -/
theorem cauchySeq_toCompletion_iff (p : Seminorm 𝕜 X) (s : ℕ → X) :
    CauchySeq (fun j => toCompletion p (s j)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, p (s a - s b) ≤ ε := by
  simp only [Metric.cauchySeq_iff, dist_eq_norm, ← map_sub, norm_toCompletion]
  refine ⟨fun h ε hε => (h ε hε).imp fun N hN a ha b hb => (hN a ha b hb).le, fun h ε hε => ?_⟩
  exact (h (ε / 2) (half_pos hε)).imp fun N hN a ha b hb =>
    (hN a ha b hb).trans_lt (half_lt_self hε)

variable {D : X →ₗ[𝕜] Y} {p q : Seminorm 𝕜 X} {r : Seminorm 𝕜 Y} {C₁ C₂ C : ℝ}

/-- The extension to the completions is semi-Fredholm. -/
theorem semiFredholm_extend (hD : ∀ x, r (D x) ≤ C₁ * p x) (hq : ∀ x, q x ≤ C₂ * p x)
    (h : ∀ x, p x ≤ C * (r (D x) + q x))
    (hcomp : ∀ s : ℕ → X, (∀ j, p (s j) ≤ 2) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, q (s (φ a) - s (φ b)) ≤ ε) :
    ∃ T : Completion (SeminormSpace p) →L[𝕜] Completion (SeminormSpace r),
      (∀ x, T (toCompletion p x) = toCompletion r (D x)) ∧ FiniteDimensional 𝕜 T.ker ∧
        IsClosed (T.range : Set (Completion (SeminormSpace r))) := by
  have hd : DenseRange (toCompletion p) := denseRange_toCompletion p
  have hD' : ∀ x, ‖(toCompletion r ∘ₗ D) x‖ ≤ C₁ * ‖toCompletion p x‖ := fun x => by
    simpa [norm_toCompletion] using hD x
  have hq' : ∀ x, ‖toCompletion q x‖ ≤ C₂ * ‖toCompletion p x‖ := fun x => by
    simpa [norm_toCompletion] using hq x
  set T := (toCompletion r ∘ₗ D).extendOfNorm (toCompletion p)
  set K := (toCompletion q).extendOfNorm (toCompletion p)
  have hT : ∀ x, T (toCompletion p x) = toCompletion r (D x) :=
    LinearMap.extendOfNorm_eq hd ⟨C₁, hD'⟩
  have hK : ∀ x, K (toCompletion p x) = toCompletion q x :=
    LinearMap.extendOfNorm_eq hd ⟨C₂, hq'⟩
  have hcK : IsCompactOperator K := isCompactOperator_of_denseRange K hd fun s hs => by
    obtain ⟨φ, hφ, hc⟩ := hcomp s fun j => by simpa [norm_toCompletion] using hs j
    exact ⟨φ, hφ, by simpa only [hK] using (cauchySeq_toCompletion_iff q _).2 hc⟩
  have hest := norm_le_of_denseRange T K hd (C := C) fun x => by
    simpa [hT, hK, norm_toCompletion] using h x
  exact ⟨T, hT, FloerAnalysis.semiFredholm_of_norm_le T K hcK hest⟩

/-- The kernel is finite dimensional when `p` is definite on it. -/
theorem finiteDimensional_ker_of_seminorm (hD : ∀ x, r (D x) ≤ C₁ * p x)
    (hq : ∀ x, q x ≤ C₂ * p x) (h : ∀ x, p x ≤ C * (r (D x) + q x))
    (hcomp : ∀ s : ℕ → X, (∀ j, p (s j) ≤ 2) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, q (s (φ a) - s (φ b)) ≤ ε)
    (hdef : ∀ x, D x = 0 → p x = 0 → x = 0) : FiniteDimensional 𝕜 (LinearMap.ker D) := by
  obtain ⟨T, hT, hfin, -⟩ := semiFredholm_extend hD hq h hcomp
  refine Module.Finite.of_injective
    (((toCompletion p).comp (LinearMap.ker D).subtype).codRestrict T.ker fun x => ?_) ?_
  · show T (toCompletion p x.1) = 0
    rw [hT, show D x.1 = 0 from x.2, map_zero]
  · refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (hdef _ x.2 ?_)
    have h0 : toCompletion p x.1 = 0 := congrArg Subtype.val hx
    rw [← norm_toCompletion, h0, norm_zero]

/-- A Cauchy sequence of images is, up to a null sequence, the image of a Cauchy sequence. -/
theorem exists_cauchy_preimage_of_seminorm (hD : ∀ x, r (D x) ≤ C₁ * p x)
    (hq : ∀ x, q x ≤ C₂ * p x) (h : ∀ x, p x ≤ C * (r (D x) + q x))
    (hcomp : ∀ s : ℕ → X, (∀ j, p (s j) ≤ 2) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, q (s (φ a) - s (φ b)) ≤ ε)
    {s : ℕ → X} (hs : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, r (D (s a) - D (s b)) ≤ ε) :
    ∃ s' : ℕ → X, (∀ ε : ℝ, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, p (s' a - s' b) ≤ ε) ∧
      Tendsto (fun j => r (D (s' j) - D (s j))) atTop (𝓝 0) := by
  obtain ⟨T, hT, -, hcl⟩ := semiFredholm_extend hD hq h hcomp
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ((cauchySeq_toCompletion_iff r _).2 hs)
  obtain ⟨x, rfl⟩ : y ∈ T.range := hcl.mem_of_tendsto hy
    (Eventually.of_forall fun j => ⟨toCompletion p (s j), hT _⟩)
  choose s' hs' using fun j : ℕ => (denseRange_toCompletion p).exists_dist_lt x
    (Nat.one_div_pos_of_nat (α := ℝ) (n := j))
  have hx : Tendsto (fun j => toCompletion p (s' j)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun j => by rw [dist_comm]; exact (hs' j).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨s', (cauchySeq_toCompletion_iff p s').1 hx.cauchySeq, ?_⟩
  have hsub : Tendsto (fun j => ‖T (toCompletion p (s' j)) - toCompletion r (D (s j))‖) atTop
      (𝓝 0) := by
    simpa using (((T.continuous.tendsto x).comp hx).sub hy).norm
  simpa [hT, ← map_sub, norm_toCompletion] using hsub

end EllipticFredholm
