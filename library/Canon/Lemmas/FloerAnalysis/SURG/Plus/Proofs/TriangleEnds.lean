/-
The weighted triangle inputs at truncated variables from the ends of each multiplicity.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LevelBridge

/-!
# The triangles of bounded multiplicity at the basepoint

At the value `X` in `F₂[X]/(X ^ (N + 1))` of one point the weight of an exponent above `N`
vanishes.  So when the discs and triangles are nowhere negative at the point and those of each
multiplicity are finitely many, finitely many have a non-zero weight, and the ends of each
multiplicity are the inputs of the weighted identities at every truncation.  This is the converse
of `FloerAnalysis.Weighted.TriangleEnds.levelEnds`.

## Main results

* `FloerAnalysis.Weighted.weight_truncValue_eq_zero`: the truncated variable.
* `FloerAnalysis.Weighted.finite_support_weight_truncValue`: finitely many weights.
* `FloerAnalysis.MinusTriangle.LevelEnds.weightedTriangleEnds`: the inputs.
-/

open scoped Manifold ContDiff Polynomial
open Function Set HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis

open Degeneration (exponentOf exponentOf_eq)

namespace Weighted

/-- The weight of an exponent above `N` at the truncated variable is zero. -/
theorem weight_truncValue_eq_zero {N : ℕ} {e : Fin 1 →₀ ℕ} (h : N < e 0) :
    weight (truncValue N) e = 0 := by
  rw [weight, Fin.prod_univ_one, truncValue, ← AdjoinRoot.mk_X, ← map_pow,
    AdjoinRoot.mk_eq_zero]
  exact pow_dvd_pow _ h

/-- Finitely many points of each multiplicity, none of them negative, leave finitely many
non-zero weights at every truncation. -/
theorem finite_support_weight_truncValue {T : Type*} {P : T → ℤ → Prop} (hu : ∀ t, ∃! k, P t k)
    (h0 : ∀ t k, P t k → 0 ≤ k) (hfin : ∀ k, Finite {t // P t k}) (N : ℕ) :
    (support fun t => weight (truncValue N) (exponentOf fun _ => P t)).Finite := by
  refine ((Finset.Icc (0 : ℤ) N).finite_toSet.biUnion fun k _ =>
    finite_coe_iff.1 (hfin k)).subset fun t ht => ?_
  obtain ⟨k, hk, hku⟩ := hu t
  refine mem_biUnion (x := k) (Finset.mem_Icc.2 ⟨h0 t k hk, not_lt.1 fun hlt => ht ?_⟩) hk
  refine weight_truncValue_eq_zero ?_
  rw [exponentOf_eq (n := fun _ => k) fun _ r => ⟨hku r, fun e => e ▸ hk⟩]
  omega

end Weighted

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {p : S}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

open Weighted in
/-- **The ends of each multiplicity are the weighted inputs at every truncation.** -/
theorem MinusTriangle.LevelEnds.weightedTriangleEnds
    (h : MinusTriangle.LevelEnds α β γ p Jab Jbc Jac K) (N : ℕ) :
    Weighted.TriangleEnds (truncValue N) α β γ (fun _ => p) Jab Jbc Jac K where
  off _ k := h.off k
  finite_ab x x' := finite_support_weight_truncValue (T := Degeneration.Disc α β Jab x x')
    (P := fun t => IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1)
    (fun t => Degeneration.existsUnique_mult t.1.1
      (mem_offCurves_of_notMem (fun k => (h.off k).1) fun k => (h.off k).2.1))
    (h.nonneg_ab x x') (h.finite_ab x x') N
  finite_bc y y' := finite_support_weight_truncValue (T := Degeneration.Disc β γ Jbc y y')
    (P := fun t => IsClassMultiplicity (range ∘ β) (range ∘ γ) p t.1.1)
    (fun t => Degeneration.existsUnique_mult t.1.1
      (mem_offCurves_of_notMem (fun k => (h.off k).2.1) fun k => (h.off k).2.2))
    (h.nonneg_bc y y') (h.finite_bc y y') N
  finite_ac v v' := finite_support_weight_truncValue (T := Degeneration.Disc α γ Jac v v')
    (P := fun t => IsClassMultiplicity (range ∘ α) (range ∘ γ) p t.1.1)
    (fun t => Degeneration.existsUnique_mult t.1.1
      (mem_offCurves_of_notMem (fun k => (h.off k).1) fun k => (h.off k).2.2))
    (h.nonneg_ac v v') (h.finite_ac v v') N
  finite x y v := finite_support_weight_truncValue (T := Weighted.Triangle α β γ K x y v)
    (P := fun t => IsTriangleMultiplicity p t.1.1)
    (fun t => existsUnique_isTriangleMultiplicity (fun k => (h.off k).1) (fun k => (h.off k).2.1)
      (fun k => (h.off k).2.2) t.1.1)
    (h.nonneg x y v) (h.finite x y v) N
  nonneg_ab x x' t _ := h.nonneg_ab x x' t
  nonneg_bc y y' t _ := h.nonneg_bc y y' t
  nonneg_ac v v' t _ := h.nonneg_ac v v' t
  nonneg x y v t _ := h.nonneg x y v t
  even x y v ψ hψ _ := h.even x y v ψ hψ

end FloerAnalysis

end
