import Canon.CobordismProgram.Submanifolds.Proofs.FamilySpace
import Mathlib.Topology.UnitInterval

/-!
# Members joined by families over the interval

Two members are joined in a class of families when a family over the interval takes them as its
values at the ends.  This is symmetric and transitive.

## Main definitions

* `CobordismProgram.Delooping.IsJoined`: the relation.

## Main results

* `CobordismProgram.Delooping.IsJoined.trans`, `IsJoined.symm`.
-/

open Set CobordismProgram.Submanifolds
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Delooping

variable {M : Type}

/-- The members are the ends of a family over the interval. -/
def IsJoined (G : FamilyClass M) (μ ν : M) : Prop :=
  ∃ w : I → M, G.IsMember w ∧ w 0 = μ ∧ w 1 = ν

variable {G : FamilyClass M} {μ ν ρ : M}

/-- Being joined is symmetric. -/
theorem IsJoined.symm (h : IsJoined G μ ν) : IsJoined G ν μ := by
  obtain ⟨w, hw, h₀, h₁⟩ := h
  exact ⟨w ∘ σ, G.comp hw ⟨σ, unitInterval.continuous_symm⟩, by simp [h₁], by simp [h₀]⟩

/-- Being joined is transitive. -/
theorem IsJoined.trans (h : IsJoined G μ ν) (h' : IsJoined G ν ρ) : IsJoined G μ ρ := by
  classical
  obtain ⟨u, hu, hu₀, hu₁⟩ := h
  obtain ⟨v, hv, hv₀, hv₁⟩ := h'
  let l : C(I, I) := ⟨fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ)), by fun_prop⟩
  let r : C(I, I) := ⟨fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), by fun_prop⟩
  let w : I → M := fun t => if (t : ℝ) ≤ 1 / 2 then u (l t) else v (r t)
  refine ⟨w, G.glue (fun b : Bool => if b then {t : I | (t : ℝ) ≤ 1 / 2} else {t | 1 / 2 ≤ (t : ℝ)})
    (fun b => ?_) (fun t => ?_) (fun b => ?_), ?_, ?_⟩
  · cases b
    · exact isClosed_le continuous_const continuous_subtype_val
    · exact isClosed_le continuous_subtype_val continuous_const
  · rcases le_total (t : ℝ) (1 / 2) with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  · cases b
    · have e : (fun t : {t : I | 1 / 2 ≤ (t : ℝ)} => w t) = v ∘ fun t : {t : I | 1 / 2 ≤ (t : ℝ)} =>
        r t := funext fun t => by
        obtain ht | ht := (show 1 / 2 ≤ (t.1 : ℝ) from t.2).lt_or_eq
        · exact if_neg ht.not_ge
        · show w t = v (r t)
          rw [show r t.1 = 0 from by simp [r, ← ht], hv₀]
          exact (if_pos ht.ge).trans (by rw [show l t.1 = 1 from by simp [l, ← ht], hu₁])
      show G.IsMember fun t : {t : I | 1 / 2 ≤ (t : ℝ)} => w t
      rw [e]
      exact G.comp hv (r.comp ⟨Subtype.val, continuous_subtype_val⟩)
    · have e : (fun t : {t : I | (t : ℝ) ≤ 1 / 2} => w t) =
        u ∘ fun t : {t : I | (t : ℝ) ≤ 1 / 2} => l t :=
        funext fun t => if_pos t.2
      show G.IsMember fun t : {t : I | (t : ℝ) ≤ 1 / 2} => w t
      rw [e]
      exact G.comp hu (l.comp ⟨Subtype.val, continuous_subtype_val⟩)
  · simp [w, l, hu₀]
  · norm_num [w, r, hv₁]

end CobordismProgram.Delooping
