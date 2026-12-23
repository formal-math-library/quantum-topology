/-
A path transport that tells apart the homotopy classes of the paths from a point.
-/
import Canon.Lemmas.Covering.TransportCochain
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# A faithful path transport

With a choice of paths from a point, each path in its path component is closed up to a loop.  The
classes of these loops are the values of a path transport.

## Main result

* `PathTransport.exists_faithful`: the transport tells apart the homotopy classes of the paths that
  begin at the point.
-/

open MulOpposite

universe u

namespace PathTransport

variable {X : Type u} [TopologicalSpace X]

/-- For every point of a space there is a path transport that tells apart the homotopy classes of
the paths which begin at this point. -/
theorem exists_faithful (x₀ : X) : ∃ (H : Type u) (_ : Group H) (τ : PathTransport X H),
    ∀ {y : X} {γ γ' : Path x₀ y}, τ.toFun γ = τ.toFun γ' → γ.Homotopic γ' := by
  classical
  let c {y : X} (h : Joined x₀ y) : Path.Homotopic.Quotient x₀ y := .mk h.somePath
  let T {a b : X} (ha : Joined x₀ a) (hb : Joined x₀ b) (γ : Path.Homotopic.Quotient a b) :
      FundamentalGroup X x₀ := ((c ha).trans γ).trans (c hb).symm
  have hT {a b d : X} (ha : Joined x₀ a) (hb : Joined x₀ b) (hd : Joined x₀ d)
      (γ : Path.Homotopic.Quotient a b) (γ' : Path.Homotopic.Quotient b d) :
      T ha hd (γ.trans γ') = T hb hd γ' * T ha hb γ := by
    rw [FundamentalGroup.mul_def]
    simp only [T, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (c hb).symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  let τ : PathTransport X (FundamentalGroup X x₀)ᵐᵒᵖ :=
    { toFun := fun {a b} γ => if h : Joined x₀ a then op (T h (h.trans ⟨γ⟩) (.mk γ)) else 1
      map_trans := fun {a b d} γ γ' => by
        by_cases h : Joined x₀ a
        · rw [dif_pos h, dif_pos h, dif_pos (h.trans ⟨γ⟩), Path.Homotopic.Quotient.mk_trans,
            hT h (h.trans ⟨γ⟩), op_mul]
        · rw [dif_neg h, dif_neg h, dif_neg fun h' => h (h'.trans ⟨γ.symm⟩), one_mul]
      map_homotopic := fun {a b γ γ'} h => by
        rw [Path.Homotopic.Quotient.eq.2 h] }
  refine ⟨_, inferInstance, τ, fun {y γ γ'} h => ?_⟩
  have h0 : Joined x₀ x₀ := Joined.refl x₀
  simp only [τ, dif_pos h0, T] at h
  have h1 := op_injective h
  have h2 := congrArg (fun g : Path.Homotopic.Quotient x₀ x₀ =>
    (c h0).symm.trans (g.trans (c ⟨γ⟩))) h1
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at h2
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h2
  exact Path.Homotopic.Quotient.exact h2

end PathTransport
