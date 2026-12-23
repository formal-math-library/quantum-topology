import Canon.Bridge.Proofs.SpinModular.DegreeVanishing
import Canon.Bridge.Proofs.SpinModular.Link.GradedValue

/-!
# Graded values off the linking equations

The graded value of a framed link is zero unless the degrees solve the linking equations of the
link, so only these degrees contribute to the number of the link.

## Main results

* `Canon.SpinModular.gradedValue_eq_zero`
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace Canon.SpinModular

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
  [Fintype (SimpleClass C)] {G : Type*} [AddCommGroup G] [Finite G] {deg : SimpleClass C → G}

/-- **Degrees off the linking equations have the graded value zero.** -/
theorem gradedValue_eq_zero (hS : IsUnit (sMatrix ℂ C)) (h : IsDegree ℂ deg)
    (J : AddChar G ℂ → SimpleClass C) (hJ : ∀ χ, IsBraidingClass deg χ (J χ)) (c : G)
    (hd0 : ∀ χ, deg (J χ) = 0) (hθ : ∀ χ, twistScalar ℂ (J χ).rep = χ c) (D : ℂ)
    {L : SpatialFramedLink} (v : Fin L.numComponents → G)
    (hv : ¬ ∀ i, ∑ l, L.linkingMatrix i l • v l + L.framingNumber i • c = 0) :
    gradedValue ℂ D deg L v = 0 := by
  classical
  push Not at hv
  obtain ⟨i, hi⟩ := hv
  obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
  rw [gradedValue_eq_sum_eval hd]
  refine mul_eq_zero_of_right _ ((Eq.trans ?_
    (sum_degree_eval_eq_zero (by convert hS) h hd J hJ c hd0 hθ v i hi)))
  rw [Finset.sum_filter]
  refine (Finset.sum_congr rfl fun f _ => ?_).trans (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
  by_cases hf : ∀ l, deg (f l) = v l
  · rw [if_pos hf]
    exact congrArg (· * _) (Finset.prod_congr rfl fun l _ => if_pos (hf l))
  · rw [if_neg hf]
    push Not at hf
    obtain ⟨l, hl⟩ := hf
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl), zero_mul]

end Canon.SpinModular

end
