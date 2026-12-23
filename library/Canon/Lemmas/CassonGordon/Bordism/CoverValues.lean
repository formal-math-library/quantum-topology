/-
Values on cycles of the cochains of covers, and the homomorphism of a cocycle.
-/
import Canon.Lemmas.CassonGordon.Bordism.CharacterCocycle
import Canon.Lemmas.CassonGordon.Bordism.TorsionTarget

/-!
# Values on cycles

A cocycle of degree one gives a homomorphism on first homology, and the cochains of two covers
related by an equivariant map agree on cycles.

## Main results

* `Knot.CassonGordon.exists_hom_chainClass`: the homomorphism of a cocycle.
* `Knot.CassonGordon.IsCocycleCover.linearCombination_map_eq`: naturality on cycles.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open Knot.IsZeroSurgeryOfLift SingularHomology

noncomputable section

namespace Knot.CassonGordon

/-- **A cocycle of degree one gives a homomorphism on first homology.** -/
theorem exists_hom_chainClass {X A : Type} [TopologicalSpace X] [AddCommGroup A]
    {φ : singularCochain X A 1} (hφ : φ ∈ singularCocyclesB ℤ X A 1) :
    ∃ ψ : integralH1 X →+ A, ∀ c : singularChain X 1, singularChainBoundary X 1 c = 0 →
      ψ (chainClass c) = Finsupp.linearCombination ℤ φ c :=
  ⟨(singularCohomologyB.kronecker ℤ X A 1 (Submodule.Quotient.mk ⟨φ, hφ⟩)).toAddMonoidHom,
    fun c hc => kronecker_mk_cycleClass_symm ⟨φ, hφ⟩ c hc⟩

variable {X Y E F G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [TopologicalSpace F] [AddCommGroup G] [MulAction (Multiplicative G) E]
  [MulAction (Multiplicative G) F] {a : singularCochain X G 1} {p : C(E, X)} {b : E → G}
  {a' : singularCochain Y G 1} {q : C(F, Y)} {b' : F → G}

/-- **Naturality on cycles.**  An equivariant map of covers pulls the cochain back to one with
the same values on cycles. -/
theorem IsCocycleCover.linearCombination_map_eq (hp : IsCocycleCover a p b)
    (hq : IsCocycleCover a' q b') (hpc : IsQuotientCoveringMap p (Multiplicative G))
    (hb : ∀ (g : Multiplicative G) e, b (g • e) = g.toAdd + b e)
    (hb' : ∀ (g : Multiplicative G) e, b' (g • e) = g.toAdd + b' e) (f : C(X, Y)) (L : C(E, F))
    (hL : ∀ (g : Multiplicative G) e, L (g • e) = g • L e) (hf : ∀ e, f (p e) = q (L e))
    {c : singularChain X 1} (hc : singularChainBoundary X 1 c = 0) :
    Finsupp.linearCombination ℤ a' (chainImage f c) = Finsupp.linearCombination ℤ a c := by
  choose s hs using hpc.surjective
  set D : X → G := fun x => b' (L (s x)) - b (s x) with hD
  have hDp : ∀ e, D (p e) = b' (L e) - b e := fun e => by
    obtain ⟨g, hg⟩ := hpc.apply_eq_iff_mem_orbit.1 (hs (p e))
    simp only [hD, ← hg, hL, hb, hb']
    abel
  have hedge : ∀ ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌,
      a' (singularSimplexMap 1 f ρ) = a ρ +
        (D (toMap ρ (stdSimplex.vertex 1)) - D (toMap ρ (stdSimplex.vertex 0))) := fun ρ => by
    obtain ⟨τ, rfl, -⟩ := _root_.CassonGordon.exists_lift_quotient hpc ρ
      (s (toMap ρ (stdSimplex.vertex 0))) (hs _)
    have h1 : singularSimplexMap 1 f (singularSimplexMap 1 p τ) =
        singularSimplexMap 1 q (singularSimplexMap 1 L τ) :=
      ext_toMap fun t => hf (toMap τ t)
    have h2 := hp.edge τ
    have h3 := hq.edge (singularSimplexMap 1 L τ)
    simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply] at h3
    rw [h1, eq_sub_of_add_eq' h3]
    simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, hDp]
    rw [← h2]
    abel
  rw [chainImage, Finsupp.linearCombination_mapDomain]
  refine (congrArg (fun φ => Finsupp.linearCombination ℤ φ c) (funext hedge)).trans ?_
  refine Eq.trans ?_ (add_eq_left.2 (linearCombination_increase_eq_zero D hc))
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_add, Finset.sum_add_distrib]

end Knot.CassonGordon

end
