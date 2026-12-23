/-
The homomorphism on first homology of a path transport in a commutative group.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.ClassOfValues
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.Covering.TransportGluing

/-!
# The homomorphism of a path transport

A path transport with values in a commutative group is a cocycle on the singular `1`-simplices,
so it is a homomorphism on the first homology that takes on a closed curve the transport around
it.

## Main results

* `PathTransport.existsUnique_hom_closedCurveClass`
-/

open CategoryTheory AlgebraicTopology

noncomputable section

namespace PathTransport

variable {X : Type} [TopologicalSpace X] {G : Type} [CommGroup G]

/-- **The homomorphism of a transport**: exactly one homomorphism on first homology takes on
every closed curve the transport around it. -/
theorem existsUnique_hom_closedCurveClass (τ : PathTransport X G) :
    ∃! θ : Canon.singularHomology 1 X →+ Additive G, ∀ γ : C(Circle, X),
      θ (Canon.closedCurveClass γ) =
        Additive.ofMul (τ.toFun (FundamentalGroup.circleLoop γ)) := by
  let φ : singularCochain X (Additive G) 1 := fun s => Additive.ofMul (τ.edgeValue s 0 1)
  have hφ : singularCoboundary ℤ X (Additive G) 1 φ = 0 := funext fun s => by
    rw [singularCoboundary_apply_eq_sum]
    refine (Fin.sum_univ_three _).trans ?_
    simp only [φ, edgeValue_δ]
    rw [show ((0 : Fin 3).succAbove (0 : Fin 2)) = 1 from rfl,
      show ((0 : Fin 3).succAbove (1 : Fin 2)) = 2 from rfl,
      show ((1 : Fin 3).succAbove (0 : Fin 2)) = 0 from rfl,
      show ((1 : Fin 3).succAbove (1 : Fin 2)) = 2 from rfl,
      show ((2 : Fin 3).succAbove (0 : Fin 2)) = 0 from rfl,
      show ((2 : Fin 3).succAbove (1 : Fin 2)) = 1 from rfl, ← τ.edgeValue_mul s 0 1 2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two, Even.neg_pow,
      one_pow, one_smul, neg_smul, ofMul_mul, Pi.zero_apply]
    abel
  have hmem : φ ∈ relativeCocycles ℤ X (Additive G) ∅ 1 := by
    refine ⟨LinearMap.mem_ker.2 ?_, hφ⟩
    rw [singularCochainMap_restrict_eq_zero_iff]
    intro σ hσ
    exact absurd (hσ (stdSimplex.vertex 0)) id
  refine ⟨Canon.RelativeCohomologyOne.toHomologyHom
    (relativeCohomology.equivOther ∅ (Submodule.Quotient.mk ⟨φ, hmem⟩)), fun γ => ?_,
    fun θ hθ => Canon.addMonoidHom_ext_closedCurveClass fun γ => ?_⟩ <;>
  have key : Canon.RelativeCohomologyOne.toHomologyHom
      (relativeCohomology.equivOther ∅ (Submodule.Quotient.mk ⟨φ, hmem⟩))
      (Canon.closedCurveClass γ) = Additive.ofMul (τ.toFun (FundamentalGroup.circleLoop γ)) := by
    rw [Canon.closedCurveClass_eq_loopHomologyClass,
      relativeCohomology.toHomologyHom_equivOther_loopHomologyClass,
      relativeCohomology.evalLoop_mk]
    refine congrArg Additive.ofMul (τ.toFun_congr _ _ fun t => ?_)
    show SingularSimplex.toMap (SingularSimplex.ofPath _) (SingularSimplex.stdVertexPath 0 1 t) = _
    rw [SingularSimplex.toMap_ofPath]
    congr 1
    refine Subtype.ext ?_
    show (stdSimplex.map ![0, 1] (stdSimplexHomeomorphUnitInterval.symm t)).1 1 = (t : ℝ)
    rw [show (![0, 1] : Fin 2 → Fin 2) = id from funext fun i => by fin_cases i <;> rfl,
      stdSimplex.map_id_apply]
    exact congrArg Subtype.val (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)
  · exact key
  · exact (hθ γ).trans key.symm

end PathTransport

end
