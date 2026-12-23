import Canon.Bridge.Proofs.SpinModular.Link.StatementValue
import Canon.Bridge.Proofs.SpinModular.Plumbing.TreeValue

/-!
# Graded evaluations of plumbing links

The evaluation of the framed link of a plumbing tree, its components coloured by the parts of the
Kirby colour of degrees `±1`, is a sum over the colourings of these degrees of products of powers of
dimensions and twists over the vertices and of entries of the S-matrix over the edges.

## Main results

* `Canon.SpinModular.eq_sum_of_isGradedEvaluation_of_isChainedLink`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function
open scoped Manifold ContDiff

namespace Canon.SpinModular

open GrothendieckRing (dualClass)

universe w v u g

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  {G : Type g} [CommGroup G] {deg : TensorCat.SimpleClass C → G} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

open Classical in
/-- **Graded evaluations of plumbing links.** -/
theorem eq_sum_of_isGradedEvaluation_of_isChainedLink (hdeg : IsDegree k (additiveDegree deg))
    {T : SimpleGraph (Fin m)} (hL : Plumbing.IsChainedLink T L.toLink) {d : Fin m → G}
    (hd : ∀ i, d i * d i = 1) {F : k}
    (hF : ReshetikhinTuraev.IsGradedEvaluation k (TensorCat.otherTwist C) deg L d F) :
    F = ∑ f : Fin m → SimpleClass C,
      (∏ i, if deg (TensorCat.otherSimpleClassEquiv (f i)) = d i then qdim k (f i).rep else 0) *
        ((∏ i, qdim k (f i).rep ^ (1 - ((T.neighborSet i).ncard : ℤ)) *
            twistScalar k (f i).rep ^ L.framing i) *
          ∏ i, ∏ j, if i < j ∧ T.Adj i j then sMatrix k C (f i) (f j) else 1) := by
  obtain ⟨K, v, hv, hiso, hfr, -, hval⟩ := exists_weightedValue_of_isGradedEvaluation hdeg hF
  obtain ⟨hT, L', σ, hL', hstep⟩ := hL
  have hneg : ∀ i, -Additive.ofMul (d i) = Additive.ofMul (d i) := fun i =>
    congrArg Additive.ofMul (inv_eq_of_mul_eq_one_left (hd i))
  have h := RibbonValue.weightedValue_of_isChainedLink (k := k) (K := K)
    ⟨hT, L', σ, hiso.symm.trans hL', hstep⟩ hv
    (w := fun i => degreeWeight k (additiveDegree deg) (-Additive.ofMul (d i))) fun i s s' e => ?_
  · refine hval.trans (h.trans (Finset.sum_congr rfl fun f _ => congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ => ?_) (congrArg (· * _)
        (Finset.prod_congr rfl fun i _ => congrArg (fun a => _ * twistScalar k (f i).rep ^ a)
          (hfr i)))))
    rw [hneg]
    exact if_congr Additive.ofMul.injective.eq_iff rfl rfl
  · have hs : dualClass k s = s' := (GrothendieckRing.dualClass_eq_iff k s s').2 ⟨e.some.symm⟩
    rw [hneg, ← hs, degreeWeight, degreeWeight, hdeg.deg_dualClass, qdim_dualClass,
      neg_eq_iff_eq_neg, hneg]

end Canon.SpinModular

end
