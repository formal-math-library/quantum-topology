import Canon.Analysis.UnitaryGroup
import Canon.Lemmas.Analysis.UnitaryGroup.Stone

/-!
# The graph of the generator of a unitary group

The derivative criterion for membership in the graph of `UnitaryGroup.generator`, and criteria
for a partial operator to have the generator as closure.

## Main results

* `UnitaryGroup.mem_graph_generator`: the graph.
* `UnitaryGroup.isSelfAdjoint_generator'`: the generator is self-adjoint.
* `UnitaryGroup.eq_of_generator_eq`: the generator determines the group.
* `UnitaryGroup.closure_eq_generator`: a core determines the closure.
* `UnitaryGroup.closure_add_generator`: the closure of a sum of generators of a Weyl pair.
-/

open scoped LinearPMap Topology
open Filter Complex

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U V S : ℝ → H →L[ℂ] H}

namespace UnitaryGroup

/-- `(x, z)` is in the graph of the generator exactly when `t ↦ U t x` has derivative `i z` at
`0`. -/
theorem mem_graph_generator (x z : H) :
    (x, z) ∈ (generator U).graph ↔ HasDerivAt (fun t => U t x) (I • z) 0 := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y, h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    have hy : DifferentiableAt ℝ (fun t => U t (y : H)) 0 := y.2
    convert hy.hasDerivAt using 1
    show I • (-I • deriv (fun t => U t (y : H)) 0) = _
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  · intro h
    refine ⟨⟨x, h.differentiableAt⟩, rfl, ?_⟩
    show -I • deriv (fun t => U t x) 0 = z
    rw [h.deriv, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

/-- The value of the generator as a derivative. -/
theorem hasDerivAt_generator (x : (generator U).domain) :
    HasDerivAt (fun t => U t (x : H)) (I • generator U x) 0 :=
  (mem_graph_generator _ _).1 ((generator U).mem_graph x)

variable [CompleteSpace H]

/-- The generator of a unitary group is self-adjoint. -/
theorem isSelfAdjoint_generator' (hU : UnitaryGroup U) : IsSelfAdjoint (generator U) :=
  hU.isSelfAdjoint_generator mem_graph_generator

/-- Two groups with the same generator are equal. -/
theorem eq_of_generator_eq (hU : UnitaryGroup U) (hV : UnitaryGroup V)
    (h : generator U = generator V) : U = V :=
  hU.eq_of_generator hV mem_graph_generator fun x z => by rw [h]; exact mem_graph_generator x z

/-- An operator inside the generator, whose graph is dense in the graph of the generator, is
closable with the generator as closure. -/
theorem closure_eq_generator (hS : UnitaryGroup S) {T : H →ₗ.[ℂ] H}
    (hle : ∀ x : T.domain, HasDerivAt (fun t => S t (x : H)) (I • T x) 0)
    (hcore : ∀ x z, HasDerivAt (fun t => S t x) (I • z) 0 →
      ∃ y : ℕ → T.domain, Tendsto (fun n => (y n : H)) atTop (𝓝 x) ∧
        Tendsto (fun n => T (y n)) atTop (𝓝 z)) :
    T.IsClosable ∧ T.closure = generator S := by
  have hgraph : T.graph.topologicalClosure = (generator S).graph := by
    refine le_antisymm ?_ fun p hp => ?_
    · intro p hp
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hp
      obtain ⟨u, hu, hlim⟩ := hp
      refine (mem_graph_generator p.1 p.2).2 (hS.generator_closed (x := fun n => (u n).1)
        (z := fun n => I • (u n).2) (fun n => ?_) ((continuous_fst.tendsto p).comp hlim)
        (((continuous_const_smul I).tendsto p.2).comp ((continuous_snd.tendsto p).comp hlim)))
      obtain ⟨y, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 (hu n)
      rw [← h1, ← h2]
      exact hle y
    · obtain ⟨y, h1, h2⟩ := hcore p.1 p.2 ((mem_graph_generator _ _).1 hp)
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact mem_closure_of_tendsto (b := atTop) (f := fun n => ((y n : H), T (y n)))
        (h1.prodMk_nhds h2) (.of_forall fun n => T.mem_graph _)
  have hcl : T.IsClosable := ⟨_, hgraph⟩
  exact ⟨hcl, LinearPMap.eq_of_eq_graph (hcl.graph_closure_eq_closure_graph.symm.trans hgraph)⟩

/-- **The sum of the generators of a Weyl pair** has as closure the generator of the product
group. -/
theorem closure_add_generator (hU : UnitaryGroup U) (hV : UnitaryGroup V) (c : ℝ)
    (hcomm : ∀ s t v, U s (V t v) = exp ((c * (s * t) : ℝ) * I) • V t (U s v))
    (hS : UnitaryGroup S)
    (hSdef : ∀ t v, S t v = exp ((-(c / 2) * t ^ 2 : ℝ) * I) • U t (V t v)) :
    (generator U + generator V).IsClosable ∧
      (generator U + generator V).closure = generator S := by
  have hfun : ∀ v, (fun t => S t v) =
      fun t : ℝ => exp ((-(c / 2) * t ^ 2 : ℝ) * I) • U t (V t v) := fun v => funext (hSdef · v)
  refine hS.closure_eq_generator (fun x => ?_) fun x z hz => ?_
  · have hx := Submodule.mem_inf.1 x.2
    rw [hfun, LinearPMap.add_apply, smul_add]
    exact hU.hasDerivAt_weyl_sum hV _ (hasDerivAt_generator (U := U) ⟨x, hx.1⟩)
      (hasDerivAt_generator (U := V) ⟨x, hx.2⟩)
  · rw [hfun] at hz
    obtain ⟨y, a, b, ha, hb, hy, hab⟩ := hU.exists_approx_weyl_sum hV c hcomm hz
    have hdom : ∀ n, y n ∈ (generator U + generator V).domain := fun n =>
      Submodule.mem_inf.2 ⟨(ha n).differentiableAt, (hb n).differentiableAt⟩
    refine ⟨fun n => ⟨y n, hdom n⟩, hy, ?_⟩
    have h := ((continuous_const_smul (-I)).tendsto _).comp hab
    rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at h
    refine h.congr fun n => ?_
    rw [LinearPMap.add_apply]
    simp only [Function.comp_apply, smul_add]
    congr 1
    · exact congrArg (-I • ·) (ha n).deriv.symm
    · exact congrArg (-I • ·) (hb n).deriv.symm

end UnitaryGroup
