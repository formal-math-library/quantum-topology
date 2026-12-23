/-
Regular differentials of a curve with nodes.
-/
import Canon.Geometry.Manifold.RiemannSurface.AbelJacobi

/-!
# Regular differentials

A curve with nodes is given by its normalisation `X` and the pairs of points of `X` that are glued
to nodes.  The sections of its dualizing sheaf are the differentials of `X` with simple poles at
most at these points, and with opposite residues at the two points of each pair.

## Main definitions

* `RiemannSurface.branches`: the points of the normalisation over the nodes.
* `RiemannSurface.regularOneForms`: the regular differentials.
-/

open Filter Set
open scoped Topology

namespace RiemannSurface

variable {X κ : Type*}

/-- The points of the normalisation over the nodes, which are given as pairs of such points. -/
def branches (node : κ → X × X) : Set X :=
  range (fun k => (node k).1) ∪ range (fun k => (node k).2)

variable [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The differential `ω`, given by its coefficients in the charts, has a simple pole at most at the
point `x`, with **residue** `r`: in the chart `z` at `x` the product `(z - z(x)) ω(z)` tends to
`r`. -/
def HasSimpleResidue (ω : atlas ℂ X → ℂ → ℂ) (x : X) (r : ℂ) : Prop :=
  Tendsto (fun z => (z - chartAt ℂ x x) * ω ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ z)
    (𝓝[≠] chartAt ℂ x x) (𝓝 r)

/-- The **regular differentials** of the nodal curve that arises from the Riemann surface `X` when
each pair `node k` of points is glued to a node: the sections `H⁰(C, ω_C)` of its dualizing sheaf.
They are the differentials of `X` that are holomorphic off the points over the nodes and have
simple poles at most there, with opposite residues at the two points over each node.

See more: faber-pandharipande-hodge-integrals-gromov p.1
Convention: `f_e` is the coefficient in the chart `e` of the atlas, as in `RiemannSurface.holomorphicOneForms`, set to `0` off the chart and at the points over the nodes. `X` need not be compact or connected; any family of pairs is allowed, the source's being finite, of points that are all distinct. In full: a differential is given by its coefficients `f_e` in the charts `e` of the atlas, as in `RiemannSurface.holomorphicOneForms`; they are set to `0` off the chart and at the points over the nodes. -/
def regularOneForms [RiemannSurface X] (node : κ → X × X) :
    Submodule ℂ (atlas ℂ X → ℂ → ℂ) where
  carrier := {ω | (∀ e e' : atlas ℂ X,
      DifferentiableOn ℂ (ω e) (e.1.target ∩ e.1.symm ⁻¹' (branches node)ᶜ) ∧
      EqOn (ω e) 0 (e.1.target ∩ e.1.symm ⁻¹' (branches node)ᶜ)ᶜ ∧
      ∀ z ∈ (e'.1.symm.trans e.1).source,
        ω e' z = ω e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) ∧
    ∀ k, ∃ r, HasSimpleResidue ω (node k).1 r ∧ HasSimpleResidue ω (node k).2 (-r)}
  zero_mem' := by
    refine ⟨fun e e' => ⟨differentiableOn_const 0, fun _ _ => rfl, fun z _ => ?_⟩, fun k => ⟨0, ?_⟩⟩
    · simp only [Pi.zero_apply, zero_mul]
    · simp only [HasSimpleResidue, Pi.zero_apply, mul_zero, neg_zero, tendsto_const_nhds_iff,
        and_self]
  add_mem' {a b} ha hb := by
    refine ⟨fun e e' => ⟨(ha.1 e e').1.add (hb.1 e e').1, fun z hz => ?_, fun z hz => ?_⟩,
      fun k => ?_⟩
    · simp only [Pi.add_apply, (ha.1 e e').2.1 hz, (hb.1 e e').2.1 hz, Pi.zero_apply, add_zero]
    · simp only [Pi.add_apply, (ha.1 e e').2.2 z hz, (hb.1 e e').2.2 z hz]
      ring
    · obtain ⟨⟨r, h₁, h₂⟩, ⟨s, h₃, h₄⟩⟩ := And.intro (ha.2 k) (hb.2 k)
      refine ⟨r + s, (h₁.add h₃).congr fun z => ?_, ?_⟩
      · simp only [Pi.add_apply, mul_add]
      · rw [neg_add]
        exact (h₂.add h₄).congr fun z => by simp only [Pi.add_apply, mul_add]
  smul_mem' c a ha := by
    refine ⟨fun e e' => ⟨(ha.1 e e').1.const_smul c, fun z hz => ?_, fun z hz => ?_⟩, fun k => ?_⟩
    · simp only [Pi.smul_apply, (ha.1 e e').2.1 hz, Pi.zero_apply, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, (ha.1 e e').2.2 z hz]
      ring
    · obtain ⟨r, h₁, h₂⟩ := ha.2 k
      refine ⟨c * r, (h₁.const_mul c).congr fun z => ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · rw [← mul_neg]
        exact (h₂.const_mul c).congr fun z => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]

end RiemannSurface
