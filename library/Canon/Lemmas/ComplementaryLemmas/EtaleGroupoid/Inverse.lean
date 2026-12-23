/-
The inverse of a loop in the étale fundamental groupoid.
-/
import Canon.RepresentationTheory.GeometricLanglands.LocSys.EtaleGroupoid

/-!
# The étale fundamental groupoid

## Main results

* `ComplementaryLemmas.EtaleGroupoid.continuous_inv`: on loops, the inverse is continuous.
* `ComplementaryLemmas.EtaleGroupoid.map_eq`: on loops, the functor of a morphism of schemes is the
  homomorphism of étale fundamental groups.
-/

universe u

open CategoryTheory AlgebraicGeometry Scheme Topology

noncomputable section

namespace ComplementaryLemmas.EtaleGroupoid

variable {X Y : Scheme.{u}}

/-- The inverse of a loop depends continuously on it. -/
theorem continuous_inv (x : EtaleGroupoid X) : Continuous fun γ : x ⟶ x => Groupoid.inv γ := by
  refine continuous_iInf_rng.2 fun Z => continuous_iInf_rng.2 fun z => continuous_induced_rng.2 ?_
  let _ : TopologicalSpace ((FiniteEtale.fiberFunctor x.point).obj Z) := ⊥
  have : DiscreteTopology ((FiniteEtale.fiberFunctor x.point).obj Z) := ⟨rfl⟩
  refine continuous_discrete_rng.2 fun w => ?_
  have h : Continuous fun γ : x ⟶ x => γ.hom.app Z w :=
    continuous_iInf_dom (continuous_iInf_dom continuous_induced_dom)
  have hs : (fun γ : x ⟶ x => γ.hom.app Z w) ⁻¹' {z} = (fun γ : x ⟶ x => γ.inv.app Z z) ⁻¹' {w} := by
    ext γ
    constructor
    · rintro rfl
      exact congr(NatTrans.app $(γ.hom_inv_id) Z w)
    · rintro rfl
      exact congr(NatTrans.app $(γ.inv_hom_id) Z z)
  have h1 : IsOpen ((fun γ : x ⟶ x => γ.hom.app Z w) ⁻¹' {z}) := continuous_discrete_rng.1 h z
  rw [hs] at h1
  exact h1

/-- On loops, `f_*` is the homomorphism of étale fundamental groups. -/
theorem map_eq (f : X ⟶ Y) (x : EtaleGroupoid X) (γ : x ⟶ x) :
    (map f).map γ = EtaleFundamentalGroup.map f x.point γ :=
  rfl

end ComplementaryLemmas.EtaleGroupoid
