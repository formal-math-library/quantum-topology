import Canon.NumberTheory.GaloisRepresentation.Basic

/-!
# Continuous linear representations

A representation `ρ` of a topological group on a module over a topological ring `k` is continuous
(`Representation.IsContinuousLinear`) if the action is continuous for the topology that the module
has from `k`.

## Main results

* `ComplementaryLemmas.LocalTrait.isContinuousLinear_of_comp`: if `σ g = p ∘ ρ g ∘ i` for linear maps `i`
  and `p` and all `g`, and `ρ` is continuous, then so is `σ`.
* `ComplementaryLemmas.LocalTrait.isContinuousLinear_of_injective`: a subrepresentation over a field of a
  continuous representation is continuous.
* `ComplementaryLemmas.LocalTrait.isContinuousLinear_of_discrete`: every representation of a discrete group
  is continuous.
* `ComplementaryLemmas.LocalTrait.isContinuousLinear_trivial`: the trivial action is continuous.
* `ComplementaryLemmas.LocalTrait.isContinuousLinear_of_iso`: continuity passes along isomorphisms.
-/

namespace ComplementaryLemmas.LocalTrait

open Representation CategoryTheory

section Ring

variable {k G V W : Type*} [CommRing k] [TopologicalSpace k] [Monoid G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A representation that is cut out of a continuous one by linear maps is continuous. -/
theorem isContinuousLinear_of_comp {ρ : Representation k G V} {σ : Representation k G W}
    (i : W →ₗ[k] V) (p : V →ₗ[k] W) (h : ∀ g w, p (ρ g (i w)) = σ g w)
    (hρ : ρ.IsContinuousLinear) : σ.IsContinuousLinear := by
  let := moduleTopology k V
  let := moduleTopology k W
  have : IsModuleTopology k V := ⟨rfl⟩
  have : IsModuleTopology k W := ⟨rfl⟩
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd k V
  have : ContinuousAdd W := IsModuleTopology.toContinuousAdd k W
  refine ((IsModuleTopology.continuous_of_linearMap p).comp (hρ.comp (continuous_fst.prodMk
    ((IsModuleTopology.continuous_of_linearMap i).comp continuous_snd)))).congr fun x => ?_
  exact h x.1 x.2

/-- Every representation of a discrete group is continuous. -/
theorem isContinuousLinear_of_discrete [DiscreteTopology G] (ρ : Representation k G V) :
    ρ.IsContinuousLinear := by
  let := moduleTopology k V
  have : IsModuleTopology k V := ⟨rfl⟩
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd k V
  exact continuous_prod_of_discrete_left.2 fun g => IsModuleTopology.continuous_of_linearMap (ρ g)

variable (k G V) in
/-- The trivial action is continuous. -/
theorem isContinuousLinear_trivial : (Representation.trivial k G V).IsContinuousLinear :=
  let := moduleTopology k V
  continuous_snd

end Ring

/-- Over a field, a subrepresentation of a continuous representation is continuous. -/
theorem isContinuousLinear_of_injective {k G V W : Type*} [Field k] [TopologicalSpace k] [Monoid G]
    [TopologicalSpace G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (i : W →ₗ[k] V)
    (hi : Function.Injective i) (h : ∀ g w, i (σ g w) = ρ g (i w)) (hρ : ρ.IsContinuousLinear) :
    σ.IsContinuousLinear := by
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  exact isContinuousLinear_of_comp i p (fun g w => by
    rw [← h]
    exact LinearMap.congr_fun hp _) hρ

/-- A representation isomorphic to a continuous one is continuous. -/
theorem isContinuousLinear_of_iso {k : Type*} {G : Type*} [CommRing k] [TopologicalSpace k]
    [Monoid G] [TopologicalSpace G] {V W : FDRep k G} (e : V ≅ W) (hV : IsContinuousLinear V.ρ) :
    IsContinuousLinear W.ρ :=
  isContinuousLinear_of_comp (FDRep.isoToLinearEquiv e).symm.toLinearMap
    (FDRep.isoToLinearEquiv e).toLinearMap
    (fun g w => by rw [FDRep.Iso.conj_ρ e g]; rfl) hV

end ComplementaryLemmas.LocalTrait
