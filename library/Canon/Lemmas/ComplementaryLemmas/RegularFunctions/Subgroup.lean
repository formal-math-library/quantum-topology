import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.MatrixRepresentation
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Product
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Representations along homomorphisms, and the Lie algebra of a subgroup

An algebraic representation may be restricted along a homomorphism of affine groups, and the
differential of the homomorphism gives the derivative.  For the inclusion of a subgroup `H` the
differential is injective: the Lie algebra of `H` consists of the point derivations that kill the
functions vanishing on `H`.

## Main results

* `ComplementaryLemmas.RegularFunctions.IsAlgebraic.comp_hom`: restriction along a homomorphism.
* `ComplementaryLemmas.RegularFunctions.subgroupDifferential`: the Lie algebra of a subgroup.
* `ComplementaryLemmas.RegularFunctions.isAlgebraic_of_separating`: a locally finite representation is
  algebraic if it is differentiable along linear forms that separate the vectors.
-/

noncomputable section

open HopfAlgebra

namespace ComplementaryLemmas.RegularFunctions

variable {k K K' V : Type*} [Field k] [Group K] [Group K'] [AddCommGroup V] [Module k V]

section Homomorphism

variable {S : RegularFunctions k K} {S' : RegularFunctions k K'} (φ : K →* K')
  (hφ : ∀ f ∈ S'.toSubalgebra, (fun x ↦ f (φ x)) ∈ S.toSubalgebra)

/-- The differential of a homomorphism is equivariant. -/
theorem differential_adjoint (x : K) (ξ : PointDerivation k S.Ring) :
    differential φ hφ (PointDerivation.adjoint (S.eval x) ξ) =
      PointDerivation.adjoint (S'.eval (φ x)) (differential φ hφ ξ) := by
  refine PointDerivation.ext fun f ↦ ?_
  rw [toForm_differential, PointDerivation.adjoint_apply, PointDerivation.adjoint_apply,
    toForm_differential]
  congr 1
  exact Ring.ext fun y ↦ by
    rw [eval_pointConjugation, eval_comap, eval_comap, eval_pointConjugation, map_mul, map_mul,
      map_inv]

/-- The restriction of an action along a homomorphism is differentiable along the same forms. -/
theorem HasDerivative.comp_hom {ρ : K' → Module.End k V}
    {a : PointDerivation k S'.Ring → Module.End k V} {ℓ : Module.Dual k V}
    (h : S'.HasDerivative ρ a ℓ) :
    S.HasDerivative (fun x ↦ ρ (φ x)) (fun ξ ↦ a (differential φ hφ ξ)) ℓ := fun v ↦ by
  obtain ⟨f, hf, hf'⟩ := h v
  exact ⟨comap φ hφ f, fun x ↦ hf (φ x), fun ξ ↦ hf' (differential φ hφ ξ)⟩

/-- The restriction of an algebraic representation along a homomorphism is algebraic, and its
derivative is that of the representation after the differential. -/
theorem IsAlgebraic.comp_hom {ρ : Representation k K' V}
    {a : PointDerivation k S'.Ring → Module.End k V} (h : S'.IsAlgebraic ρ a) :
    S.IsAlgebraic (ρ.comp φ) fun ξ ↦ a (differential φ hφ ξ) where
  locallyFinite v := (h.locallyFinite v).imp fun _ hW ↦ ⟨hW.1, hW.2.1, fun x ↦ hW.2.2 (φ x)⟩
  hasDerivative ℓ := (h.hasDerivative ℓ).comp_hom φ hφ

end Homomorphism

section Subgroup

variable (S : RegularFunctions k K) (H : Subgroup K)

/-- The restriction of a regular function to a subgroup is regular. -/
theorem comp_subtype_mem (f : K → k) (hf : f ∈ S.toSubalgebra) :
    (fun x ↦ f (H.subtype x)) ∈ (S.restrict H).toSubalgebra :=
  ⟨f, hf, rfl⟩

/-- The inclusion of the Lie algebra of a subgroup: the differential of the inclusion. -/
def subgroupDifferential :
    PointDerivation k (S.restrict H).Ring →ₗ⁅k⁆ PointDerivation k S.Ring :=
  differential H.subtype (comp_subtype_mem S H)

/-- Every regular function on a subgroup is the restriction of a regular function. -/
theorem comap_subtype_surjective :
    Function.Surjective (comap H.subtype (comp_subtype_mem S H)) := by
  rintro ⟨_, f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, rfl⟩

variable {S H} in
/-- The Lie algebra of a subgroup consists of the point derivations that kill the functions which
vanish on the subgroup. -/
theorem mem_range_subgroupDifferential {ξ : PointDerivation k S.Ring} :
    ξ ∈ (subgroupDifferential S H).range ↔
      ∀ f : S.Ring, (∀ x ∈ H, S.eval x f = 0) → PointDerivation.toForm k S.Ring ξ f = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨η, rfl⟩ f hf
    have h0 : comap H.subtype (comp_subtype_mem S H) f = 0 := Ring.ext fun x ↦ by
      rw [eval_comap, map_zero]
      exact hf x x.2
    refine (toForm_differential H.subtype _ η f).trans ?_
    rw [h0, map_zero]
  · let c := comap H.subtype (comp_subtype_mem S H)
    have hs : Function.Surjective c := comap_subtype_surjective S H
    have hc : LinearMap.ker c.toLinearMap ≤ LinearMap.ker (PointDerivation.toForm k S.Ring ξ) :=
      fun f hf ↦ h f fun x hx ↦ by
        have := congrArg ((S.restrict H).eval ⟨x, hx⟩) (LinearMap.mem_ker.1 hf)
        rwa [map_zero] at this
    let e := c.toLinearMap.quotKerEquivOfSurjective hs
    let d : (S.restrict H).Ring →ₗ[k] k :=
      (LinearMap.ker c.toLinearMap).liftQ _ hc ∘ₗ e.symm.toLinearMap
    have hd (f : S.Ring) : d (c f) = PointDerivation.toForm k S.Ring ξ f := by
      have : e.symm (c f) = Submodule.Quotient.mk f := e.symm_apply_eq.2 rfl
      change (LinearMap.ker c.toLinearMap).liftQ _ hc (e.symm (c f)) = _
      rw [this]
      rfl
    refine ⟨PointDerivation.mk d fun a b ↦ ?_, PointDerivation.ext fun f ↦ hd f⟩
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨b, rfl⟩ := hs b
    have h1 (f : S.Ring) : Coalgebra.counit (R := k) (c f) = Coalgebra.counit f :=
      counit_comap H.subtype (comp_subtype_mem S H) f
    rw [← map_mul, hd, hd, hd, PointDerivation.toForm_mul, h1, h1]

/-- The inclusion of the Lie algebra of a subgroup is injective. -/
theorem subgroupDifferential_injective : Function.Injective (subgroupDifferential S H) := by
  intro ξ η h
  refine PointDerivation.ext fun f ↦ ?_
  obtain ⟨_, f, hf, rfl⟩ := f
  exact congrArg (fun ζ ↦ PointDerivation.toForm k S.Ring ζ ⟨f, hf⟩) h

end Subgroup

section Separating

variable {S : RegularFunctions k K} {ρ : Representation k K V}
  {a : PointDerivation k S.Ring → Module.End k V}

/-- A locally finite representation of `K` is algebraic with derivative `a` as soon as it is
differentiable along linear forms that separate the vectors. -/
theorem isAlgebraic_of_separating
    (hlf : ∀ v : V, ∃ W : Submodule k V, v ∈ W ∧ FiniteDimensional k W ∧ ∀ x, W ≤ W.comap (ρ x))
    (hsep : ∀ v : V, v ≠ 0 → ∃ ℓ : Module.Dual k V, ℓ v ≠ 0 ∧ S.HasDerivative ρ a ℓ) :
    S.IsAlgebraic ρ a where
  locallyFinite := hlf
  hasDerivative ℓ v := by
    let D : Submodule k (Module.Dual k V) :=
      { carrier := {ℓ | S.HasDerivative ρ a ℓ}
        zero_mem' := fun v ↦ ⟨0, fun x ↦ map_zero _, fun ξ ↦ map_zero _⟩
        add_mem' := fun {ℓ ℓ'} h h' v ↦ by
          obtain ⟨f, hf, hf'⟩ := h v
          obtain ⟨g, hg, hg'⟩ := h' v
          exact ⟨f + g, fun x ↦ by rw [map_add, hf, hg]; rfl, fun ξ ↦ by rw [map_add, hf', hg']; rfl⟩
        smul_mem' := fun c ℓ h v ↦ by
          obtain ⟨f, hf, hf'⟩ := h v
          exact ⟨c • f, fun x ↦ by rw [map_smul, hf]; rfl, fun ξ ↦ by rw [map_smul, hf']; rfl⟩ }
    -- every form on a finite-dimensional subspace extends to a form in `D`
    have key (W : Submodule k V) [FiniteDimensional k W] (m : Module.Dual k W) :
        ∃ ℓ ∈ D, ∀ w : W, ℓ w = m w := by
      have hD : D.map W.subtype.dualMap = ⊤ := by
        rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D.map W.subtype.dualMap),
          eq_top_iff]
        intro m _
        rw [Submodule.mem_dualAnnihilator]
        intro w hw
        rw [Submodule.mem_dualCoannihilator] at hw
        by_contra h
        obtain ⟨ℓ, hℓ, hℓ'⟩ := hsep w fun h0 ↦ h (by rw [Submodule.coe_eq_zero.1 h0, map_zero])
        exact hℓ (hw _ ⟨ℓ, hℓ', rfl⟩)
      obtain ⟨ℓ, hℓ, e⟩ := (hD ▸ Submodule.mem_top : m ∈ D.map W.subtype.dualMap)
      exact ⟨ℓ, hℓ, fun w ↦ LinearMap.congr_fun e w⟩
    obtain ⟨W, hv, _, hW⟩ := hlf v
    have ha (ξ : PointDerivation k S.Ring) : a ξ v ∈ W := by
      by_contra hn
      obtain ⟨m, hm, hle⟩ := Submodule.exists_le_ker_of_notMem hn
      obtain ⟨ℓ', hℓ', e⟩ := key (W ⊔ k ∙ a ξ v) (m ∘ₗ (W ⊔ k ∙ a ξ v).subtype)
      obtain ⟨f, hf, hf'⟩ := hℓ' v
      have hf0 : f = 0 := Ring.ext fun x ↦ by
        rw [hf, map_zero]
        exact (e ⟨ρ x v, Submodule.mem_sup_left (hW x hv)⟩).trans (hle (hW x hv))
      refine hm ?_
      have := hf' ξ
      rw [hf0, map_zero] at this
      exact ((e ⟨a ξ v, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩).symm.trans
        this.symm)
    obtain ⟨ℓ', hℓ', e⟩ := key W (ℓ ∘ₗ W.subtype)
    obtain ⟨f, hf, hf'⟩ := hℓ' v
    exact ⟨f, fun x ↦ (hf x).trans (e ⟨ρ x v, hW x hv⟩), fun ξ ↦ (hf' ξ).trans (e ⟨a ξ v, ha ξ⟩)⟩

end Separating

end ComplementaryLemmas.RegularFunctions
