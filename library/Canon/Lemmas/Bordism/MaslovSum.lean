/-
The Maslov index of direct sums, for the intersection form of a disjoint union of surfaces.
-/
import Canon.LinearAlgebra.MaslovIndex
import Canon.Lemmas.Goeritz.Signature
import Canon.Lemmas.Bordism.CylinderEnds

/-!
# The Maslov index of direct sums

The Maslov index of three subspaces is additive on orthogonal sums: if a real vector space `V`
with a bilinear form is the orthogonal sum of two spaces `V₁` and `V₂` with bilinear forms, the
Maslov index of three subspaces of `V` that are direct sums of subspaces of `V₁` and of `V₂` is
the sum of the two Maslov indices, as long as the two spaces of pairs on which the indices are
computed have finite dimension.  Without the last condition the statement fails: the signature,
and with it the Maslov index, is zero by default on a space of infinite dimension.

This is applied to the first real cohomology of a disjoint union of two closed oriented surfaces:
the orthogonal sum of intersection forms of the two surfaces is an intersection form of the
disjoint union, and the Maslov index of three direct sums of subspaces for it is the sum of the
Maslov indices for the two surfaces.  This is the reason why the weights of extended bordisms add
up under disjoint unions with no correction term.

## Main results

* `LinearMap.BilinForm.maslovIndex_add_of_bijective`: the Maslov index is additive on orthogonal
  sums.
* `BordismB.ClosedOrientedManifold.IsCupPairing.sum`: the orthogonal sum of intersection
  forms of two surfaces is an intersection form of their disjoint union.
* `BordismB.maslovIndex_sumForm_sumLagrangian`: the Maslov index of three direct sums of subspaces
  of the first real cohomology of a disjoint union of two surfaces.
-/

open scoped Manifold ContDiff
open AlgebraicTopology QuadraticMap

noncomputable section

namespace LinearMap.BilinForm

variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup V₂] [Module ℝ V₂]

/-- A pair of vectors of `V` lies in the space of pairs for three direct sums of subspaces exactly
when its two images lie in the spaces of pairs for the summands. -/
theorem mem_maslovDomain_comap_inf_comap_iff (r₁ : V →ₗ[ℝ] V₁) (r₂ : V →ₗ[ℝ] V₂)
    (L₁ L₂ L₃ : Submodule ℝ V₁) (L₁' L₂' L₃' : Submodule ℝ V₂) (x : V × V) :
    x ∈ maslovDomain (L₁.comap r₁ ⊓ L₁'.comap r₂) (L₂.comap r₁ ⊓ L₂'.comap r₂)
        (L₃.comap r₁ ⊓ L₃'.comap r₂) ↔
      (r₁ x.1, r₁ x.2) ∈ maslovDomain L₁ L₂ L₃ ∧ (r₂ x.1, r₂ x.2) ∈ maslovDomain L₁' L₂' L₃' := by
  simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
    LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_add]
  tauto

/-- **The Maslov index is additive on orthogonal sums.**  Let `r₁ : V → V₁` and `r₂ : V → V₂` be
linear maps which together identify `V` with `V₁ × V₂`.  For the orthogonal sum of bilinear forms
`B₁` on `V₁` and `B₂` on `V₂`, the Maslov index of the three direct sums `Lᵢ ⊕ Lᵢ'`, the vectors
of `V` with first component in `Lᵢ` and second component in `Lᵢ'`, is the sum of the Maslov index
of `L₁`, `L₂`, `L₃` for `B₁` and of the Maslov index of `L₁'`, `L₂'`, `L₃'` for `B₂`, when the
two spaces of pairs of these have finite dimension. -/
theorem maslovIndex_add_of_bijective (r₁ : V →ₗ[ℝ] V₁) (r₂ : V →ₗ[ℝ] V₂)
    (hr : Function.Bijective (r₁.prod r₂)) (B₁ : LinearMap.BilinForm ℝ V₁)
    (B₂ : LinearMap.BilinForm ℝ V₂) (L₁ L₂ L₃ : Submodule ℝ V₁) (L₁' L₂' L₃' : Submodule ℝ V₂)
    [FiniteDimensional ℝ (maslovDomain L₁ L₂ L₃)]
    [FiniteDimensional ℝ (maslovDomain L₁' L₂' L₃')] :
    maslovIndexB (B₁.compl₁₂ r₁ r₁ + B₂.compl₁₂ r₂ r₂) (L₁.comap r₁ ⊓ L₁'.comap r₂)
        (L₂.comap r₁ ⊓ L₂'.comap r₂) (L₃.comap r₁ ⊓ L₃'.comap r₂) =
      maslovIndexB B₁ L₁ L₂ L₃ + maslovIndexB B₂ L₁' L₂' L₃' := by
  set D := maslovDomain (L₁.comap r₁ ⊓ L₁'.comap r₂) (L₂.comap r₁ ⊓ L₂'.comap r₂)
    (L₃.comap r₁ ⊓ L₃'.comap r₂) with hD
  have hmem := mem_maslovDomain_comap_inf_comap_iff r₁ r₂ L₁ L₂ L₃ L₁' L₂' L₃'
  let f : D →ₗ[ℝ] maslovDomain L₁ L₂ L₃ × maslovDomain L₁' L₂' L₃' :=
    LinearMap.prod
      (((r₁.prodMap r₁).comp D.subtype).codRestrict _ fun x => ((hmem x.1).1 x.2).1)
      (((r₂.prodMap r₂).comp D.subtype).codRestrict _ fun x => ((hmem x.1).1 x.2).2)
  have hf : ∀ x : D, f x = (⟨(r₁ x.1.1, r₁ x.1.2), ((hmem x.1).1 x.2).1⟩,
      ⟨(r₂ x.1.1, r₂ x.1.2), ((hmem x.1).1 x.2).2⟩) := fun x => rfl
  have hprod : ∀ y, (r₁.prod r₂) y = (r₁ y, r₂ y) := fun y => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [hf, Prod.mk_eq_zero, Submodule.mk_eq_zero, Submodule.mk_eq_zero, Prod.mk_eq_zero,
      Prod.mk_eq_zero] at hx
    refine Subtype.ext (Prod.ext (hr.1 ?_) (hr.1 ?_))
    · show (r₁.prod r₂) x.1.1 = (r₁.prod r₂) 0
      rw [hprod, hx.1.1, hx.2.1, map_zero]
      rfl
    · show (r₁.prod r₂) x.1.2 = (r₁.prod r₂) 0
      rw [hprod, hx.1.2, hx.2.2, map_zero]
      rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨⟨a₁, a₂⟩, ha⟩, ⟨⟨b₁, b₂⟩, hb⟩⟩
    obtain ⟨x₁, hx₁⟩ := hr.2 (a₁, b₁)
    obtain ⟨x₂, hx₂⟩ := hr.2 (a₂, b₂)
    rw [hprod, Prod.mk.injEq] at hx₁ hx₂
    have hx : (x₁, x₂) ∈ D := by
      rw [hD, hmem]
      exact ⟨by rw [hx₁.1, hx₂.1]; exact ha, by rw [hx₁.2, hx₂.2]; exact hb⟩
    refine ⟨⟨(x₁, x₂), hx⟩, ?_⟩
    rw [hf]
    exact Prod.ext (Subtype.ext (Prod.ext hx₁.1 hx₂.1)) (Subtype.ext (Prod.ext hx₁.2 hx₂.2))
  have he : Equivalent (maslovForm (B₁.compl₁₂ r₁ r₁ + B₂.compl₁₂ r₂ r₂)
      (L₁.comap r₁ ⊓ L₁'.comap r₂) (L₂.comap r₁ ⊓ L₂'.comap r₂) (L₃.comap r₁ ⊓ L₃'.comap r₂))
      ((maslovForm B₁ L₁ L₂ L₃).prod (maslovForm B₂ L₁' L₂' L₃')) :=
    ⟨{ toLinearEquiv := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
       map_app' := fun x => by
        show (maslovForm B₁ L₁ L₂ L₃).prod (maslovForm B₂ L₁' L₂' L₃') (f x) = _
        rw [hf]
        simp [maslovForm] }⟩
  unfold maslovIndexB
  rw [he.sigPos_eq, he.sigNeg_eq, Goeritz.sigPos_prod, Goeritz.sigNeg_prod]
  push_cast
  ring

end LinearMap.BilinForm

namespace BordismB

open LinearMap.BilinForm

variable {S S' : ClosedOrientedManifold 2}

/-- The orthogonal sum of intersection forms of two closed oriented surfaces is an intersection
form of their disjoint union. -/
theorem ClosedOrientedManifold.IsCupPairing.sum
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    {β' : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.carrier ℝ 1)}
    (h : S.IsCupPairing (p := 1) (q := 1) ℝ β) (h' : S'.IsCupPairing (p := 1) (q := 1) ℝ β') :
    (S.sum S').IsCupPairing (p := 1) (q := 1) ℝ (singularCohomologyB.sumForm β β') := by
  obtain ⟨z₁, hz₁, hβ₁⟩ := h
  obtain ⟨z₂, hz₂, hβ₂⟩ := h'
  exact ⟨_, hz₁.sum hz₂, singularCohomologyB.sumForm_mk_mk hβ₁ hβ₂⟩

/-- The restrictions to the two summands identify the first real cohomology of a disjoint union
of two surfaces with the product of the first real cohomologies of the summands. -/
theorem bijective_prod_map_sumInl_map_sumInr (S S' : ClosedOrientedManifold 2) :
    Function.Bijective ((singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(S.carrier, S.carrier ⊕ S'.carrier))).prod
      (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(S'.carrier, S.carrier ⊕ S'.carrier)))) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have ha' : (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(S.carrier, S.carrier ⊕ S'.carrier)) a,
      singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(S'.carrier, S.carrier ⊕ S'.carrier)) a) = 0 := ha
    rw [Prod.mk_eq_zero] at ha'
    exact singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ 1 a ha'.1 ha'.2
  · rintro ⟨b₁, b₂⟩
    obtain ⟨c, hc₁, hc₂⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℝ ℝ 1 b₁ b₂
    exact ⟨c, Prod.ext hc₁ hc₂⟩

/-- **The Maslov index is additive under disjoint unions of surfaces**: for the orthogonal sum of
bilinear forms on the first real cohomologies of two surfaces, the Maslov index of three direct
sums of subspaces is the sum of the Maslov indices of the summands, when the two spaces of pairs
on which these are computed have finite dimension. -/
theorem maslovIndex_sumForm_sumLagrangian
    (β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1))
    (β' : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.carrier ℝ 1))
    (L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1))
    (L₁' L₂' L₃' : Submodule ℝ (singularCohomologyB ℝ S'.carrier ℝ 1))
    [FiniteDimensional ℝ (maslovDomain L₁ L₂ L₃)]
    [FiniteDimensional ℝ (maslovDomain L₁' L₂' L₃')] :
    (singularCohomologyB.sumForm β β').maslovIndexB (sumLagrangian L₁ L₁') (sumLagrangian L₂ L₂')
        (sumLagrangian L₃ L₃') =
      β.maslovIndexB L₁ L₂ L₃ + β'.maslovIndexB L₁' L₂' L₃' :=
  maslovIndex_add_of_bijective _ _ (bijective_prod_map_sumInl_map_sumInr S S') β β' L₁ L₂ L₃
    L₁' L₂' L₃'

end BordismB
