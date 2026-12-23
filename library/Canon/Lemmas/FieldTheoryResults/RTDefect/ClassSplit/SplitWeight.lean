/-
Weights of extended bordisms read between other Lagrangian subspaces of their ends.
-/
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.ComponentLagrangian
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartCohomology

/-!
# Weights at split Lagrangian subspaces

An extended bordism composed at both ends with cylinders that change the Lagrangian subspaces
has a weight that is computed from the Maslov indices at its ends.  These weights compose with
the correction of the new subspaces alone, so at split subspaces the correction of a gluing is
the sum of the corrections of the gluings of the parts.

## Main definitions

* `FieldTheoryResults.RTDefect.surfaceIntersectionForm`: the intersection form of a surface.
* `FieldTheoryResults.RTDefect.conjugatedWeight M a a'`: the weight of `M` read between `a` and `a'`.

## Main results

* `FieldTheoryResults.RTDefect.conjugatedWeight_isGluing`: the conjugated weight of a gluing.
* `FieldTheoryResults.RTDefect.conjugatedWeight_isGluing_split`: the same at split subspaces.
* `FieldTheoryResults.RTDefect.conjugatedWeight_sum`, `FieldTheoryResults.RTDefect.conjugatedWeight_cylinder`.
-/

open scoped Manifold ContDiff
open Set Function BordismB AlgebraicTopology

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- The intersection form of a closed oriented surface. -/
def surfaceIntersectionForm (S : ClosedOrientedManifold 2) :
    LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
  (exists_isCupPairing S).choose

/-- The intersection form is a cup pairing. -/
theorem isCupPairing_surfaceIntersectionForm (S : ClosedOrientedManifold 2) :
    S.IsCupPairing (p := 1) (q := 1) ℝ (surfaceIntersectionForm S) :=
  (exists_isCupPairing S).choose_spec

/-- A Lagrangian subspace is one for the intersection form. -/
theorem isLagrangianB_surfaceIntersectionForm {S : ClosedOrientedManifold 2}
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} (h : S.IsLagrangianB L) :
    (surfaceIntersectionForm S).IsLagrangianB L :=
  h.of_isCupPairing (isCupPairing_surfaceIntersectionForm S)

section Maslov

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {β : LinearMap.BilinForm ℝ V} {A B F : Submodule ℝ V}

/-- The Maslov index vanishes when the outer subspaces coincide. -/
theorem maslovIndexB_self_outer (hβ : β.IsAlt) (hB : β.IsLagrangianB B) (hF : β.IsLagrangianB F) :
    β.maslovIndexB B F B = 0 := by
  rw [LinearMap.BilinForm.maslovIndexB_rotate hβ hB hB hF,
    LinearMap.BilinForm.maslovIndexB_rotate hβ hF hB hB]
  exact LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic β F hB.1

/-- The Maslov index changes its sign when the last two subspaces are exchanged. -/
theorem maslovIndexB_swap_right (hβ : β.IsAlt) (hA : β.IsLagrangianB A) (hB : β.IsLagrangianB B)
    (hF : β.IsLagrangianB F) : β.maslovIndexB A F B = -β.maslovIndexB A B F := by
  have h := LinearMap.BilinForm.maslovIndexB_cocycle hβ hA hB hF hB
  rw [LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic β A hB.1,
    maslovIndexB_self_outer hβ hB hF] at h
  omega

end Maslov

variable {S T U : ExtendedSurface}

/-- The weight of `M` read between the subspaces `a` and `a'`: the weight of its composite with
the cylinders from `a` to the subspace of the incoming end and from that of the outgoing end to
`a'`. -/
def conjugatedWeight (M : ExtendedBordismB S T)
    (a : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (a' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)) : ℤ :=
  M.weight -
      (surfaceIntersectionForm S.surface).maslovIndexB a S.lagrangian
        (M.toBordismB.pullLagrangian T.lagrangian) -
    (surfaceIntersectionForm T.surface).maslovIndexB (M.toBordismB.pushLagrangian a) T.lagrangian a'

/-- **The conjugated weight of a gluing**: the sum of those of the pieces minus the Maslov index
of the new subspaces. -/
theorem conjugatedWeight_isGluing {M : ExtendedBordismB S T} {M' : ExtendedBordismB T U}
    {X : ExtendedBordismB S U} {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : M'.toBordismB.carrier → X.toBordismB.carrier} (hg : M.IsGluing M' X j₁ j₂)
    {a : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    {b : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)}
    {c : Submodule ℝ (singularCohomologyB ℝ U.surface.carrier ℝ 1)}
    (ha : S.surface.IsLagrangianB a) (hb : T.surface.IsLagrangianB b)
    (hc : U.surface.IsLagrangianB c) :
    conjugatedWeight X a c = conjugatedWeight M a b + conjugatedWeight M' b c -
      (surfaceIntersectionForm T.surface).maslovIndexB (M.toBordismB.pushLagrangian a) b
        (M'.toBordismB.pullLagrangian c) := by
  obtain ⟨hg, β, hβ, hw⟩ := hg
  obtain rfl : β = surfaceIntersectionForm T.surface :=
    hβ.eq (k := 1) (isCupPairing_surfaceIntersectionForm _)
  have hS := isCupPairing_surfaceIntersectionForm S.surface
  have hU := isCupPairing_surfaceIntersectionForm U.surface
  replace ha := isLagrangianB_surfaceIntersectionForm ha
  replace hb := isLagrangianB_surfaceIntersectionForm hb
  replace hc := isLagrangianB_surfaceIntersectionForm hc
  have hA := isLagrangianB_surfaceIntersectionForm S.isLagrangian
  have hF := isLagrangianB_surfaceIntersectionForm T.isLagrangian
  have hG := isLagrangianB_surfaceIntersectionForm U.isLagrangian
  have hMa := M.toBordismB.isLagrangianB_pushLagrangian hS hβ ha
  have hG' := M'.toBordismB.isLagrangianB_pullLagrangian hβ hU hG
  have : FiniteDimensional ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have h₁ := M.toBordismB.maslovIndexB_exchange hS hβ ha hA hF hG'
  have h₂ := M'.toBordismB.maslovIndexB_exchange hβ hU hMa hb hG hc
  have h₃ := LinearMap.BilinForm.maslovIndexB_cocycle hβ.isAlt hMa hb hF hG'
  have h₄ := maslovIndexB_swap_right hβ.isAlt hMa hb hF
  simp only [conjugatedWeight, hw, hg.pushLagrangian_eq, hg.pullLagrangian_eq]
  omega

/-- Between the subspaces of the ends the conjugated weight is the weight. -/
theorem conjugatedWeight_self (M : ExtendedBordismB S T) :
    conjugatedWeight M S.lagrangian T.lagrangian = M.weight := by
  have hS := isCupPairing_surfaceIntersectionForm S.surface
  have hT := isCupPairing_surfaceIntersectionForm T.surface
  have hA := isLagrangianB_surfaceIntersectionForm S.isLagrangian
  have hF := isLagrangianB_surfaceIntersectionForm T.isLagrangian
  have hF' := M.toBordismB.isLagrangianB_pullLagrangian hS hT hF
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : FiniteDimensional ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  rw [conjugatedWeight, LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ hF.1,
    LinearMap.BilinForm.maslovIndexB_rotate hS.isAlt hF' hA hA,
    LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ hA.1, sub_zero, sub_zero]

/-- The cylinder over a surface between two subspaces, read between two others. -/
theorem conjugatedWeight_cylinder (S : ClosedOrientedManifold 2)
    {L L' a a' : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} (hL : S.IsLagrangianB L)
    (hL' : S.IsLagrangianB L') :
    conjugatedWeight (ExtendedBordismB.cylinder S hL hL') a a' =
      -(surfaceIntersectionForm S).maslovIndexB a L L' -
        (surfaceIntersectionForm S).maslovIndexB a L' a' := by
  have e₁ : (cylinder S).pullLagrangian L' = L' := map_comap_map_outEnd_cylinder _ L'
  have e₂ : (cylinder S).pushLagrangian a = a := map_comap_map_inEnd_cylinder _ a
  simp only [conjugatedWeight, ExtendedBordismB.cylinder, e₁, e₂]
  ring

/-- The conjugated weight is additive for disjoint unions. -/
theorem conjugatedWeight_sum {S' T' : ExtendedSurface} (M : ExtendedBordismB S T)
    (M' : ExtendedBordismB S' T')
    (a : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (a' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (b : Submodule ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1))
    (b' : Submodule ℝ (singularCohomologyB ℝ T'.surface.carrier ℝ 1)) :
    conjugatedWeight (M.sum M') (sumLagrangian a b) (sumLagrangian a' b') =
      conjugatedWeight M a a' + conjugatedWeight M' b b' := by
  have := singularCohomologyB.finite_one_of_compactSpace (R := ℝ) (A := ℝ) (𝓡 2) S.surface.carrier
  have := singularCohomologyB.finite_one_of_compactSpace (R := ℝ) (A := ℝ) (𝓡 2) S'.surface.carrier
  have := singularCohomologyB.finite_one_of_compactSpace (R := ℝ) (A := ℝ) (𝓡 2) T.surface.carrier
  have := singularCohomologyB.finite_one_of_compactSpace (R := ℝ) (A := ℝ) (𝓡 2) T'.surface.carrier
  have eS : surfaceIntersectionForm (S.sum S').surface = singularCohomologyB.sumForm
      (surfaceIntersectionForm S.surface) (surfaceIntersectionForm S'.surface) :=
    (isCupPairing_surfaceIntersectionForm _).eq (k := 1)
      ((isCupPairing_surfaceIntersectionForm S.surface).sumForm
        (isCupPairing_surfaceIntersectionForm S'.surface))
  have eT : surfaceIntersectionForm (T.sum T').surface = singularCohomologyB.sumForm
      (surfaceIntersectionForm T.surface) (surfaceIntersectionForm T'.surface) :=
    (isCupPairing_surfaceIntersectionForm _).eq (k := 1)
      ((isCupPairing_surfaceIntersectionForm T.surface).sumForm
        (isCupPairing_surfaceIntersectionForm T'.surface))
  simp only [conjugatedWeight, eS, eT]
  have e₁ : (M.sum M').toBordismB.pullLagrangian (T.sum T').lagrangian = sumLagrangian
      (M.toBordismB.pullLagrangian T.lagrangian) (M'.toBordismB.pullLagrangian T'.lagrangian) :=
    map_comap_map_outEnd_sum M.toBordismB M'.toBordismB T.lagrangian T'.lagrangian
  have e₂ : (M.sum M').toBordismB.pushLagrangian (sumLagrangian a b) = sumLagrangian
      (M.toBordismB.pushLagrangian a) (M'.toBordismB.pushLagrangian b) :=
    map_comap_map_inEnd_sum M.toBordismB M'.toBordismB a b
  rw [e₁, e₂]
  show M.weight + M'.weight -
      (singularCohomologyB.sumForm _ _).maslovIndexB _
        (sumLagrangian S.lagrangian S'.lagrangian) _ -
      (singularCohomologyB.sumForm _ _).maslovIndexB _
        (sumLagrangian T.lagrangian T'.lagrangian) _ =
    _
  rw [maslovIndex_sumForm_sumLagrangian, maslovIndex_sumForm_sumLagrangian]
  ring

section Split

variable {K : Type*} {M : ExtendedBordismB S T} {M' : ExtendedBordismB T U}
  {X : ExtendedBordismB S U} {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : M'.toBordismB.carrier → X.toBordismB.carrier}
  {cS : LocallyConstant S.surface.carrier K} {cT : LocallyConstant T.surface.carrier K}
  {cU : LocallyConstant U.surface.carrier K} {J : Finset K}
  (c₁ : LocallyConstant M.toBordismB.carrier K) (c₂ : LocallyConstant M'.toBordismB.carrier K)
  (hS₁ : ∀ x, c₁ (M.toBordismB.inEnd x) = cS x) (hT₁ : ∀ y, c₁ (M.toBordismB.outEnd y) = cT y)
  (hT₂ : ∀ y, c₂ (M'.toBordismB.inEnd y) = cT y) (hU₂ : ∀ z, c₂ (M'.toBordismB.outEnd z) = cU z)

/-- **The conjugated weight of a gluing at split subspaces**: the correction is the sum of the
corrections of the gluings of the parts. -/
theorem conjugatedWeight_isGluing_split (hJ₁ : ∀ w, c₁ w ∈ J) (hJ₂ : ∀ w, c₂ w ∈ J)
    (hg : M.IsGluing M' X j₁ j₂)
    {a : ∀ r, Submodule ℝ (singularCohomologyB ℝ (manifoldPart S.surface cS r).carrier ℝ 1)}
    {b : ∀ r, Submodule ℝ (singularCohomologyB ℝ (manifoldPart T.surface cT r).carrier ℝ 1)}
    {c : ∀ r, Submodule ℝ (singularCohomologyB ℝ (manifoldPart U.surface cU r).carrier ℝ 1)}
    (ha : ∀ r, (manifoldPart S.surface cS r).IsLagrangianB (a r))
    (hb : ∀ r, (manifoldPart T.surface cT r).IsLagrangianB (b r))
    (hc : ∀ r, (manifoldPart U.surface cU r).IsLagrangianB (c r)) :
    conjugatedWeight X (splitLagrangian _ cS a) (splitLagrangian _ cU c) =
      conjugatedWeight M (splitLagrangian _ cS a) (splitLagrangian _ cT b) +
        conjugatedWeight M' (splitLagrangian _ cT b) (splitLagrangian _ cU c) -
      ∑ r ∈ J, (surfaceIntersectionForm (manifoldPart T.surface cT r)).maslovIndexB
        ((bordismPart M.toBordismB c₁ hS₁ hT₁ r).pushLagrangian (a r)) (b r)
        ((bordismPart M'.toBordismB c₂ hT₂ hU₂ r).pullLagrangian (c r)) := by
  have hJT : ∀ y, cT y ∈ J := fun y => hT₁ y ▸ hJ₁ _
  rw [conjugatedWeight_isGluing hg
    (isLagrangianB_splitLagrangian (fun x => hS₁ x ▸ hJ₁ _) ha)
    (isLagrangianB_splitLagrangian hJT hb)
    (isLagrangianB_splitLagrangian (fun z => hU₂ z ▸ hJ₂ _) hc),
    pushLagrangian_splitLagrangian M.toBordismB hS₁ hT₁ hJ₁,
    pullLagrangian_splitLagrangian M'.toBordismB hT₂ hU₂ hJ₂,
    maslovIndexB_splitLagrangian hJT (isCupPairing_surfaceIntersectionForm _)
      (fun r => isCupPairing_surfaceIntersectionForm _), ← Finset.sum_coe_sort J]

end Split

end FieldTheoryResults.RTDefect

end
