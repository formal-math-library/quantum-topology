/-
The pull-back of a principal bundle with discrete structure group along a continuous map.
-/
import Canon.FiniteGauge.PrincipalBundle
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Pull-backs of principal bundles

A principal `Γ`-bundle `P` over `X` and a continuous map `f : Y → X` give the principal
`Γ`-bundle `f^*P` over `Y` whose fibre over `y` is the fibre of `P` over `f y`.  For the
inclusion of a subspace, such as the boundary of a manifold or one end of a bordism, this is
the restriction of `P` to the subspace.

## Main definitions

* `FiniteGauge.PrincipalBundleB.pullback P f`: the pull-back `f^*P`.
-/

universe u v

namespace FiniteGauge

open CategoryTheory Topology

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The right action of the structure group on the fibre product of `Y` and the total space of
a principal bundle `P` over `X`, along a map `f : Y → X`: the group acts on the point of `P`
and leaves the point of `Y` fixed. -/
@[implicit_reducible] def pullbackMulAction (P : PrincipalBundleB Γ X) (f : C(Y, X)) :
    MulAction Γᵐᵒᵖ {q : Y × P.TotalSpace // f q.1 = P.proj q.2} where
  smul g q := ⟨(q.1.1, g • q.1.2), q.2.trans (P.isQuotientCoveringMap.map_smul g).symm⟩
  one_smul _ := Subtype.ext (Prod.ext rfl (one_smul _ _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext rfl (mul_smul _ _ _))

/-- The projection of the fibre product of `Y` and the total space of a principal bundle over
`X`, along a continuous map `f : Y → X`, onto `Y` is the quotient by a free, properly
discontinuous action of the structure group. -/
theorem isQuotientCoveringMap_pullback (P : PrincipalBundleB Γ X) (f : C(Y, X)) :
    letI := P.pullbackMulAction f
    IsQuotientCoveringMap
      (fun q : {q : Y × P.TotalSpace // f q.1 = P.proj q.2} => q.1.1) Γᵐᵒᵖ := by
  let := P.pullbackMulAction f
  have hp := P.isQuotientCoveringMap
  refine
    { toIsQuotientMap := ?_
      continuous_const_smul := fun g => ?_
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · refine IsOpenMap.isQuotientMap ?_ (continuous_fst.comp continuous_subtype_val) ?_
    · intro W hW
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hW
      obtain ⟨A, B, hA, hB, hqA, hqB, hAB⟩ := isOpen_prod_iff.mp hO q.1.1 q.1.2 hq
      have hBo : IsOpen (P.proj '' B) := hp.isCoveringMap.isOpenMap B hB
      have hmem : f ⁻¹' (P.proj '' B) ∩ A ∈ 𝓝 q.1.1 :=
        ((hBo.preimage f.continuous).inter hA).mem_nhds ⟨⟨q.1.2, hqB, q.2.symm⟩, hqA⟩
      filter_upwards [hmem] with y hy
      obtain ⟨⟨e, he, hye⟩, hyA⟩ := hy
      exact ⟨⟨(y, e), hye.symm⟩, hAB (Set.mk_mem_prod hyA he), rfl⟩
    · intro y
      obtain ⟨e, he⟩ := hp.surjective (f y)
      exact ⟨⟨(y, e), he.symm⟩, rfl⟩
  · exact Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      ((hp.continuous_const_smul g).comp (continuous_snd.comp continuous_subtype_val))) _
  · intro q₁ q₂
    constructor
    · intro h
      have h' : q₁.1.1 = q₂.1.1 := h
      have h2 : P.proj q₁.1.2 = P.proj q₂.1.2 := by rw [← q₁.2, ← q₂.2, h']
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp h2
      exact ⟨g, Subtype.ext (Prod.ext h'.symm hg)⟩
    · rintro ⟨g, rfl⟩
      rfl
  · intro q
    obtain ⟨U, hU, hgU⟩ := hp.disjoint q.1.2
    refine ⟨(fun q' : {q : Y × P.TotalSpace // f q.1 = P.proj q.2} => q'.1.2) ⁻¹' U,
      (continuous_snd.comp continuous_subtype_val).continuousAt hU, fun g => ?_⟩
    rintro ⟨_, ⟨b, hb, rfl⟩, hc⟩
    exact hgU g ⟨g • b.1.2, ⟨b.1.2, hb, rfl⟩, hc⟩

/-- The **pull-back** `f^*P` of a principal `Γ`-bundle `P` over `X` along a continuous map
`f : Y → X`: the principal `Γ`-bundle over `Y` whose total space is the fibre product of `Y`
and the total space of `P`, the space of the pairs `(y, e)` with `f y` the image of `e` in `X`;
the group acts on `e`, and the projection sends `(y, e)` to `y`.  Its fibre over `y` is the
fibre of `P` over `f y`.  When `f` is the inclusion of a subspace, such as the boundary of a
manifold or an end of a bordism, this is the **restriction** of `P` to the subspace.

See more: standard textbooks
Convention: the total space is the subspace of the pairs `(y, e)` of the product of `Y` and the total space of `P` with `f y` the image of `e`; the restriction of a bundle to a subspace is its pull-back along the inclusion, which is isomorphic to the part of the bundle over the subspace. -/
def pullback (P : PrincipalBundleB Γ X) (f : C(Y, X)) : PrincipalBundleB Γ Y :=
  letI := P.pullbackMulAction f
  { TotalSpace := {q : Y × P.TotalSpace // f q.1 = P.proj q.2}
    proj := fun q => q.1.1
    isQuotientCoveringMap := P.isQuotientCoveringMap_pullback f }

end PrincipalBundleB

end FiniteGauge
