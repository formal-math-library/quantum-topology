/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DerivedGeometry.SingularSupport.PullbackClass
import Mathlib.Algebra.Category.Ring.Basic

/-!
# The singularities of `Z` over `Z'` are the base change of those of `Z`

For a map `Z' → Z` of affine dg schemes, with `Z` quasi-smooth and of finite type, the scheme
`Sing(Z)_{Z'}` is the classical fibre product of `Sing(Z)` and `Z'` over `Z`, as in 2.4.1 of
Arinkin and Gaitsgory's article.

## Main results

* `DerivedGeometry.DG.isPushout_singularityProjection`: the fibre product, on functions.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {A B : CommDGAlgCat.{u} k}
  [Fact (IsSemifree A)] [Algebra.FiniteType k A.zeroHomology]

/-- **The singularities of `Z` over `Z'` are the fibre product** of the singularities of `Z` and
the classical scheme of `Z'` over that of `Z`, for quasi-smooth `Z`. -/
theorem isPushout_singularityProjection (hB : IsSemifree B)
    (hA : IsQuasiSmoothAlgebra ⟨A, Fact.out⟩) (f : A ⟶ B) :
    IsPushout (CommRingCat.ofHom (algebraMap A.zeroHomology (SingularityRing A)))
      (CommRingCat.ofHom (zeroHomologyMap f).toRingHom)
      (CommRingCat.ofHom (singularityProjection f))
      (CommRingCat.ofHom (algebraMap B.zeroHomology (SingularityRingAlong f))) := by
  have h (s : Limits.PushoutCocone (CommRingCat.ofHom (algebraMap A.zeroHomology
      (SingularityRing A))) (CommRingCat.ofHom (zeroHomologyMap f).toRingHom)) :=
    exists_singularityRingAlong_eval Fact.out hB hA f s.inl.hom s.inr.hom
      (congrArg CommRingCat.Hom.hom s.condition).symm
  choose ev hA' hB' using h
  refine ⟨⟨CommRingCat.hom_ext (RingHom.ext fun a => singularityProjection_algebraMap f a)⟩,
    ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s => CommRingCat.ofHom (ev s))
      (fun s => CommRingCat.hom_ext (hA' s)) (fun s => CommRingCat.hom_ext (hB' s))
      fun s m hl hr => CommRingCat.hom_ext (RingHom.ext fun x => ?_)⟩⟩
  have hl' := RingHom.congr_fun ((congrArg CommRingCat.Hom.hom hl).trans (hA' s).symm)
  have hr' := RingHom.congr_fun ((congrArg CommRingCat.Hom.hom hr).trans (hB' s).symm)
  change m.hom x = ev s x
  induction x using SymmetricAlgebra.induction with
  | algebraMap b => exact hr' b
  | ι ζ =>
    have hζ : ζ ∈ Submodule.span B.zeroHomology (Set.range (pullbackClass f)) :=
      span_range_pullbackClass Fact.out hB hA f ▸ Submodule.mem_top
    induction hζ using Submodule.span_induction with
    | mem ζ hζ =>
      obtain ⟨ξ, rfl⟩ := hζ
      rw [← singularityProjection_ι]
      exact hl' _
    | zero => rw [map_zero, map_zero, map_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
    | smul c a _ ha =>
      rw [map_smul, Algebra.smul_def, map_mul, map_mul, ha]
      exact congrArg (· * _) (hr' c)
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end DerivedGeometry.DG
