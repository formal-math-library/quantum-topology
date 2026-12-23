import Canon.DerivedGeometry.SingularityFunctional
import Canon.Lemmas.DerivedGeometry.SingularSupport.ClassPullback

/-!
# Functionals on classes of degree two along smooth maps

Along a smooth map of quasi-smooth algebras of finite type a point of the singularities of the
source over a point of the target is the image of exactly one point of the singularities of the
target over it.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 2.4.

## Main results

* `DerivedGeometry.DG.existsUnique_singularityFunctionals_of_smooth`
* `DerivedGeometry.DG.ext_singularityFunctionals_of_smooth`
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {A B : CommDGAlgCat.{u} k}
  [Fact (IsSemifree A)] [Fact (IsSemifree B)] (hA : IsSemifree A) (hB : IsSemifree B)
  [Algebra.FiniteType k A.zeroHomology] [Algebra.FiniteType k B.zeroHomology]
  (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) (hqB : IsQuasiSmoothAlgebra ⟨B, hB⟩)
  {f : A ⟶ B} (hflat : IsFlatMap f) (hs : (zeroHomologyMap f).toRingHom.Smooth)
  {K : Type u} [CommRing K] {w : zeroHomology B →+* K}
include hA hB hqA hqB hflat hs

/-- A functional on the classes of the target is determined on the related classes. -/
theorem ext_singularityFunctionals_of_smooth {P Q : singularityFunctionals w}
    (h : ∀ ξ η, IsRelatedClass f ξ η → P.1 η = Q.1 η) : P = Q := by
  refine Subtype.ext (AddMonoidHom.ext fun η => ?_)
  have hη : η ∈ Submodule.span B.zeroHomology {ξ' | ∃ ξ, IsRelatedClass f ξ ξ'} := by
    rw [(exists_isRelatedClass_and_span_eq_top hA hB hqA hqB hflat hs).2]
    exact Submodule.mem_top
  induction hη using Submodule.span_induction with
  | mem η hη =>
    obtain ⟨ξ, hξ⟩ := hη
    exact h ξ η hξ
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul r a _ ha => rw [P.2, Q.2, ha]

/-- **A point of the singularities of the source over a point of the target is the image of exactly
one point of the singularities of the target.** -/
theorem existsUnique_singularityFunctionals_of_smooth
    (Λ : singularityFunctionals (w.comp (zeroHomologyMap f).toRingHom)) :
    ∃! P : singularityFunctionals w, ∀ ξ η, IsRelatedClass f ξ η → P.1 η = Λ.1 ξ := by
  obtain ⟨l, hl, hlΛ⟩ := exists_extension_pullbackClass hA hB hqA w Λ.1 Λ.2
  let P : singularityFunctionals w := ⟨l.comp (tangentClassMap f).toAddMonoidHom, fun c η =>
    (congrArg l (map_smul (tangentClassMap f) c η)).trans (hl c _)⟩
  have hP : ∀ ξ η, IsRelatedClass f ξ η → P.1 η = Λ.1 ξ := fun ξ η h =>
    (congrArg l ((isRelatedClass_iff_tangentClassMap f).1 h)).trans (hlΛ ξ)
  exact ⟨P, hP, fun Q hQ => ext_singularityFunctionals_of_smooth hA hB hqA hqB hflat hs
    fun ξ η h => (hQ ξ η h).trans (hP ξ η h).symm⟩

end DerivedGeometry.DG
