import Canon.AlgebraicGeometry.Group.Torsor.Connection.Degree
import Canon.Lemmas.ComplementaryLemmas.ConstantGroup.Equivalence
import Canon.Lemmas.ComplementaryLemmas.TorsorDegree.Family
import Canon.Lemmas.ComplementaryLemmas.TorsorDegree.Torus
import Canon.Lemmas.MainEquivalence.CurveClasses.ConstantDegree

/-!
# Families of bundles of each degree

A family of bundles on a curve has exactly one degree if its base is connected. For a torus each
linear form on the characters is the degree of a family over each base.

## Main results

* `ComplementaryLemmas.ConstantGroup.existsUnique_hasDegree`: the degree exists and is unique.
* `ComplementaryLemmas.ConstantGroup.exists_hasDegree_torus`: each linear form is the degree of a family.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace ComplementaryLemmas.ConstantGroup

open TorsorDegree

attribute [local instance] grpObjSpec Over.grpObjMkPullbackSnd

variable {X : Scheme.{u}} {k : Type u} [Field k] [IsAlgClosed k] {q : X ⟶ Spec (CommRingCat.of k)}
  [IsSmoothProjectiveCurve q]

/-- **A family of bundles with a connected base has exactly one degree.** -/
theorem existsUnique_hasDegree {H : Type u} [CommRing H] [HopfAlgebra k H]
    (F : BunG q (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k))) [ConnectedSpace F.base.left] :
    ∃! u, F.HasDegree u :=
  have : IsSmoothProjectiveCurve (Over.mk q).hom := ‹_›
  existsUnique_familyDegree (S := F.base) ((toBun q _).obj F).torsor

variable (q) in
/-- **Each linear form on the characters of a torus is the degree of a family of bundles**, over
each base. -/
theorem exists_hasDegree_torus {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {Λ : Type*} [AddCommGroup Λ] (e : H ≃ₐc[k] AddMonoidAlgebra k Λ)
    (T : Over (Spec (CommRingCat.of k))) (u : Additive (GroupLike k H) →+ ℤ) :
    ∃ F : BunG q (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k)),
      F.base = T ∧ F.HasDegree u := by
  have : IsSmoothProjectiveCurve (Over.mk q).hom := ‹_›
  obtain ⟨P, hP⟩ := exists_hasLineDegree_torus (Over.mk q) e u
  obtain ⟨F, ⟨i⟩⟩ := exists_toBun_torsor_iso (P.pullback (fst (Over.mk q) T))
  let m := (SchemeTorsor.MapOver.ofIso i).compOver (.ofPullback P (fst (Over.mk q) T))
    (Category.id_comp _)
  exact ⟨⟨T, F⟩, rfl, fun χ => ((hP χ).hasFibreDegree T).of_iso
    (@asIso _ _ _ _ _ (LanglandsSpectral.isIso_pullbackComparison m (characterLine χ)))⟩

end ComplementaryLemmas.ConstantGroup
