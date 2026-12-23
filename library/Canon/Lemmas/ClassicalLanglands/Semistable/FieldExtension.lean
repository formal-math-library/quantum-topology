/-
Semistable families of bundles through their members over larger fields.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.AlgebraicClosure
import Canon.Lemmas.ClassicalLanglands.Semistable.AdjointExtension
import Canon.Lemmas.ClassicalLanglands.Semistable.OnCurve

/-!
# Semistable families of bundles over a field

Let `G` be a connected reductive group over a field `k` of characteristic zero and `P` a family of
`G`-bundles on a curve `C`. Over each point of the base in an algebraically closed field `K`, the
family has a member: a bundle under `G_K` on the curve `C_K`. All members are semistable exactly if
their adjoint bundles, which are the inverse images of that of `P`, have no subbundles of positive
degree.

## Main results

* `ClassicalLanglands.Bun.isSemistable_iff_hasSemistableAdjoint`
* `ClassicalLanglands.Bun.isSemistable_eq_hasSemistableAdjoint`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open ClassicalLanglands hiding associatedBundle

namespace FurtherNotions.Semistable

open Scheme.Modules

/-- The submodules of isomorphic modules on a curve have the same degrees. -/
theorem forall_degree_nonpos_of_iso {Z : Scheme.{u}} {K : Type u} [Field K]
    {f : Z ⟶ Spec (.of K)} {M N : Z.Modules} (e : M ≅ N)
    (h : ∀ (F : Z.Modules) (i : F ⟶ M) (r : ℕ), Mono i → IsLocallyFreeOfRank r F →
      ∀ d, (det F r).HasLineDegree f d → d ≤ 0) (F : Z.Modules) (i : F ⟶ N) (r : ℕ) (_ : Mono i) :
    IsLocallyFreeOfRank r F → ∀ d, (det F r).HasLineDegree f d → d ≤ 0 :=
  h F (i ≫ e.inv) r (mono_comp _ _)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))} {K : Type u} [Field K] [Algebra k K]

/-- The adjoint bundle of a member of a family, as a bundle under the group over the larger field,
is the restriction of the adjoint bundle of the family. -/
theorem nonempty_adjointBundle_iso_pullback
    {a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    {s : (Spec (.of K)).asOver (Spec (.of k)) ⟶ a.base}
    {P : SchemeTorsor ((Spec (CommRingCat.of (K ⊗[k] H))).asOver (Spec (CommRingCat.of K)))
      ((Over.pullback (Spec (.of K) ↘ Spec (.of k))).obj C)}
    (h : P.IsInverseImage a.torsor (C ◁ s).left) :
    Nonempty (P.adjointBundle ≅ (a.torsor.pullback (C ◁ s)).adjointBundle) := by
  obtain ⟨e⟩ := h.nonempty_adjointBundle_iso
  let c : (pullback (C ◁ s).left).obj a.torsor.adjointBundle ⟶
      (a.torsor.pullback (C ◁ s)).adjointBundle :=
    LanglandsSpectral.pullbackComparison (.ofPullback a.torsor (C ◁ s)) _
  have hc : IsIso c := LanglandsSpectral.isIso_pullbackComparison _ _
  exact ⟨e.trans (@asIso _ _ _ _ c hc)⟩

end FurtherNotions.Semistable

open FurtherNotions.Semistable SchemeTorsor

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)

include hH

/-- **Semistable families of bundles** under a connected reductive group are those without subbundles
of positive degree in the adjoint bundles of the members. -/
theorem isSemistable_iff_hasSemistableAdjoint {C : Over (Spec (CommRingCat.of k))}
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    a.IsSemistable ↔ a.HasSemistableAdjoint := by
  constructor
  · intro h K _ _ b s hC
    obtain ⟨φ, rfl⟩ := Spec.map_surjective b
    let _ : Algebra k K := φ.hom.toAlgebra
    have := charZero_of_injective_algebraMap (algebraMap k K).injective
    have := HopfAlgebra.connectedSpace_extension k H K
    have : IsSmoothProjectiveCurve ((Over.pullback (Spec (.of K) ↘ Spec (.of k))).obj C).hom := hC
    obtain ⟨P, hP⟩ := exists_isInverseImage (K := K)
      (Y' := (Over.pullback (Spec (.of K) ↘ Spec (.of k))).obj C) (f := (C ◁ s).left) a.torsor
      ((Over.w (C ◁ s)).trans Limits.pullback.condition)
    obtain ⟨e⟩ := nonempty_adjointBundle_iso_pullback hP
    exact ⟨hH, forall_degree_nonpos_of_iso e ((isSemistable_hom_iff P).1 (h K s P hP)).2⟩
  · intro h K _ _ _ _ s hC P hP
    have := HopfAlgebra.connectedSpace_extension k H K
    obtain ⟨e⟩ := nonempty_adjointBundle_iso_pullback hP
    have hC' : IsSmoothProjectiveCurve (snd C (Over.mk (Spec (.of K) ↘ Spec (.of k)))).left := hC
    exact (isSemistable_hom_iff P).2
      ⟨hH.extension_of_charZero K, forall_degree_nonpos_of_iso e.symm (h K _ s).2⟩

/-- The semistable families are those without subbundles of positive degree in the adjoint
bundles. -/
theorem isSemistable_eq_hasSemistableAdjoint (C : Over (Spec (CommRingCat.of k))) :
    (IsSemistable : ObjectProperty (Bun C ((Spec (.of H)).asOver (Spec (.of k))))) =
      HasSemistableAdjoint :=
  funext fun a ↦ propext (isSemistable_iff_hasSemistableAdjoint hH a)

end ClassicalLanglands.Bun
