/-
Semistable bundles through their adjoint bundles.
-/
import Canon.ClassicalLanglands.BunSemistable
import Canon.Lemmas.ClassicalLanglands.Semistable.Adjoint
import Canon.Lemmas.ClassicalLanglands.TorsorPullIso
import Canon.Lemmas.FurtherNotions.Semistable.ParabolicReductions

/-!
# Semistable bundles through their adjoint bundles

A bundle under a connected reductive group on a smooth projective curve is semistable exactly if no
subbundle of its adjoint bundle has positive degree.

## Main results

* `AlgebraicGeometry.SchemeTorsor.isSemistable_iff_hasSemistableAdjoint`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))}

namespace AlgebraicGeometry.SchemeTorsor

section

variable {Y : Over (Spec (CommRingCat.of k))} {K : Type u} [Field K] {f : Y.left ⟶ Spec (.of K)}
  [IsSmoothProjectiveCurve f] {P Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}

/-- Without subbundles of positive degree in the adjoint bundle a bundle is semistable. -/
theorem HasSemistableAdjoint.isSemistable (h : P.HasSemistableAdjoint f) : P.IsSemistable f :=
  ⟨h.1, fun _ _ _ _ _ _ q hπ hq hact _ ↦
    FurtherNotions.Semistable.hasLineDegree_nonpos_of_reduction hπ.1 ⟨q, hq, hact⟩ h.2⟩

omit [Algebra.FiniteType k H] in
/-- A bundle isomorphic to a semistable one is semistable. -/
theorem IsSemistable.of_iso (e : P ≅ Q) (h : P.IsSemistable f) : Q.IsSemistable f := by
  refine ⟨h.1, fun H' _ _ _ π R q hπ hq hact ↦ h.2 H' π R (q ≫ e.inv.hom) hπ ?_ ?_⟩
  · rw [Category.assoc, e.inv.hom_proj, hq]
  · rw [reassoc_of% hact, e.inv.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]

end

variable [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve C.hom]

/-- **Semistable bundles** are those without subbundles of positive degree in the adjoint bundle. -/
theorem isSemistable_iff_hasSemistableAdjoint {K : Type u} [Field K] [IsAlgClosed K]
    {b : Spec (.of K) ⟶ Spec (.of k)} [hb : IsSmoothProjectiveCurve (snd C (Over.mk b)).left]
    (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (C ⊗ Over.mk b)) :
    P.IsSemistable (snd C (Over.mk b)).left ↔
      P.HasSemistableAdjoint (snd C (Over.mk b)).left := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  let _ : Algebra k K := φ.hom.toAlgebra
  have : IsSmoothProjectiveCurve (snd C ((Spec (.of K)).asOver (Spec (.of k)))).left := hb
  exact and_congr_right fun hH ↦ FurtherNotions.Semistable.forall_parabolic_nonpos_iff hH P

end AlgebraicGeometry.SchemeTorsor
