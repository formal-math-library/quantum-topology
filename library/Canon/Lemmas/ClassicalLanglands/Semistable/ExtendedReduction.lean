/-
Reductions of bundles over a field that is extended to itself.
-/
import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.ParabolicIso
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PointsHom
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.LanglandsSpectral.LS.GroupResidueDuality
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Reductions over a field that is extended to itself

A family of bundles over a field `k` is tested over fields `K` over `k`, on the scheme `C_K` and
with the group `G_K`. For `K = k` these are the product of `C` with a point and `G` up to an
isomorphism, and the reductions of a bundle to parabolic subgroups are carried along, with the
degrees of their adjoint bundles.

## Main results

* `FurtherNotions.Semistable.exists_extended_reduction`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsTheory.BunPicard LanglandsSpectral Module
open scoped TensorProduct

namespace FurtherNotions.Semistable

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {C : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (C ⊗ (Spec (.of k)).asOver (Spec (.of k)))}
  {R : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
    (C ⊗ (Spec (.of k)).asOver (Spec (.of k)))} {π : H →ₐc[k] H'}

/-- A reduction of a bundle on the product of `C` with a point to a parabolic subgroup is one of a
bundle under the group `Spec (k ⊗ H)` on the change of base of `C` along the identity of `k`, with
an adjoint bundle of the same degree. -/
theorem exists_extended_reduction (hπ : IsParabolic π) (w : TorsorMapAlong π R E) {d : ℤ}
    (hd : (Scheme.Modules.det R.adjointBundle (finrank k (PointDerivation k H'))).HasLineDegree
      (snd C ((Spec (.of k)).asOver (Spec (.of k)))).left d) :
    ∃ (P : SchemeTorsor ((Spec (.of (k ⊗[k] H))).asOver (Spec (.of k)))
        ((Over.pullback (Spec (.of k) ↘ Spec (.of k))).obj C)) (ρ : k ⊗[k] H →ₐc[k] H')
      (R' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        ((Over.pullback (Spec (.of k) ↘ Spec (.of k))).obj C)),
      IsParabolic ρ ∧ Nonempty (TorsorMapAlong ρ R' P) ∧
        (Scheme.Modules.det R'.adjointBundle (finrank k (PointDerivation k H'))).HasLineDegree
          ((Over.pullback (Spec (.of k) ↘ Spec (.of k))).obj C).hom d := by
  let e := Bialgebra.TensorProduct.lid k H
  have hu : 𝟙 _ ≫ Limits.pullback.fst C.hom (Spec (.of k) ↘ Spec (.of k)) ≫ C.hom =
      Limits.pullback.snd C.hom (Spec (.of k) ↘ Spec (.of k)) := by
    rw [Category.id_comp, Limits.pullback.condition]
    exact (congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)
  let u : (Over.pullback (Spec (.of k) ↘ Spec (.of k))).obj C ⟶
      C ⊗ (Spec (.of k)).asOver (Spec (.of k)) := Over.homMk (𝟙 _) hu
  let φ := algHomEquivSpec ((e : k ⊗[k] H →ₐc[k] H) : k ⊗[k] H →ₐ[k] H)
  have := BorelTorus.isMonHom_algHomEquivSpec (e : k ⊗[k] H →ₐc[k] H)
  have := StatementNotions.isAffineHom_asOver k (k ⊗[k] H)
  have := StatementNotions.flat_asOver k (k ⊗[k] H)
  have := StatementNotions.locallyOfFinitePresentation_asOver k (k ⊗[k] H)
  let w' := w.pullback u
  refine ⟨inducedAlong φ (E.pullback u), π.comp (e : k ⊗[k] H →ₐc[k] H), R.pullback u,
    hπ.comp_bialgEquiv e, ⟨⟨w'.hom ≫ toInducedAlong φ _, ?_, ?_⟩⟩, ?_⟩
  · rw [Category.assoc, toInducedAlong_proj, w'.hom_proj]
  · have hφ : algHomEquivSpec ((π.comp (e : k ⊗[k] H →ₐc[k] H) : k ⊗[k] H →ₐc[k] H') :
        k ⊗[k] H →ₐ[k] H') = algHomEquivSpec (π : H →ₐ[k] H') ≫ φ :=
      (congrArg algHomEquivSpec (AlgHom.ext fun _ => rfl)).trans
        (algHomEquivSpec_comp (π : H →ₐ[k] H') ((e : k ⊗[k] H →ₐc[k] H) : k ⊗[k] H →ₐ[k] H))
    rw [hφ, reassoc_of% w'.act_hom, act_toInducedAlong, comp_lift_assoc]
    simp
  · let c : (Scheme.Modules.pullback u.left).obj R.adjointBundle ⟶ (R.pullback u).adjointBundle :=
      pullbackComparison (.ofPullback R u) _
    have : IsIso c := isIso_pullbackComparison _ _
    let A : ((Over.pullback (Spec (.of k) ↘ Spec (.of k))).obj C).left.Modules := R.adjointBundle
    let i : A ≅ (Scheme.Modules.pullback u.left).obj R.adjointBundle :=
      (Scheme.Modules.pullbackId _).symm.app _
    exact hd.of_iso (Scheme.Modules.detIso (i ≪≫ asIso c) _)

end FurtherNotions.Semistable
