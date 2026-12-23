import Canon.Lemmas.AffineGroup.Torsor.EtaleSection
import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Canon.Lemmas.AffineGroup.TorsorLifting.Frame
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Cosets
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Translation

/-!
# The quotient of an affine group by a linearly reductive closed subgroup

For a surjection `π` of Hopf algebras from `H'` to `H` with `H` linearly reductive and smooth,
`Spec H' → Spec B` for the invariants `B` of right translation by `G = Spec H` is a torsor.  So it
is flat, its fibres on points are the cosets, and points of the base lift étale locally.

## Main result

* `DerivedGeometry.exists_affineCosets`: the base, with the three properties.
-/

universe u

open CategoryTheory TensorProduct Coalgebra WithConv RightComodule RightComodule.IsAlgebraCoaction

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H' →ₐc[k] H)

/-- Translation of points by the subgroup is multiplication by their images. -/
theorem act_subgroupCoaction {T : CommAlgCat.{u} k} (x : H' →ₐ[k] T)
    (s : HopfAlgebra.Points k H T) :
    (isAlgebraCoaction_subgroupCoaction π).act x (s : WithConv (H →ₐ[k] T)) =
      (toConv x * (pointsPrecomp π T s : WithConv (H' →ₐ[k] T))).ofConv :=
  act_subgroupCoaction_toConv π x (s : WithConv (H →ₐ[k] T)).ofConv

/-- **The cosets of a linearly reductive smooth closed subgroup are affine**: there are `B` and a
flat `ι : B → H'` whose fibres on points are the cosets, and every point of `B` lifts étale
locally. -/
theorem exists_affineCosets [Infinite k] [Algebra.Smooth k H] (hπ : Function.Surjective π)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) :
    ∃ (B : CommAlgCat.{u} k) (ι : B →ₐ[k] H'), ι.toRingHom.Flat ∧
      (∀ (R : CommAlgCat.{u} k) (g₁ g₂ : HopfAlgebra.Points k H' R),
        (g₁ : WithConv (H' →ₐ[k] R)).ofConv.comp ι = (g₂ : WithConv (H' →ₐ[k] R)).ofConv.comp ι ↔
          g₁⁻¹ * g₂ ∈ subgroupPoints π R) ∧
      ∀ (R : CommAlgCat.{u} k) (y : B ⟶ R), ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R')
        (g : HopfAlgebra.Points k H' R'), f.hom.toRingHom.Etale ∧
          f.hom.toRingHom.FaithfullyFlat ∧
            (g : WithConv (H' →ₐ[k] R')).ofConv.comp ι = (y ≫ f).hom := by
  have hP := isAlgebraCoaction_subgroupCoaction π
  have h := hP.isTorsor_invariantSubalgebra hμ (surjective_shear_subgroupCoaction π hπ)
  have := h.faithfullyFlat
  refine ⟨CommAlgCat.of k hP.invariantSubalgebra, hP.invariantSubalgebra.val, ?_,
    fun R g₁ g₂ => ⟨fun e => ?_, fun ⟨s, hs⟩ => ?_⟩, fun R y => ?_⟩
  · exact RingHom.flat_algebraMap_iff.2
      (inferInstance : Module.Flat hP.invariantSubalgebra H')
  · let x := (g₁ : WithConv (H' →ₐ[k] R)).ofConv
    let z := (g₂ : WithConv (H' →ₐ[k] R)).ofConv
    have hxz : ∀ r : hP.invariantSubalgebra, x (algebraMap _ H' r) = z (algebraMap _ H' r) :=
      fun r => DFunLike.congr_fun e r
    let s : HopfAlgebra.Points k H R :=
      HopfAlgebra.Points.ofAlgHom k H (h.translation x z hxz).ofConv
    refine ⟨s, (eq_inv_mul_iff_mul_eq (G := HopfAlgebra.Points k H' R)).2
      (Units.ext (ofConv_injective ?_))⟩
    exact (act_subgroupCoaction π x s).symm.trans (h.act_translation x z hxz)
  · refine AlgHom.ext fun r => ?_
    have e : g₂ = g₁ * pointsPrecomp π R s := by rw [hs, mul_inv_cancel_left]
    rw [e]
    refine (act_algebraMap hP h.isInvariantOver (g₁ : WithConv (H' →ₐ[k] R)).ofConv
      (s : WithConv (H →ₐ[k] R)) r).symm.trans ?_
    rw [act_subgroupCoaction]
    rfl
  · obtain ⟨R', f, x, hf, hf', hx⟩ := h.exists_etale_point (T := R) y.hom
    exact ⟨R', f, HopfAlgebra.Points.ofAlgHom k H' x, hf, hf', AlgHom.ext hx⟩

end DerivedGeometry
