/-
The intertwiners as a projective representation of the saturated modular group.
-/
import Canon.Cluster.SaturatedMorphism
import Canon.RepresentationTheory.ProjectiveUnitary
import Canon.Lemmas.Cluster.QuantumIntertwiner.Groupoid

/-!
# The projective representation given by the intertwiners

The operators `K_c` of the transformations of a feed give a projective unitary representation of
its saturated modular group.

## Main results

* `Cluster.exists_isProjectiveUnitary_quantumIntertwiner`: the representation.
-/

noncomputable section

open CategoryTheory

universe u

namespace Cluster

attribute [local instance] FintypeCat.fintype

/-- The operators `K_c` of the transformations from a feed to itself are, up to numbers of modulus
one, a projective unitary representation of its saturated modular group. -/
theorem exists_isProjectiveUnitary_quantumIntertwiner {ħ : ℝ} (hħ : 0 < ħ) (i : IndexedFeed.{u}) :
    ∃ ρ : saturatedModularGroup i → unitary (IndexedFeed.L2 i →L[ℂ] IndexedFeed.L2 i),
      Representation.IsProjectiveUnitary ρ ∧
        ∀ (x : saturatedModularGroup i) (c : Quiver.Path i i), RepresentsInverse c x →
          ∃ l : Circle, (ρ x : IndexedFeed.L2 i →L[ℂ] IndexedFeed.L2 i) =
            (l : ℂ) • quantumIntertwiner ħ c := by
  obtain ⟨c, hc⟩ : ∃ c : saturatedModularGroup i → Quiver.Path i i,
      ∀ x, RepresentsInverse (c x) x :=
    Classical.skolem.1 fun x : saturatedModularGroup i =>
      (Quotient.functor SaturatedRel.{u}).map_surjective
        (X := (Paths.of IndexedFeed.{u}).obj i) (Y := (Paths.of IndexedFeed.{u}).obj i) x.inv.hom
  set e : saturatedModularGroup i → Schrodinger.L2 i.1 ≃ₗᵢ[ℂ] Schrodinger.L2 i.1 := fun x =>
    LinearIsometryEquiv.ofSurjective
      ⟨(quantumIntertwiner ħ (c x)).toLinearMap, norm_quantumIntertwiner_apply hħ (c x)⟩
      (bijective_quantumIntertwiner hħ (c x)).2
  refine ⟨fun x => Unitary.linearIsometryEquiv.symm (e x), fun g h => ?_, fun x c' hc' => ?_⟩
  · have hmul : (Quotient.functor SaturatedRel.{u}).map (c (g * h)) =
        (Quotient.functor SaturatedRel.{u}).map ((c g).comp (c h)) :=
      ((hc (g * h)).trans (by rw [hc g, hc h]; rfl)).trans
        ((Quotient.functor SaturatedRel.{u}).map_comp (c g) (c h)).symm
    obtain ⟨l, hl⟩ := exists_phase_of_map_eq hħ hmul
    refine ⟨l⁻¹, ContinuousLinearMap.ext fun z => ?_⟩
    have e1 := DFunLike.congr_fun hl z
    rw [quantumIntertwiner_comp] at e1
    change quantumIntertwiner ħ (c g) (quantumIntertwiner ħ (c h) z) =
      ((l⁻¹ : Circle) : ℂ) • quantumIntertwiner ħ (c (g * h)) z
    rw [e1, smul_apply, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
    rfl
  · obtain ⟨l, hl⟩ := exists_phase_of_map_eq hħ ((hc x).trans hc'.symm)
    exact ⟨l, hl⟩

end Cluster

end
