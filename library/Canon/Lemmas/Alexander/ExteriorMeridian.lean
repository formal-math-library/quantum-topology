/-
The abelianisation of the group of a knot exterior, through its meridians.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Knot.ExteriorRetraction

/-!
# The group of a knot exterior and its meridians

The exterior of a tube of a knot `K` in the 3-sphere is a deformation retract of the complement
of `K`, so that its fundamental group is the group of the knot.  Hence it has a homomorphism onto
the infinite cyclic group, with kernel the commutator subgroup, that sends to the generator
every element whose image in the group of the knot is a meridian, and such elements exist
(`Knot.Tube.exists_monoidHom_exterior_meridian`).
-/

open scoped Manifold
open Metric

namespace Knot.Tube

/-- **The abelianisation of the group of a knot exterior.**  The fundamental group of the
exterior of a tube of a knot in the 3-sphere has a homomorphism onto the infinite cyclic group
whose kernel is the commutator subgroup and which sends to the generator every element whose
image in the group of the knot is a meridian; such elements exist. -/
theorem exists_monoidHom_exterior_meridian
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : Knot.Tube K)
    (x₀ : ↥N.exterior) :
    ∃ ψ : FundamentalGroup ↥N.exterior x₀ →* Multiplicative ℤ,
      Function.Surjective ψ ∧ ψ.ker = commutator (FundamentalGroup ↥N.exterior x₀) ∧
      (∀ g, K.IsMeridian 0 (FundamentalGroup.map N.exteriorInclusion x₀ g) →
        ψ g = Multiplicative.ofAdd 1) ∧
      ∃ g, K.IsMeridian 0 (FundamentalGroup.map N.exteriorInclusion x₀ g) := by
  have hpc := K.pathConnectedSpace_complement_sphere
  obtain ⟨ψ, hψs, -, hψm⟩ := K.exists_monoidHom_meridian (N.exteriorInclusion x₀)
  let f : FundamentalGroup ↥N.exterior x₀ ≃*
      FundamentalGroup ↥K.complement (N.exteriorInclusion x₀) :=
    FundamentalGroup.mulEquivOfHomotopyEquiv N.exteriorHomotopyEquiv x₀
  have hf : ∀ g, f g = FundamentalGroup.map N.exteriorInclusion x₀ g := fun g => by
    induction g using Quotient.inductionOn with
    | _ γ => rfl
  let c : Multiplicative (Fin 1 → ℤ) →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0)
  have hcs : Function.Surjective c := fun m =>
    ⟨Multiplicative.ofAdd fun _ => Multiplicative.toAdd m, rfl⟩
  have hcyc : IsCyclic (Abelianization (FundamentalGroup ↥N.exterior x₀)) := by
    have := K.isCyclic_abelianization_fundamentalGroup_complement (N.exteriorInclusion x₀)
    exact isCyclic_of_surjective f.abelianizationCongr.symm f.abelianizationCongr.symm.surjective
  have hs : Function.Surjective ((c.comp ψ).comp f.toMonoidHom) :=
    (hcs.comp hψs).comp f.surjective
  refine ⟨(c.comp ψ).comp f.toMonoidHom, hs,
    MonoidHom.ker_eq_commutator_of_isCyclic_abelianization _ hs, fun g hg => ?_, ?_⟩
  · change c (ψ (f g)) = Multiplicative.ofAdd 1
    rw [hf, hψm 0 _ hg]
    change Multiplicative.ofAdd ((Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) 0) = _
    rw [Pi.single_eq_same]
  · obtain ⟨T, -, ho, -⟩ :=
      Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
    obtain ⟨g, hg⟩ := f.surjective (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (hpc.somePath (T.basePoint 0) (N.exteriorInclusion x₀)) (T.meridianClass 0))
    exact ⟨g, T, ho, hpc.somePath (T.basePoint 0) (N.exteriorInclusion x₀), (hg.symm.trans (hf g))⟩

end Knot.Tube
