/-
Renumbering maps are balanced equivalences.
-/
import Canon.FoamCategories.Ball.Proofs.RigidSlices
import Canon.Lemmas.FloerLinks.RootValue.IsotopyBalanced
import Canon.Lemmas.FloerLinks.SmallMove.MatchedMap
import Canon.Lemmas.FoamCategories.Lasagna.RenumberMap

/-!
# Renumbering maps

The map of the constant isotopy and a renumbering of the crossings is an isomorphism of complexes
and, being made of straight foams between the oriented resolutions, carries the monochrome
functionals and cycles with a power of the value of a sphere.

## Main results

* `FloerLinks.LocalMaps.hasRenumberEquivs`: renumberings are balanced equivalences.
-/

open FoamCat

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **Renumbering maps are balanced equivalences.** -/
theorem hasRenumberEquivs (N : ℕ) : HasRenumberEquivs N := by
  intro D hD σ
  obtain ⟨F, G, hF, hinv⟩ := SmallMove.exists_isTracingMap_of_codeMatch_isHomotopyInverse
    (renumberMatch D σ) hD (uncoloured_renumber σ hD) PlaneIsotopy.refl
    (carriesDiagram_of_lineMap (D' := renumber D σ) (Equiv.refl _)
      (fun c => by simp [renumberMatch]) (fun c => by simp [renumberMatch])
      (isPositive_renumber D σ) (fun _ _ => rfl))
    (fun r => (isSubdivision_renumber σ hD r).stateSpaceEquiv (N := N) (k := ℤ))
    (fun r => ⟨_, isTraceFoam_renumber σ hD r, rfl⟩) (foamMap_stepFoam_renumber σ hD N)
    fun r j => Submodule.ext fun y => ⟨fun ⟨z, hz, e⟩ => e ▸
      ((isSubdivision_renumber σ hD r).stateSpaceEquiv_mem_part_iff z j).2 hz,
      fun hy => ⟨_, ((isSubdivision_renumber σ hD r).stateSpaceEquiv_mem_part_iff _ j).1
        (by rwa [LinearEquiv.apply_symm_apply]), LinearEquiv.apply_symm_apply _ y⟩⟩
  obtain ⟨p, hp⟩ := RootValue.exists_isRootBalanced_of_isTracingMap hF
  exact ⟨F, G, p, hF, hinv, hp⟩

end FloerLinks.LocalMaps
