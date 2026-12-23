/-
The maps of births at targets.
-/
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.CupTargets
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.GeneratorShells

/-!
# Births at targets

Every target of the parallels before a birth extends to one after it, at any place of the birth,
and between the isomorphisms of the two the map of a birth is the bare annulus.

## Main definitions and results

* `FoamCat.KirbyColour.extendTarget`: the extension.
* `FoamCat.KirbyColour.targetMap_birthMap`: births are bare annuli.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna (Strand cable)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {c : (Fin n → ℕ) × (Fin n → ℕ)}

/-- The target after a birth that keeps the old parallels at their strands. -/
def extendTarget (hj : j ≤ m i) (f : Parallel m ≃ Strand c) :
    Parallel (addPair m i) ≃ Strand (Lasagna.addPair c i) :=
  (pairEquiv hj).symm.trans (pairTarget f i)

/-- It is an extension. -/
theorem isExtendedTarget_extendTarget (hj : j ≤ m i) (f : Parallel m ≃ Strand c) :
    IsExtendedTarget hj f (extendTarget hj f) := fun b => by simp [extendTarget]

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {k : Type} [Field k] {A : Lasagna.Theory.{0} k 2}

/-- **A birth at targets is the bare annulus.** -/
theorem targetMap_birthMap (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q)
    (hF : A.IgnoresSweptFields T.toSphere) (hU : HasUniqueGeneratorShells A T) (hj : j ≤ m i)
    {f : Parallel m ≃ Strand c} (hf : IsTarget f)
    {g : Parallel (addPair m i) ≃ Strand (Lasagna.addPair c i)} (hg : IsExtendedTarget hj f g)
    (v : ⨁ d, A.space (framedCable T m) d) :
    targetMap T hfac (hg.isTarget hf) (birthMap A T hj rfl v) =
      A.bareMap T.toSphere c i (targetMap T hfac hf v) := by
  obtain ⟨-, -, -, -, S, E, hS, hE, -⟩ := exists_birth_shell A T (m := m) (i := i) hj
  rw [← totalMap_eq_birthMap hU hS hE]
  exact LinearMap.congr_fun (targetMap_comp_birth hfac hF hU hf hg hS hE) v

end FoamCat.KirbyColour

end
