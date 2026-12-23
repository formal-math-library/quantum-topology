/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.DefectTQFT.TrivialRT
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Existence

/-!
# Orbifold data from state sums

Labels whose two sides of every move have one state sum are an orbifold datum for the theory of
state sums, whose spaces lie in functions on colourings.

## Main results

* `DefectTQFT.exists_orbifoldDatum_of_stateSum`: the datum from labels.
-/

open CategoryTheory

universe u

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k]

/-- Labels with modelled spheres and moves that do not change the state sum are an orbifold datum
for the theory of state sums. -/
theorem exists_orbifoldDatum_of_stateSum
    {Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k} [Z.Braided]
    (hZ : Prebordism.IsTrivialRTTheory Z) (A : OrbifoldLabels (trivialRTData k))
    (hmod : ∀ (ε : ℤˣ), ∀ v ∈ (A.sphereComplex ε).vertices,
      StratifiedComplex.IsModelledAt (trivialRTData k).adjacency (A.sphereComplex ε) v)
    (hmove : ∀ T : Finset (Fin 5), T.Nonempty → T ≠ Finset.univ → ∀ ε : ℤˣ,
      ∃ (E : DefectObj (trivialRTData k))
        (B B' : DefectBordism (DefectObj.empty (trivialRTData k)) E),
        E.complex = A.seamComplex T ε ∧
        B.complex = A.ballComplex T ε ∧ Set.EqOn B.outMap id E.complex.vertices ∧
        B'.complex = A.ballComplex Tᶜ (-ε) ∧ Set.EqOn B'.outMap id E.complex.vertices ∧
        ∀ (μ : ObjectMarking (DefectObj.empty (trivialRTData k)).complex)
          (ν : ObjectMarking E.complex) (d : Decoration B.complex B.inMap B.outMap μ ν)
          (d' : Decoration B'.complex B'.inMap B'.outMap μ ν), d.stateSumMap = d'.stateSumMap) :
    ∃ A' : OrbifoldDatum Z, A'.toOrbifoldLabels = A := by
  obtain ⟨ι, hinj, -, hmap, -, -⟩ := hZ
  refine ⟨⟨A, hmod, fun T hT hT' ε => ?_⟩, rfl⟩
  obtain ⟨E, B, B', hE, hB, hout, hB', hout', heq⟩ := hmove T hT hT' ε
  refine ⟨E, B, B', hE, hB, hout, hB', hout', ?_⟩
  obtain ⟨μ⟩ := nonempty_objectMarking (DefectObj.empty (trivialRTData k))
  obtain ⟨ν⟩ := nonempty_objectMarking E
  obtain ⟨d⟩ := nonempty_decoration B.isDecorated μ ν
  obtain ⟨d'⟩ := nonempty_decoration B'.isDecorated μ ν
  refine ModuleCat.hom_ext (LinearMap.ext fun z => hinj E ν ?_)
  exact (hmap _ E μ ν B d z).trans
    ((LinearMap.congr_fun (heq μ ν d d') _).trans (hmap _ E μ ν B' d' z).symm)

end DefectTQFT
