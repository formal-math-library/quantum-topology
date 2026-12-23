/-
The squares of chain maps of diagrams, read on the codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeRead

/-!
# Chain maps and edges on the codes

Read on the codes with fixed slots, the entries of a chain map between diagrams commute with the
edges of the two cubes.

## Main result

* `ClarkMorrisonWalker.sum_recordHom_chainEntry_comp_edgeMap`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory
open Canon.ClarkMorrisonWalker (dottedMap edgeMap)

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}

/-- Entries between different heights are read as zero. -/
theorem recordHom_chainEntry_eq_zero (φ : recordComplex R ω X ⟶ recordComplex R ω Y)
    {a : Fin X.numCrossings → Bool} {a' : Fin Y.numCrossings → Bool}
    (hr : Y.toCode.1.stateHeight Y.toCode.2 a' ≠ X.toCode.1.stateHeight X.toCode.2 a) :
    recordHom R ω X Y a a' (chainEntry φ a a') = 0 :=
  (congrArg _ (dif_neg hr)).trans (map_zero _)

/-- An edge changes the height by one. -/
theorem dottedMap_edgeMap_eq_zero (Z : OrientedTangleDiagram [])
    {a a' : Fin Z.numCrossings → Bool}
    (hr : Z.toCode.1.stateHeight Z.toCode.2 a' ≠ Z.toCode.1.stateHeight Z.toCode.2 a + 1) :
    dottedMap (edgeMap (R := R) ω Z.linkCode (Z.toCode.1.stateFinset a)
      (Z.toCode.1.stateFinset a')) = 0 := by
  rw [Canon.ClarkMorrisonWalker.edgeMap_eq_zero fun h => hr ?_,
    Canon.ClarkMorrisonWalker.dottedMap_zero]
  rw [Diagram.PD.stateHeight_eq_card, Diagram.PD.stateHeight_eq_card]
  exact h

/-- An entry of a chain map in its height. -/
theorem recordHom_chainEntry_of_height (φ : recordComplex R ω X ⟶ recordComplex R ω Y)
    {r : ℤ} (p : X.toCode.1.StateLayer X.toCode.2 r) (q : Y.toCode.1.StateLayer Y.toCode.2 r) :
    recordHom R ω X Y p.1 q.1 (chainEntry φ p.1 q.1) =
      recordHom R ω X Y p.1 q.1 (φ.f r p q) := by
  obtain ⟨a, rfl⟩ := p
  exact congrArg _ (dif_pos q.2)

/-- **The squares of a chain map** of diagrams, read on the codes. -/
theorem sum_recordHom_chainEntry_comp_edgeMap
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y)
    (a : Fin X.numCrossings → Bool) (u : Fin Y.numCrossings → Bool) :
    ∑ a' : Fin Y.numCrossings → Bool, recordHom R ω X Y a a' (chainEntry φ a a') ≫
        dottedMap (edgeMap (R := R) ω Y.linkCode (Y.toCode.1.stateFinset a')
          (Y.toCode.1.stateFinset u)) =
      ∑ a₁ : Fin X.numCrossings → Bool,
        dottedMap (edgeMap (R := R) ω X.linkCode (X.toCode.1.stateFinset a)
          (X.toCode.1.stateFinset a₁)) ≫ recordHom R ω X Y a₁ u (chainEntry φ a₁ u) := by
  classical
  set r := X.toCode.1.stateHeight X.toCode.2 a with hra
  by_cases hr : Y.toCode.1.stateHeight Y.toCode.2 u = r + 1
  · have e := congrFun (congrFun (φ.comm r (r + 1)) ⟨a, hra.symm⟩) ⟨u, hr⟩
    rw [show (recordComplex R ω X).d r (r + 1) =
        X.toCode.1.cubeDifferential X.toCode.2 R ω r from CochainComplex.of_d ..,
      show (recordComplex R ω Y).d r (r + 1) =
        Y.toCode.1.cubeDifferential Y.toCode.2 R ω r from CochainComplex.of_d ..] at e
    replace e := congrArg (recordHom R ω X Y a u) ((Mat_.comp_apply ..).symm.trans
      (e.trans (Mat_.comp_apply ..)))
    rw [map_sum, map_sum] at e
    refine Eq.trans ?_ (e.trans ?_)
    · refine ((Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a' =>
          Y.toCode.1.stateHeight Y.toCode.2 a' = r)) fun a' _ ha' => ?_).symm.trans
        ((Finset.sum_subtype _ (fun a' => by simp) _).trans
          (Finset.sum_congr rfl fun q _ => ?_)))
      · exact (congrArg (· ≫ _) (recordHom_chainEntry_eq_zero φ (by simpa using ha'))).trans
          Limits.zero_comp
      · refine Eq.trans ?_ (homEquivOfRelabellings_comp _
          (Y.toCode.1.codeRelabelling Y.toCode.2 (Y.toCode.1.mem_stateFinset q.1)) _ _ _).symm
        exact congrArg₂ (· ≫ ·) (recordHom_chainEntry_of_height φ ⟨a, hra.symm⟩ q)
          (Y.toCode.1.codeHom_edgeMap Y.toCode.2 q.1 u).symm
    · refine Eq.symm ((Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun a₁ =>
          X.toCode.1.stateHeight X.toCode.2 a₁ = r + 1)) fun a₁ _ ha₁ => ?_).symm.trans
        ((Finset.sum_subtype _ (fun a₁ => by simp) _).trans
          (Finset.sum_congr rfl fun p _ => ?_)))
      · exact (congrArg (· ≫ _) (dottedMap_edgeMap_eq_zero X (by simpa using ha₁))).trans
          Limits.zero_comp
      · refine Eq.symm ((homEquivOfRelabellings_comp _
          (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset p.1)) _ _ _).trans ?_)
        exact congrArg₂ (· ≫ ·) (X.toCode.1.codeHom_edgeMap X.toCode.2 a p.1)
          (recordHom_chainEntry_of_height φ p ⟨u, hr⟩).symm
  · rw [Finset.sum_eq_zero fun a' _ => ?_, Finset.sum_eq_zero fun a₁ _ => ?_]
    · by_cases h₁ : X.toCode.1.stateHeight X.toCode.2 a₁ = r + 1
      · rw [recordHom_chainEntry_eq_zero φ (h₁ ▸ hr), Limits.comp_zero]
      · rw [dottedMap_edgeMap_eq_zero X h₁, Limits.zero_comp]
    · by_cases h₁ : Y.toCode.1.stateHeight Y.toCode.2 a' = r
      · rw [dottedMap_edgeMap_eq_zero Y (h₁ ▸ hr), Limits.comp_zero]
      · rw [recordHom_chainEntry_eq_zero φ h₁, Limits.zero_comp]

end ClarkMorrisonWalker

end
