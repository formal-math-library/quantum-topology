import Canon.CobordismLow.Structured.Proofs.Assembly.Deform
import Canon.CobordismLow.Structured.Proofs.Frames.OverContractible
import Canon.CobordismLow.Structured.Proofs.Frames.OverEmpty

/-!
# The first cases of the induction over the base

The comparison of orbits of framed bordisms and points with bordisms with fields of classes is
local over the empty set and over a contractible set with a section of the bundle.

## Main results

* `CobordismLow.isLocal_overMap_empty`
* `CobordismLow.isLocal_overMap_of_contractible`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism

namespace CobordismLow

variable {n : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] {π : C(P, X)}

/-- The comparison over a set has as target the bordisms with classes of the part over it. -/
theorem isLocal_overMap_of_overSet
    (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p) {S : Set X}
    (h : ∀ hmaps, Local.IsLocal (Local.Sub.restrictMap (frameFieldMap (n := n) P)
      (pointOrbitsOver π (extSub S))
      (Opens.valueSub (structureClassType n P) (classesOver (overSet π hπ S))) hmaps)) :
    Local.IsLocal (overMap π hπ S) := by
  have e : valuesOver π hπ S =
      Opens.valueSub (structureClassType n P) (classesOver (overSet π hπ S)) := by
    rw [classesOver_overSet]
    rfl
  have key : ∀ (b : Local.Sub (Opens.fieldBord (structureClassType n P)))
      (hb : Local.Sub.MapsInto (frameFieldMap P) (pointOrbitsOver π (extSub S)) b),
      b = valuesOver π hπ S → Local.IsLocal (Local.Sub.restrictMap (frameFieldMap P) _ b hb) →
        Local.IsLocal (overMap π hπ S) := by
    rintro b hb rfl hl
    exact hl
  exact key _ (fun z hz => e ▸ mapsInto_frameFieldMap π hπ S z hz) e.symm (h _)

/-- **The comparison over the empty set** is local. -/
theorem isLocal_overMap_empty
    (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p) :
    Local.IsLocal (overMap π hπ ∅) :=
  isLocal_overMap_of_overSet hπ fun hmaps =>
    isLocal_restrictMap_frameFieldMap_of_empty (overSet π hπ ∅) (fun _ hp => hp) hmaps

/-- **The comparison over a contractible set with a section** is local. -/
theorem isLocal_overMap_of_contractible
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π) {S : Set X}
    (hS : ContractibleSpace S) (hsec : ∃ s : S → P, Continuous s ∧ ∀ x, π (s x) = x) :
    Local.IsLocal (overMap π h.map_smul S) :=
  isLocal_overMap_of_overSet h.map_smul fun hmaps =>
    isLocal_restrictMap_frameFieldMap_of_contractible (overSet π h.map_smul S) h
      (fun _ => Iff.rfl) hsec hmaps

end CobordismLow
