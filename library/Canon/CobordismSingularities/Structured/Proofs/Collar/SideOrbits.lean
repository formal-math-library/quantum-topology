import Canon.CobordismSingularities.Structured.Proofs.Collar.BaseSides
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassLocality
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassNoPoints
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassPointCase
import Canon.CobordismSingularities.Structured.Proofs.Collar.Export

/-!
# Pairing over the two sides of a clopen part of the base

The orbits of configurations, with and without wall, and simplices over one side of a clopen part
of the base pair into the class configurations over that side by equivalences for every target,
when the pairings with all frames are local.

## Main definitions

* `CobordismSingularities.Collar.configSideOrbits`, `lowerSideOrbits`: the orbits over a side, and
  `sideLowerIncl` between them.
* `CobordismSingularities.Collar.classSideMap`, `classLowerSideMap`: the pairings over a side.

## Main results

* `CobordismSingularities.Collar.isEquivFor_classSideMap`, `isEquivFor_classLowerSideMap`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherBord
open CobordismLow
open CobordismLow.Opens (fieldBord value valueSub)
open CobordismSingularities.Excision
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Collar

/-- The two sides of a clopen part are open. -/
theorem isOpen_clopenSide {B : Type} [TopologicalSpace B] {B₁ : Set B} (hB : IsClopen B₁)
    (b : Bool) : IsOpen (clopenSide B₁ b) := by
  cases b
  · simpa [clopenSide, compl_def] using hB.1.isOpen_compl
  · simpa [clopenSide] using hB.2

/-- Every point is on a side. -/
theorem univ_subset_clopenSide {B : Type} (B₁ : Set B) :
    (univ : Set B) ⊆ clopenSide B₁ true ∪ clopenSide B₁ false := fun x _ ↦ by
  by_cases h : x ∈ B₁
  · exact Or.inl (iff_of_true h rfl)
  · exact Or.inr (iff_of_false h Bool.false_ne_true)

variable {n k : ℕ} {X : SingularityShape n (k + 1)} (hX : IsRotationStable X)
  {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P] (π : C(P, B))
  {S : SSet.{0}} [ModObj (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) S]
  (v : S ⟶ extComplex P) [IsModHom (extComplex (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) v]
  {B₁ : Set B} (hB : IsClopen B₁)
  (hπ : ∀ (g : Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) u, π (g • u) = π u)

/-- The orbits of configurations and simplices over a side. -/
abbrev configSideOrbits (b : Bool) : Local.Diagram n :=
  letI := sideModObj π v hB hπ b
  configOrbitsWith hX (sideSimplices π v hB b : SSet.{0})

/-- The orbits of configurations without wall and simplices over a side. -/
abbrev lowerSideOrbits (b : Bool) : Local.Diagram n :=
  letI := sideModObj π v hB hπ b
  lowerOrbitsWith hX (sideSimplices π v hB b : SSet.{0})

/-- The orbits without wall over a side, in all orbits over it. -/
def sideLowerIncl (b : Bool) :
    lowerSideOrbits hX π v hB hπ b ⟶ configSideOrbits hX π v hB hπ b :=
  letI := sideModObj π v hB hπ b
  lowerOrbitsIncl hX (sideSimplices π v hB b : SSet.{0})

/-- **The pairing over a side.** -/
def classSideMap (b : Bool) : configSideOrbits hX π v hB hπ b ⟶
    (overBase (classPointBase π hπ) (classConfigSub X P) (clopenSide B₁ b)).toDiagram :=
  letI := configModObj hX
  haveI := configIsModHom hX
  sideMap π v hB hπ (mapsInto_classOrbitMap hX hπ) b

/-- The pairing over a side without wall. -/
def classLowerSideMap (b : Bool) : lowerSideOrbits hX π v hB hπ b ⟶
    (overBase (classPointBase π hπ) (classLowerSub X P) (clopenSide B₁ b)).toDiagram :=
  letI := lowerModObj hX
  haveI := lowerIsModHom hX
  sideMap π v hB hπ (mapsInto_classLowerOrbitMap hX hπ) b

variable (hk : k + 1 ≤ n) {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  (hC : Local.IsTarget C) (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) π)
  (hv : HigherCat.IsWeakEquivalence v)
include hk hC hv

/-- **The pairings over the sides are equivalences.** -/
theorem isEquivFor_classSideMap (hS : Local.IsLocal (classOrbitMap hX P)) (b : Bool) :
    IsEquivFor C (classSideMap hX π v hB h.map_smul b) := by
  let _ := configModObj hX
  have := configIsModHom hX
  exact isEquivFor_sideMap π v hB (mapsInto_classOrbitMap hX h.map_smul) hC h hv hS
    (valueSub_false_le_classConfigSub X P) (isLocal_classConfigSub_union π h.map_smul hk
      (isOpen_clopenSide hB _) (isOpen_clopenSide hB _) (univ_subset_clopenSide B₁)) b

/-- The pairings over the sides without wall are equivalences. -/
theorem isEquivFor_classLowerSideMap (hS : Local.IsLocal (classLowerOrbitMap hX P)) (b : Bool) :
    IsEquivFor C (classLowerSideMap hX π v hB h.map_smul b) := by
  let _ := lowerModObj hX
  have := lowerIsModHom hX
  exact isEquivFor_sideMap π v hB (mapsInto_classLowerOrbitMap hX h.map_smul) hC h hv hS
    (valueSub_false_le_classLowerSub X P) (isLocal_classLowerSub_union π h.map_smul hk
      (isOpen_clopenSide hB _) (isOpen_clopenSide hB _) (univ_subset_clopenSide B₁)) b

end CobordismSingularities.Collar

end
