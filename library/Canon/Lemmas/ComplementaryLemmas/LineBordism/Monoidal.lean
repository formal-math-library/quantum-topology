/-
The symmetric monoidal structure of the bordism category of directed lines.
-/
import Canon.Lemmas.ComplementaryLemmas.HnUnion.Bordism
import Canon.Bordism.Category
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Collars
import Canon.Lemmas.ComplementaryLemmas.LineBordism.GluedUnique
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Glued
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Uncollared
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Placement
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Signed points of appended and empty families of directed lines
-/

open CategoryTheory MonoidalCategory Function Bordism Checks Manifold BordismB
open BordismB.ClosedOrientedManifold
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.LineBordism

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ}

/-- A bijection together with the empty map. -/
theorem bijective_elim_elim0 {k n : ℕ} {f : Fin k → Fin n} (hf : Bijective f) :
    Bijective (Sum.elim f Fin.elim0 : Fin k ⊕ Fin 0 → Fin n) := by
  convert hf.comp (Equiv.sumEmpty (Fin k) (Fin 0)).bijective
  funext i
  rcases i with i | i
  · rfl
  · exact i.elim0

theorem bijective_natAdd_zero (k : ℕ) : Bijective (Fin.natAdd 0 : Fin k → Fin (0 + k)) := by
  convert (finCongr (Nat.zero_add k).symm).bijective
  exact funext fun i ↦ Fin.ext (Nat.zero_add _)

/-- The points of a disjoint union of two families. -/
def pointsAppend (X Y : Σ k, Fin k → HnObject.{0} ρ) :
    points X.2 ⊗ points Y.2 ≅ points (Fin.append X.2 Y.2) :=
  isoOfDiffeo (place (funext (Fin.append_left X.2 Y.2)) (funext (Fin.append_right X.2 Y.2))
    finSumFinEquiv.bijective) (preserves_place _ _ _)

instance : IsEmpty (points (Fin.elim0 : Fin 0 → HnObject.{0} ρ)).carrier := ⟨fun p ↦ p.1.elim0⟩

variable (ρ) in
/-- The empty family has no points. -/
def emptyPoints : (ClosedOrientedManifold.empty 0).carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯
    (points (Fin.elim0 : Fin 0 → HnObject.{0} ρ)).carrier where
  toEquiv := Equiv.equivOfIsEmpty _ _
  contMDiff_toFun x := isEmptyElim x
  contMDiff_invFun x := isEmptyElim x

variable (ρ) in
theorem preserves_emptyPoints : (ClosedOrientedManifold.empty 0).orientation.Preserves
    (points (Fin.elim0 : Fin 0 → HnObject.{0} ρ)).orientation (emptyPoints ρ) :=
  fun x ↦ isEmptyElim x

end ComplementaryLemmas.LineBordism
