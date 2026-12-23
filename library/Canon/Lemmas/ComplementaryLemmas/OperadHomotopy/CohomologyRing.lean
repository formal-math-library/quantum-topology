import Canon.Lemmas.ComplementaryLemmas.LinearIsometries.Contractible
import Canon.Lemmas.ComplementaryLemmas.OperadHomotopy.Operation
import Mathlib.Algebra.Ring.Basic

/-!
# Maps to the space `X(0)` of an `A_∞` ring spectrum

Let `X` be an algebra over the operad `ℒ × Σ`, that is an `A_∞` ring spectrum. This file is about
the maps from a compactly generated space `S` to the space `X(0)`.
-/

universe u v w z

open CategoryTheory CoordinateFree OnePoint Topology unitInterval
open CoordinateFree.IndexingSet (imageLevel)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The zero subspace. -/
def originLevel : (IndexingSet.univ : IndexingSet U) :=
  ⟨⊥, (inferInstance : FiniteDimensional ℝ (⊥ : Submodule ℝ U))⟩

/-- The image of a sum of zero subspaces is zero. -/
theorem originLevel_eq {n : ℕ} (f : LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U) :
    (originLevel (U := U)).1 = (imageLevel f fun _ => originLevel).1 := by
  refine (eq_bot_iff.2 ?_).symm
  rintro _ ⟨y, hy, rfl⟩
  have h : y = 0 := PiLp.ext fun i => FunctionSpectrum.mem_piLevel.1 hy i
  exact (congrArg f h).trans (map_zero f.toLinearIsometry)

namespace OperadOverL.Action

variable {C : OperadOverL.{u, w} U} {X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)}
  (a : C.Action X) {S : Type z} [TopologicalSpace S] [UCompactlyGeneratedSpace.{max v w} S]

/-- The operation `c` on maps from a compactly generated space to `X(0)`. -/
def onMaps {n : ℕ} (c : C.ops n) (x : Fin n → C(S, X.obj.space originLevel)) :
    C(S, X.obj.space originLevel) :=
  (a.family n).onMaps c (originLevel_eq _) x

/-- The unit of the operad acts as the identity. -/
theorem onMaps_one (x : Fin 1 → C(S, X.obj.space originLevel)) : a.onMaps C.one x = x 0 :=
  ContinuousMap.ext fun s => by
    have h : (fun i => x i s) = fun _ => x 0 s :=
      funext fun i => congrArg (fun i => x i s) (Subsingleton.elim i 0)
    exact (congrArg _ h).trans (a.map_one originLevel _ (x 0 s))

/-- A composite operation acts by the composite of the operations. -/
theorem onMaps_comp {k : ℕ} (js : Fin k → ℕ) (c : C.ops k) (d : ∀ i, C.ops (js i))
    (x : Fin (∑ i, js i) → C(S, X.obj.space originLevel)) : a.onMaps (C.comp js c d) x =
      a.onMaps c fun i => a.onMaps (d i) fun l => x (finSigmaFinEquiv ⟨i, l⟩) :=
  ContinuousMap.ext fun s => a.map_comp js c d (fun _ => originLevel) (fun _ => originLevel)
    originLevel (fun _ => originLevel_eq _) _ _ fun m => x m s

end OperadOverL.Action

variable [IsUniverse U] {X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)}

end ComplementaryLemmas
