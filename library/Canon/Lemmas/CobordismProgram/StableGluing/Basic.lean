import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# Lifting problems of cubes against maps of spectra, up to suspension

A lifting problem for a map `f : X ⟶ Y` of sequential spectra is a map of a cube into a space of
`Y` with a lift to `X` on the boundary of the cube.  It is solved by an extension of the lift whose
image is homotopic to the given map relative to the boundary, and it is solvable if some iterated
suspension of it is solved.  The homotopies may be asked to stay inside prescribed subsets.

## Main definitions

* `CobordismProgram.StableGluing.Solvable`: solvability after suspensions.
* `CobordismProgram.StableGluing.LiftsStably`: every problem inside the given subsets is solvable
  inside them.
-/

universe u

open CategoryTheory Set
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram.StableGluing

variable {X Y : SequentialSpectrum.{u}} {k m : ℕ}

/-- The first coordinate is one of the two ends of the interval, or the rest lies in `C`. -/
def suspendSet (C : Set (Fin m → I)) : Set (Fin (m + 1) → I) :=
  {y | y 0 = 0 ∨ y 0 = 1 ∨ (fun i => y i.succ) ∈ C}

/-- The suspension of a map of a cube into a space of a spectrum. -/
def suspend (γ : (Fin m → I) → X.space k) (y : Fin (m + 1) → I) : X.space (k + 1) :=
  X.structMap k (y 0, γ fun i => y i.succ)

/-- The suspension of a homotopy, on the coordinates after the parameter. -/
def suspendHomotopy (K : I × (Fin m → I) → X.space k) (p : I × (Fin (m + 1) → I)) :
    X.space (k + 1) :=
  suspend (fun x => K (p.1, x)) p.2

/-- A suspended map is the base point over the ends of the new coordinate. -/
theorem suspend_end (γ : (Fin m → I) → X.space k) {y : Fin (m + 1) → I}
    (h : y 0 = 0 ∨ y 0 = 1) : suspend γ y = X.base (k + 1) := by
  rcases h with h | h <;> simp only [suspend, h, X.structMap_zero, X.structMap_one]

/-- The suspension of the boundary of a cube is the boundary of the larger cube. -/
theorem suspendSet_boundary :
    suspendSet (Cube.boundary (Fin m)) = Cube.boundary (Fin (m + 1)) := by
  ext y
  simp only [suspendSet, Cube.boundary, mem_ofPred_eq, Fin.exists_fin_succ, or_assoc]

/-- The suspension of a closed set is closed. -/
theorem isClosed_suspendSet {C : Set (Fin m → I)} (hC : IsClosed C) :
    IsClosed (suspendSet C) :=
  (isClosed_eq (continuous_apply 0) continuous_const).union
    ((isClosed_eq (continuous_apply 0) continuous_const).union
      (hC.preimage (continuous_pi fun i => continuous_apply i.succ)))

/-- A suspended map is continuous on the suspension of a closed set on which it is continuous. -/
theorem continuousOn_suspend {γ : (Fin m → I) → X.space k} {C : Set (Fin m → I)}
    (hC : IsClosed C) (h : ContinuousOn γ C) : ContinuousOn (suspend γ) (suspendSet C) := by
  have e0 : IsClosed {y : Fin (m + 1) → I | y 0 = 0} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have e1 : IsClosed {y : Fin (m + 1) → I | y 0 = 1} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have ct : Continuous fun (y : Fin (m + 1) → I) (i : Fin m) => y i.succ :=
    continuous_pi fun i => continuous_apply i.succ
  refine (continuousOn_const.congr fun y hy => suspend_end γ (Or.inl hy)).union_of_isClosed
    (ContinuousOn.union_of_isClosed (continuousOn_const.congr fun y hy =>
      suspend_end γ (Or.inr hy)) ?_ e1 (hC.preimage ct)) e0 (e1.union (hC.preimage ct))
  exact (X.structMap k).continuous.comp_continuousOn
    ((continuous_apply 0).continuousOn.prodMk (h.comp ct.continuousOn fun _ hy => hy))

/-- A suspended homotopy is continuous over the suspension of a closed set. -/
theorem continuousOn_suspendHomotopy {K : I × (Fin m → I) → X.space k} {C : Set (Fin m → I)}
    (hC : IsClosed C) (h : ContinuousOn K (univ ×ˢ C)) :
    ContinuousOn (suspendHomotopy K) (univ ×ˢ suspendSet C) := by
  have ct : Continuous fun (p : I × (Fin (m + 1) → I)) (i : Fin m) => p.2 i.succ :=
    continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
  have hs : IsClosed {p : I × (Fin (m + 1) → I) | p.2 0 = 0 ∨ p.2 0 = 1} :=
    (isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const).union
      (isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const)
  refine ContinuousOn.mono ((continuousOn_const.congr fun p hp =>
    suspend_end (fun x => K (p.1, x)) hp).union_of_isClosed ?_ hs (hC.preimage ct)) fun p hp =>
      hp.2.elim (fun h => Or.inl (Or.inl h)) (Or.imp (fun h => Or.inr h) id)
  exact (X.structMap k).continuous.comp_continuousOn
    (((continuous_apply 0).comp continuous_snd).continuousOn.prodMk
      (h.comp (continuous_fst.prodMk ct).continuousOn fun _ hp => ⟨trivial, hp⟩))

variable (f : X ⟶ Y) (W : ∀ k, Set (Y.space k))

/-- Suspension commutes with a map of spectra. -/
theorem app_suspend (γ : (Fin m → I) → X.space k) (y : Fin (m + 1) → I) :
    SequentialSpectrum.Hom.app f (k + 1) (suspend γ y) =
      suspend (fun x => SequentialSpectrum.Hom.app f k (γ x)) y :=
  SequentialSpectrum.Hom.app_structMap f k _ _

/-- A solution of the lifting problem `(γ, H)` of a cube whose homotopy stays inside `W`. -/
structure Solution (k m : ℕ) (γ : (Fin m → I) → X.space k) (H : (Fin m → I) → Y.space k) where
  /-- The lift. -/
  lift : (Fin m → I) → X.space k
  /-- The homotopy from the given map to the image of the lift. -/
  homotopy : I × (Fin m → I) → Y.space k
  continuous_lift : Continuous lift
  continuous_homotopy : Continuous homotopy
  homotopy_zero : ∀ x, homotopy (0, x) = H x
  homotopy_one : ∀ x, homotopy (1, x) = SequentialSpectrum.Hom.app f k (lift x)
  lift_boundary : ∀ x ∈ Cube.boundary (Fin m), lift x = γ x
  homotopy_boundary : ∀ (s : I), ∀ x ∈ Cube.boundary (Fin m), homotopy (s, x) = H x
  homotopy_mem : ∀ p, homotopy p ∈ W k

/-- A lifting problem is solvable if an iterated suspension of it has a solution inside `W`. -/
inductive Solvable : ∀ (k m : ℕ), ((Fin m → I) → X.space k) → ((Fin m → I) → Y.space k) → Prop
  | solved {k m : ℕ} {γ : (Fin m → I) → X.space k} {H : (Fin m → I) → Y.space k}
      (S : Nonempty (Solution f W k m γ H)) : Solvable k m γ H
  | suspended {k m : ℕ} {γ : (Fin m → I) → X.space k} {H : (Fin m → I) → Y.space k}
      (h : Solvable (k + 1) (m + 1) (suspend γ) (suspend H)) : Solvable k m γ H

/-- A map of spectra lifts stably inside `W` when every lifting problem whose map lands in `W` is
solvable inside `W`. -/
def LiftsStably : Prop :=
  ∀ (k m : ℕ) (γ : (Fin m → I) → X.space k) (H : (Fin m → I) → Y.space k),
    ContinuousOn γ (Cube.boundary (Fin m)) → Continuous H → (∀ x, H x ∈ W k) →
      (∀ x ∈ Cube.boundary (Fin m), SequentialSpectrum.Hom.app f k (γ x) = H x) →
        Solvable f W k m γ H

end CobordismProgram.StableGluing
