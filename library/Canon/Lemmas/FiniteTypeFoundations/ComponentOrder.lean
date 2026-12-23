/-
The components of a q-tangle may be taken in any order.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Symmetrized
import Canon.FiniteTypeFoundations.QTangleIntegral.Integral
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.ZigzagStabilise

/-!
# The order of the components

The integrals of q-tangles sum powers of `ν` onto the components one after the other, and the
symmetrisation of open diagrams runs through the colours one after the other.  A series on a single
strand is central, and the legs of different colours are placed independently, so the components and
the colours may be taken in any order.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.normalizedValue_eq_prod`,
  `FiniteTypeFoundations.QTangleDecomposition.withNu_eq_prod`: the factors of the components in any
  order, above or below the composite value.
* `FiniteTypeFoundations.symmetrizeClose_eq`: the colours in any order.
-/

open Jacobi StrandChord StrandChord.CompletedChordAlgebra

namespace FiniteTypeFoundations

variable {X : Type} [DecidableEq X] [Fintype X]

namespace QTangleDecomposition

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- A series on one component is central. -/
theorem commute_onComponent (x : X) (a : CompletedChordAlgebra R (Fin 1))
    (y : CompletedChordAlgebra R X) : Commute (onComponent x a) y :=
  commute_pull_single _ x (fun z hz => by by_contra h; exact hz (if_neg h)) a y

omit [Algebra ℚ R] in
/-- The product of series on the components does not depend on the order of the components. -/
theorem prod_onComponent_eq {l : List X} (hl : l.Nodup) (h : ∀ x, x ∈ l)
    (a : X → CompletedChordAlgebra R (Fin 1)) :
    (Finset.univ.toList.map fun x => onComponent x (a x)).prod =
      (l.map fun x => onComponent x (a x)).prod := by
  have hp : (Finset.univ : Finset X).toList.Perm l :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hl).2 fun x => by simp [h]
  refine (hp.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun x y => ?_))
  exact commute_onComponent x _ _

variable (D : QTangleDecomposition X) (Φ : CompletedChordAlgebra R (Fin 3))

/-- **The powers of `ν` on the components** may be multiplied in any order, and they may stand above
or below the composite value. -/
theorem withNu_eq_prod (n : X → ℕ) {l : List X} (hl : l.Nodup) (h : ∀ x, x ∈ l) :
    D.withNu Φ n = (l.map fun x => onComponent x (nu Φ ^ n x)).prod * D.compositeValue Φ ∧
      D.withNu Φ n = D.compositeValue Φ * (l.map fun x => onComponent x (nu Φ ^ n x)).prod := by
  have h1 : D.withNu Φ n = (l.map fun x => onComponent x (nu Φ ^ n x)).prod * D.compositeValue Φ :=
    congrArg (· * D.compositeValue Φ) (prod_onComponent_eq hl h fun x => nu Φ ^ n x)
  refine ⟨h1, h1.trans (Commute.list_prod_left _ _ fun y hy => ?_)⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  exact commute_onComponent x _ _

/-- **The invariant of Le and Murakami**: the powers `φ ^ (-s)` on the components may be multiplied
in any order, and they may stand above or below the composite value. -/
theorem normalizedValue_eq_prod {l : List X} (hl : l.Nodup) (h : ∀ x, x ∈ l) :
    D.normalizedValue Φ = completedChordsToJacobi R D.closed
        ((l.map fun x => onComponent x (nu Φ ^ D.numMaxima x)).prod * D.compositeValue Φ) ∧
      D.normalizedValue Φ = completedChordsToJacobi R D.closed
        (D.compositeValue Φ * (l.map fun x => onComponent x (nu Φ ^ D.numMaxima x)).prod) := by
  have h0 : D.normalizedValue Φ = completedChordsToJacobi R D.closed (D.withNu Φ D.numMaxima) := by
    refine congrArg (fun z => completedChordsToJacobi R D.closed (z * D.compositeValue Φ))
      (congrArg List.prod (List.map_congr_left fun x _ => ?_))
    have hf : ∀ (y : X) (i : Fin 1), (if y = x then some 0 else none) = some i ↔ x = y :=
      fun y i => by rw [Subsingleton.elim i 0, eq_comm (a := x)]; split_ifs <;> simp [*]
    have h1 := pull_glue_of_injective (R := R) hf (p := fun i : Fin 1 => (i, 0))
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => false) (nu Φ ^ D.numMaxima x)
    rw [glue_self R fun _ => 0] at h1
    exact h1.symm
  exact ⟨h0.trans (congrArg _ (D.withNu_eq_prod Φ _ hl h).1),
    h0.trans (congrArg _ (D.withNu_eq_prod Φ _ hl h).2)⟩

end QTangleDecomposition

/-- **Symmetrisation along all colours** may take the colours in any order. -/
theorem symmetrizeClose_eq (closed : X → Bool) {l : List X} (hl : l.Nodup) (h : ∀ x, x ∈ l) :
    symmetrizeClose closed =
      (TangleSpace.closeStrands ℚ (fun _ : X => SiteKind.interval) (skeletonKinds closed)
        (fun x => by cases h : closed x <;> simp [skeletonKinds, h])).comp
        (symmetrization ℚ l (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval) hl
          (fun _ _ => ⟨rfl, rfl⟩) fun t ht => absurd (h t) ht) := by
  have hp : (Finset.univ : Finset X).toList.Perm l :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hl).2 fun x => by simp [h]
  refine congrArg _ (TangleSpace.hom_ext fun D => ?_)
  rw [symmetrization_of, symmetrization_of, ((D.reorderings_perm hp).map _).sum_eq,
    (hp.map _).prod_eq]

end FiniteTypeFoundations
