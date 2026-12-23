/-
Flat charts for finite subsets of the line.
-/
import Canon.TopManifold.Submanifold
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Sets.Opens

/-!
# The chain of a finite set of points in the line

For a finite `A ⊆ ℝ` the sets `A ⊆ ℝ` form a chain of closed flat submanifolds of dimensions
`0` and `1`.
-/

noncomputable section

open Set Topology TopManifold TopologicalSpace

namespace LineChain

/-- The two members `A ⊆ ℝ`. -/
abbrev members (A : Set ℝ) : Fin (1 + 1) → Set ℝ := ![A, univ]

/-- An open interval, as an open set. -/
abbrev interval (a b : ℝ) : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩

theorem mono (A : Set ℝ) : Monotone (members A) := by
  refine Fin.monotone_iff_le_succ.2 fun i => ?_
  rw [Subsingleton.elim i 0]
  exact subset_univ _

theorem last (A : Set ℝ) : members A (Fin.last 1) = univ := rfl

theorem isClosed {A : Set ℝ} (hA : A.Finite) : ∀ i, IsClosed (members A i) :=
  Fin.forall_fin_two.2 ⟨hA.isClosed, isClosed_univ⟩

/-- Translation taking `a` to the origin of the Euclidean line. -/
def centred (a : ℝ) : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  (Homeomorph.addRight (-a)).trans
    ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)).symm

theorem centred_self (a : ℝ) : centred a a = 0 := by
  ext i
  show a + -a = 0
  exact add_neg_cancel a

theorem hasFlatChartAt {A : Set ℝ} (hA : A.Finite) :
    ∀ (i : Fin (1 + 1)), ∀ x ∈ members A i, HasFlatChartAt 1 i (members A i) x := by
  refine Fin.forall_fin_two.2 ⟨fun a ha => ?_, fun x _ => ?_⟩
  · let O : Set ℝ := (A \ {a})ᶜ
    have hO : IsOpen O := hA.sdiff.isClosed.isOpen_compl
    have haO : a ∈ O := fun h => h.2 rfl
    have hpl : coordPlane 1 ((0 : Fin 2) : ℕ) = {0} := by
      ext y
      exact ⟨fun h => by ext i; exact h i (Nat.zero_le _), fun h i _ => by rw [h]; rfl⟩
    refine ⟨((centred a).toOpenPartialHomeomorph).restrOpen O hO, ⟨trivial, haO⟩, ?_⟩
    rw [hpl]
    ext y
    constructor
    · rintro ⟨x, ⟨⟨-, hxO⟩, hxA⟩, rfl⟩
      have hx : x = a := by_contra fun hne => hxO ⟨hxA, hne⟩
      refine ⟨OpenPartialHomeomorph.map_source _ ⟨trivial, hxO⟩, ?_⟩
      exact hx ▸ centred_self a
    · rintro ⟨-, hy⟩
      exact ⟨a, ⟨⟨trivial, haO⟩, ha⟩, (centred_self a).trans (Eq.symm hy)⟩
  · refine ⟨(centred x).toOpenPartialHomeomorph, trivial, ?_⟩
    have hpl : coordPlane 1 ((1 : Fin 2) : ℕ) = univ :=
      eq_univ_of_forall fun y i hi => absurd hi (by have := i.2; show ¬ 1 ≤ (i : ℕ); omega)
    rw [hpl]
    ext y
    exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨(centred x).symm y, ⟨trivial, trivial⟩,
      (centred x).apply_symm_apply y⟩⟩

end LineChain

end
