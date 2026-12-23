import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Orbit counts of small permutation groups

Counting lemmas for the orbits of subgroups of `Equiv.Perm H`, and the Euler counts of two small
rotation systems on the sphere: the segment (one edge, two vertices) and the loop with a pendant
edge (a trivalent vertex carrying a loop, joined to a univalent vertex). They serve as
examples for `Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph`, on which this file does not
depend.
-/

namespace Canon.Lemmas.ColoredGraph

/-- A function that is invariant under the generators is invariant under the subgroup. -/
theorem apply_eq_of_mem_closure {H ι : Type} (f : H → ι) (s : Set (Equiv.Perm H))
    (hs : ∀ g ∈ s, ∀ x, f (g x) = f x) {g : Equiv.Perm H} (hg : g ∈ Subgroup.closure s) (x : H) :
    f (g x) = f x := by
  revert x
  refine Subgroup.closure_induction (p := fun g _ => ∀ x, f (g x) = f x) hs (fun _ => rfl) ?_ ?_ hg
  · intro a b _ _ ha hb x
    rw [Equiv.Perm.mul_apply, ha, hb]
  · intro a _ ha x
    rw [← ha (a⁻¹ x)]
    exact congrArg f (Equiv.apply_symm_apply a x)

/-- A subgroup that carries every point to `x₀` has one orbit. -/
theorem card_orbitQuotient_eq_one {H : Type} (G : Subgroup (Equiv.Perm H)) (x₀ : H)
    (h : ∀ y, ∃ g ∈ G, g y = x₀) : Nat.card (MulAction.orbitRel.Quotient G H) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ x₀⟩⟩
  induction a using Quotient.inductionOn with | h y => ?_
  induction b using Quotient.inductionOn with | h z => ?_
  obtain ⟨g, hg, e⟩ := h y
  obtain ⟨g', hg', e'⟩ := h z
  refine Quotient.sound ⟨⟨g⁻¹ * g', G.mul_mem (G.inv_mem hg) hg'⟩, ?_⟩
  change (g⁻¹ * g') z = y
  rw [Equiv.Perm.mul_apply, e', ← e]
  exact g.symm_apply_apply y

/-- The orbits of the powers of `σ` are counted by a labelling `f` that is constant on them and
separates them. -/
theorem card_orbitQuotient_zpowers {H ι : Type} (σ : Equiv.Perm H) (f : H → ι) (N : ℕ)
    (hf : ∀ x, f (σ x) = f x) (hs : Function.Surjective f)
    (ht : ∀ x y, f x = f y → ∃ n : Fin N, (σ ^ (n : ℕ)) y = x) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) H) = Nat.card ι := by
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift f ?_) ⟨?_, ?_⟩)
  · rintro a b ⟨⟨g, hg⟩, e⟩
    rw [Subgroup.zpowers_eq_closure] at hg
    exact (congrArg f (show g b = a from e)).symm.trans
      (apply_eq_of_mem_closure f {σ} (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, hf]) hg b)
  · intro a b
    induction a using Quotient.inductionOn with | h x => ?_
    induction b using Quotient.inductionOn with | h y => ?_
    intro hxy
    obtain ⟨n, hn⟩ := ht x y hxy
    exact Quotient.sound ⟨⟨σ ^ (n : ℕ), Subgroup.npow_mem_zpowers σ n⟩, hn⟩
  · intro i
    obtain ⟨x, hx⟩ := hs i
    exact ⟨Quotient.mk _ x, hx⟩

/-- Euler's count for the segment: darts `true`, `false` of one edge, each its own vertex; two
vertices, one face, one component. -/
theorem segment_euler :
    2 * (Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (1 : Equiv.Perm Bool)) Bool) +
      Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.zpowers ((1 : Equiv.Perm Bool) * Equiv.swap false true)) Bool)) =
    Nat.card Bool + 4 * Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure {Equiv.swap false true, (1 : Equiv.Perm Bool)}) Bool) := by
  have hV := card_orbitQuotient_zpowers (1 : Equiv.Perm Bool) id 1 (fun _ => rfl)
    Function.surjective_id (by decide)
  have hF := card_orbitQuotient_eq_one
    (Subgroup.zpowers ((1 : Equiv.Perm Bool) * Equiv.swap false true)) true fun y => by
      cases y
      · exact ⟨_, Subgroup.mem_zpowers _, by decide⟩
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
  have hK := card_orbitQuotient_eq_one
    (Subgroup.closure {Equiv.swap false true, (1 : Equiv.Perm Bool)}) true fun y => by
      cases y
      · exact ⟨_, Subgroup.subset_closure (Set.mem_insert _ _), by decide⟩
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
  rw [hV, hF, hK, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The rotation of the loop with a pendant edge: the darts `0, 1, 2` in this cyclic order at the
trivalent vertex, the dart `3` alone at the other vertex. -/
def loopPendantRotation : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The edges of the loop with a pendant edge: the loop `{0, 1}` and the pendant edge `{2, 3}`. -/
def loopPendantEdgeInv : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- The rotation of the loop with a pendant edge sends the dart `0` to the dart `1`. -/
theorem loopPendantRotation_apply_zero : loopPendantRotation 0 = 1 := by decide

/-- Euler's count for the loop with a pendant edge: two vertices, two faces, one component. -/
theorem loopPendant_euler :
    2 * (Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers loopPendantRotation) (Fin 4)) +
      Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.zpowers (loopPendantRotation * loopPendantEdgeInv)) (Fin 4))) =
    Nat.card (Fin 4) + 4 * Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure {loopPendantEdgeInv, loopPendantRotation}) (Fin 4)) := by
  have hV := card_orbitQuotient_zpowers loopPendantRotation (![0, 0, 0, 1] : Fin 4 → Fin 2) 4
    (by decide) (by decide) (by decide)
  have hF := card_orbitQuotient_zpowers (loopPendantRotation * loopPendantEdgeInv)
    (![0, 1, 0, 0] : Fin 4 → Fin 2) 4 (by decide) (by decide) (by decide)
  have hα : loopPendantEdgeInv ∈ Subgroup.closure {loopPendantEdgeInv, loopPendantRotation} :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hρ : loopPendantRotation ∈ Subgroup.closure {loopPendantEdgeInv, loopPendantRotation} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hK := card_orbitQuotient_eq_one
    (Subgroup.closure {loopPendantEdgeInv, loopPendantRotation}) 0 fun y => by
      fin_cases y
      · exact ⟨1, Subgroup.one_mem _, by decide⟩
      · exact ⟨loopPendantEdgeInv, hα, by decide⟩
      · exact ⟨loopPendantRotation, hρ, by decide⟩
      · exact ⟨loopPendantRotation * loopPendantEdgeInv, Subgroup.mul_mem _ hρ hα, by decide⟩
  rw [hV, hF, hK]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

end Canon.Lemmas.ColoredGraph
