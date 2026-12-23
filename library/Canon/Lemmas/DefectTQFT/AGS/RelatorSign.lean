import Canon.Lemmas.DefectTQFT.AGS.HandleTwists
import Canon.Lemmas.GroupTheory.HeisenbergThree
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The word around the cilium is not reversed by automorphisms trivial on homology

Two endomorphisms of the free group on the loops that agree up to commutators agree on the word
around the cilium in every group of class two, so, in positive genus, one cannot fix the word
while the other inverts it.

Route: the Heisenberg group modulo `3`, in which the word has a central image of order `3`.

## Main results

* `DefectTQFT.ne_inv_boundaryWord_of_div_mem_commutator`
-/

open scoped commutatorElement

namespace DefectTQFT

/-- In the Heisenberg group a commutator depends only on the two abelian coordinates. -/
theorem heisenbergThree_commutator_eq (p q : HeisenbergThree) :
    ⁅p, q⁆ = ⟨0, 0, p.a * q.b - q.a * p.b⟩ := by
  refine HeisenbergThree.ext ?_ ?_ ?_
  · show p.a + q.a + -p.a + -q.a = 0
    ring
  · show p.b + q.b + -p.b + -q.b = 0
    ring
  · show p.c + q.c + p.a * q.b + (-p.c + p.a * p.b) + (p.a + q.a) * -p.b + (-q.c + q.a * q.b) +
      (p.a + q.a + -p.a) * -q.b = p.a * q.b - q.a * p.b
    ring

variable {g : ℕ}

/-- **No reversal.**  Endomorphisms that agree modulo commutators do not take the word around the
cilium to itself and to its inverse. -/
theorem ne_inv_boundaryWord_of_div_mem_commutator (hg : 0 < g)
    {ρ α : FreeGroup (Fin (2 * g)) →* FreeGroup (Fin (2 * g))}
    (h : ∀ a, ρ a * (α a)⁻¹ ∈ commutator (FreeGroup (Fin (2 * g))))
    (hρ : ρ (AGS.boundaryWord g) = AGS.boundaryWord g) :
    α (AGS.boundaryWord g) ≠ (AGS.boundaryWord g)⁻¹ := by
  classical
  intro hα
  let i₀ : Fin g := ⟨0, hg⟩
  let φ : FreeGroup (Fin (2 * g)) →* HeisenbergThree := FreeGroup.lift fun m =>
    if m = indexA i₀ then HeisenbergThree.x else if m = indexB i₀ then HeisenbergThree.y else 1
  let ab : HeisenbergThree →* Multiplicative (ZMod 3 × ZMod 3) :=
    MonoidHom.mk' (fun p => Multiplicative.ofAdd (p.a, p.b)) fun _ _ => rfl
  have hab : ∀ a, ab (φ (ρ a)) = ab (φ (α a)) := fun a => by
    have h1 : ab.comp φ (ρ a * (α a)⁻¹) = 1 := Abelianization.commutator_subset_ker _ (h a)
    rw [_root_.map_mul, _root_.map_inv, mul_inv_eq_one] at h1
    exact h1
  have hcomm : ∀ u v, φ (ρ ⁅u, v⁆) = φ (α ⁅u, v⁆) := fun u v => by
    have hu := congrArg Multiplicative.toAdd (hab u)
    have hv := congrArg Multiplicative.toAdd (hab v)
    change ((φ (ρ u)).a, (φ (ρ u)).b) = ((φ (α u)).a, (φ (α u)).b) at hu
    change ((φ (ρ v)).a, (φ (ρ v)).b) = ((φ (α v)).a, (φ (α v)).b) at hv
    simp only [Prod.mk.injEq] at hu hv
    simp only [map_commutatorElement, heisenbergThree_commutator_eq, hu.1, hu.2, hv.1, hv.2]
  have hR : φ (ρ (AGS.boundaryWord g)) = φ (α (AGS.boundaryWord g)) := by
    simp only [boundaryWord_eq_prod, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (List.ofFn_inj.2 (funext fun j => ?_))
    have : handleA j * (handleB j)⁻¹ * (handleA j)⁻¹ * handleB j =
        ⁅handleA j, (handleB j)⁻¹⁆ := by rw [commutatorElement_def, inv_inv]
    simp only [Function.comp_apply, this]
    exact hcomm _ _
  have hval : φ (AGS.boundaryWord g) = ⟨0, 0, 2⟩ := by
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    rw [boundaryWord_eq_prod, map_list_prod, List.map_ofFn, List.ofFn_succ, List.prod_cons,
      List.prod_eq_one (l := List.ofFn _) (fun x hx => ?_), _root_.mul_one]
    · simp only [Function.comp_apply, _root_.map_mul, _root_.map_inv, φ, FreeGroup.lift_apply_of]
      rw [if_pos (show indexA (0 : Fin (n + 1)) = indexA i₀ from rfl),
        if_neg (show indexB (0 : Fin (n + 1)) ≠ indexA i₀ by simp [indexA, indexB, i₀]),
        if_pos (show indexB (0 : Fin (n + 1)) = indexB i₀ from rfl)]
      decide
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      simp only [Function.comp_apply, _root_.map_mul, _root_.map_inv, φ, FreeGroup.lift_apply_of]
      obtain ⟨hAA, hAB, hBA, hBB⟩ : indexA j.succ ≠ indexA i₀ ∧ indexA j.succ ≠ indexB i₀ ∧
          indexB j.succ ≠ indexA i₀ ∧ indexB j.succ ≠ indexB i₀ := by
        simp only [ne_eq, indexA, indexB, i₀, Fin.ext_iff, Fin.val_succ]
        omega
      rw [if_neg hAA, if_neg hAB, if_neg hBA, if_neg hBB]
      simp
  rw [hρ, hα, _root_.map_inv, hval] at hR
  exact absurd hR (by decide)

end DefectTQFT
