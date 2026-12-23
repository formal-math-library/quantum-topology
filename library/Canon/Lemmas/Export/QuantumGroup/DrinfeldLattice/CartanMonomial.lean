/-
Products of lists of Cartan generators as monomials.
-/
import Canon.Lemmas.Export.QuantumGroup.DrinfeldLattice.Letters
import Mathlib.Data.Finset.NoncommProd

/-!
# Lists of Cartan generators and monomials

The product of a list of Cartan generators `H_i` is the monomial of the multiplicities, in any
order of the factors.
-/

open PowerSeries QuantumGroup

noncomputable section

namespace Export.DrinfeldLattice

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧}

omit [Fintype I] [DecidableEq I] in
/-- The Cartan generators commute. -/
theorem commute_H_pow (κ : I → ℕ) (i j : I) :
    Commute (UhB.H k C t i ^ κ i) (UhB.H k C t j ^ κ j) :=
  Commute.pow_pow (UhB.H_mul_H k C t i j) _ _

/-- The product of a list of Cartan generators is the monomial of its multiplicities. -/
theorem prod_map_H (l : List I) :
    (l.map (UhB.H k C t)).prod =
      Finset.univ.noncommProd (fun i => UhB.H k C t i ^ l.count i)
        (fun i _ j _ _ => commute_H_pow (fun a => l.count a) i j) := by
  let m : List I := Finset.univ.toList.flatMap fun i => List.replicate (l.count i) i
  have hp : l.Perm m := by
    refine List.perm_iff_count.2 fun a => ?_
    simp only [m, List.count_flatMap, List.count_replicate, Function.comp_def, beq_iff_eq]
    rw [Finset.sum_map_toList]
    simp
  have hprod : (l.map (UhB.H k C t)).prod = (m.map (UhB.H k C t)).prod :=
    (hp.map _).prod_eq' (List.pairwise_map.2
      (List.pairwise_of_forall fun a b => UhB.H_mul_H k C t a b))
  have hflat : ∀ L : List I, ((L.flatMap fun i => List.replicate (l.count i) i).map
      (UhB.H k C t)).prod = (L.map fun i => UhB.H k C t i ^ l.count i).prod := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => simp [List.flatMap_cons, ih]
  rw [hprod, hflat, ← Finset.noncommProd_toFinset (hl := Finset.nodup_toList Finset.univ)]
  · exact Finset.noncommProd_congr (Finset.toList_toFinset _) (fun _ _ => rfl) _
  · exact fun i _ j _ _ => commute_H_pow (fun a => l.count a) i j

/-- Killing the rescaled Cartan monomials kills the rescaled products of lists of generators. -/
theorem apply_list_of_apply_monomial {M : Type*} [Zero M] (f : UhB k C t → M)
    (h : ∀ κ : I → ℕ, f ((X ^ (∑ i, κ i) : k⟦X⟧) • Finset.univ.noncommProd
      (fun i => UhB.H k C t i ^ κ i) (fun i _ j _ _ => commute_H_pow κ i j)) = 0) (l : List I) :
    f ((X ^ l.length : k⟦X⟧) • (l.map (UhB.H k C t)).prod) = 0 := by
  have hlen : ∑ i, l.count i = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons]
  rw [prod_map_H, ← hlen]
  exact h _

end Export.DrinfeldLattice

end
