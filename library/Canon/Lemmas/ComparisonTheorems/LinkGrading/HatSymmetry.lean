/-
The totals of grid homology of a link are symmetric for every set of marked columns.
-/
import Canon.Lemmas.FloerAnalysis.LINK.HatSymmetry

/-!
# The symmetry of grid homology with several marked columns on a component

Let `Z` be a set of columns of a grid diagram of a link that contains `k_c ≥ 1` columns of every
component `c`, and set the variables of `Z` to zero.  The total over the Maslov gradings of the
grid homology at the Alexander multi-grading `s` equals the one at `-s - (k_c - 1)_c`.  With one
marked column on every component this is the symmetry of hat grid homology, and one more marked
column on `c` adds to the total at `s` the total at `s + e_c` (Manolescu, Ozsváth, Szabó and
Thurston, Section 2).

## Main results

* `ComparisonTheorems.LinkGrading.markedTotal_insert`: one more marked column.
* `ComparisonTheorems.LinkGrading.markedTotal_reflect`: the symmetry.
-/

noncomputable section

open scoped Manifold

namespace ComparisonTheorems.LinkGrading

open _root_.Grid _root_.Grid.Diagram FloerAnalysis.Link

variable {n r : ℕ} (G : Diagram n)

/-- The total over the Maslov gradings of the grid homology with the variables of `Z` zero. -/
def markedTotal (Z : Finset (Fin n)) (s : G.Component → ℚ) : ℕ :=
  ∑ᶠ d : ℤ, Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) Z d s)

variable {Z : Finset (Fin n)} (hZ : ∀ c : G.Component, ∃ i ∈ Z, G.comp i = c)

include hZ

/-- Grid homology with a marked column on every component is nonzero in finitely many Maslov
gradings only. -/
theorem finite_support_finrank_gridHomology (s : G.Component → ℚ) :
    (Function.support fun d : ℤ =>
      Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) Z d s)).Finite := by
  refine ((G.finite_setOf_nontrivial_gridHomology (ZMod 2) (S := fun _ => 1) (Or.inl rfl) Z
    hZ).preimage (f := fun d : ℤ => (d, s)) fun _ _ _ _ h => congrArg Prod.fst h).subset
      fun d hd => ?_
  exact Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hd)

/-- A dimension with one more marked column. -/
theorem finrank_gridHomology_insert {j : Fin n} (hj : j ∉ Z) (d : ℤ) (s : G.Component → ℚ) :
    Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) (insert j Z) d s) =
      Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) Z d s) +
        Module.finrank (ZMod 2)
          (G.gridHomology (ZMod 2) (fun _ => 1) Z (d + 1) (s + Pi.single (G.comp j) 1)) := by
  have hS : IsSignFunction (ZMod 2) (fun _ : EmptyRectB n => (1 : ℤˣ)) := Or.inl rfl
  obtain ⟨i, hi, hij⟩ := hZ (G.comp j)
  obtain ⟨e⟩ := G.nonempty_blockedHomology_prod_equiv_insert (ZMod 2) Z j i hj hi hij d s
  have f1 := G.finite_gridHomology (ZMod 2) (fun _ => 1) Z d s
  have f2 := G.finite_gridHomology (ZMod 2) (fun _ => 1) Z (d + 1) (s + Pi.single (G.comp j) 1)
  rw [G.gridHomology_eq (ZMod 2) _ _ hS] at f1 f2
  rw [G.gridHomology_eq (ZMod 2) _ _ hS, G.gridHomology_eq (ZMod 2) _ _ hS,
    G.gridHomology_eq (ZMod 2) _ _ hS, ← e.finrank_eq]
  exact Module.finrank_prod_of_finite _ _

/-- **One more marked column** on the component `c` adds the total at `s + e_c`. -/
theorem markedTotal_insert {j : Fin n} (hj : j ∉ Z) (s : G.Component → ℚ) :
    markedTotal G (insert j Z) s =
      markedTotal G Z s + markedTotal G Z (s + Pi.single (G.comp j) 1) := by
  let f : (G.Component → ℚ) → ℤ → ℕ := fun s d =>
    Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) Z d s)
  have hf : ∀ s, (Function.support (f s)).Finite := finite_support_finrank_gridHomology G hZ
  have h : markedTotal G (insert j Z) s =
      ∑ᶠ d : ℤ, (f s d + f (s + Pi.single (G.comp j) 1) (d + 1)) :=
    finsum_congr fun d => finrank_gridHomology_insert G hZ hj d s
  rw [h, finsum_add_distrib (hf s) ((hf (s + Pi.single (G.comp j) 1)).preimage
    (f := fun d : ℤ => d + 1) (add_left_injective 1).injOn)]
  exact congrArg (_ + ·) (finsum_comp_equiv (Equiv.addRight (1 : ℤ))
    (f := f (s + Pi.single (G.comp j) 1)))

/-- **The symmetry of grid homology** of a link with `k_c` marked columns on the component `c`. -/
theorem markedTotal_reflect {start : Fin r → Fin n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r}
    (hG : G.PresentsAt start K) (s : G.Component → ℚ) :
    markedTotal G Z (fun c => -s c - (((Z.filter fun i => G.comp i = c).card : ℚ) - 1)) =
      markedTotal G Z s := by
  classical
  choose u hu hcomp using hZ
  -- add the further marked columns one at a time to one column on every component
  have key : ∀ T : Finset (Fin n), Disjoint (Finset.univ.image u) T → ∀ s : G.Component → ℚ,
      markedTotal G (Finset.univ.image u ∪ T) (fun c => -s c -
        ((((Finset.univ.image u ∪ T).filter fun i => G.comp i = c).card : ℚ) - 1)) =
          markedTotal G (Finset.univ.image u ∪ T) s := fun T => by
    induction T using Finset.induction_on with
    | empty =>
      intro _ s
      have hcard : ∀ c, ((Finset.univ.image u).filter fun i => G.comp i = c) = {u c} := fun c => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨by rintro ⟨⟨c', rfl⟩, h⟩; rw [← h, hcomp], by rintro rfl; exact ⟨⟨c, rfl⟩, hcomp c⟩⟩
      simp only [Finset.union_empty, hcard, Finset.card_singleton, Nat.cast_one, sub_self, sub_zero]
      let e : Fin r ≃ G.Component := Equiv.ofBijective _ hG.bijective
      exact hatTotal_neg G u hcomp hG e.symm (fun i => e.symm_apply_apply i) s
    | insert j T hj ih =>
      intro hT s
      rw [Finset.disjoint_insert_right] at hT
      have hj' : j ∉ Finset.univ.image u ∪ T := fun h => (Finset.mem_union.1 h).elim hT.1 hj
      have hZ' : ∀ c : G.Component, ∃ i ∈ Finset.univ.image u ∪ T, G.comp i = c := fun c =>
        ⟨u c, Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ c)), hcomp c⟩
      have h1 := ih hT.2 s
      have h2 := ih hT.2 (s + Pi.single (G.comp j) 1)
      rw [Finset.union_insert, markedTotal_insert G hZ' hj', markedTotal_insert G hZ' hj', ← h1,
        ← h2, add_comm]
      have hcard : ∀ c,
          (((insert j (Finset.univ.image u ∪ T)).filter fun i => G.comp i = c).card : ℚ) =
            ((Finset.univ.image u ∪ T).filter fun i => G.comp i = c).card +
            (Pi.single (G.comp j) 1 : G.Component → ℚ) c := fun c => by
        rw [Finset.filter_insert, Pi.single_apply]
        split_ifs with h h' h'
        · rw [Finset.card_insert_of_notMem fun h => hj' (Finset.mem_filter.1 h).1]
          push_cast
          rfl
        · exact absurd h.symm h'
        · exact absurd h'.symm h
        · rw [add_zero]
      congr 2 <;> funext c <;> simp only [hcard, Pi.add_apply] <;> ring
  have hsub : Finset.univ.image u ⊆ Z := fun i hi => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hi
    exact hu c
  have := key (Z \ Finset.univ.image u) Finset.disjoint_sdiff s
  rwa [Finset.union_sdiff_of_subset hsub] at this

end ComparisonTheorems.LinkGrading
