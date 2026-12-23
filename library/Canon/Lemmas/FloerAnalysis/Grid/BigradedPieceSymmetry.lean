/-
The symmetry of the bigraded hat knot Floer homology, read on grid diagrams.
-/
import Canon.Lemmas.FloerAnalysis.Grid.GradedSymmetry

/-!
# The symmetry with the Maslov grading

The totals over the Maslov gradings of the graded homology of the filtered hat complex of a knot
are symmetric in the level.  The same argument, along each line of slope one of the bigradings,
gives the finer statement that the rank at `(e, s)` is that at `(e - 2 s, -s)`, so it fixes both
gradings of the complex with the basepoints exchanged.

## Main results

* `FloerAnalysis.Grid.pieceRank_neg_of_isHatKnotComplex`: the symmetry of the ranks.
* `FloerAnalysis.Grid.eq_zero_of_pieceRank_translate`: the ranks are invariant under no translation.
-/

namespace FloerAnalysis.Grid

open _root_.Grid GridConcordance Module
open scoped Manifold

/-- The rank of the associated graded homology in Maslov grading `e` at the level `s`. -/
noncomputable def pieceRank (C : GridConcordance.FilteredComplex) (e s : ℤ) : ℕ :=
  finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d e s)

/-- Equivalent complexes have the same ranks. -/
theorem pieceRank_eq_of_equivalent {C C' : GridConcordance.FilteredComplex}
    (h : C.Equivalent C') (e s : ℤ) : pieceRank C e s = pieceRank C' e s :=
  (nonempty_gradedPieceHomology_equiv_of_homotopyEquivalent (d_mem_grading C) (d_mem_grading C')
    h e s).some.finrank_eq

/-- The ranks of `C ⊗ W^k` are the sums of those of `C` along lines of slope one. -/
theorem pieceRank_tensor_wPower (C : GridConcordance.FilteredComplex) (k : ℕ) (e s : ℤ) :
    pieceRank (C.tensor (wPower k)) e s =
      ∑ b : Fin k → Bool, pieceRank C (e + lowCount b) (s + lowCount b) := by
  classical
  have : Fintype C.Generator := Fintype.ofFinite _
  let _ : Fintype (wPower k).Generator := (inferInstance : Fintype (Fin k → Bool))
  obtain ⟨φ⟩ := FloerAnalysis.nonempty_gradedPieceHomology_tensor_equiv (C := C) (V := wPower k)
    rfl e s
  unfold pieceRank
  rw [φ.finrank_eq]
  refine (finrank_pi_fintype (ZMod 2)).trans (Fintype.sum_congr _ _ fun b => ?_)
  have hcongr : ∀ x y x' y' : ℤ, x = x' → y = y' →
      finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d x y) =
        finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d x' y') := by
    rintro _ _ _ _ rfl rfl
    rfl
  exact hcongr _ _ _ _ (sub_neg_eq_add _ _) (sub_neg_eq_add _ _)

variable {n m : ℕ}

/-- Exchanging the decorations carries the rank at `(e, s)` to `(e - 2 s - m, -s - m)`. -/
theorem pieceRank_tildeComplex_swapMarks {G : Diagram (m + 1)}
    (hG : ∀ i j, G.comp i = G.comp j) (e s : ℤ) :
    pieceRank (tildeComplex G) e s =
      pieceRank (tildeComplex (swapMarks G)) (e - 2 * s - m) (-s - m) := by
  have hM : ∀ x : Equiv.Perm (Fin (m + 1)), G.totalAlexander x = s →
      (swapMarks G).maslov x = G.maslov x + (-2 * s - m) := fun x hx => by
    rw [maslov_swapMarks hG, hx]
    ring
  have hL : ∀ x : Equiv.Perm (Fin (m + 1)),
      (swapMarks G).totalAlexander x = -s - m ↔ G.totalAlexander x = s := fun x => by
    rw [totalAlexander_swapMarks hG]
    omega
  have hd : ∀ x y : Equiv.Perm (Fin (m + 1)), G.totalAlexander x = s → G.totalAlexander y = s →
      tildeDifferential (swapMarks G) (Finsupp.single x 1) y =
        tildeDifferential G (Finsupp.single x 1) y := fun x y hx hy =>
    tildeDifferential_swapMarks_apply G (hx.trans hy.symm)
  obtain ⟨φ⟩ := nonempty_gradedPieceHomology_equiv_of_level (C := tildeComplex G)
    (C' := tildeComplex (swapMarks G)) (Equiv.refl (Equiv.Perm (Fin (m + 1)))) hM hL hd e
  rw [show e - 2 * s - (m : ℤ) = e + (-2 * s - m) by ring]
  exact φ.finrank_eq

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The ranks of the tilde homology of a diagram from those of the filtered hat complex. -/
theorem pieceRank_tildeComplex {G : Diagram (m + 1)} (hG : G.Presents K)
    {C₀ : GridConcordance.FilteredComplex} (h₀ : IsHatKnotComplex K C₀) (e s : ℤ) :
    pieceRank (tildeComplex G) e s =
      ∑ b : Fin m → Bool, pieceRank C₀ (e + lowCount b) (s + lowCount b) :=
  (pieceRank_eq_of_equivalent
    (tildeComplex_equivalent_tensor_wPower (i := 0) hG.comp_eq (h₀.2 _ G hG 0)) e s).trans
    (pieceRank_tensor_wPower C₀ m e s)

/-- The ranks vanish outside the levels of the generators. -/
theorem level_mem_range_of_pieceRank_ne_zero {C : GridConcordance.FilteredComplex} {e s : ℤ}
    (h : pieceRank C e s ≠ 0) : s ∈ Set.range C.level :=
  levelSupport_subset_range C ⟨e, nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h)⟩

/-- **The symmetry of bigraded hat knot Floer homology**: the ranks at `(e, s)` and at
`(e - 2 s, -s)` agree. -/
theorem pieceRank_neg_of_isHatKnotComplex {C₀ : GridConcordance.FilteredComplex}
    (h₀ : IsHatKnotComplex K C₀) (e s : ℤ) :
    pieceRank C₀ (e - 2 * s) (-s) = pieceRank C₀ e s := by
  obtain ⟨n, G, hG⟩ := h₀.1
  obtain ⟨p, rfl⟩ := hG.exists_add_two
  obtain ⟨q, hq⟩ := Diagram.presents_iff_exists_presentsAt.1 hG
  have hH : G.halfTurn.Presents K := hq.halfTurn.presents
  have key : ∀ u t : ℤ, ∑ b : Fin (p + 1) → Bool,
      pieceRank C₀ (u + (t + lowCount b)) (t + lowCount b) =
      ∑ b : Fin (p + 1) → Bool,
        pieceRank C₀ (u - (t + lowCount b)) (-(t + lowCount b)) := fun u t => by
    have h1 := pieceRank_tildeComplex_swapMarks hH.comp_eq (u + t) t
    rw [pieceRank_tildeComplex hH h₀, swapMarks_halfTurn,
      pieceRank_tildeComplex (presents_transpose hG) h₀.reverse] at h1
    simp only [add_assoc] at h1
    rw [h1]
    refine Fintype.sum_equiv ⟨fun b j => !b j, fun b j => !b j, fun b => funext fun j => by simp,
      fun b => funext fun j => by simp⟩ _ _ fun b => ?_
    change _ = pieceRank C₀ (u - (t + (lowCount fun j => !b j : ℤ)))
      (-(t + (lowCount fun j => !b j : ℤ)))
    rw [lowCount_not]
    congr 1 <;> push_cast <;> ring
  have hfin : (Set.range C₀.level).Finite := Set.finite_range _
  have h := congrFun (eq_zero_of_sum_lowCount (p + 1)
    (g := fun t => (pieceRank C₀ (e - s + t) t : ℤ) - pieceRank C₀ (e - s - t) (-t))
    ((hfin.union (hfin.preimage neg_injective.injOn)).subset fun t ht => ?_) fun t => ?_) s
  · simp only [Pi.zero_apply, sub_eq_zero, Nat.cast_inj, sub_add_cancel] at h
    rw [h, show e - s - s = e - 2 * s by ring]
  · by_contra hns
    rw [Set.mem_union, not_or] at hns
    refine ht ?_
    simp only [sub_eq_zero, Nat.cast_inj]
    rw [show pieceRank C₀ (e - s + t) t = 0 from
        by_contra fun h => hns.1 (level_mem_range_of_pieceRank_ne_zero h),
      show pieceRank C₀ (e - s - t) (-t) = 0 from
        by_contra fun h => hns.2 (level_mem_range_of_pieceRank_ne_zero h)]
  · rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact_mod_cast key (e - s) t

/-- A shift moves the ranks. -/
theorem pieceRank_shiftComplex (C : GridConcordance.FilteredComplex) (μ κ e s : ℤ) :
    pieceRank (shiftComplex C μ κ) e s = pieceRank C (e - μ) (s - κ) :=
  (nonempty_gradedPieceHomology_shiftComplex_equiv C μ κ e s).some.finrank_eq

/-- The ranks of a complex with a nonzero rank are invariant under no translation but zero. -/
theorem eq_zero_of_pieceRank_translate {C : GridConcordance.FilteredComplex} {μ κ e₀ s₀ : ℤ}
    (h₀ : pieceRank C e₀ s₀ ≠ 0)
    (h : ∀ e s, pieceRank C (e - μ) (s - κ) = pieceRank C e s) : μ = 0 ∧ κ = 0 := by
  have hj : ∀ j : ℕ, pieceRank C (e₀ - j * μ) (s₀ - j * κ) ≠ 0 := fun j => by
    induction j with
    | zero => simpa using h₀
    | succ j ih =>
      rw [← h] at ih
      rwa [show e₀ - ((j + 1 : ℕ) : ℤ) * μ = e₀ - j * μ - μ by push_cast; ring,
        show s₀ - ((j + 1 : ℕ) : ℤ) * κ = s₀ - j * κ - κ by push_cast; ring]
  obtain rfl : κ = 0 := by
    by_contra hκ
    exact Set.infinite_of_injective_forall_mem (f := fun j : ℕ => s₀ - j * κ)
      (fun i j hij => by simpa [hκ] using hij)
      (fun j => level_mem_range_of_pieceRank_ne_zero (hj j)) (Set.finite_range C.level)
  refine ⟨?_, rfl⟩
  by_contra hμ
  exact Set.infinite_of_injective_forall_mem (f := fun j : ℕ => e₀ - j * μ)
    (fun i j hij => by simpa [hμ] using hij)
    (fun j => by have h1 := hj j; rw [mul_zero, sub_zero] at h1; exact h1)
    (finite_support_finrank_gradedPieceHomology C s₀)

end FloerAnalysis.Grid
