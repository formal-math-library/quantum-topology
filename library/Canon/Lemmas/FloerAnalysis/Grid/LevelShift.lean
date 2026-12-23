/-
The level shift between two filtered complexes with symmetric graded homology is zero.
-/
import Canon.Lemmas.FloerAnalysis.ALG.GradedPieceEquivalence
import Canon.Lemmas.FloerAnalysis.Grid.TauFromTilde
import Canon.Lemmas.GridConcordance.EulerCharacteristic.AssociatedGraded

/-!
# Pinning the shift of the Alexander filtration

The level support of a filtered complex is the set of levels at which the homology of the
associated graded complex is not zero in some Maslov grading.  It is finite, it is unchanged by
filtered homotopy equivalences and moves with shifts, and it is not empty if some cycle does not
bound.  So if two complexes that differ by a shift of the level have level supports symmetric
about zero, the shift is zero.  This is how the normalisation of the Alexander grading by symmetry
fixes the constant between a Heegaard diagram and a grid diagram.

## Main results

* `FloerAnalysis.Grid.eq_zero_of_symmetric_levelSupport`: the pinning.
* `FloerAnalysis.Grid.mem_levelSupport_iff_neg_of_finrank`: symmetry from equal totals of ranks.
* `FloerAnalysis.Grid.mem_levelSupport_iff_gridHomology`: the support of a hat complex through
  hat grid homology.
* `FloerAnalysis.Grid.isHatTau_iff_of_tildeComplex_symmetric`: the grid `τ`-invariant with both
  shifts pinned.
-/

namespace FloerAnalysis.Grid

open _root_.Grid GridConcordance Module
open scoped Manifold

/-- The levels at which the associated graded homology of `C` is not zero. -/
def levelSupport (C : GridConcordance.FilteredComplex) : Set ℤ :=
  {a | ∃ e : ℤ, Nontrivial (GradedPieceHomology C.grading C.filtration C.d e a)}

/-- Equivalent complexes have the same level support. -/
theorem levelSupport_eq_of_equivalent {C C' : GridConcordance.FilteredComplex}
    (h : C.Equivalent C') : levelSupport C = levelSupport C' := by
  refine Set.ext fun a => exists_congr fun e => ?_
  obtain ⟨φ⟩ := nonempty_gradedPieceHomology_equiv_of_homotopyEquivalent (d_mem_grading C)
    (d_mem_grading C') h e a
  exact φ.toEquiv.nontrivial_congr

/-- A shift of the gradings moves the associated graded homology. -/
theorem nonempty_gradedPieceHomology_shiftComplex_equiv (C : GridConcordance.FilteredComplex)
    (μ κ e a : ℤ) :
    Nonempty (GradedPieceHomology (shiftComplex C μ κ).grading (shiftComplex C μ κ).filtration
        (shiftComplex C μ κ).d e a ≃ₗ[ZMod 2]
      GradedPieceHomology C.grading C.filtration C.d (e - μ) (a - κ)) := by
  have hG : ∀ e, (shiftComplex C μ κ).grading e = C.grading (e - μ) := fun e => by
    ext v
    simp only [GridConcordance.FilteredComplex.grading, Finsupp.mem_supported]
    refine forall₂_congr fun x _ => ?_
    change C.maslov x + μ = e ↔ C.maslov x = e - μ
    omega
  have hF : ∀ k, (shiftComplex C μ κ).filtration k = C.filtration (k - κ) := fun k => by
    ext v
    simp only [GridConcordance.FilteredComplex.filtration, Finsupp.mem_supported]
    refine forall₂_congr fun x _ => ?_
    change C.level x + κ ≤ k ↔ C.level x ≤ k - κ
    omega
  have congr : ∀ P P' Q Q' : Submodule (ZMod 2) (C.Generator →₀ ZMod 2), P = P' → Q = Q' →
      Nonempty (Submodule.subquotient P Q ≃ₗ[ZMod 2] Submodule.subquotient P' Q') := by
    rintro _ _ _ _ rfl rfl
    exact ⟨LinearEquiv.refl _ _⟩
  have he : e + 1 - μ = e - μ + 1 := by ring
  have ha : a - 1 - κ = a - κ - 1 := by ring
  refine congr _ _ _ _ ?_ ?_
  · simp only [gradedPieceCycles, hG, hF, ha]
    rfl
  · simp only [gradedPieceBoundaries, hG, hF, he, ha]
    rfl

/-- A shift of the levels moves the level support. -/
theorem mem_levelSupport_shiftComplex (C : GridConcordance.FilteredComplex) (μ κ a : ℤ) :
    a ∈ levelSupport (shiftComplex C μ κ) ↔ a - κ ∈ levelSupport C := by
  have key : ∀ e, Nontrivial (GradedPieceHomology (shiftComplex C μ κ).grading
      (shiftComplex C μ κ).filtration (shiftComplex C μ κ).d e a) ↔
      Nontrivial (GradedPieceHomology C.grading C.filtration C.d (e - μ) (a - κ)) := fun e => by
    obtain ⟨φ⟩ := nonempty_gradedPieceHomology_shiftComplex_equiv C μ κ e a
    exact φ.toEquiv.nontrivial_congr
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e - μ, (key e).1 he⟩
  · rintro ⟨e, he⟩
    exact ⟨e + μ, (key (e + μ)).2 (by rwa [add_sub_cancel_right])⟩

/-- The level support consists of levels of generators. -/
theorem levelSupport_subset_range (C : GridConcordance.FilteredComplex) :
    levelSupport C ⊆ Set.range C.level := by
  rintro a ⟨e, he⟩
  by_contra ha
  have hF : C.filtration a = C.filtration (a - 1) := by
    refine le_antisymm (Finsupp.supported_mono fun x (hx : C.level x ≤ a) => ?_)
      (C.monotone_filtration (by omega))
    have : C.level x ≠ a := fun h => ha ⟨x, h⟩
    change C.level x ≤ a - 1
    omega
  suffices h : Subsingleton (GradedPieceHomology C.grading C.filtration C.d e a) from
    not_subsingleton _ h
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ => ?_)
  have hx : (x : C.Generator →₀ ZMod 2) ∈ gradedPieceCycles C.grading C.filtration C.d e a := x.2
  rw [mem_gradedPieceCycles] at hx
  exact Submodule.mem_sup_right ⟨hx.1.1, hF ▸ hx.1.2⟩

/-- A complex with a cycle that does not bound has a non-empty level support. -/
theorem levelSupport_nonempty (C : GridConcordance.FilteredComplex) {e : ℤ}
    {c : C.Generator →₀ ZMod 2} (hc : c ∈ C.grading e) (hdc : C.d c = 0)
    (hnc : c ∉ LinearMap.range C.d) : (levelSupport C).Nonempty := by
  obtain ⟨a₀, b₀, ha₀, hb₀⟩ := C.exists_filtration_bounds
  let S : ℤ → Prop := fun a => ∃ y ∈ C.grading (e + 1), c + C.d y ∈ C.filtration a
  have hS : ∀ a, S a → a₀ < a := by
    rintro a ⟨y, -, hy⟩
    by_contra hle
    rw [ha₀ a (by omega), Submodule.mem_bot] at hy
    exact hnc ⟨-y, by rw [map_neg, neg_eq_of_add_eq_zero_right]; rwa [add_comm] at hy⟩
  obtain ⟨a, ⟨y, hy, hya⟩, hmin⟩ := Int.exists_least_of_bdd (P := S)
    ⟨a₀, fun a ha => (hS a ha).le⟩
    ⟨b₀, 0, zero_mem _, by rw [hb₀ b₀ le_rfl]; trivial⟩
  refine ⟨a, e, ?_⟩
  have hdy : C.d y ∈ C.grading e := by
    simpa using d_mem_grading C (e + 1) y hy
  have hmem : c + C.d y ∈ gradedPieceCycles C.grading C.filtration C.d e a := by
    rw [mem_gradedPieceCycles, map_add, hdc, show C.d (C.d y) = 0 from
      LinearMap.congr_fun C.d_comp_d y, add_zero]
    exact ⟨⟨add_mem hc hdy, hya⟩, zero_mem _⟩
  refine Submodule.Quotient.nontrivial_iff.2 fun htop => ?_
  have h1 : (⟨c + C.d y, hmem⟩ : gradedPieceCycles C.grading C.filtration C.d e a) ∈
      (⊤ : Submodule (ZMod 2) _) := Submodule.mem_top
  rw [← htop] at h1
  obtain ⟨_, ⟨u, ⟨hu, -⟩, rfl⟩, w, ⟨-, hw⟩, huw⟩ := Submodule.mem_sup.1 h1
  have huw' : C.d u + w = c + C.d y := huw
  have : S (a - 1) := ⟨y - u, sub_mem hy hu, by
    rw [map_sub, ← add_sub_assoc, ← huw', add_sub_cancel_left]
    exact hw⟩
  have := hmin _ this
  omega

/-- At each level the associated graded homology has positive rank in finitely many gradings. -/
theorem finite_support_finrank_gradedPieceHomology (C : GridConcordance.FilteredComplex) (s : ℤ) :
    (Function.support fun e : ℤ =>
      finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d e s)).Finite := by
  refine (Set.finite_range C.maslov).subset fun e he => ?_
  by_contra hne
  refine he ?_
  have hg : C.grading e = ⊥ := by
    rw [GridConcordance.FilteredComplex.grading,
      Set.eq_empty_of_forall_notMem (s := {x | C.maslov x = e}) fun x hx => hne ⟨x, hx⟩,
      Finsupp.supported_empty]
  have : Subsingleton (GradedPieceHomology C.grading C.filtration C.d e s) := by
    refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ => ?_)
    have hx : (x : C.Generator →₀ ZMod 2) ∈ gradedPieceCycles C.grading C.filtration C.d e s := x.2
    rw [mem_gradedPieceCycles, hg, Submodule.mem_bot] at hx
    change (x : C.Generator →₀ ZMod 2) ∈ gradedPieceBoundaries C.grading C.filtration C.d e s
    rw [hx.1.1]
    exact zero_mem _
  exact finrank_zero_of_subsingleton

/-- Equal totals of the ranks at the levels `s` and `-s` make the level support symmetric. -/
theorem mem_levelSupport_iff_neg_of_finrank (C : GridConcordance.FilteredComplex)
    (h : ∀ s : ℤ, ∑ᶠ e : ℤ, finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d e s) =
      ∑ᶠ e : ℤ, finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d e (-s)))
    (a : ℤ) : a ∈ levelSupport C ↔ -a ∈ levelSupport C := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype C.Generator := Fintype.ofFinite _
  have hfin := finite_support_finrank_gradedPieceHomology C
  have key : ∀ s, s ∈ levelSupport C ↔
      ∑ᶠ e : ℤ, finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d e s) ≠ 0 := by
    intro s
    rw [finsum_eq_sum _ (hfin s), ← pos_iff_ne_zero, Finset.sum_pos_iff]
    refine exists_congr fun e => ⟨fun he => ?_, fun he => ?_⟩
    · have := finrank_pos (R := ZMod 2)
        (M := GradedPieceHomology C.grading C.filtration C.d e s)
      exact ⟨(hfin s).mem_toFinset.2 this.ne', this⟩
    · exact Module.nontrivial_of_finrank_pos (R := ZMod 2) he.2
  rw [key, key, h]

/-- **Pinning the level shift.**  If two complexes differ by shifts, their level supports are
symmetric about zero and one has a cycle that does not bound, the shift of the level is zero. -/
theorem eq_zero_of_symmetric_levelSupport {C C₀ : GridConcordance.FilteredComplex} {μ κ : ℤ}
    (e : C₀.Equivalent (shiftComplex C μ κ))
    (hC : ∀ a, a ∈ levelSupport C ↔ -a ∈ levelSupport C)
    (hC₀ : ∀ a, a ∈ levelSupport C₀ ↔ -a ∈ levelSupport C₀)
    (hne : (levelSupport C₀).Nonempty) : κ = 0 := by
  have hmem : ∀ a, a ∈ levelSupport C₀ ↔ a - κ ∈ levelSupport C := fun a => by
    rw [levelSupport_eq_of_equivalent e, mem_levelSupport_shiftComplex]
  have hstep : ∀ a ∈ levelSupport C₀, a - 2 * κ ∈ levelSupport C₀ := fun a ha => by
    rw [hC₀, hmem, hC, show -(-(a - 2 * κ) - κ) = a - κ by ring, ← hmem]
    exact ha
  obtain ⟨a, ha⟩ := hne
  have hfin : (levelSupport C₀).Finite :=
    (Set.finite_range C₀.level).subset (levelSupport_subset_range C₀)
  by_contra hκ
  have hall : ∀ j : ℕ, a - 2 * κ * j ∈ levelSupport C₀ := fun j => by
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      have := hstep _ ih
      rwa [show a - 2 * κ * ((j + 1 : ℕ) : ℤ) = a - 2 * κ * (j : ℤ) - 2 * κ by push_cast; ring]
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => a - 2 * κ * j) (fun i j hij => ?_)
    hall hfin
  have h1 : 2 * κ * ((i : ℤ) - j) = 0 := by
    have h2 : a - 2 * κ * i = a - 2 * κ * j := hij
    linarith
  rcases mul_eq_zero.1 h1 with h | h <;> omega

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The level support of a hat complex of a knot through the hat grid homology of any of its
diagrams. -/
theorem mem_levelSupport_iff_gridHomology {C₀ : GridConcordance.FilteredComplex}
    (h₀ : IsHatKnotComplex K C₀) {n : ℕ} {G : Diagram n} (hG : G.Presents K) (i : Fin n) (a : ℤ) :
    a ∈ levelSupport C₀ ↔
      ∃ e : ℤ, Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) {i} e fun _ => (a : ℚ)) := by
  refine exists_congr fun e => ?_
  obtain ⟨φ⟩ := nonempty_hatPieceHomology_equiv_gridHomology i hG.comp_eq e a
  obtain ⟨ψ⟩ := nonempty_gradedPieceHomology_equiv_of_homotopyEquivalent
    (gA := hatGrading G i) (lA := hatFiltration G i) (dA := GridConcordance.hatDifferential G i)
    (fun j x hx => differential_mem_hatGrading G i hx) (d_mem_grading C₀) (h₀.2 n G hG i) e a
  exact (ψ.symm.trans φ).toEquiv.nontrivial_congr

/-- **The grid `τ`-invariant with both shifts pinned.**  If the tilde complex of a diagram of a
knot is a shift of `C ⊗ W^(n-1)`, the cycles of `C` of non-zero grading bound, the level support
of `C` is symmetric and so is that of hat grid homology, then both shifts are zero and `τ(G)` is
the least level of `C`. -/
theorem isHatTau_iff_of_tildeComplex_symmetric {m : ℕ} {G : Diagram (m + 1)} (hG : G.Presents K)
    {C : GridConcordance.FilteredComplex} {μ κ : ℤ}
    (e : (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
    (hdeg : ∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d)
    (hC : ∀ a, a ∈ levelSupport C ↔ -a ∈ levelSupport C)
    (hgrid : ∀ a : ℤ,
      (∃ d : ℤ, Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) {0} d fun _ => (a : ℚ))) ↔
        ∃ d : ℤ, Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) {0} d fun _ => ((-a : ℤ) : ℚ)))
    (t : ℤ) :
    (μ = 0 ∧ κ = 0) ∧ (G.IsHatTau t ↔
      IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} t) := by
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG
  have e₀ := equivalent_shiftComplex_of_tildeComplex hG h₀ e
  obtain ⟨c, hc, hdc, hnc⟩ := exists_cycle_grading_zero h₀
  have hκ : κ = 0 := eq_zero_of_symmetric_levelSupport e₀ hC
    (fun a => by
      rw [mem_levelSupport_iff_gridHomology h₀ hG 0, mem_levelSupport_iff_gridHomology h₀ hG 0]
      exact hgrid a)
    (levelSupport_nonempty C₀ hc hdc hnc)
  refine ⟨⟨eq_zero_of_isHatKnotComplex_shift h₀ hdeg e₀, hκ⟩, ?_⟩
  rw [isHatTau_iff_of_tildeComplex hG e, hκ, sub_zero]

end FloerAnalysis.Grid
