/-
The symmetry of the graded homology of the filtered hat complex of a knot.
-/
import Canon.Lemmas.FloerAnalysis.ALG.TensorV
import Canon.Lemmas.FloerAnalysis.Grid.GradedPieceLevel
import Canon.Lemmas.FloerAnalysis.Grid.LevelShift
import Canon.Lemmas.Grid.GradingCut
import Canon.Lemmas.GridConcordance.Symmetry.Reverse

/-!
# The symmetry of hat knot Floer homology, read on grid diagrams

Exchanging the two kinds of decorations of a grid diagram of a knot with `m + 1` columns keeps
the rectangles that meet neither kind, and takes the Alexander grading `A` to `-A - m`.  With
the half turn, which presents the same knot, and the invariance of the filtered hat complex this
gives equal totals of ranks of the graded tilde homology at the levels `s` and `-s - m`, and,
after the powers of the two-dimensional complex are cancelled, equal totals at the levels `s`
and `-s` for the filtered hat complex of the knot.

## Main results

* `FloerAnalysis.Grid.levelRank_neg_of_isHatKnotComplex`: the symmetry.
* `FloerAnalysis.Grid.mem_levelSupport_neg_of_isHatKnotComplex`: the level support is symmetric.
* `FloerAnalysis.Grid.eq_zero_of_levelRank_neg`: a complex with symmetric totals that differs
  from the hat complex of a knot by shifts does not differ in the level.
* `FloerAnalysis.Grid.levelRank_shift_neg`: the shift that makes the totals symmetric.
* `FloerAnalysis.Grid.isHatTau_iff_of_tildeComplex_levelRank`: the grid `τ`-invariant from a
  complex with symmetric totals.
-/

namespace FloerAnalysis.Grid

open _root_.Grid GridConcordance Module
open scoped Manifold

/-- The total over the Maslov gradings of the ranks of the associated graded homology at the
level `s`. -/
noncomputable def levelRank (C : GridConcordance.FilteredComplex) (s : ℤ) : ℕ :=
  ∑ᶠ e : ℤ, finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d e s)

/-- Isomorphisms of pieces that move the Maslov grading by a constant keep the totals. -/
theorem levelRank_eq_of_equiv {C C' : GridConcordance.FilteredComplex} {s s' a : ℤ}
    (h : ∀ e, Nonempty (GradedPieceHomology C.grading C.filtration C.d e s ≃ₗ[ZMod 2]
      GradedPieceHomology C'.grading C'.filtration C'.d (e + a) s')) :
    levelRank C s = levelRank C' s' := by
  rw [levelRank, levelRank, ← finsum_comp_equiv (Equiv.addRight a) (f := fun e =>
    finrank (ZMod 2) (GradedPieceHomology C'.grading C'.filtration C'.d e s'))]
  exact finsum_congr fun e => (h e).some.finrank_eq

/-- Equivalent complexes have the same totals. -/
theorem levelRank_eq_of_equivalent {C C' : GridConcordance.FilteredComplex}
    (h : C.Equivalent C') (s : ℤ) : levelRank C s = levelRank C' s :=
  levelRank_eq_of_equiv (a := 0) fun e => by
    rw [add_zero]
    exact nonempty_gradedPieceHomology_equiv_of_homotopyEquivalent (d_mem_grading C)
      (d_mem_grading C') h e s

/-- A shift moves the totals. -/
theorem levelRank_shiftComplex (C : GridConcordance.FilteredComplex) (μ κ s : ℤ) :
    levelRank (shiftComplex C μ κ) s = levelRank C (s - κ) :=
  levelRank_eq_of_equiv (a := -μ) fun e =>
    nonempty_gradedPieceHomology_shiftComplex_equiv C μ κ e s

/-- The totals of `C ⊗ W^k`. -/
theorem levelRank_tensor_wPower (C : GridConcordance.FilteredComplex) (k : ℕ) (s : ℤ) :
    levelRank (C.tensor (wPower k)) s = ∑ b : Fin k → Bool, levelRank C (s + lowCount b) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype C.Generator := Fintype.ofFinite _
  let _ : Fintype (wPower k).Generator := (inferInstance : Fintype (Fin k → Bool))
  have h : ∀ e, finrank (ZMod 2) (GradedPieceHomology (C.tensor (wPower k)).grading
      (C.tensor (wPower k)).filtration (C.tensor (wPower k)).d e s) =
      ∑ b : Fin k → Bool, finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d
        (e + lowCount b) (s + lowCount b)) := fun e => by
    obtain ⟨φ⟩ := FloerAnalysis.nonempty_gradedPieceHomology_tensor_equiv (C := C) (V := wPower k)
      rfl e s
    rw [φ.finrank_eq]
    refine (finrank_pi_fintype (ZMod 2)).trans (Fintype.sum_congr _ _ fun b => ?_)
    have hcongr : ∀ x y x' y' : ℤ, x = x' → y = y' →
        finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d x y) =
          finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d x' y') := by
      rintro _ _ _ _ rfl rfl
      rfl
    exact hcongr _ _ _ _ (sub_neg_eq_add _ _) (sub_neg_eq_add _ _)
  rw [levelRank, finsum_congr h, finsum_sum_comm _ _ fun b _ =>
    ((finite_support_finrank_gradedPieceHomology C (s + lowCount b)).preimage
      (add_left_injective (lowCount b : ℤ)).injOn).subset fun _ h => h]
  exact Finset.sum_congr rfl fun b _ => finsum_comp_equiv (Equiv.addRight (lowCount b : ℤ))
    (f := fun e => finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d e
      (s + lowCount b)))

/-- The totals vanish outside the levels of the generators. -/
theorem support_levelRank_subset (C : GridConcordance.FilteredComplex) :
    Function.support (levelRank C) ⊆ levelSupport C := by
  intro s hs
  by_contra hne
  refine hs (finsum_eq_zero_of_forall_eq_zero fun e => ?_)
  have : Subsingleton (GradedPieceHomology C.grading C.filtration C.d e s) :=
    not_nontrivial_iff_subsingleton.1 fun h => hne ⟨e, h⟩
  exact finrank_zero_of_subsingleton

/-- A level in the support has a total that is not zero. -/
theorem levelRank_ne_zero_of_mem_levelSupport (C : GridConcordance.FilteredComplex) {s : ℤ}
    (hs : s ∈ levelSupport C) : levelRank C s ≠ 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype C.Generator := Fintype.ofFinite _
  obtain ⟨e, he⟩ := hs
  have hfin := finite_support_finrank_gradedPieceHomology C s
  have h := finrank_pos (R := ZMod 2) (M := GradedPieceHomology C.grading C.filtration C.d e s)
  rw [levelRank, finsum_eq_sum _ hfin, ← pos_iff_ne_zero]
  exact Finset.sum_pos_iff.2 ⟨e, hfin.mem_toFinset.2 h.ne', h⟩

/-- A finitely supported function whose sums along all the translates by `lowCount` vanish is
zero: multiplication by `(1 + t) ^ k` is injective on Laurent polynomials. -/
theorem eq_zero_of_sum_lowCount (k : ℕ) {g : ℤ → ℤ} (hg : (Function.support g).Finite)
    (h : ∀ s : ℤ, ∑ b : Fin k → Bool, g (s + lowCount b) = 0) : g = 0 := by
  induction k generalizing g with
  | zero => exact funext fun s => by simpa [lowCount] using h s
  | succ k ih =>
    have hc : ∀ (c : Bool) (b : Fin k → Bool),
        (lowCount (Fin.cons c b : Fin (k + 1) → Bool) : ℤ) = c.toNat + lowCount b := fun c b => by
      simp [← sum_toNat_eq_lowCount, Fin.sum_univ_succ]
    have hsum : ∀ s, g s + g (s + 1) = 0 := by
      refine congrFun (ih (g := fun s => g s + g (s + 1))
        ((hg.union (hg.preimage (add_left_injective 1).injOn)).subset fun s hs => ?_) fun s => ?_)
      · by_contra hns
        simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, not_not] at hns
        exact hs (by simp [hns.1, hns.2])
      · have := h s
        rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
          Fintype.sum_bool] at this
        simp only [Fin.consEquiv, Equiv.coe_fn_mk, hc, Bool.toNat_true, Bool.toNat_false,
          Nat.cast_one, Nat.cast_zero, zero_add] at this
        rw [Finset.sum_add_distrib, ← this, add_comm]
        simp only [add_assoc, add_comm (1 : ℤ)]
    refine funext fun s => by_contra fun hs => ?_
    refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => s + j)
      (fun i j hij => by simpa using hij) (fun j => ?_) hg
    induction j with
    | zero => simpa using hs
    | succ j ih' =>
      intro h0
      refine ih' ?_
      have := hsum (s + j)
      rw [show s + (j : ℤ) + 1 = s + ((j + 1 : ℕ) : ℤ) by push_cast; ring, h0, add_zero] at this
      exact this

variable {n m : ℕ}

/-- The fall of the Alexander function along a rectangle is its number of `X`s minus its number
of `O`s. -/
theorem totalAlexander_src_sub_tgt (G : Diagram n) (r : EmptyRectB n) :
    G.totalAlexander r.src - G.totalAlexander r.tgt =
      ∑ i, (r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)) := by
  refine Int.cast_injective (α := ℚ) ?_
  rw [Int.cast_sub, G.totalAlexander_cast, G.totalAlexander_cast, ← Finset.sum_sub_distrib]
  simp only [G.alexander_src_sub_tgt r, ← Int.cast_sum]
  exact congrArg (fun z : ℤ => (z : ℚ)) (Finset.sum_fiberwise Finset.univ G.comp _)

/-- Exchanging the decorations of a diagram of a knot takes `A` to `-A - (n - 1)`. -/
theorem totalAlexander_swapMarks {G : Diagram (m + 1)} (hG : ∀ i j, G.comp i = G.comp j)
    (x : Equiv.Perm (Fin (m + 1))) :
    (swapMarks G).totalAlexander x = -G.totalAlexander x - m := by
  have hS : ∀ i j, (swapMarks G).comp i = (swapMarks G).comp j := fun i j =>
    (Diagram.comp_eq_comp_iff_of_exchange rfl rfl i j).2 (hG i j)
  have hone : ∀ (H : Diagram (m + 1)), (∀ i j, H.comp i = H.comp j) →
      (H.totalAlexander x : ℚ) = H.alexander x (H.comp 0) := fun H hH => by
    rw [H.totalAlexander_cast]
    refine Finset.sum_eq_single _ (fun c _ hc => absurd ?_ hc)
      fun h => absurd (Finset.mem_univ _) h
    obtain ⟨i, rfl⟩ := H.comp_surjective c
    exact hH i 0
  have hnum : G.numO (G.comp 0) = m + 1 := by
    rw [Diagram.numO, show G.columns (G.comp 0) = Finset.univ from
      Finset.eq_univ_iff_forall.2 fun i => G.mem_columns.2 (hG i 0), Finset.card_univ,
      Fintype.card_fin]
  have h := G.alexander_of_exchange (swapMarks G) rfl rfl x 0
  rw [← hone G hG, ← hone _ hS, hnum] at h
  push_cast at h
  exact Int.cast_injective (α := ℚ) (by push_cast; linarith)

/-- Exchanging the decorations of a diagram of a knot takes `M` to `M - 2A - (n - 1)`. -/
theorem maslov_swapMarks {G : Diagram (m + 1)} (hG : ∀ i j, G.comp i = G.comp j)
    (x : Equiv.Perm (Fin (m + 1))) :
    (swapMarks G).maslov x = G.maslov x - 2 * G.totalAlexander x - m := by
  have h := G.maslov_sub_maslov_of_exchange (swapMarks G) rfl x
  have hl : Fintype.card G.Component = 1 :=
    Fintype.card_eq_one_iff.2 ⟨G.comp 0, fun c => by
      obtain ⟨i, rfl⟩ := G.comp_surjective c
      exact hG i 0⟩
  rw [← G.totalAlexander_cast, hl] at h
  have h2 : G.maslov x - (swapMarks G).maslov x = 2 * G.totalAlexander x + m :=
    Int.cast_injective (α := ℚ) (by push_cast at h ⊢; linarith)
  omega

/-- Between states of the same level the tilde differential does not see the exchange of the
decorations. -/
theorem tildeDifferential_swapMarks_apply (G : Diagram n) {x y : Equiv.Perm (Fin n)}
    (h : G.totalAlexander x = G.totalAlexander y) :
    tildeDifferential (swapMarks G) (Finsupp.single x 1) y =
      tildeDifferential G (Finsupp.single x 1) y := by
  rw [tildeDifferential_single_apply, tildeDifferential_single_apply]
  refine congrArg (fun s : Finset (EmptyRectB n) => (s.card : ZMod 2)) (Finset.filter_congr ?_)
  rintro r -
  refine and_congr_right fun hx => and_congr_right fun hy => ?_
  have hsum : ∑ i, r.rect.chain (i, G.X i) = ∑ i, r.rect.chain (i, G.O i) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← totalAlexander_src_sub_tgt G r, hx, hy, h,
      sub_self]
  have h0 : ∀ σ : Equiv.Perm (Fin n),
      (∀ i, r.rect.chain (i, σ i) = 0) ↔ ∑ i, r.rect.chain (i, σ i) = 0 := fun σ => by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => ?_]
    · simp
    · rcases r.rect.chain_eq_zero_or_eq_one (i, σ i) with h | h <;> simp [h]
  simp only [TildeCond, swapMarks, h0, hsum]

/-- Exchanging the decorations reverses the totals of the graded tilde homology about `-m/2`. -/
theorem levelRank_tildeComplex_swapMarks {G : Diagram (m + 1)} (hG : ∀ i j, G.comp i = G.comp j)
    (s : ℤ) :
    levelRank (tildeComplex G) s = levelRank (tildeComplex (swapMarks G)) (-s - m) := by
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
  exact levelRank_eq_of_equiv (C := tildeComplex G) (C' := tildeComplex (swapMarks G))
    (a := -2 * s - m) fun e =>
      nonempty_gradedPieceHomology_equiv_of_level (C := tildeComplex G)
        (C' := tildeComplex (swapMarks G)) (Equiv.refl (Equiv.Perm (Fin (m + 1)))) hM hL hd e

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The totals of the graded tilde homology of a diagram, from the filtered hat complex. -/
theorem levelRank_tildeComplex {G : Diagram (m + 1)} (hG : G.Presents K)
    {C₀ : GridConcordance.FilteredComplex} (h₀ : IsHatKnotComplex K C₀) (s : ℤ) :
    levelRank (tildeComplex G) s = ∑ b : Fin m → Bool, levelRank C₀ (s + lowCount b) :=
  (levelRank_eq_of_equivalent
    (tildeComplex_equivalent_tensor_wPower (i := 0) hG.comp_eq (h₀.2 _ G hG 0)) s).trans
    (levelRank_tensor_wPower C₀ m s)

/-- **The symmetry of hat knot Floer homology**: the totals of the ranks at the levels `s` and
`-s` agree. -/
theorem levelRank_neg_of_isHatKnotComplex {C₀ : GridConcordance.FilteredComplex}
    (h₀ : IsHatKnotComplex K C₀) (s : ℤ) : levelRank C₀ (-s) = levelRank C₀ s := by
  obtain ⟨n, G, hG⟩ := h₀.1
  obtain ⟨p, rfl⟩ := hG.exists_add_two
  obtain ⟨q, hq⟩ := Diagram.presents_iff_exists_presentsAt.1 hG
  have hH : G.halfTurn.Presents K := hq.halfTurn.presents
  have key : ∀ t, ∑ b : Fin (p + 1) → Bool, levelRank C₀ (t + lowCount b) =
      ∑ b : Fin (p + 1) → Bool, levelRank C₀ (-(t + lowCount b)) := fun t => by
    have h1 := levelRank_tildeComplex_swapMarks hH.comp_eq t
    rw [levelRank_tildeComplex hH h₀, swapMarks_halfTurn,
      levelRank_tildeComplex (presents_transpose hG) h₀.reverse] at h1
    rw [h1]
    refine Fintype.sum_equiv ⟨fun b j => !b j, fun b j => !b j, fun b => funext fun j => by simp,
      fun b => funext fun j => by simp⟩ _ _ fun b => congrArg _ ?_
    change _ = -(t + (lowCount fun j => !b j : ℤ))
    rw [lowCount_not]
    push_cast
    ring
  have hfin : (Function.support (levelRank C₀)).Finite :=
    ((Set.finite_range C₀.level).subset (levelSupport_subset_range C₀)).subset
      (support_levelRank_subset C₀)
  have h := congrFun (eq_zero_of_sum_lowCount (p + 1)
    (g := fun t => (levelRank C₀ (-t) : ℤ) - levelRank C₀ t)
    ((hfin.union (hfin.preimage neg_injective.injOn)).subset fun t ht => ?_) fun t => ?_) s
  · simpa [sub_eq_zero] using h
  · by_contra hns
    simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, not_not] at hns
    exact ht (by simp [hns.1, hns.2])
  · rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact_mod_cast (key t).symm

/-- The level support of the filtered hat complex of a knot is symmetric about zero. -/
theorem mem_levelSupport_neg_of_isHatKnotComplex {C₀ : GridConcordance.FilteredComplex}
    (h₀ : IsHatKnotComplex K C₀) (a : ℤ) : a ∈ levelSupport C₀ ↔ -a ∈ levelSupport C₀ :=
  mem_levelSupport_iff_neg_of_finrank C₀
    (fun s => (levelRank_neg_of_isHatKnotComplex h₀ s).symm) a

/-- A complex with symmetric totals that is, after shifts, the filtered hat complex of a knot is
so without a shift of the level. -/
theorem eq_zero_of_levelRank_neg {C₀ C : GridConcordance.FilteredComplex}
    (h₀ : IsHatKnotComplex K C₀) {μ κ : ℤ} (e : C₀.Equivalent (shiftComplex C μ κ))
    (hC : ∀ s, levelRank C (-s) = levelRank C s) : κ = 0 := by
  obtain ⟨c, hc, hdc, hnc⟩ := exists_cycle_grading_zero h₀
  exact eq_zero_of_symmetric_levelSupport e
    (mem_levelSupport_iff_neg_of_finrank C fun s => (hC s).symm)
    (mem_levelSupport_neg_of_isHatKnotComplex h₀) (levelSupport_nonempty C₀ hc hdc hnc)

/-- **The normalisation by symmetry.**  If the tilde complex of a diagram of a knot with `m + 1`
columns is a shift of `C ⊗ W^m`, the shift of the level makes the totals of `C` symmetric. -/
theorem levelRank_shift_neg {G : Diagram (m + 1)} (hG : G.Presents K)
    {C : GridConcordance.FilteredComplex} {μ κ : ℤ}
    (e : (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ)) (s : ℤ) :
    levelRank (shiftComplex C 0 κ) (-s) = levelRank (shiftComplex C 0 κ) s := by
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG
  have e₀ := equivalent_shiftComplex_of_tildeComplex hG h₀ e
  have h := levelRank_neg_of_isHatKnotComplex h₀ s
  rw [levelRank_eq_of_equivalent e₀, levelRank_eq_of_equivalent e₀] at h
  simpa only [levelRank_shiftComplex] using h

/-- **The grid `τ`-invariant from a normalised complex.**  If the tilde complex of a diagram of a
knot with `m + 1` columns is a shift of `C ⊗ W^m`, the cycles of `C` of non-zero grading bound
and the totals of `C` are symmetric, then both shifts are zero and `τ(G)` is the least level of
`C`. -/
theorem isHatTau_iff_of_tildeComplex_levelRank {G : Diagram (m + 1)} (hG : G.Presents K)
    {C : GridConcordance.FilteredComplex} {μ κ : ℤ}
    (e : (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
    (hdeg : ∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d)
    (hC : ∀ s, levelRank C (-s) = levelRank C s) (t : ℤ) :
    (μ = 0 ∧ κ = 0) ∧ (G.IsHatTau t ↔
      IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} t) := by
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG
  refine isHatTau_iff_of_tildeComplex_symmetric hG e hdeg
    (mem_levelSupport_iff_neg_of_finrank C fun s => (hC s).symm) (fun a => ?_) t
  rw [← mem_levelSupport_iff_gridHomology h₀ hG 0, ← mem_levelSupport_iff_gridHomology h₀ hG 0]
  exact mem_levelSupport_neg_of_isHatKnotComplex h₀ a

end FloerAnalysis.Grid
