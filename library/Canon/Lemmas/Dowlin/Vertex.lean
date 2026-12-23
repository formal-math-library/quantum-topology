/-
The homology of a crossingless weighted grid extended by pairs of scalars.
-/
import Canon.Lemmas.Dowlin.CommuteEquiv
import Canon.Lemmas.Dowlin.DeletionIdeal
import Canon.Lemmas.Dowlin.RegularPairs

/-!
# The vertices of the cube: crossingless grids

Let the cells of a crossingless grid of degrees `d` carry homogeneous polynomials of those degrees,
units where the degree is zero, and let pairs of scalars be given, as many as there are more
variables than rows, so that the potential plus the products of the pairs is zero and the relations
of the grid with the entries of the pairs generate the kernel `P` of the algebra of `|C|` circles,
no weight of degree one lying in `P`.  Then the weighted complex extended by the pairs has cyclic
homology with annihilator `P`, and the degree of a generator is determined by `Grid.markOffset`
(`Grid.exists_hasPairsHomology_crossingless`): commutations and destabilisations reduce the grid
to a single cell, where the homology is that of the pairs alone.

## Main results

* `Grid.exists_hasPairsHomology_crossingless`.
-/

open Finset MvPolynomial Dowlin

namespace Grid

variable {σ : Type} [Fintype σ] {n : ℕ}

/-- A shift of a grading is a grading. -/
theorem markGrading_add_tgt {d : Fin n × Fin n → ℕ} (h : IsCrossingless d) (A : ℤ)
    (r : EmptyRectB n) : markGrading d r.tgt + A =
      markGrading d r.src + A - 2 + 2 * cellDegree (fun p => (d p : ℤ)) r.rect.chain := by
  rw [markGrading_tgt d h.row_sum h.col_sum r]
  ring

/-- The hexagon weight of two columns with marks in complementary arcs is a unit. -/
theorem isUnit_hexWeight {A : Type*} [CommRing A] {w : Fin n × Fin n → A} {i j ra rb : Fin n}
    (hij : (i : ℕ) + 1 = j) (hab : ra ≠ rb) (hi : ∀ ρ, InArc ra rb ρ → IsUnit (w (i, ρ)))
    (hj : ∀ ρ, InArc rb ra ρ → IsUnit (w (j, ρ))) : IsUnit (hexWeight w i j ra rb) := by
  classical
  let w₀ : Fin n × Fin n → A := fun p => if IsUnit (w p) then 1 else w p
  let w₁ : Fin n × Fin n → A := fun p => if IsUnit (w p) then w p else 1
  have hw : w = w₀ * w₁ := funext fun p => by simp only [w₀, w₁, Pi.mul_apply]; split_ifs <;> simp
  rw [hw, hexWeight, cellWeight_mul]
  refine IsUnit.mul ?_ (IsUnit.prod_iff.2 fun p _ => IsUnit.pow _ ?_)
  · change IsUnit (hexWeight w₀ i j ra rb)
    rw [hexWeight_eq_one (w := w₀) hij hab (fun ρ hρ => if_pos (hi ρ hρ))
      fun ρ hρ => if_pos (hj ρ hρ)]
    exact isUnit_one
  · simp only [w₁]
    split_ifs with h
    · exact h
    · exact isUnit_one

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  (φ : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial C ℚ) (hφ : ∀ s, (φ (X s)).IsHomogeneous 1)
  (hsurj : Function.Surjective φ)

include hφ hsurj in
/-- **One cell**: the pairs alone. -/
theorem exists_hasPairsHomology_one {d : Fin 1 × Fin 1 → ℕ} (hd : IsCrossingless d)
    (w : Fin 1 × Fin 1 → MvPolynomial σ ℚ) (S : SignAssignment 1)
    {l : List (MvPolynomial σ ℚ × MvPolynomial σ ℚ × ℤ)}
    (hdeg : ∀ p ∈ l, ∃ i : ℕ, i ≤ 2 ∧ p.2.2 = i ∧ p.1.IsHomogeneous i ∧
      p.2.1.IsHomogeneous (2 - i))
    (hlen : l.length + 1 = Fintype.card σ)
    (hsum : potential w + (l.map fun p => p.1 * p.2.1).sum = 0)
    (hP : Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} ⊔ relationIdeal w =
      (squareIdeal ℚ C).comap φ) (A : ℤ) :
    ∃ e : ℤ, 8 * e = 8 * A - markOffset d +
        8 * ((Fintype.card C : ℤ) - 2 + (l.map fun p => p.2.2 - 1).sum) ∧
      HasPairsHomology l (weightedBoundary S w) (stateProj fun x => markGrading d x + A) ⊥
        ((squareIdeal ℚ C).comap φ) e := by
  have hd0 : d (0, 0) = 2 := by simpa using hd.row_sum 0
  have hI : relationIdeal w = ⊥ := by
    refine Ideal.span_eq_bot.2 ?_
    rintro _ ⟨v, rfl⟩
    simp [potentialDerivative, Subsingleton.elim v (0, 0)]
  rw [hI, sup_bot_eq] at hP
  have hpot : potential w = 0 := by simp [potential]
  rw [hpot, zero_add] at hsum
  have hmem : ∀ p ∈ l, φ p.1 ∈ squareIdeal ℚ C ∧ φ p.2.1 ∈ squareIdeal ℚ C := fun p hp =>
    ⟨hP.le (Ideal.subset_span ⟨p, hp, Or.inl rfl⟩),
      hP.le (Ideal.subset_span ⟨p, hp, Or.inr rfl⟩)⟩
  have hgr : markGrading d 1 + A = A - 2 := by
    have hq : quadCount (1 : Equiv.Perm (Fin 1)) (0, 0) = 1 := by simp [quadCount]
    have hlt : ∀ a b : Fin 1, ¬ a < b := fun a b => by omega
    simp [markGrading, Fintype.sum_prod_type, hd0, hq, hlt]
    ring
  have hoff : markOffset d = 8 := by
    simp [markOffset, pairIndex, rowSide, sideIndex, Fintype.sum_prod_type, hd0]
  obtain ⟨_, -, -, -, -, hcount⟩ :=
    exists_regular_picks φ hφ hsurj hdeg hmem hP.ge hlen hsum
  let π : ℤ → MvPolynomial σ ℚ →+ MvPolynomial σ ℚ := fun k =>
    (degreePart (A - 2 - k)).toAddMonoidHom
  have hπdeg : ∀ (f : MvPolynomial σ ℚ) (k : ℕ), f.IsHomogeneous k → IsDegree π f k := by
    intro f k hf e v
    show degreePart _ (f * v) = f * degreePart _ v
    rw [degreePart_mul hf]
    congr 3
    ring
  refine ⟨A - 2 + 2 * l.countP fun p => decide (p.2.2 = 2), ?_, ?_⟩
  · have hl : (l.map fun p => p.2.2 - 1).sum = 2 * (l.countP fun p => decide (p.2.2 = 2) : ℕ) -
        ((l.countP fun p => !decide (p.2.2 = 1) : ℕ) : ℤ) := by
      clear hlen hsum hP hmem hcount
      induction l with
      | nil => simp
      | cons p l ih =>
        obtain ⟨i, hi, hji, -, -⟩ := hdeg p List.mem_cons_self
        rw [List.map_cons, List.sum_cons, ih fun q hq => hdeg q (List.mem_cons_of_mem _ hq),
          List.countP_cons, List.countP_cons, hji]
        interval_cases i <;> simp <;> ring
    rw [hl, hoff, ← hcount]
    push_cast
    ring
  · have h := hasPairsHomology_circleKernel φ hφ hsurj hdeg hmem hP.ge hlen hsum (π := π)
      (fun k v => degreePart_degreePart _ v) (fun p hp => by
        obtain ⟨i, hi, hji, h₁, h₂⟩ := hdeg p hp
        refine ⟨hji ▸ hπdeg _ _ h₁, ?_⟩
        have := hπdeg _ _ h₂
        rwa [Nat.cast_sub hi, ← hji] at this) (e := A - 2) (by
        show degreePart _ (1 : MvPolynomial σ ℚ) = 1
        refine MvPolynomial.ext _ _ fun m => ?_
        rw [coeff_degreePart]
        classical
        by_cases hm : m = 0
        · simp [hm]
        · rw [coeff_one, if_neg (Ne.symm hm), ite_self])
    have : IsEmpty (EmptyRectB 1) := ⟨fun r => r.rect.left_ne_right (Subsingleton.elim _ _)⟩
    have hD : weightedBoundary S w = 0 :=
      Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp [weightedBoundary, rectCount_single])
    let u : MvPolynomial σ ℚ ≃ₗ[MvPolynomial σ ℚ] (Equiv.Perm (Fin 1) →₀ MvPolynomial σ ℚ) :=
      (Finsupp.uniqueLinearEquiv _ _ (1 : Equiv.Perm (Fin 1))).symm
    refine h.of_homotopyEquivalence
      { toMap := u.toLinearMap
        invMap := u.symm.toLinearMap
        homotopy := 0
        homotopy' := 0
        toMap_comm := by simp [hD]
        invMap_comm := by simp [hD]
        invMap_toMap := by simp
        toMap_invMap := by simp [hD] } fun k v => Finsupp.ext fun x => ?_
    have hu : ∀ v y, u v y = v := fun v y => by
      rw [Subsingleton.elim y 1]
      exact u.symm_apply_apply v
    show u (degreePart (A - 2 - k) v) x = stateProj _ k (u v) x
    rw [stateProj_apply, hu, hu, Subsingleton.elim x 1, hgr]

include hφ hsurj in
/-- **The homology of a crossingless weighted grid extended by pairs.** -/
theorem exists_hasPairsHomology_crossingless (n : ℕ) {d : Fin (n + 1) × Fin (n + 1) → ℕ}
    (hd : IsCrossingless d) (w : Fin (n + 1) × Fin (n + 1) → MvPolynomial σ ℚ)
    (S : SignAssignment (n + 1)) (hw : ∀ p, (w p).IsHomogeneous (d p))
    (hu : ∀ p, d p = 0 → IsUnit (w p))
    {l : List (MvPolynomial σ ℚ × MvPolynomial σ ℚ × ℤ)}
    (hdeg : ∀ p ∈ l, ∃ i : ℕ, i ≤ 2 ∧ p.2.2 = i ∧ p.1.IsHomogeneous i ∧
      p.2.1.IsHomogeneous (2 - i))
    (hlen : l.length + (n + 1) = Fintype.card σ)
    (hsum : potential w + (l.map fun p => p.1 * p.2.1).sum = 0)
    (hP : Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} ⊔ relationIdeal w =
      (squareIdeal ℚ C).comap φ)
    (hone : ∀ p, d p = 1 → φ (w p) ∉ squareIdeal ℚ C) (A : ℤ) :
    ∃ e : ℤ, 8 * e = 8 * A - markOffset d +
        8 * ((Fintype.card C : ℤ) - 2 + (l.map fun p => p.2.2 - 1).sum) ∧
      HasPairsHomology l (weightedBoundary S w) (stateProj fun x => markGrading d x + A) ⊥
        ((squareIdeal ℚ C).comap φ) e := by
  induction n generalizing l A with
  | zero => exact exists_hasPairsHomology_one φ hφ hsurj hd w S hdeg hlen hsum hP A
  | succ n ih =>
    revert w S l A
    refine IsCrossingless.induction_on (P := fun d => ∀ w S, (∀ p, (w p).IsHomogeneous (d p)) →
      (∀ p, d p = 0 → IsUnit (w p)) → ∀ {l : List (MvPolynomial σ ℚ × MvPolynomial σ ℚ × ℤ)},
      (∀ p ∈ l, ∃ i : ℕ, i ≤ 2 ∧ p.2.2 = i ∧ p.1.IsHomogeneous i ∧
        p.2.1.IsHomogeneous (2 - i)) →
      l.length + (n + 1 + 1) = Fintype.card σ →
      potential w + (l.map fun p => p.1 * p.2.1).sum = 0 →
      Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} ⊔ relationIdeal w =
        (squareIdeal ℚ C).comap φ →
      (∀ p, d p = 1 → φ (w p) ∉ squareIdeal ℚ C) → ∀ A : ℤ,
      ∃ e : ℤ, 8 * e = 8 * A - markOffset d +
          8 * ((Fintype.card C : ℤ) - 2 + (l.map fun p => p.2.2 - 1).sum) ∧
        HasPairsHomology l (weightedBoundary S w) (stateProj fun x => markGrading d x + A) ⊥
          ((squareIdeal ℚ C).comap φ) e) ?_ ?_ hd
    · intro d hd ⟨c, j, hcj⟩ w S hw hu l hdeg hlen hsum hP hone A
      obtain ⟨up, hr⟩ : ∃ up, d (c.castSucc, blockRow j up) + d (c.succ, blockRow j up) = 2 := by
        rcases hcj with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      obtain ⟨zi, hz⟩ : ∃ zi, zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1 :=
        isUnit_iff_exists_inv'.1 (isUnit_rowProd hd hr hu)
      have hzi : IsUnit zi := IsUnit.of_mul_eq_one _ hz
      set jd := d (blockCol c up, blockRow j up) with hjd
      have hpair : jd + d (blockCol c (!up), blockRow j up) = 2 :=
        add_blockCol_eq (up' := up) hd hr
      set f := cutFirst c j w up with hf
      set g := cutSecond c j w up zi with hg
      have hPd : ∀ v, d v = 1 → w v ∉ (squareIdeal ℚ C).comap φ := hone
      have hle : relationIdeal w ≤ (squareIdeal ℚ C).comap φ := hP ▸ le_sup_right
      obtain ⟨T, E, hE⟩ := exists_destabEquiv_stateProj (c := c) (j := j)
        (γ := fun x => markGrading d x + A) S hw hr (markGrading_add_tgt hd A) hz
      obtain ⟨e, he, hH⟩ := ih (hd.deleteRowDegree hr) (deletedWeight c j w up zi) T
        (isHomogeneous_deletedWeight hd hr hw hzi) (isUnit_deletedWeight hd hr hu hzi)
        (l := (f, g, (jd : ℤ)) :: l)
        (by
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨jd, by omega, rfl, isHomogeneous_cutFirst hd hr hw hu,
              isHomogeneous_cutSecond hd hr hw hzi⟩
          · exact hdeg p hp)
        (by simp only [List.length_cons]; omega)
        (by
          rw [List.map_cons, List.sum_cons]
          linear_combination hsum - potential_eq_add_cutFirst_mul w hz)
        (by
          have hpairs : Ideal.span {x | ∃ p ∈ (f, g, (jd : ℤ)) :: l, x = p.1 ∨ x = p.2.1} =
              Ideal.span {f, g} ⊔ Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} := by
            rw [← Ideal.span_union]
            congr 1
            ext x
            simp [or_assoc]
          rw [hpairs]
          refine le_antisymm (sup_le (sup_le ?_ (hP ▸ le_sup_left)) ?_) ?_
          · exact (Ideal.span_le.2 (Set.insert_subset cutFirst_mem_relationIdeal
              (Set.singleton_subset_iff.2 (cutSecond_mem_relationIdeal hz)))).trans hle
          · exact relationIdeal_deletedWeight_le hd hu hr hz hPd hle
          · rw [← hP]
            refine sup_le (le_sup_right.trans le_sup_left)
              ((relationIdeal_le_span_sup hz).trans ?_)
            exact sup_le (le_sup_left.trans le_sup_left) le_sup_right)
        (fun p hp => deletedWeight_notMem hd hu hr hz hPd hp)
        (A - offRowCount c (blockRow j up) d - jd)
      refine ⟨e, ?_, ?_⟩
      · rw [hd.markOffset_deleteRowDegree hr]
        rw [List.map_cons, List.sum_cons] at he
        simp only at he
        linarith
      · rw [hasPairsHomology_cons] at hH
        refine hH.of_homotopyEquivalence E fun k v => ?_
        rw [← hE k v]
        refine congrArg E.toMap (congrArg (fun γ' => pairProj (jd : ℤ) (stateProj γ') k v)
          (funext fun x => ?_))
        rw [← markGrading_insertPoint hd (blockRow_eq_or j up) hr x]
        have hb : (if blockRow j up = j.succ then (d (c.succ, blockRow j up) : ℤ)
            else d (c.castSucc, blockRow j up)) = d (blockCol c (!up), blockRow j up) := by
          cases up <;> simp [blockRow, blockCol, Fin.ext_iff]
        rw [hb]
        omega
    · intro d i j ra rb hd hij hab hia hjb hd' hP' w S hw hu l hdeg hlen hsum hP hone A
      set t := tailDegree d i j rb
      obtain ⟨e, he, hH⟩ := hP' (swapWeight i j w) S (fun p => hw _) (fun p => hu _) hdeg hlen
        (by rw [potential_swapWeight]; exact hsum) (by rw [relationIdeal_swapWeight]; exact hP)
        (fun p => hone _) (A - 2 - 2 * t)
      refine ⟨e, ?_, ?_⟩
      · rw [markOffset_swapWeight hij (hd.col_sum i) (hd.col_sum j) hab hia hjb] at he
        linarith
      · have hU : IsUnit (hexWeight (swapWeight i j w) i j rb ra) := by
          refine isUnit_hexWeight hij hab.symm (fun ρ hρ => ?_) fun ρ hρ => ?_
          · simpa [swapWeight] using hu _ (hjb ρ hρ)
          · simpa [swapWeight] using hu _ (hia ρ hρ)
        refine (swapWeight_swapWeight i j w) ▸ hH.of_homotopyEquivalence
          (weightedBoundarySwapEquiv (T := S) hij hab.symm hU) fun k v => ?_
        change signStates (pentMap S (swapWeight i j w) i j rb _) =
          stateProj _ k (signStates (pentMap S (swapWeight i j w) i j rb v))
        have hbal : ∑ ρ, ((Grid.swapWeight i j d (i, ρ) : ℕ) : ℤ) =
            ∑ ρ, ((Grid.swapWeight i j d (j, ρ) : ℕ) : ℤ) := by
          rw [← Nat.cast_sum, ← Nat.cast_sum, hd'.col_sum, hd'.col_sum]
        have h := pentMap_stateProj S (w := swapWeight i j w) (d := Grid.swapWeight i j d)
          (ra := rb) (γ := fun x => markGrading (Grid.swapWeight i j d) x + (A - 2 - 2 * t))
          (fun p => hw _) hij hbal (markGrading_add_tgt hd' _) k v
        rw [← h]
        have hγ : pentDegree (fun p => ((Grid.swapWeight i j d p : ℕ) : ℤ)) i j rb
            (fun x => markGrading (Grid.swapWeight i j d) x + (A - 2 - 2 * t)) =
            fun x => markGrading d x + A := funext fun x => by
          rw [pentDegree_markGrading hij (hd.col_sum i) (hd.col_sum j)]
          ring
        rw [hγ]
        generalize pentMap S (swapWeight i j w) i j rb v = u
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single x a => rw [stateProj_single, signStates_single, signStates_single, map_zsmul,
            stateProj_single]

end Grid
