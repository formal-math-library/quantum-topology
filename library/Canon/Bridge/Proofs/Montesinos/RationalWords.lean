/-
Tangle words that present rational tangles with a given fraction.
-/
import Canon.Bridge.Proofs.Montesinos.TangleWords

/-!
# Tangle words of rational tangles

A braid word in the first two generators on two minima side by side is a tangle, and the image of
`(1, 0)` under the product of the matrices `(1 1; 0 1)` and `(1 0; -1 1)` that its letters name is
a pair `(q, p)` with fraction `p / q`.  Tangles with one fraction are the same, a turn takes the
fraction to `-q / p`, and a horizontal crossing added on either side adds one to it or takes one
away.

## Main definitions

* `Canon.UnorientedWord.IsRational`: the tangle of a pair.

## Main results

* `Canon.UnorientedWord.IsRational.same`
* `Canon.UnorientedWord.IsRational.turnWord`
* `Canon.UnorientedWord.IsRational.addWord_crossing`
-/

namespace Canon.UnorientedWord

open BraidGroup Matrix MatrixGroups Matrix.SpecialLinearGroup

/-- The matrix `(1 0; -1 1)`. -/
def lowerShear : SL(2, ℤ) := ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The matrices of the two letters. -/
def matrixHom : FreeGroup (Fin 2) →* SL(2, ℤ) := FreeGroup.lift ![ModularGroup.T, lowerShear]

/-- The image of `(1, 0)`. -/
def column (M : SL(2, ℤ)) : ℤ × ℤ := (M 0 0, M 1 0)

/-- The braid of the two letters on the first and the middle pair of strands. -/
def braidHom : FreeGroup (Fin 2) →* BraidGroup 4 := FreeGroup.lift ![σ 0, σ 1]

/-- The word `A` is a tangle of the braid of a word whose matrix takes `(1, 0)` to `v` or to its
negative. -/
def IsRational (v : ℤ × ℤ) (A : List UnorientedSlice) : Prop :=
  ∃ (w : FreeGroup (Fin 2)) (u : BraidWord 4), ofWord u = braidHom w ∧ Same 4 A (platOf u) ∧
    (column (matrixHom w) = v ∨ column (matrixHom w) = -v)

private theorem coe_matrixHom_of :
    ((matrixHom (FreeGroup.of 0) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] ∧
      ((matrixHom (FreeGroup.of 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := by
  constructor <;> simp [matrixHom, ModularGroup.coe_T, lowerShear]

private theorem gens_top :
    Subgroup.closure ({σ 0, σ 1, σ 2} : Set (BraidGroup 4)) = ⊤ := by
  refine eq_top_iff.2 fun g hg => ?_
  clear hg
  have hm : ∀ i : Fin (4 - 1), σ i ∈ Subgroup.closure ({σ 0, σ 1, σ 2} : Set (BraidGroup 4)) := by
    intro i
    refine Subgroup.subset_closure ?_
    fin_cases i <;> simp
  induction g using BraidGroup.induction_on with
  | one => exact one_mem _
  | σ_mul i b hb => exact mul_mem (hm i) hb
  | inv_σ_mul i b hb => exact mul_mem (inv_mem (hm i)) hb

private theorem braid_rels :
    (σ 0 * σ 1 * σ 0 : BraidGroup 4) = σ 1 * σ 0 * σ 1 ∧
      (σ 1 * σ 2 * σ 1 : BraidGroup 4) = σ 2 * σ 1 * σ 2 ∧
      (σ 0 * σ 2 : BraidGroup 4) = σ 2 * σ 0 :=
  ⟨σ_braid rfl, σ_braid rfl, σ_comm (by decide)⟩

private theorem exists_normal :
    ∃ L : Subgroup (BraidGroup 4), L.Normal ∧ L ≤ platStabiliser ∧ σ 0 * (σ 2)⁻¹ ∈ L :=
  let ⟨L, hL, hle, hx, _⟩ := PlatStabiliser.exists_normal_le braid_rels.1 braid_rels.2.1
    braid_rels.2.2 gens_top mem_platStabiliser.1 mem_platStabiliser.2.1
    mem_platStabiliser.2.2.1 mem_platStabiliser.2.2.2
  ⟨L, hL, hle, hx⟩

theorem column_mul (M N : SL(2, ℤ)) :
    column (M * N) = (M 0 0 * (column N).1 + M 0 1 * (column N).2,
      M 1 0 * (column N).1 + M 1 1 * (column N).2) := by
  simp [column, Matrix.mul_apply, Fin.sum_univ_two]

theorem IsRational.of_same {v : ℤ × ℤ} {A B : List UnorientedSlice} (h : IsRational v A)
    (hAB : Same 4 A B) : IsRational v B :=
  let ⟨w, u, hu, hA, hv⟩ := h
  ⟨w, u, hu, hAB.symm.trans hA, hv⟩

theorem IsRational.neg {v : ℤ × ℤ} {A : List UnorientedSlice} (h : IsRational v A) :
    IsRational (-v) A :=
  let ⟨w, u, hu, hA, hv⟩ := h
  ⟨w, u, hu, hA, by simpa using hv.symm⟩

/-- Tangles of one pair are the same. -/
theorem IsRational.same {v : ℤ × ℤ} {A B : List UnorientedSlice} (hA : IsRational v A)
    (hB : IsRational v B) : Same 4 A B := by
  obtain ⟨w, u, hu, hAu, hv⟩ := hA
  obtain ⟨w', u', hu', hBu, hv'⟩ := hB
  have hmem : braidHom (w'⁻¹ * w) ∈ platStabiliser := by
    refine PlatStabiliser.lift_mem_of_apply_eq_zero braid_rels.1 braid_rels.2.1 braid_rels.2.2
      gens_top mem_platStabiliser.1 mem_platStabiliser.2.1 mem_platStabiliser.2.2.1
      mem_platStabiliser.2.2.2 coe_matrixHom_of.1 coe_matrixHom_of.2 ?_
    have e : column (matrixHom w) = column (matrixHom w') ∨
        column (matrixHom w) = -column (matrixHom w') := by
      rcases hv with h | h <;> rcases hv' with h' | h' <;> rw [h, h'] <;> simp
    rw [map_mul, map_inv]
    simp only [column, Prod.neg_mk, Prod.mk.injEq] at e
    rcases e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, coe_inv, Matrix.adjugate_fin_two, e₁, e₂] <;> ring
  refine hAu.trans ((hmem u u' ?_).trans hBu.symm)
  rw [hu, hu', map_mul, map_inv, mul_inv_cancel_left]

/-- Two minima side by side. -/
theorem isRational_zero : IsRational (1, 0) (platOf []) :=
  ⟨1, [], rfl, .refl _ _, Or.inl (by simp [column])⟩

private theorem append_letters_of_mem {A : List UnorientedSlice} {u : BraidWord 4}
    (hA : Same 4 A (platOf u)) (i : Fin 3) (o : Bool) :
    Same 4 (A ++ letters [(i, o)]) (platOf ((i, o) :: u)) := by
  simpa [platOf, letters, List.append_assoc] using hA.append_letters [(i, o)]

/-- A crossing of the middle pair on top adds or takes away one. -/
theorem IsRational.append_middle {q p : ℤ} {A : List UnorientedSlice} (h : IsRational (q, p) A)
    (o : Bool) : IsRational (q, bif o then p - q else p + q) (A ++ letters [(1, o)]) := by
  obtain ⟨w, u, hu, hA, hv⟩ := h
  refine ⟨cond o (FreeGroup.of 1) (FreeGroup.of 1)⁻¹ * w, (1, o) :: u, ?_,
    append_letters_of_mem hA 1 o, ?_⟩
  · rw [ofWord_cons, hu, map_mul]
    cases o <;> simp [braidHom]
  · rw [map_mul, column_mul]
    rcases hv with hv | hv <;> [left; right] <;> rw [hv] <;> cases o <;>
      simp [coe_matrixHom_of.2, Matrix.adjugate_fin_two_of] <;> ring

/-- A crossing of the last pair on top. -/
theorem IsRational.append_last {q p : ℤ} {A : List UnorientedSlice} (h : IsRational (q, p) A)
    (o : Bool) : IsRational (bif o then q + p else q - p, p) (A ++ letters [(2, o)]) := by
  obtain ⟨w, u, hu, hA, hv⟩ := h
  refine ⟨cond o (FreeGroup.of 0) (FreeGroup.of 0)⁻¹ * w, (0, o) :: u, ?_, ?_, ?_⟩
  · rw [ofWord_cons, hu, map_mul]
    cases o <;> simp [braidHom]
  · obtain ⟨L, hL, hle, hx⟩ := exists_normal
    have hz : cond o (σ 2) (σ 2)⁻¹ = (cond o (σ 0) (σ 0)⁻¹ : BraidGroup 4) *
        cond o (σ 0 * (σ 2)⁻¹)⁻¹ (σ 0 * (σ 2)⁻¹) := by
      have hc := braid_rels.2.2
      cases o
      · simp
      · simp [_root_.mul_inv_rev, ← mul_assoc, hc]
    have hm : cond o (σ 0 * (σ 2)⁻¹)⁻¹ (σ 0 * (σ 2)⁻¹) ∈ L := by
      cases o
      · exact hx
      · exact inv_mem hx
    refine (append_letters_of_mem hA 2 o).trans
      (hle (hL.conj_mem _ hm (braidHom w)⁻¹) _ _ ?_)
    simp only [ofWord_cons, hu, hz]
    group
  · rw [map_mul, column_mul]
    rcases hv with hv | hv <;> [left; right] <;> rw [hv] <;> cases o <;>
      simp [coe_matrixHom_of.1, Matrix.adjugate_fin_two_of] <;> ring

private theorem matrixHom_swap (w : FreeGroup (Fin 2)) :
    ((matrixHom (FreeGroup.map (Equiv.swap (0 : Fin 2) 1) w) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      !![0, 1; -1, 0] * (matrixHom w : Matrix (Fin 2) (Fin 2) ℤ) * !![0, -1; 1, 0] := by
  let S : SL(2, ℤ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩
  have hS : (S : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] := rfl
  have hS' : ((S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := by
    simp [coe_inv, hS, Matrix.adjugate_fin_two_of]
  have h : matrixHom.comp (FreeGroup.map (Equiv.swap (0 : Fin 2) 1)) =
      (MulAut.conj S).toMonoidHom.comp matrixHom := by
    refine FreeGroup.ext_hom _ _ fun i => Subtype.ext ?_
    show ((matrixHom (FreeGroup.map _ (FreeGroup.of i)) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) = ((S * matrixHom (FreeGroup.of i) * S⁻¹ : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ)
    rw [coe_mul, coe_mul, hS, hS']
    fin_cases i <;> simp [coe_matrixHom_of.1, coe_matrixHom_of.2]
  have := congrArg (fun f => ((f w : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
  refine this.trans ?_
  show ((S * matrixHom w * S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = _
  rw [coe_mul, coe_mul, hS, hS']

/-- The word of the two letters on the last and the middle pair turns into the word with the two
letters exchanged on nested minima. -/
private theorem same_turnWord_letters : ∀ L : List (Fin 2 × Bool),
    Same 4 (turnWord (platOf (L.map fun l => (![2, 1] l.1, l.2))))
      (nestedCups ++ letters (L.map fun l => (![1, 0] l.1, l.2)))
  | [] => by simpa [letters] using same_turnWord_zero
  | (j, o) :: L => by
    have hA : UnorientedSlicedTangle.IsPath 0 (platOf (L.map fun l => (![2, 1] l.1, l.2))) 4 :=
      isPath_platOf _
    have h₁ : Same 4 (turnWord (platOf (((j, o) :: L).map fun l => (![2, 1] l.1, l.2))))
        (turnWord (platOf (L.map fun l => (![2, 1] l.1, l.2))) ++ letters [(![1, 0] j, o)]) := by
      have := same_turnWord_append_letters hA (i := ![1, 0] j) (by fin_cases j <;> simp) o
      fin_cases j <;> simpa [platOf, letters] using this
    have h₂ := (same_turnWord_letters L).append_letters [(![1, 0] j, o)]
    simpa [letters] using h₁.trans h₂

/-- A turn takes `(q, p)` to `(p, -q)`. -/
theorem IsRational.turnWord {q p : ℤ} {A : List UnorientedSlice} (h : IsRational (q, p) A) :
    IsRational (p, -q) (turnWord A) := by
  obtain ⟨w, u, hu, hA, hv⟩ := h
  obtain ⟨L, hL, hle, hx⟩ := exists_normal
  obtain ⟨l, hl⟩ : ∃ l : List (Fin 2 × Bool), FreeGroup.mk l = w := Quot.exists_rep w
  have hof : ∀ (pos : Fin 2 → Fin (4 - 1)) (l : List (Fin 2 × Bool)),
      ofWord (l.map fun x => (pos x.1, x.2) : BraidWord 4) =
        FreeGroup.lift (fun i => σ (pos i)) (FreeGroup.mk l) := fun pos l => by
    rw [FreeGroup.lift_mk, ofWord, List.map_map]
    rfl
  set v : BraidWord 4 := l.map fun x => (![2, 1] x.1, x.2) with hv'
  have hmem : (ofWord v)⁻¹ * ofWord u ∈ platStabiliser := by
    have hq : (QuotientGroup.mk' L).comp (FreeGroup.lift fun i => σ (![2, 1] i)) =
        (QuotientGroup.mk' L).comp braidHom := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      fin_cases i
      · simp only [MonoidHom.comp_apply, braidHom, FreeGroup.lift_apply_of,
          QuotientGroup.mk'_apply]
        refine QuotientGroup.eq.2 ?_
        have := hL.conj_mem _ hx (σ 2)⁻¹
        simpa [mul_assoc] using this
      · rfl
    refine hle (QuotientGroup.eq.1 ?_)
    rw [hv', hof, hu, ← hl]
    exact DFunLike.congr_fun hq (FreeGroup.mk l)
  have h₁ : Same 4 A (platOf v) := hA.trans (hmem u v (by rw [mul_inv_cancel_left]))
  set v' : BraidWord 4 := l.map fun x => (![1, 0] x.1, x.2) with hv''
  have h01 : (ofWord ([(2, true), (1, true)] : BraidWord 4))⁻¹ *
      ofWord ([(0, true), (1, true)] : BraidWord 4) ∈ L := by
    have e : (ofWord ([(2, true), (1, true)] : BraidWord 4))⁻¹ *
        ofWord ([(0, true), (1, true)] : BraidWord 4) =
        (σ 1)⁻¹ * ((σ 2)⁻¹ * (σ 0 * (σ 2)⁻¹) * σ 2) * σ 1 := by
      simp [ofWord, mul_assoc]
    rw [e]
    simpa [mul_assoc] using hL.conj_mem _ (hL.conj_mem _ hx (σ 2)⁻¹) (σ 1)⁻¹
  refine ⟨FreeGroup.map (Equiv.swap (0 : Fin 2) 1) w * (FreeGroup.of 0 * FreeGroup.of 1),
    v' ++ [(0, true), (1, true)], ?_, ?_, ?_⟩
  · have e : FreeGroup.lift (fun i => σ (![1, 0] i)) =
        braidHom.comp (FreeGroup.map (Equiv.swap (0 : Fin 2) 1)) := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      fin_cases i <;> simp [braidHom]
    rw [ofWord_append, hv'', hof, hl, map_mul, e, MonoidHom.comp_apply]
    simp [braidHom, ofWord]
  · have h₂ : Same 4 (nestedCups ++ letters v') (platOf (v' ++ [(2, true), (1, true)])) := by
      simp only [platOf]
      rw [letters_append, ← List.append_assoc]
      exact (same_slide true).symm.append_letters v'
    exact h₁.turnWord.trans ((same_turnWord_letters l).trans (h₂.trans
      ((hle h01) (v' ++ [(0, true), (1, true)]) (v' ++ [(2, true), (1, true)])
        (by rw [ofWord_append, ofWord_append, mul_assoc, mul_inv_cancel_left])).symm))
  · rw [map_mul, column_mul]
    rcases hv with hv | hv <;> [left; right] <;>
    · simp only [column, Prod.neg_mk, Prod.mk.injEq] at hv
      obtain ⟨hv₁, hv₂⟩ := hv
      simp [column, matrixHom_swap, coe_matrixHom_of.1, coe_matrixHom_of.2, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv₁, hv₂]

/-- Adding a horizontal crossing on either side moves the fraction by one. -/
theorem IsRational.addWord_crossing {q p : ℤ} {A : List UnorientedSlice}
    (h : IsRational (q, p) A) (hA : UnorientedSlicedTangle.IsPath 0 A 4) (o : Bool) :
    IsRational (q, bif o then p - q else p + q) (addWord A (platOf [(1, o)])) ∧
      IsRational (q, bif o then p - q else p + q) (addWord (platOf [(1, o)]) A) := by
  refine ⟨(h.append_middle o).of_same (same_addWord_crossing hA o).symm, ?_⟩
  have h' := (((h.turnWord.append_last o).turnWord).turnWord).turnWord.of_same
    (same_crossing_addWord hA o).symm
  cases o <;> simpa [sub_eq_add_neg, add_comm] using h'

end Canon.UnorientedWord
