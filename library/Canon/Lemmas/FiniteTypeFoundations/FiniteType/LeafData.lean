/-
Brackets as functions of the linking of their leaves.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PairCalculus

/-!
# Brackets and the linking of leaves

A composite with `k` juxtaposed differences is, modulo the next step of the filtration, a
function of one symmetric matrix on the arcs and the `3 k` leaves.  A relation among composites
onto a few leaves gives a relation among the values at the matrices obtained from any larger
matrix by the substitution of the leaves.

## Main definitions

* `FiniteTypeFoundations.LeafIndex`, `leafArc`: the arcs and leaves as arcs.
* `FiniteTypeFoundations.IsLeafData`, `leafValue`: the matrices and their values.
* `FiniteTypeFoundations.placedData`: the substitution.

## Main results

* `FiniteTypeFoundations.LeafCalculus.sum_leafValue_eq_zero`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Matrix

/-- The arcs and the leaves of `k` pairs. -/
abbrev LeafIndex (g f k : ℕ) : Type :=
  ArcIndex g f ⊕ Fin k × Fin 3

variable {g f k : ℕ}

/-- The leaf `i` of the pair `v` is the bottom arc `f + 3 v + i`. -/
def leafArc : LeafIndex g f k ≃ ArcIndex g (f + 3 * k) :=
  (Equiv.sumAssoc (Fin g) (Fin f) (Fin k × Fin 3)).trans (Equiv.sumCongr (Equiv.refl (Fin g))
    ((Equiv.sumCongr (Equiv.refl (Fin f))
      (finProdFinEquiv.trans (finCongr (mul_comm k 3)))).trans finSumFinEquiv))

@[simp]
theorem leafArc_top (x : Fin g) : leafArc (f := f) (k := k) (Sum.inl (Sum.inl x)) = Sum.inl x :=
  rfl

/-- The place of a bottom arc. -/
theorem leafArc_bottom (y : Fin f) :
    leafArc (g := g) (k := k) (Sum.inl (Sum.inr y)) = Sum.inr (Fin.castAdd (3 * k) y) :=
  rfl

/-- The place of a leaf. -/
theorem leafArc_slot (v : Fin k) (i : Fin 3) : ∃ u : Fin (f + 3 * k),
    leafArc (g := g) (Sum.inr (v, i)) = Sum.inr u ∧ (u : ℕ) = f + (i + 3 * v) :=
  ⟨_, rfl, rfl⟩

/-- A symmetric matrix on arcs and leaves with no linking among the top arcs. -/
structure IsLeafData (D : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ) : Prop where
  symm : D.IsSymm
  top : ∀ x y, D (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) = 0

variable (E Y : LagrangianClass 3 0)

open Classical in
/-- The composite with juxtaposed differences of a class with the given linking, modulo the next
step. -/
def leafValue (D : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ) :
    ClassSpan g f ⧸ pairFiltration E Y g f (k + 1) :=
  if h : ∃ R : LagrangianClass g (f + 3 * k),
      R.HasLinking (D.submatrix leafArc.symm leafArc.symm) then
    Submodule.Quotient.mk (compL (classVec h.choose) (pairPower E Y f k))
  else 0

variable {E Y} (hP : LeafCalculus E Y)

include hP

/-- Any class with the linking gives the value. -/
theorem LeafCalculus.leafValue_eq {D : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ}
    {R : LagrangianClass g (f + 3 * k)}
    (hR : R.HasLinking (D.submatrix leafArc.symm leafArc.symm)) :
    leafValue E Y D = Submodule.Quotient.mk (compL (classVec R) (pairPower E Y f k)) := by
  have h : ∃ R : LagrangianClass g (f + 3 * k),
      R.HasLinking (D.submatrix leafArc.symm leafArc.symm) := ⟨R, hR⟩
  rw [leafValue, dif_pos h]
  exact (Submodule.Quotient.eq _).mpr (hP.linking.compL_sub_mem hP.tensor_idClass_zero
    hP.factors h.choose_spec hR)

/-- All leaf data occur. -/
theorem LeafCalculus.exists_hasLinking {D : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ}
    (hD : IsLeafData D) :
    ∃ R : LagrangianClass g (f + 3 * k), R.HasLinking (D.submatrix leafArc.symm leafArc.symm) := by
  obtain ⟨R, hR⟩ := hP.linking.realise (g := g) (f := f + 3 * k)
    (Matrix.of fun x u => D (Sum.inl (Sum.inl x)) (leafArc.symm (Sum.inr u)))
    (Matrix.of fun u t => D (leafArc.symm (Sum.inr u)) (leafArc.symm (Sum.inr t)))
    (Matrix.IsSymm.ext fun _ _ => hD.symm.apply _ _)
  refine ⟨R, (congrArg (LagrangianClass.HasLinking _) ?_).mp hR⟩
  ext (x | u) (y | t)
  · exact (hD.top x y).symm
  · rfl
  · exact hD.symm.apply _ _
  · rfl

omit hP

section placed

variable {n m : ℕ} (a : ℕ)

/-- The position of a leaf among the `m` leaves after the first `a` pairs. -/
def placeSlot (m : ℕ) : LeafIndex g f k → Option (Fin m)
  | Sum.inl _ => none
  | Sum.inr (v, i) =>
    if h : 3 * a ≤ (i : ℕ) + 3 * v ∧ (i : ℕ) + 3 * v < 3 * a + m then
      some ⟨i + 3 * v - 3 * a, by omega⟩
    else none

/-- The indices substituted for an arc or a leaf: those incident to it if it is one of the `m`
leaves, else itself. -/
def placeTerms (l : List (ℕ × ℕ)) (c : LeafIndex g f k) : Finset (LeafIndex g f k ⊕ Fin n) :=
  (placeSlot a m c).elim {Sum.inl c} fun y =>
    (Finset.univ.filter fun z : Fin n => ((z : ℕ), (y : ℕ)) ∈ l).map
      ⟨Sum.inr, Sum.inr_injective⟩

/-- The matrix on arcs and leaves obtained by the substitution, with the incidences `q` added
among the `m` leaves. -/
def placedData {ω : Type} (m : ℕ) (l q : List (ℕ × ℕ)) (W : Matrix ω ω ℤ)
    (θ : LeafIndex g f k ⊕ Fin n → ω) : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ :=
  Matrix.of fun c d =>
    (∑ z ∈ placeTerms (m := m) a l c, ∑ w ∈ placeTerms (m := m) a l d, W (θ z) (θ w)) +
      (placeSlot a m c).elim 0 fun y => (placeSlot a m d).elim 0 fun y' =>
        incidenceMatrix m m q y y'

/-- Substitution by single indices renames the indices. -/
theorem placedData_eq_submatrix {ω : Type} {l : List (ℕ × ℕ)} {W : Matrix ω ω ℤ}
    {θ : LeafIndex g f k ⊕ Fin n → ω} (σ : LeafIndex g f k → ω)
    (h : ∀ c, ∃ z, placeTerms (m := m) a l c = {z} ∧ θ z = σ c) :
    placedData a m l [] W θ = W.submatrix σ σ := by
  ext c d
  obtain ⟨z, hz, hzσ⟩ := h c
  obtain ⟨w, hw, hwσ⟩ := h d
  simp only [placedData, Matrix.of_apply, hz, hw, Finset.sum_singleton, hzσ, hwσ,
    Matrix.submatrix_apply, add_eq_left]
  cases placeSlot a m c <;> cases placeSlot a m d <;> simp [incidenceMatrix]

/-- The position of an arc by its number. -/
theorem placeSlot_eq {c : LeafIndex g f k} {u : Fin (f + 3 * k)} (hc : leafArc c = Sum.inr u) :
    placeSlot a m c = if h : f + 3 * a ≤ u ∧ (u : ℕ) < f + 3 * a + m then
      some ⟨u - (f + 3 * a), by omega⟩ else none := by
  rcases c with (x | y) | ⟨v, i⟩
  · simp at hc
  · rw [leafArc_bottom, Sum.inr.injEq] at hc
    subst hc
    rw [dif_neg (by simp only [Fin.val_castAdd]; omega)]
    rfl
  · obtain ⟨u', hu', hv⟩ := leafArc_slot (g := g) (f := f) v i
    obtain rfl : u' = u := Sum.inr_injective (hu'.symm.trans hc)
    simp only [placeSlot]
    split_ifs with h h' h'
    · exact congrArg some (Fin.ext (by simp only; omega))
    · omega
    · omega
    · rfl

end placed

include hP

/-- **The substituted relation**: a relation among composites of small cobordisms, given by
incidences, holds among the values at all substitutions. -/
theorem LeafCalculus.sum_leafValue_eq_zero {n j : ℕ} (a b : ℕ) (hk : a + j + b = k) {ι : Type}
    [Fintype ι] (r : ι → ℚ) (l q : ι → List (ℕ × ℕ)) (hq : ∀ i, ∀ x ∈ q i, x.swap ∈ q i)
    (hrel : ∀ μ : ι → LagrangianClass n (0 + 3 * j), (∀ i, (μ i).HasIncidences (l i) (q i)) →
      ∀ M₀ : LagrangianClass n 0,
        (∀ i p, LagrangianClass.comp (μ i) (idTensorPair E Y 0 j p) ∈ yGraphClass M₀) →
        ∑ i, r i • pairBracket E Y M₀ (μ i) ∈ yFiltration M₀ (j + 1))
    {ω : Type} (W : Matrix ω ω ℤ) (θ : LeafIndex g f k ⊕ Fin n → ω) (hW : W.IsSymm)
    (hW0 : ∀ x y, W (θ (Sum.inl (Sum.inl (Sum.inl x))))
      (θ (Sum.inl (Sum.inl (Sum.inl y)))) = 0) :
    ∑ i, r i • leafValue E Y (placedData a (0 + 3 * j) (l i) (q i) W θ) = 0 := by
  classical
  choose μ hμ using fun i => hP.linking.realise (incidenceMatrix n (0 + 3 * j) (l i))
    (incidenceMatrix _ _ (q i)) (incidenceMatrix_isSymm (hq i))
  have hrel' := hP.sum_mem_pairFiltration r μ (hrel μ hμ)
  let ρ : Fin (f + 3 * a + n + (0 + 3 * b)) → LeafIndex g f k ⊕ Fin n := fun u =>
    (finSumFinEquiv.symm u).elim (fun u => (finSumFinEquiv.symm u).elim
      (fun y : Fin (f + 3 * a) => Sum.inl (leafArc.symm (Sum.inr ⟨y, by omega⟩))) Sum.inr)
      fun y : Fin (0 + 3 * b) =>
        Sum.inl (leafArc.symm (Sum.inr ⟨f + 3 * a + 3 * j + y, by omega⟩))
  let W' := W.submatrix θ θ
  have hu : f + 3 * a + (0 + 3 * j) + (0 + 3 * b) = f + 3 * k := by omega
  let P : ι → Matrix (Fin (f + 3 * a + n + (0 + 3 * b))) (Fin (f + 3 * k)) ℤ := fun i =>
    (placedMatrix (f + 3 * a) (0 + 3 * b) (incidenceMatrix n (0 + 3 * j) (l i))).submatrix id
      (Fin.cast hu.symm)
  have key : ∀ i (h : LeafIndex g f k ⊕ Fin n → ℤ) (c : LeafIndex g f k) (u : Fin (f + 3 * k)),
      leafArc c = Sum.inr u →
      ∑ w, h (ρ w) * P i w u = ∑ z ∈ placeTerms (m := 0 + 3 * j) a (l i) c, h z := by
    intro i h c u hc
    simp only [P, Matrix.submatrix_apply, id_eq]
    obtain ⟨x, hx⟩ := finSumFinEquiv.surjective (Fin.cast hu.symm u)
    have hv := congrArg Fin.val hx
    rw [← hx, ← (Equiv.sum_comp finSumFinEquiv fun w => _), Fintype.sum_sum_type,
      ← (Equiv.sum_comp finSumFinEquiv fun w => _), Fintype.sum_sum_type]
    rw [placeTerms, placeSlot_eq a hc]
    have hρ : ∀ t : Fin (f + 3 * k), leafArc c = Sum.inr t → leafArc.symm (Sum.inr t) = c :=
      fun t ht => leafArc.symm_apply_eq.mpr ht.symm
    rcases x with x | x
    · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
      rcases x with x | x
      · simp only [finSumFinEquiv_apply_left, Fin.val_cast, Fin.val_castAdd] at hv
        rw [dif_neg (by omega)]
        simp [blockDiag, ρ, Matrix.one_apply, hρ ⟨x, by omega⟩
          (hc.trans (congrArg Sum.inr (Fin.ext hv.symm)))]
      · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_cast,
          Fin.val_castAdd, Fin.val_natAdd] at hv
        rw [dif_pos (by omega)]
        simp [blockDiag, ρ, incidenceMatrix, Finset.sum_filter,
          show (u : ℕ) - (f + 3 * a) = x by omega]
    · simp only [finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_natAdd] at hv
      rw [dif_neg (by omega)]
      simp [blockDiag, ρ, Matrix.one_apply, hρ ⟨f + 3 * a + 3 * j + x, by omega⟩
        (hc.trans (congrArg Sum.inr (Fin.ext (by simp only; omega))))]
  choose T hT using fun i => hP.exists_hasLinking
    (D := placedData a (0 + 3 * j) (l i) (q i) W θ)
    { symm := by
        refine Matrix.IsSymm.ext fun c d => ?_
        simp only [placedData, Matrix.of_apply]
        rw [Finset.sum_comm]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hW.apply _ _
        · cases placeSlot a (0 + 3 * j) c <;> cases placeSlot a (0 + 3 * j) d <;>
            simp [(incidenceMatrix_isSymm (hq i)).apply]
      top := fun x y => by simp [placedData, placeTerms, placeSlot, hW0] }
  have h := hP.linking.placed_mem hP.tensor_idClass_zero hP.factors r μ _ _ hμ hrel'
    (A := Matrix.of fun x w => W' (Sum.inl (Sum.inl (Sum.inl x))) (ρ w))
    (B := Matrix.of fun w w' => W' (ρ w) (ρ w')) (Matrix.IsSymm.ext fun _ _ => hW.apply _ _) hu hk T
    fun i => ?_
  · rw [← (Submodule.Quotient.mk_eq_zero _).mpr h, ← Submodule.mkQ_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, Submodule.mkQ_apply, hP.leafValue_eq (hT i)]
  refine (congrArg (LagrangianClass.HasLinking _) ?_).mp (hT i)
  have hA : ∀ x u, placedData a (0 + 3 * j) (l i) (q i) W θ (Sum.inl (Sum.inl x))
      (leafArc.symm (Sum.inr u)) = ∑ w, W' (Sum.inl (Sum.inl (Sum.inl x))) (ρ w) * P i w u := by
    intro x u
    rw [key i _ _ u (leafArc.apply_symm_apply _)]
    simp [placedData, placeTerms, placeSlot, W']
  have htop : ∀ x : Fin g,
      (leafArc (f := f) (k := k)).symm (Sum.inl x) = Sum.inl (Sum.inl x) :=
    fun x => leafArc.symm_apply_eq.mpr (leafArc_top x).symm
  ext (x | u) (y | t)
  · simp [placedData, placeTerms, placeSlot, htop, hW0]
  · exact hA x t
  · refine Eq.trans ?_ (hA y u)
    have := Matrix.IsSymm.apply (A := W) hW
    simp only [Matrix.submatrix_apply, leafArc.symm_apply_eq.mpr
      (leafArc_top y).symm, placedData, Matrix.of_apply]
    rw [Finset.sum_comm]
    cases placeSlot a (0 + 3 * j) (leafArc.symm (Sum.inr u)) <;>
      simp [placeSlot, this]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, Matrix.add_apply,
      placedData, Matrix.of_apply]
    rw [add_comm]
    congr 1
    · simp only [placeSlot_eq a (leafArc.apply_symm_apply _), placedForm]
      obtain ⟨x, hx⟩ := finSumFinEquiv.surjective (Fin.cast hu.symm u)
      obtain ⟨y, hy⟩ := finSumFinEquiv.surjective (Fin.cast hu.symm t)
      have hxv := congrArg Fin.val hx
      have hyv := congrArg Fin.val hy
      rw [← hx, ← hy]
      rcases x with x | x
      · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
        rcases x with x | x <;> rcases y with y | y <;>
          obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y <;>
          rcases y with y | y <;>
          simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_cast,
            Fin.val_castAdd, Fin.val_natAdd] at hxv hyv <;>
          split_ifs <;> simp [blockDiag] <;>
          first | omega | (congr 1 <;> ext <;> simp only <;> omega)
      · simp only [finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_natAdd] at hxv
        rw [dif_neg (by omega)]
        rcases y with y | y <;> simp [blockDiag]
    · refine ((Finset.sum_congr rfl fun z _ =>
        (key i (W' z) _ t (leafArc.apply_symm_apply _)).symm).trans
        (key i (fun z => ∑ w, W' z (ρ w) * P i w t) _ u (leafArc.apply_symm_apply _)).symm).trans
        ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, P,
        Matrix.submatrix_apply, id_eq, Matrix.of_apply, W']
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end FiniteTypeFoundations

end
