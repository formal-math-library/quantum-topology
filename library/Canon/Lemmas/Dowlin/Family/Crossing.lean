/-
The homology of the resolution at all blocks is that of the crossing choice.
-/
import Canon.Lemmas.Dowlin.Family.Grading
import Canon.Lemmas.Dowlin.PolyHomotopy

/-!
# The resolution and the crossing choice

At every block two of the three slots of a resolution form a contractible subquotient, and the
third carries the value of the family at the choice of the crossing.  So, over a polynomial ring
and for a graded family, the resolution at all blocks has in every degree, modulo every set of
variables, the homology of the matrix of the crossing choice evaluated at the points
`κ * slope i (!crossing i)` (`Dowlin.Family.IsGraded.nonempty_pieceHomology_total_equiv`).

## Main declarations

* `Dowlin.Family.value`.
* `Dowlin.Family.IsGraded.nonempty_pieceHomology_total_equiv`.
-/

open MvPolynomial Function Matrix MonomialGenerators

namespace Dowlin

namespace Family

section Value

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (F : Family R m ι) (κ : R) (c : Fin m → Bool)

/-- The point of the variables at which the matrix of the choice `c` is evaluated. -/
def valuePoint (i : Fin m) : R := κ * F.slope i (!c i)

/-- The matrix of the choice `c` at the point `κ * slope i (!c i)`. -/
noncomputable def value : Matrix ι ι R := (F.mat c).map (eval (F.valuePoint κ c))

/-- The value squares to the square of the resolution at all blocks. -/
theorem value_mul_self : F.value κ c * F.value κ c = F.totalOmega κ • 1 := by
  rw [value, ← Matrix.map_mul, F.sq]
  refine Matrix.ext fun x y => ?_
  by_cases h : x = y
  · subst h
    simp only [Matrix.map_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, map_add,
      map_sum, map_mul, eval_C, eval_X, totalOmega, valuePoint]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases c i
    · simp only [Bool.not_false]
    · simp only [Bool.not_true]
      ring
  · simp [h]

/-- Resolution at a block does not change the square of the resolution at all blocks. -/
theorem totalOmega_res (j : Fin m) (s : Bool) :
    (F.res κ j s).totalOmega κ = F.totalOmega κ := by
  show F.omega + κ * F.slope j true * F.slope j false +
      ∑ i, κ * update F.slope j 0 i true * update F.slope j 0 i false =
    F.omega + ∑ i, κ * F.slope i true * F.slope i false
  rw [← Finset.add_sum_erase _ (fun i => κ * F.slope i true * F.slope i false) (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i => κ * update F.slope j 0 i true * update F.slope j 0 i false)
      (Finset.mem_univ j),
    Finset.sum_congr rfl (g := fun i => κ * F.slope i true * F.slope i false) fun i hi => by
      rw [update_of_ne (Finset.ne_of_mem_erase hi)]]
  simp only [update_self, Pi.zero_apply, mul_zero, zero_add]
  ring

/-- The substitution of the value of the other choice at `j` is invisible to the evaluation. -/
theorem eval_substVar (j : Fin m) (p : R) (e : Fin m → R) (P : MvPolynomial (Fin m) R) :
    eval e (substVar j (C p) P) = eval (update e j p) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP =>
    rcases eq_or_ne i j with rfl | hi
    · simp [hP]
    · simp [hP, hi]

/-- The evaluated choices after a resolution are the values before it. -/
theorem map_eval_evalMat (j : Fin m) (s b : Bool) :
    (F.evalMat κ j c b).map (eval ((F.res κ j s).valuePoint κ c)) =
      F.value κ (update c j b) := by
  refine Matrix.ext fun x y => ?_
  simp only [evalMat, value, Matrix.map_apply, eval_substVar]
  refine congrArg (fun e => eval e (F.mat (update c j b) x y)) (funext fun i => ?_)
  rcases eq_or_ne i j with rfl | hi
  · simp [valuePoint]
  · simp [valuePoint, res, hi]

/-- The slots at a crossing `false`: the crossing slot first. -/
def slotSplitFalse (ι : Type) : Fin 3 × ι ≃ ι ⊕ (ι ⊕ ι) where
  toFun p := ![Sum.inr (Sum.inl p.2), Sum.inr (Sum.inr p.2), Sum.inl p.2] p.1
  invFun := Sum.elim (fun x => (2, x)) (Sum.elim (fun x => (0, x)) fun x => (1, x))
  left_inv p := by obtain ⟨a, x⟩ := p; fin_cases a <;> rfl
  right_inv q := by rcases q with x | x | x <;> rfl

/-- The slots at a crossing `true`: the crossing slot last. -/
def slotSplitTrue (ι : Type) : Fin 3 × ι ≃ (ι ⊕ ι) ⊕ ι where
  toFun p := ![Sum.inl (Sum.inl p.2), Sum.inr p.2, Sum.inl (Sum.inr p.2)] p.1
  invFun := Sum.elim (Sum.elim (fun x => (0, x)) fun x => (2, x)) fun x => (1, x)
  left_inv p := by obtain ⟨a, x⟩ := p; fin_cases a <;> rfl
  right_inv q := by rcases q with (x | x) | x <;> rfl

end Value

section Graded

variable {K : Type*} [CommRing K] {σ : Type*} [Fintype σ] {m : ℕ} {ι : Type}
  [Fintype ι] [DecidableEq ι] {F : Family (MvPolynomial σ K) m ι}
  {g : (Fin m → Bool) → ι → ℤ} {κ : MvPolynomial σ K}

/-- The value of a graded family lowers the grading by one. -/
theorem IsGraded.isShift_value (hF : F.IsGraded g)
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K))) (c : Fin m → Bool) :
    IsShift (g c) (g c) (-1) (F.value κ c) := by
  intro x y e he
  have hpt : ∀ i, IsTotalDegree 1
      (C (F.valuePoint κ c i) : MvPolynomial (Fin m) (MvPolynomial σ K)) := fun i => by
    rw [valuePoint, map_mul]
    exact (hκ.mul (hF.slope i _)).of_eq (zero_add 1)
  have hC : ∀ P : MvPolynomial (Fin m) (MvPolynomial σ K),
      (C (eval (F.valuePoint κ c) P) : MvPolynomial (Fin m) (MvPolynomial σ K)) =
        aeval (fun i => (C (F.valuePoint κ c i) : MvPolynomial (Fin m) (MvPolynomial σ K))) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp [hP, hQ]
    | mul_X P i hP => simp [hP]
  have h := (hF.mat c x y).aeval hpt 0 e (by simpa [← hC, value] using he)
  rw [map_zero, Finsupp.degree_eq_sum] at h
  push_cast at h
  omega

variable [DecidableEq σ]

/-- **One resolution step changes no homology of the crossing choice.** -/
theorem IsGraded.nonempty_pieceHomology_res_equiv (hF : F.IsGraded g)
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K)))
    (hω : F.totalOmega κ = 0) (j : Fin m) (c : Fin m → Bool) (Z : Finset σ) (a : ℤ) :
    Nonempty
      (pieceHomology (polyOp (((F.res κ j (c j)).value κ c).map (killHom Z)))
          (fun p => slotGrading g j (c j) c p.1 - ∑ i, (p.2 i : ℤ)) (-1) Z a ≃ₗ[K]
        pieceHomology (polyOp ((F.value κ c).map (killHom Z)))
          (fun p => g c p.1 - ∑ i, (p.2 i : ℤ)) (-1) Z a) := by
  have hres := hF.res hκ j (c j)
  have hV := hres.isShift_value hκ c
  have hsq : (F.res κ j (c j)).value κ c * (F.res κ j (c j)).value κ c = 0 := by
    rw [value_mul_self, totalOmega_res, hω, zero_smul]
  have he := F.map_eval_evalMat κ c j (c j)
  obtain ⟨W, hW⟩ : ∃ W, W = (F.res κ j (c j)).value κ c := ⟨_, rfl⟩
  have hblocks : ∀ (p q : Fin 3 × ι), W p q = ((F.slotMatrix κ j c (c j) p.1 q.1).map
      (eval ((F.res κ j (c j)).valuePoint κ c))) p.2 q.2 := fun p q => by
    rw [hW]; rfl
  rw [← hW] at hV hsq ⊢
  set E := (F.edgeMap κ j c).map (eval ((F.res κ j (c j)).valuePoint κ c))
  have hh : ∀ {g₀ : ι → ℤ}, IsShift (Sum.elim g₀ fun x => g₀ x - 1)
      (Sum.elim g₀ fun x => g₀ x - 1) 1
      (fromBlocks 0 0 1 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) (MvPolynomial σ K)) := by
    intro g₀ x y e hne
    rcases x with x | x <;> rcases y with y | y <;> try exact absurd (coeff_zero _) hne
    have := isShift_one (g := g₀) x y e hne
    simp only [Sum.elim_inl, Sum.elim_inr]
    omega
  cases hs : c j
  · rw [hs] at hblocks he
    have hcf : update c j false = c := update_eq_iff.2 ⟨hs.symm, fun _ _ => rfl⟩
    have hev : (F.evalMat κ j c false).map (eval ((F.res κ j false).valuePoint κ c)) =
        F.value κ c := by rw [he false, hcf]
    obtain ⟨e₀⟩ := nonempty_pieceHomology_reindex (slotSplitFalse ι) (slotGrading g j false c)
      (-1) W Z a
    have hM : Matrix.reindex (slotSplitFalse ι) (slotSplitFalse ι) W =
        fromBlocks (F.value κ c) (Matrix.fromCols 0 E) 0
          (fromBlocks (F.value κ (update c j true)) 1 0 (-F.value κ (update c j true))) := by
      refine Matrix.ext fun x y => ?_
      rcases x with x | x | x <;> rcases y with y | y | y <;>
        simp [slotSplitFalse, hblocks, slotMatrix, E, hs, ← he true, ← hev, Matrix.one_apply,
          apply_ite (MvPolynomial.eval ((F.res κ j false).valuePoint κ c))]
    have hg : (fun q => slotGrading g j false c ((slotSplitFalse ι).symm q)) =
        Sum.elim (g c) (Sum.elim (g (update c j true)) fun x => g (update c j true) x - 1) := by
      funext q
      rcases q with x | x | x <;> simp [slotSplitFalse, slotGrading, slotChoice, slotShift, hcf,
        sub_eq_add_neg]
    have hV' : IsShift (fun q => slotGrading g j false c ((slotSplitFalse ι).symm q))
        (fun q => slotGrading g j false c ((slotSplitFalse ι).symm q)) (-1)
        (Matrix.reindex (slotSplitFalse ι) (slotSplitFalse ι) W) := fun x y e h => by
      have := hV _ _ e h
      rwa [hs] at this
    have hsq' : Matrix.reindex (slotSplitFalse ι) (slotSplitFalse ι) W *
        Matrix.reindex (slotSplitFalse ι) (slotSplitFalse ι) W = 0 := by
      rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hsq]
      rfl
    rw [hM] at e₀ hV' hsq'
    rw [hg] at hV'
    obtain ⟨e₁⟩ := nonempty_pieceHomology_equiv_left hsq' hV'
      (h := fromBlocks 0 0 1 0) (by simpa using hh) (by
        simp [fromBlocks_multiply, fromBlocks_add]) Z a
    have hfun : (fun p : _ × (σ → ℕ) =>
        slotGrading g j false c ((slotSplitFalse ι).symm p.1) - ∑ i, (p.2 i : ℤ)) = fun p =>
        Sum.elim (g c) (Sum.elim (g (update c j true)) fun x => g (update c j true) x - 1) p.1 -
          ∑ i, (p.2 i : ℤ) := funext fun p => by rw [← hg]
    rw [hfun] at e₀
    exact ⟨e₀.trans e₁⟩
  · rw [hs] at hblocks he
    have hct : update c j true = c := update_eq_iff.2 ⟨hs.symm, fun _ _ => rfl⟩
    have hev : (F.evalMat κ j c true).map (eval ((F.res κ j true).valuePoint κ c)) =
        F.value κ c := by rw [he true, hct]
    obtain ⟨e₀⟩ := nonempty_pieceHomology_reindex (slotSplitTrue ι) (slotGrading g j true c)
      (-1) W Z a
    have hM : Matrix.reindex (slotSplitTrue ι) (slotSplitTrue ι) W =
        fromBlocks (fromBlocks (-F.value κ (update c j false)) 1 0 (F.value κ (update c j false)))
          (Matrix.fromRows E 0) 0 (F.value κ c) := by
      refine Matrix.ext fun x y => ?_
      rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
        simp [slotSplitTrue, hblocks, slotMatrix, E, hs, ← he false, ← hev, Matrix.one_apply,
          apply_ite (MvPolynomial.eval ((F.res κ j true).valuePoint κ c))]
    have hg : (fun q => slotGrading g j true c ((slotSplitTrue ι).symm q)) =
        Sum.elim (Sum.elim (fun x => g (update c j false) x + 1) fun x =>
          g (update c j false) x + 1 - 1) (g c) := by
      funext q
      rcases q with (x | x) | x <;> simp [slotSplitTrue, slotGrading, slotChoice, slotShift, hct]
    have hV' : IsShift (fun q => slotGrading g j true c ((slotSplitTrue ι).symm q))
        (fun q => slotGrading g j true c ((slotSplitTrue ι).symm q)) (-1)
        (Matrix.reindex (slotSplitTrue ι) (slotSplitTrue ι) W) := fun x y e h => by
      have := hV _ _ e h
      rwa [hs] at this
    have hsq' : Matrix.reindex (slotSplitTrue ι) (slotSplitTrue ι) W *
        Matrix.reindex (slotSplitTrue ι) (slotSplitTrue ι) W = 0 := by
      rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hsq]
      rfl
    rw [hM] at e₀ hV' hsq'
    rw [hg] at hV'
    obtain ⟨e₁⟩ := nonempty_pieceHomology_equiv_right hsq' hV'
      (h := fromBlocks 0 0 1 0) (by simpa using hh (g₀ := fun x => g (update c j false) x + 1)) (by
        simp [fromBlocks_multiply, fromBlocks_add]) Z a
    have hfun : (fun p : _ × (σ → ℕ) =>
        slotGrading g j true c ((slotSplitTrue ι).symm p.1) - ∑ i, (p.2 i : ℤ)) = fun p =>
        Sum.elim (Sum.elim (fun x => g (update c j false) x + 1) fun x =>
          g (update c j false) x + 1 - 1) (g c) p.1 - ∑ i, (p.2 i : ℤ) :=
      funext fun p => by rw [← hg]
    rw [hfun] at e₀
    exact ⟨e₀.trans e₁⟩

/-- The resolution of the first blocks has the homology of the crossing choice. -/
theorem IsGraded.nonempty_pieceHomology_resUpTo_equiv (hF : F.IsGraded g)
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K)))
    (hω : F.totalOmega κ = 0) (crossing : Fin m → Bool) (Z : Finset σ) (a : ℤ) :
    ∀ k (h : k ≤ m), (F.resUpTo κ crossing k h).totalOmega κ = 0 ∧ Nonempty
      (pieceHomology (polyOp (((F.resUpTo κ crossing k h).value κ crossing).map (killHom Z)))
          (fun p => resGrading g crossing k h crossing p.1 - ∑ i, (p.2 i : ℤ)) (-1) Z a ≃ₗ[K]
        pieceHomology (polyOp ((F.value κ crossing).map (killHom Z)))
          (fun p => g crossing p.1 - ∑ i, (p.2 i : ℤ)) (-1) Z a)
  | 0, h => by
    refine ⟨hω, ?_⟩
    obtain ⟨e⟩ := nonempty_pieceHomology_reindex (Equiv.uniqueProd ι (Fin 0 → Fin 3)).symm
      (g crossing) (-1) (F.value κ crossing) Z a
    have hfun : (fun p : ((Fin 0 → Fin 3) × ι) × (σ → ℕ) =>
        resGrading g crossing 0 h crossing p.1 - ∑ i, (p.2 i : ℤ)) = fun p =>
        g crossing ((Equiv.uniqueProd ι (Fin 0 → Fin 3)).symm.symm p.1) -
          ∑ i, (p.2 i : ℤ) := funext fun p => by simp [resGrading]
    rw [hfun]
    exact ⟨e.symm⟩
  | k + 1, h => by
    obtain ⟨hωk, ⟨ih⟩⟩ :=
      IsGraded.nonempty_pieceHomology_resUpTo_equiv hF hκ hω crossing Z a k (Nat.le_of_succ_le h)
    have hG := hF.resUpTo crossing hκ k (Nat.le_of_succ_le h)
    refine ⟨?_, ?_⟩
    · exact ((F.resUpTo κ crossing k _).totalOmega_res κ ⟨k, h⟩ (crossing ⟨k, h⟩)).trans hωk
    obtain ⟨e₁⟩ := hG.nonempty_pieceHomology_res_equiv hκ hωk ⟨k, h⟩ crossing Z a
    obtain ⟨e₂⟩ := nonempty_pieceHomology_reindex (slotsEquiv k ι)
      (slotGrading (resGrading g crossing k (Nat.le_of_succ_le h)) ⟨k, h⟩ (crossing ⟨k, h⟩)
        crossing) (-1)
      (((F.resUpTo κ crossing k _).res κ ⟨k, h⟩ (crossing ⟨k, h⟩)).value κ crossing) Z a
    have hfun : (fun p : ((Fin (k + 1) → Fin 3) × ι) × (σ → ℕ) =>
        resGrading g crossing (k + 1) h crossing p.1 - ∑ i, (p.2 i : ℤ)) = fun p =>
        slotGrading (resGrading g crossing k (Nat.le_of_succ_le h)) ⟨k, h⟩ (crossing ⟨k, h⟩)
          crossing ((slotsEquiv k ι).symm p.1) - ∑ i, (p.2 i : ℤ) :=
      funext fun p => by rw [resGrading_succ]
    rw [hfun]
    exact ⟨(e₂.symm.trans e₁).trans ih⟩

/-- **The resolution at all blocks has the homology of the crossing choice.** -/
theorem IsGraded.nonempty_pieceHomology_total_equiv (hF : F.IsGraded g)
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K)))
    (hω : F.totalOmega κ = 0) (crossing : Fin m → Bool) (Z : Finset σ) (a : ℤ) :
    Nonempty
      (pieceHomology (polyOp ((F.total κ crossing).map (killHom Z)))
          (fun p => totalGrading g crossing p.1 - ∑ i, (p.2 i : ℤ)) (-1) Z a ≃ₗ[K]
        pieceHomology (polyOp ((F.value κ crossing).map (killHom Z)))
          (fun p => g crossing p.1 - ∑ i, (p.2 i : ℤ)) (-1) Z a) := by
  obtain ⟨e⟩ := (hF.nonempty_pieceHomology_resUpTo_equiv hκ hω crossing Z a m le_rfl).2
  have hM : F.total κ crossing = (F.resUpTo κ crossing m le_rfl).value κ crossing := by
    have h0 : (F.resUpTo κ crossing m le_rfl).valuePoint κ crossing = 0 := funext fun i => by
      simp [valuePoint, slope_resUpTo]
    rw [Family.total, value, h0, eval_zero]
  have hfun : (fun p : ((Fin m → Fin 3) × ι) × (σ → ℕ) =>
      totalGrading g crossing p.1 - ∑ i, (p.2 i : ℤ)) = fun p =>
      resGrading g crossing m le_rfl crossing p.1 - ∑ i, (p.2 i : ℤ) :=
    funext fun p => by simp [resGrading, totalGrading]
  rw [hM, hfun]
  exact ⟨e⟩

end Graded

end Family

end Dowlin
