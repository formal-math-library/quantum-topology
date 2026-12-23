/-
All complex framings of a complex linear map give one orientation.
-/
import Canon.Lemmas.InstantonFloer.ComplexFraming
import Canon.Lemmas.InstantonFloer.RelSignCocycle

/-!
# The orientation of complex framings

The comparison matrix of two complex borders of one level commutes with the complex structure on
the unknowns and equations, so it is the real form of a complex matrix and its determinant is
positive.  The map need not be bijective: two complex framings of one index always have relative
sign one.

## Main results

* `FarFloer.Taubes.det_nonneg_of_commutes`: a real matrix of complex form has determinant `≥ 0`.
* `FarFloer.Taubes.relSign_eq_one_of_isComplexFraming_of_mem`,
  `FarFloer.Taubes.relSign_eq_one_of_isComplexFraming`: the relative sign.
-/

open SingularInstanton Matrix

noncomputable section

namespace FarFloer.Taubes

universe u v

/-- The index of the part `x` (real or imaginary) of the complex coordinate `a`. -/
abbrev part {k : ℕ} (a : Fin k) (x : Fin 2) : Fin (k * 2) :=
  finProdFinEquiv (a, x)

theorem part_divNat_modNat {k : ℕ} (i : Fin (k * 2)) : part i.divNat i.modNat = i :=
  finProdFinEquiv.apply_symm_apply i

theorem divNat_part {k : ℕ} (a : Fin k) (x : Fin 2) : (part a x).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, x))

theorem modNat_part {k : ℕ} (a : Fin k) (x : Fin 2) : (part a x).modNat = x :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, x))

theorem val_part {k : ℕ} (a : Fin k) (x : Fin 2) : (part a x : ℕ) = x + 2 * a := rfl

theorem sum_part {β : Type*} [AddCommMonoid β] {k : ℕ} (f : Fin (k * 2) → β) :
    ∑ i, f i = ∑ a, (f (part a 0) + f (part a 1)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two]

/-- Multiplication by `i` on the real coordinates of a complex vector. -/
def rotatePairs {k : ℕ} (p : Fin (k * 2) → ℝ) (i : Fin (k * 2)) : ℝ :=
  if i.modNat = 0 then -p (part i.divNat 1) else p (part i.divNat 0)

theorem rotatePairs_zero {k : ℕ} (p : Fin (k * 2) → ℝ) (a : Fin k) :
    rotatePairs p (part a 0) = -p (part a 1) := by
  simp [rotatePairs, divNat_part, modNat_part]

theorem rotatePairs_one {k : ℕ} (p : Fin (k * 2) → ℝ) (a : Fin k) :
    rotatePairs p (part a 1) = p (part a 0) := by
  simp [rotatePairs, divNat_part, modNat_part]

theorem rotatePairs_single {k : ℕ} (a : Fin k) :
    rotatePairs (Pi.single (part a 0) (1 : ℝ)) = Pi.single (part a 1) 1 := by
  funext i
  rw [← part_divNat_modNat i]
  rcases Fin.exists_fin_two.1 ⟨i.modNat, rfl⟩ with h | h <;>
    simp [h, rotatePairs_zero, rotatePairs_one, Pi.single_apply]

/-- A real matrix that is the real form of a complex one has determinant at least zero. -/
theorem det_nonneg_of_commutes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) (h0 : ∀ s t, N (s, 0) (t, 1) = -N (s, 1) (t, 0))
    (h1 : ∀ s t, N (s, 1) (t, 1) = N (s, 0) (t, 0)) : 0 ≤ N.det := by
  let e : Fin (Fintype.card ι * 2) ≃ ι × Fin 2 :=
    finProdFinEquiv.symm.trans ((Fintype.equivFin ι).symm.prodCongr (Equiv.refl _))
  let C : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := Matrix.of fun a b =>
    ⟨N ((Fintype.equivFin ι).symm a, 0) ((Fintype.equivFin ι).symm b, 0),
      N ((Fintype.equivFin ι).symm a, 1) ((Fintype.equivFin ι).symm b, 0)⟩
  have h : N.submatrix e e = Matrix.of fun i j : Fin (Fintype.card ι * 2) =>
      if (i.modNat : ℕ) = (j.modNat : ℕ) then (C i.divNat j.divNat).re
      else if (i.modNat : ℕ) = 0 then -(C i.divNat j.divNat).im
      else (C i.divNat j.divNat).im := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, C, e, Equiv.trans_apply,
      Equiv.prodCongr_apply, finProdFinEquiv_symm_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
    generalize i.modNat = x
    generalize j.modNat = y
    fin_cases x <;> fin_cases y <;> simp [h0, h1]
  rw [← Matrix.det_submatrix_equiv_self e, h, det_realification]
  exact Complex.normSq_nonneg _

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {J : U → U}
  {JT : T →ₗ[ℝ] T}

/-- A complex border brought to a level of complex coordinates is complex linear. -/
theorem pad_ofComplex {k l A B : ℕ} (ψ : Fin k → T)
    (Q : U → Fin l → ℂ) (M : Matrix (Fin l) (Fin k) ℂ)
    (hQ : ∀ u ∈ U0, ∀ i, Q (J u) i = Complex.I * Q u i) :
    let b : Border U T := Border.ofComplex JT k l ψ Q M
    (∀ a, b.padψ (A * 2) (part a 1) = JT (b.padψ (A * 2) (part a 0))) ∧
      (∀ u ∈ U0, b.padQ (B * 2) (J u) = rotatePairs (b.padQ (B * 2) u)) ∧
      ∀ i a, b.padM (A * 2) (B * 2) (part i 0) (part a 1) =
          -b.padM (A * 2) (B * 2) (part i 1) (part a 0) ∧
        b.padM (A * 2) (B * 2) (part i 1) (part a 1) =
          b.padM (A * 2) (B * 2) (part i 0) (part a 0) := by
  intro b
  have hψ : ∀ (a : Fin A) (x : Fin 2), b.padψ (A * 2) (part a x) =
      if h : (a : ℕ) < k then if x = 0 then ψ ⟨a, h⟩ else JT (ψ ⟨a, h⟩) else 0 := fun a x => by
    by_cases ha : (a : ℕ) < k
    · rw [dif_pos ha, Border.padψ,
        dif_pos (show (part a x : ℕ) < b.m by rw [val_part]; show _ < k * 2; omega)]
      show (if ((part ⟨a, ha⟩ x).modNat : ℕ) = 0 then ψ (part ⟨a, ha⟩ x).divNat
        else JT (ψ (part ⟨a, ha⟩ x).divNat)) = _
      simp [divNat_part, modNat_part]
    · rw [dif_neg ha, Border.padψ,
        dif_neg (show ¬(part a x : ℕ) < b.m by rw [val_part]; show ¬_ < k * 2; omega)]
  have hQ' : ∀ (u : U) (i : Fin B) (x : Fin 2), b.padQ (B * 2) u (part i x) =
      if h : (i : ℕ) < l then if x = 0 then (Q u ⟨i, h⟩).re else (Q u ⟨i, h⟩).im else 0 :=
      fun u i x => by
    by_cases hi : (i : ℕ) < l
    · rw [dif_pos hi, Border.padQ,
        dif_pos (show (part i x : ℕ) < b.n by rw [val_part]; show _ < l * 2; omega)]
      show (if ((part ⟨i, hi⟩ x).modNat : ℕ) = 0 then (Q u (part ⟨i, hi⟩ x).divNat).re
        else (Q u (part ⟨i, hi⟩ x).divNat).im) = _
      simp [divNat_part, modNat_part]
    · rw [dif_neg hi, Border.padQ,
        dif_neg (show ¬(part i x : ℕ) < b.n by rw [val_part]; show ¬_ < l * 2; omega)]
  have hM : ∀ (i : Fin B) (a : Fin A) (x y : Fin 2),
      b.padM (A * 2) (B * 2) (part i x) (part a y) =
        if hi : (i : ℕ) < l then
          if ha : (a : ℕ) < k then
            if x = y then (M ⟨i, hi⟩ ⟨a, ha⟩).re
            else if x = 0 then -(M ⟨i, hi⟩ ⟨a, ha⟩).im else (M ⟨i, hi⟩ ⟨a, ha⟩).im
          else 0
        else if k ≤ (a : ℕ) ∧ (i : ℕ) - l = (a : ℕ) - k ∧ x = y then 1 else 0 := fun i a x y => by
    have hv : ∀ {m : ℕ} (a : Fin m) (x : Fin 2), ((part a x : ℕ)) = x + 2 * a := fun _ _ => rfl
    simp only [Border.padM, Matrix.of_apply]
    by_cases hi : (i : ℕ) < l
    · rw [dif_pos hi, dif_pos (show (part i x : ℕ) < b.n by rw [hv]; show _ < l * 2; omega)]
      by_cases ha : (a : ℕ) < k
      · rw [dif_pos ha, dif_pos (show (part a y : ℕ) < b.m by rw [hv]; show _ < k * 2; omega)]
        show (if ((part ⟨i, hi⟩ x).modNat : ℕ) = ((part ⟨a, ha⟩ y).modNat : ℕ) then
            (M (part ⟨i, hi⟩ x).divNat (part ⟨a, ha⟩ y).divNat).re
          else if ((part ⟨i, hi⟩ x).modNat : ℕ) = 0 then
            -(M (part ⟨i, hi⟩ x).divNat (part ⟨a, ha⟩ y).divNat).im
          else (M (part ⟨i, hi⟩ x).divNat (part ⟨a, ha⟩ y).divNat).im) = _
        rw [modNat_part, modNat_part, divNat_part, divNat_part]
        fin_cases x <;> fin_cases y <;> simp
      · rw [dif_neg ha, dif_neg (show ¬(part a y : ℕ) < b.m by rw [hv]; show ¬_ < k * 2; omega)]
    · rw [dif_neg hi, dif_neg (show ¬(part i x : ℕ) < b.n by rw [hv]; show ¬_ < l * 2; omega)]
      refine if_congr ?_ rfl rfl
      show k * 2 ≤ _ ∧ _ - l * 2 = _ - k * 2 ↔ _
      rw [hv, hv, Fin.ext_iff]
      omega
  refine ⟨fun a => ?_, fun u hu => funext fun i => ?_, fun i a => ?_⟩
  · rw [hψ, hψ]
    split <;> simp
  · rw [← part_divNat_modNat i]
    generalize i.divNat = a
    generalize i.modNat = x
    fin_cases x <;>
      simp only [Fin.zero_eta, Fin.mk_one, rotatePairs_zero, rotatePairs_one, hQ'] <;>
      split <;> simp [hQ u hu]
  · by_cases hi : (i : ℕ) < l <;> by_cases ha : (a : ℕ) < k <;> simp [hM, hi, ha]

/-- Two complex framings of one index of a complex linear map have relative sign one.  The complex
structure squares to minus one on the values of the map. -/
theorem relSign_eq_one_of_isComplexFraming_of_mem (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hJ : ∀ u ∈ U0, J u ∈ U0) (hcomm : ∀ u ∈ U0, D (J u) = JT (D u))
    (hJT : ∀ w ∈ T0, JT w ∈ T0) (hJT2 : ∀ w ∈ T0, JT (JT w) = -w) {f g : Border U T}
    (hf : f.IsComplexFraming D J JT U0 T0 Q0) (hg : g.IsComplexFraming D J JT U0 T0 Q0)
    (hidx : f.n + g.m = g.n + f.m) : relSign D (U0 : Set U) T0 Q0 f g = 1 := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, hf⟩ := hf
  obtain ⟨k', l', ψ', Q', M', rfl, hQ', hg⟩ := hg
  have hidx' : l * 2 + k' * 2 = l' * 2 + k * 2 := hidx
  obtain ⟨A, hA⟩ : ∃ A, A = k + k' := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = l + k' := ⟨_, rfl⟩
  have a1 : A * 2 = k * 2 + k' * 2 := by omega
  have a2 : B * 2 = l * 2 + k' * 2 := by omega
  have b1 : A * 2 = k' * 2 + k * 2 := by omega
  have b2 : B * 2 = l' * 2 + k * 2 := by omega
  obtain ⟨fψ, fQ, fM⟩ := pad_ofComplex (JT := JT) (U0 := U0) (A := A) (B := B) ψ Q M hQ
  obtain ⟨gψ, gQ, gM⟩ := pad_ofComplex (JT := JT) (U0 := U0) (A := A) (B := B) ψ' Q' M' hQ'
  rw [relSign_eq hD hf hg (μ := A * 2) (ν := B * 2) a1 a2 b1 b2]
  have Hf := hf.isUniquelySolvable_pad (μ := A * 2) (ν := B * 2) _ a1 a2
  have Hg := hg.isUniquelySolvable_pad (μ := A * 2) (ν := B * 2) _ b1 b2
  generalize (Border.ofComplex JT k l ψ Q M).padψ (A * 2) = ψ₁ at *
  generalize (Border.ofComplex JT k l ψ Q M).padQ (B * 2) = Q₁ at *
  generalize (Border.ofComplex JT k l ψ Q M).padM (A * 2) (B * 2) = M₁ at *
  generalize (Border.ofComplex JT k' l' ψ' Q' M').padψ (A * 2) = ψ₂ at *
  generalize (Border.ofComplex JT k' l' ψ' Q' M').padQ (B * 2) = Q₂ at *
  generalize (Border.ofComplex JT k' l' ψ' Q' M').padM (A * 2) (B * 2) = M₂ at *
  have hmul : ∀ {M : Matrix (Fin (B * 2)) (Fin (A * 2)) ℝ},
      (∀ i a, M (part i 0) (part a 1) = -M (part i 1) (part a 0) ∧
        M (part i 1) (part a 1) = M (part i 0) (part a 0)) →
      ∀ p, M.mulVec (rotatePairs p) = rotatePairs (M.mulVec p) := by
    intro M hM p
    funext i
    rw [← part_divNat_modNat i]
    generalize i.divNat = b
    generalize i.modNat = x
    fin_cases x <;>
      simp only [Fin.zero_eta, Fin.mk_one, rotatePairs_zero, rotatePairs_one, Matrix.mulVec,
        dotProduct, sum_part, ← Finset.sum_neg_distrib] <;>
      refine Finset.sum_congr rfl fun a _ => ?_ <;>
      simp only [(hM b a).1, (hM b a).2] <;> ring
  -- the extended map of the second border commutes with the complex structures
  have hext : ∀ u ∈ U0, ∀ p, Border.extend D ψ₂ Q₂ M₂ (J u, rotatePairs p) =
      (JT (Border.extend D ψ₂ Q₂ M₂ (u, p)).1,
        rotatePairs (Border.extend D ψ₂ Q₂ M₂ (u, p)).2) := fun u hu p => by
    refine Prod.ext ?_ ?_
    · simp only [Border.extend, hcomm u hu, map_add, map_sum, map_smul, sum_part,
        rotatePairs_zero, rotatePairs_one, gψ, hJT2 _ (Hg.mem _)]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => ?_)
      module
    · simp only [Border.extend]
      rw [gQ u hu, hmul gM]
      funext i
      simp only [rotatePairs, Pi.add_apply]
      split <;> ring
  -- so do its solutions
  have hsolve : ∀ w ∈ T0, ∀ y, Border.solve D (U0 : Set U) ψ₂ Q₂ M₂ (JT w, rotatePairs y) =
      (J (Border.solve D (U0 : Set U) ψ₂ Q₂ M₂ (w, y)).1,
        rotatePairs (Border.solve D (U0 : Set U) ψ₂ Q₂ M₂ (w, y)).2) := fun w hw y => by
    obtain ⟨hu, hx⟩ := Border.solve_spec (Hg.existsUnique w hw y).exists
    refine Border.solve_eq (Hg.existsUnique _ (hJT w hw) _) ⟨hJ _ hu, ?_⟩
    rw [hext _ hu, hx]
  let H := Border.compMatrix D (U0 : Set U) ψ₁ ψ₂ Q₁ Q₂ M₁ M₂
  let e : (Fin A ⊕ Fin B) × Fin 2 ≃ Fin (A * 2) ⊕ Fin (B * 2) :=
    (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr finProdFinEquiv finProdFinEquiv)
  have he1 : ∀ a x, e (Sum.inl a, x) = Sum.inl (part a x) := fun _ _ => rfl
  have he2 : ∀ b x, e (Sum.inr b, x) = Sum.inr (part b x) := fun _ _ => rfl
  -- the column of `i` times a unit vector is `i` times the column
  let col : Fin (A * 2) ⊕ Fin (B * 2) → U × (Fin (A * 2) → ℝ) := fun k =>
    Border.solve D (U0 : Set U) ψ₂ Q₂ M₂
      (Sum.elim (fun j => (ψ₁ j - ψ₂ j, (0 : Fin (B * 2) → ℝ)))
        (fun i => ((0 : T), Pi.single i (1 : ℝ))) k)
  have hcol : ∀ s, col (e (s, 1)) = (J (col (e (s, 0))).1, rotatePairs (col (e (s, 0))).2) ∧
      (col (e (s, 0))).1 ∈ U0 := by
    rintro (a | b)
    · have hw := T0.sub_mem (Hf.mem (part a 0)) (Hg.mem (part a 0))
      refine ⟨?_, (Border.solve_spec (Hg.existsUnique _ hw 0).exists).1⟩
      have h0 : rotatePairs (0 : Fin (B * 2) → ℝ) = 0 := funext fun i => by simp [rotatePairs]
      have h := hsolve _ hw 0
      rw [h0, map_sub, ← fψ, ← gψ] at h
      exact h
    · refine ⟨?_, (Border.solve_spec (Hg.existsUnique 0 T0.zero_mem _).exists).1⟩
      have h := hsolve 0 T0.zero_mem (Pi.single (part b 0) 1)
      rw [map_zero, rotatePairs_single] at h
      exact h
  have hpos : 0 ≤ (H.submatrix e e).det := by
    refine det_nonneg_of_commutes _ (fun s t => ?_) (fun s t => ?_) <;>
    · obtain ⟨hc, hu⟩ := hcol t
      show (1 : Matrix _ _ ℝ) _ _ + Sum.elim (col (e (t, 1))).2
          (Q₁ (col (e (t, 1))).1 - Q₂ (col (e (t, 1))).1 + (M₁ - M₂).mulVec (col (e (t, 1))).2)
          (e (s, _)) = _
      rw [hc]
      simp only [fQ _ hu, gQ _ hu, Matrix.sub_mulVec, hmul fM, hmul gM]
      simp only [H, Matrix.submatrix_apply, Border.compMatrix, Matrix.of_apply, col]
      rcases s with a | b <;> rcases t with a' | b' <;>
        simp [he1, he2, Matrix.one_apply, rotatePairs_zero, rotatePairs_one, Matrix.sub_mulVec,
          part] <;> ring
  rw [Matrix.det_submatrix_equiv_self] at hpos
  have hne := Border.IsUniquelySolvable.det_compMatrix_ne_zero hD Hf Hg
  rw [sign_pos (lt_of_le_of_ne hpos hne.symm)]
  rfl

/-- Two complex framings of one index of a complex linear map have relative sign one. -/
theorem relSign_eq_one_of_isComplexFraming (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hJ : ∀ u ∈ U0, J u ∈ U0) (hcomm : ∀ u ∈ U0, D (J u) = JT (D u))
    (hJT : ∀ w ∈ T0, JT w ∈ T0) (hJT2 : ∀ w, JT (JT w) = -w) {f g : Border U T}
    (hf : f.IsComplexFraming D J JT U0 T0 Q0) (hg : g.IsComplexFraming D J JT U0 T0 Q0)
    (hidx : f.n + g.m = g.n + f.m) : relSign D (U0 : Set U) T0 Q0 f g = 1 :=
  relSign_eq_one_of_isComplexFraming_of_mem hD hJ hcomm hJT (fun w _ => hJT2 w) hf hg hidx

end FarFloer.Taubes

end
