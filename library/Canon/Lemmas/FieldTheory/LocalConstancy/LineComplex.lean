/-
Elliptic complexes on the line: an operator that inverts the differential up to lower order.
-/
import Canon.Lemmas.FieldTheory.LocalConstancy.LineSymbol

/-!
# Elliptic complexes on the line

For an elliptic complex on the line there is an operator of degree `-1` whose anticommutator with
the differential is an ordinary differential operator with leading coefficient one.

## Main results

* `BVTheory.HasLineSymbol.exists_form`: operators with leading coefficient one.
* `BVTheory.IsEllipticComplex.exists_lineLaplacian`: the operator of degree `-1`.
-/

open scoped Manifold ContDiff Matrix
open DifferentialOperator EllipticTorus
open FurtherTheory.BV FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

variable {E : FieldBundle 1 (Rn 1)}

theorem contMDiff_lineDeriv (s : ℕ) {u : Rn 1 → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ (lineDeriv E s u) :=
  (hasLineSymbol_lineDeriv s).1.contMDiff_apply u hu

theorem lineDeriv_succ (s : ℕ) (u : Rn 1 → Fin E.size → ℝ) :
    lineDeriv E (s + 1) u = partialDeriv 0 (lineDeriv E s u) :=
  Function.iterate_succ_apply' _ _ _

/-- Derivatives commute with constant matrices. -/
theorem lineDeriv_mulVec (s : ℕ) (B : Matrix (Fin E.size) (Fin E.size) ℝ)
    {u : Rn 1 → Fin E.size → ℝ} (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    lineDeriv E s (fun y => B *ᵥ u y) = fun x => B *ᵥ lineDeriv E s u x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [lineDeriv_succ, ih]
    have e := partialDeriv_comp (Matrix.mulVecLin B).toContinuousLinearMap
      (contMDiff_iff_contDiff.1 (contMDiff_lineDeriv s hu)) (0 : Fin 1)
    rw [lineDeriv_succ]
    exact e

/-- The symbol of higher order vanishes. -/
theorem HasLineSymbol.of_lt {k m : ℕ} {σ : Rn 1 → (Fin E.size → ℝ) → Fin E.size → ℝ}
    {A : FieldOp E} (hA : HasLineSymbol k σ A) (h : k < m) :
    HasLineSymbol m (fun _ _ => 0) A := by
  refine ⟨hA.1.mono h.le, fun x v => ?_⟩
  have e := (hA.1.mono (Nat.le_sub_one_of_lt h)).iteratedCommutator_eq_zero
    (List.replicate m lineCoord) (by rw [List.length_replicate]; omega)
    (fun f hf => by rw [List.eq_of_mem_replicate hf]; exact contMDiff_lineCoord) _
    (contMDiff_const (c := v))
  exact congrFun e x

/-- The point of the line with a coordinate. -/
theorem line_ext {x y : Rn 1} (h : x 0 = y 0) : x = y := by
  ext i
  rwa [Subsingleton.elim i 0]

/-- Partial derivatives on the line in coordinates are iterated derivatives. -/
theorem multiPartial_line (k : ℕ) {u : Rn 1 → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    multiPartial (fun _ => k) (u ∘ (EuclideanSpace.equiv (Fin 1) ℝ).symm) =
      lineDeriv E k u ∘ (EuclideanSpace.equiv (Fin 1) ℝ).symm := by
  set e := EuclideanSpace.equiv (Fin 1) ℝ
  induction k with
  | zero => exact multiPartial_zero _
  | succ k ih =>
    funext z
    have h := multiPartial_single_add isOpen_univ (fun _ : Fin 1 => k) 0
      ((contMDiff_iff_contDiff.1 hu).comp e.symm.contDiff).contDiffOn (Set.mem_univ z)
    rw [show (fun _ : Fin 1 => k) + Pi.single 0 1 = fun _ => k + 1 from
      funext fun i => by rw [Subsingleton.elim i 0]; simp] at h
    have hd : DifferentiableAt ℝ (lineDeriv E k u) (e.symm z) :=
      (contMDiff_iff_contDiff.1 (contMDiff_lineDeriv k hu)).differentiable (by simp) _
    rw [h, ih, lineDeriv_succ]
    show fderiv ℝ (lineDeriv E k u ∘ e.symm) z (coordVector 0) = _
    rw [fderiv_comp _ hd e.symm.differentiableAt, e.symm.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, partialDeriv]
    refine congrArg _ (e.injective ?_)
    rw [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
    funext i
    rw [Subsingleton.elim i 0]
    simp [coordVector, e]

/-- The symbol of a derivative with a coefficient. -/
theorem hasLineSymbol_coefficient (k : ℕ) {c : ℝ → (Fin E.size → ℝ) →L[ℝ] (Fin E.size → ℝ)}
    (hc : ContDiff ℝ ∞ c) : HasLineSymbol k (fun x v => c (x 0) ((k.factorial : ℝ) • v))
      (fun u x => c (x 0) (lineDeriv E k u x) : FieldOp E) := by
  have h := (HasLineSymbol.mulVec (E := E)
    (B := fun x => LinearMap.toMatrix' (c (x 0) : (Fin E.size → ℝ) →ₗ[ℝ] Fin E.size → ℝ))
    fun a b => by
      simp only [LinearMap.toMatrix'_apply]
      exact contMDiff_iff_contDiff.2 ((contDiff_apply ℝ ℝ a).comp ((hc.comp
        (contMDiff_iff_contDiff.1 contMDiff_lineCoord)).clm_apply contDiff_const))).comp
    (hasLineSymbol_lineDeriv k) (zero_add k)
  simpa [LinearMap.toMatrix'_mulVec] using h

/-- **An operator on the line whose leading coefficient is one.** -/
theorem HasLineSymbol.exists_form {m : ℕ} {A : FieldOp E}
    (hA : HasLineSymbol m (fun _ v => (m.factorial : ℝ) • v) A) :
    ∃ c : ℕ → ℝ → (Fin E.size → ℝ) →L[ℝ] (Fin E.size → ℝ), (∀ k < m, ContDiff ℝ ∞ (c k)) ∧
      ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x, A u x = lineDeriv E m u x +
        ∑ k ∈ Finset.range m, c k (x 0) (lineDeriv E k u x) := by
  obtain ⟨a, ha, hform⟩ := hA.1.exists_global_form
  set e := EuclideanSpace.equiv (Fin 1) ℝ
  have hmem : ∀ k, k ≤ m → (fun _ : Fin 1 => k) ∈ multiIndices (Fin 1) m := fun k hk => by
    simpa using hk
  let c : ℕ → ℝ → (Fin E.size → ℝ) →L[ℝ] (Fin E.size → ℝ) := fun k t => a (fun _ => k) fun _ => t
  have hc : ∀ k ≤ m, ContDiff ℝ ∞ (c k) := fun k hk =>
    (ha _ (hmem k hk)).comp (contDiff_pi.2 fun _ => contDiff_id)
  have hsum : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A u =
      ∑ k ∈ Finset.range m, (fun x => c k (x 0) (lineDeriv E k u x)) +
        fun x => c m (x 0) (lineDeriv E m u x) := fun u hu => by
    funext x
    rw [hform u (contMDiff_iff_contDiff.1 hu) x, ← Finset.sum_range_succ
      fun k x => c k (x 0) (lineDeriv E k u x), Finset.sum_apply]
    refine Finset.sum_nbij' (fun α => α 0) (fun k _ => k) (fun α hα => ?_) (fun k hk => ?_)
      (fun α _ => ?_) (fun k _ => rfl) fun α hα => ?_
    · simpa [Nat.lt_succ_iff] using hα
    · exact hmem k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    · exact funext fun i => by rw [Subsingleton.elim i 0]
    · have h1 : α = fun _ => α 0 := funext fun i => by rw [Subsingleton.elim i 0]
      have h2 : e x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      have h3 := congrFun (multiPartial_line (α 0) hu) (e x)
      rw [← h1, Function.comp_apply, e.symm_apply_apply] at h3
      rw [h3]
      show a α (e x) _ = a (fun _ => α 0) (fun _ => x 0) _
      rw [← h1, h2]
  have htop : ∀ (x : Rn 1) v, c m (x 0) v = v := fun x v => by
    have h := (HasLineSymbol.sum (Finset.range m) fun k hk => (hasLineSymbol_coefficient k
      (hc k (Finset.mem_range.1 hk).le)).of_lt (Finset.mem_range.1 hk)).add
        (hasLineSymbol_coefficient m (hc m le_rfl))
    have e := (hA.2 x v).symm.trans ((congrFun (iteratedCommutator_congr hsum
      (List.replicate m lineCoord) (fun f hf => by
        rw [List.eq_of_mem_replicate hf]; exact contMDiff_lineCoord) _ (contMDiff_const (c := v)))
          x).trans (h.2 x v))
    simp only [Finset.sum_const_zero, zero_add, map_smul] at e
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 m.factorial_ne_zero) e).symm
  refine ⟨c, fun k hk => hc k hk.le, fun u hu x => ?_⟩
  rw [hsum u hu, add_comm, Pi.add_apply, htop, Finset.sum_apply]

/-! ### The differential inverted up to lower order -/

variable {Q : FieldOp E} {r : ℤ → ℕ} {m : ℕ}

theorem degreeMatrix_mul_self (q : ℤ) : degreeMatrix E q * degreeMatrix E q = degreeMatrix E q := by
  simp [degreeMatrix, Matrix.diagonal_mul_diagonal]

/-- The operator on one degree sees the fields of that degree alone. -/
theorem lineInverse_congr (q : ℤ) {u v : Rn 1 → Fin E.size → ℝ}
    (h : ∀ y, E.proj y *ᵥ degreeMatrix E q *ᵥ u y = E.proj y *ᵥ degreeMatrix E q *ᵥ v y) :
    lineInverse Q r m q u = lineInverse Q r m q v := by
  have e : (fun y => (degreeMatrix E q * E.proj y) *ᵥ u y) =
      fun y => (degreeMatrix E q * E.proj y) *ᵥ v y := funext fun y => by
    rw [← proj_mul_degreeMatrix, ← Matrix.mulVec_mulVec, h y, Matrix.mulVec_mulVec]
  unfold lineInverse
  rw [e]

/-- The differential has values of the next degree. -/
theorem IsFieldOperator.degreeMatrix_apply (hQ : IsFieldOperator 1 Q) (q : ℤ)
    {u : Rn 1 → Fin E.size → ℝ} (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (y : Rn 1) :
    degreeMatrix E q *ᵥ Q u y = Q.onDegree (q - 1) u y := by
  obtain ⟨k, hk⟩ := hQ.isDiffOp
  have hd := contMDiff_degreeMatrix_mulVec (E := E) (q - 1) hu
  have hsplit : u = (fun y => degreeMatrix E (q - 1) *ᵥ u y) +
      fun y => (u y - degreeMatrix E (q - 1) *ᵥ u y) := funext fun y => by simp
  rw [onDegree_eq]
  funext a
  rw [degreeMatrix_mulVec]
  split_ifs with ha
  · conv_lhs => rw [hsplit, hk.map_add _ _ hd (hu.sub hd)]
    rw [Pi.add_apply, Pi.add_apply, hQ.apply_eq_zero _ (hu.sub hd) a y fun z c hc => ?_, add_zero]
    rw [Pi.sub_apply, degreeMatrix_mulVec, if_pos (by omega), sub_self]
  · refine (hQ.apply_eq_zero _ hd a y fun z c hc => ?_).symm
    rw [degreeMatrix_mulVec, if_neg fun h => ha (by omega)]

section Parametrix

variable (hQ : IsFieldOperator 1 Q)
  (hQQ : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
  (hr : ∀ p, IsDiffOpOfOrder (𝓡 1) (r p) (Q.onDegree p))
  (hinj : ∀ (x : Rn 1) v, E.proj x *ᵥ v = v →
    (rolledSymbol Q r lineCoord x + (rolledSymbol Q r lineCoord x)ᵀ) *ᵥ v = 0 → v = 0)

include hQ hQQ hr hinj

/-- The inverse on degree `q` has values of degree `q - 1`. -/
theorem degreeMatrix_lineInverse (q : ℤ) {u : Rn 1 → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (x : Rn 1) :
    degreeMatrix E (q - 1) *ᵥ lineInverse Q r m q u x = lineInverse Q r m q u x := by
  have hT := symbolInverse_mul_degreeMatrix hQ hQQ hr hinj x (q - 1)
  rw [sub_add_cancel] at hT
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun y => (degreeMatrix E q * E.proj y) *ᵥ u y :=
    (isDiffOpOfOrder_mulVec fun a b => by
      simp only [degreeMatrix, Matrix.diagonal_mul]
      exact contMDiff_const.mul (E.contMDiff_proj a b)).contMDiff_apply u hu
  have e := congrFun (lineDeriv_mulVec (m - r (q - 1)) (degreeMatrix E q) hs) x
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, degreeMatrix_mul_self] at e
  simp only [lineInverse, Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec, ← hT, ← Matrix.mulVec_mulVec, ← e]

/-- The inverse on one degree has values in the fields. -/
theorem proj_lineInverse (q : ℤ) (u : Rn 1 → Fin E.size → ℝ) (x : Rn 1) :
    E.proj x *ᵥ lineInverse Q r m q u x = lineInverse Q r m q u x := by
  simp only [lineInverse, Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec, (symbolInverse_rolledSymbol hQ hQQ hr hinj x).2.1]

/-- The inverses on all degrees form an operator of degree `-1` on the fields. -/
theorem isFieldOperator_lineInverse : IsFieldOperator (-1) fun u =>
    ∑ q ∈ Finset.univ.image E.degree, lineInverse Q r m q u := by
  have hd := fun q => (hasLineSymbol_lineInverse (m := m) hr hinj q).1
  refine ⟨⟨m, (HasLineSymbol.sum _ fun q _ =>
    ⟨(hd q).mono (Nat.sub_le _ _), fun _ _ => rfl⟩).1⟩, fun u hu => ?_, fun u hu => ?_,
    fun u hu a x h => ?_⟩
  · refine Finset.sum_congr rfl fun q _ => lineInverse_congr q fun y => ?_
    simp only [FieldBundle.projectField]
    rw [Matrix.mulVec_mulVec (u y), ← proj_mul_degreeMatrix, ← Matrix.mulVec_mulVec (u y),
      Matrix.mulVec_mulVec _ (E.proj y), E.proj_mul_proj]
  · funext x
    simp only [FieldBundle.projectField, Finset.sum_apply, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun q _ => proj_lineInverse hQ hQQ hr hinj q u x
  · rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [← degreeMatrix_lineInverse hQ hQQ hr hinj q hu x, degreeMatrix_mulVec]
    split_ifs with ha
    · rw [lineInverse_congr q (v := 0) fun y => ?_, (hd q).map_zero]
      · rfl
      · refine congrArg _ (funext fun c => ?_)
        rw [degreeMatrix_mulVec, degreeMatrix_mulVec]
        split_ifs with hc
        exacts [h y c (by omega), rfl]
    · rfl

/-- The Laplacian is the anticommutator with the differential, up to the complement of the
fields. -/
theorem lineLaplacian_apply {u : Rn 1 → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (x : Rn 1) :
    lineLaplacian Q r m u x = Q (∑ q ∈ Finset.univ.image E.degree, lineInverse Q r m q u) x +
      (∑ q ∈ Finset.univ.image E.degree, lineInverse Q r m q (Q u)) x +
        (1 - E.proj x) *ᵥ lineDeriv E m (fun y => (1 - E.proj y) *ᵥ u y) x := by
  obtain ⟨k, hk⟩ := hQ.isDiffOp
  have hs := fun q => (hasLineSymbol_lineInverse (m := m) hr hinj q).1.contMDiff_apply u hu
  rw [hk.map_sum _ fun q _ => hs q, ← Pi.add_apply (∑ q ∈ _, _), ← Finset.sum_add_distrib]
  refine congrArg (fun w : Fin E.size → ℝ => w + _)
    (congrFun (Finset.sum_congr rfl fun q _ => ?_) x)
  congr 1
  · rw [onDegree_eq]
    exact congrArg Q (funext fun y => degreeMatrix_lineInverse hQ hQQ hr hinj q hu y)
  · refine lineInverse_congr q fun y => congrArg _ ?_
    rw [← hQ.degreeMatrix_apply q hu y, Matrix.mulVec_mulVec, degreeMatrix_mul_self]

end Parametrix

theorem mfderiv_lineCoord_ne_zero (x : Rn 1) : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) lineCoord x ≠ 0 := by
  rw [mfderiv_eq_fderiv]
  intro h
  have h1 : fderiv ℝ lineCoord x (EuclideanSpace.single 0 1) = 0 := by
    rw [show fderiv ℝ lineCoord x = 0 from h]
    rfl
  rw [show fderiv ℝ lineCoord x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) from
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).fderiv] at h1
  simp at h1

/-- **An elliptic complex on the line has an operator of degree `-1` whose anticommutator with the
differential is a power of the derivative up to lower order.** -/
theorem IsEllipticComplex.exists_lineLaplacian (hQ : IsEllipticComplex Q) :
    ∃ (m : ℕ) (A : FieldOp E) (c : ℕ → ℝ → (Fin E.size → ℝ) →L[ℝ] (Fin E.size → ℝ)),
      IsFieldOperator (-1) A ∧ (∀ k < m, ContDiff ℝ ∞ (c k)) ∧
      ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x, Q (A u) x + A (Q u) x +
          (1 - E.proj x) *ᵥ lineDeriv E m (fun y => (1 - E.proj y) *ᵥ u y) x =
        lineDeriv E m u x + ∑ k ∈ Finset.range m, c k (x 0) (lineDeriv E k u x) := by
  obtain ⟨h1, hQQ, r, hr, hinj⟩ := isEllipticComplex_iff_injective_rolledSymbol.1 hQ
  have hinj' : ∀ (x : Rn 1) v, E.proj x *ᵥ v = v →
      (rolledSymbol Q r lineCoord x + (rolledSymbol Q r lineCoord x)ᵀ) *ᵥ v = 0 → v = 0 :=
    fun x => hinj x lineCoord contMDiff_lineCoord (mfderiv_lineCoord_ne_zero x)
  let m := (Finset.univ.image E.degree).sup fun q => r (q - 1)
  obtain ⟨c, hc, hform⟩ := (hasLineSymbol_lineLaplacian (m := m) h1 hQQ hr hinj' fun q hq =>
    Finset.le_sup (f := fun q => r (q - 1)) hq).exists_form
  refine ⟨m, _, c, isFieldOperator_lineInverse (m := m) h1 hQQ hr hinj', hc, fun u hu x => ?_⟩
  rw [← hform u hu x, lineLaplacian_apply h1 hQQ hr hinj' hu x]

end BVTheory
