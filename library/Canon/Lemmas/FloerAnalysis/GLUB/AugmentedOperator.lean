import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Patching bounded inverses

In gluing, the operator at a long glued configuration is inverted by patching the inverses at the
pieces.  The operator at each piece is made square by adding one functional for each direction of
its kernel, so the patched operator is a two-sided approximate inverse and no kernel has to be
followed along the gluing parameter.

## Main statements

* `FloerAnalysis.GLUB.exists_inverse_of_norm_comp_sub_id`: an operator with a two-sided approximate
  inverse is invertible, with a bound on the inverse.
* `FloerAnalysis.GLUB.exists_inverse_of_patching`: an operator that almost commutes with the insertions
  and restrictions of finitely many invertible operators is invertible, uniformly.
* `FloerAnalysis.GLUB.exists_inverse_of_augmented_patching`: the same for operators augmented on
  each piece by a map to a complete space.
-/

namespace FloerAnalysis.GLUB

open ContinuousLinearMap

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An operator `A` between Banach spaces with an approximate inverse `P` on both sides is a
linear homeomorphism, and `‖w‖ ≤ 2 ‖P‖ ‖A w‖`. -/
theorem exists_inverse_of_norm_comp_sub_id [CompleteSpace W] [CompleteSpace E]
    (A : W →L[ℝ] E) (P : E →L[ℝ] W)
    (hl : ‖P.comp A - ContinuousLinearMap.id ℝ W‖ ≤ 1 / 2)
    (hr : ‖A.comp P - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ∃ e : W ≃L[ℝ] E, (e : W →L[ℝ] E) = A ∧ ‖(e.symm : E →L[ℝ] W)‖ ≤ 2 * ‖P‖ := by
  have hbound : ∀ w, ‖w‖ ≤ 2 * ‖P‖ * ‖A w‖ := by
    intro w
    have h1 : ‖P (A w) - w‖ ≤ 1 / 2 * ‖w‖ := by
      simpa using (P.comp A - ContinuousLinearMap.id ℝ W).le_of_opNorm_le hl w
    have h2 := norm_sub_norm_le w (P (A w))
    rw [norm_sub_rev] at h2
    nlinarith [P.le_opNorm (A w), norm_nonneg (A w)]
  have hinj : LinearMap.ker (A : W →ₗ[ℝ] E) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
    have hw' : A w = 0 := hw
    have := hbound w
    rw [hw', norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  obtain ⟨u, hu⟩ : IsUnit (A.comp P) := by
    have h : ‖ContinuousLinearMap.id ℝ E - A.comp P‖ < 1 := by
      rw [norm_sub_rev]; exact hr.trans_lt (by norm_num)
    have := isUnit_one_sub_of_norm_lt_one (x := ContinuousLinearMap.id ℝ E - A.comp P) h
    simpa [ContinuousLinearMap.one_def] using this
  have hsurj : LinearMap.range (A : W →ₗ[ℝ] E) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ⟨P ((↑u⁻¹ : E →L[ℝ] E) y), ?_⟩
    have := congrArg (fun f : E →L[ℝ] E => f y) u.mul_inv
    simpa [hu] using this
  refine ⟨ContinuousLinearEquiv.ofBijective A hinj hsurj, ?_, ?_⟩
  · exact ContinuousLinearMap.ext fun w => rfl
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    refine (hbound _).trans_eq ?_
    congr 2
    exact (ContinuousLinearEquiv.ofBijective A hinj hsurj).apply_symm_apply y

private theorem norm_sum_le_card {V ι : Type*} [NormedAddCommGroup V] [Fintype ι] {f : ι → V}
    {b : ℝ} (hf : ∀ i, ‖f i‖ ≤ b) : ‖∑ i, f i‖ ≤ Fintype.card ι * b := by
  simpa [nsmul_eq_mul] using norm_sum_le_of_le Finset.univ fun i _ => hf i

/-- Patching: finitely many invertible operators `a i : X i → Y i` have insertions and
restrictions into the spaces of `A : W → E` that are partitions of unity and intertwine `A` with
the `a i` up to `ε`.  For small `ε` the operator `A` is invertible with a bound that depends only
on the bounds of the pieces. -/
theorem exists_inverse_of_patching [CompleteSpace W] [CompleteSpace E] {ι : Type*} [Fintype ι]
    {X Y : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (A : W →L[ℝ] E) (a : ∀ i, X i ≃L[ℝ] Y i)
    (insW : ∀ i, X i →L[ℝ] W) (resW : ∀ i, W →L[ℝ] X i)
    (insE : ∀ i, Y i →L[ℝ] E) (resE : ∀ i, E →L[ℝ] Y i) {c M ε : ℝ} (hc : 0 ≤ c)
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hW : ∀ w, ∑ i, insW i (resW i w) = w) (hE : ∀ y, ∑ i, insE i (resE i y) = y)
    (ha : ∀ i, ‖((a i).symm : Y i →L[ℝ] X i)‖ ≤ M)
    (hiW : ∀ i, ‖insW i‖ ≤ c) (hrE : ∀ i, ‖resE i‖ ≤ c)
    (hins : ∀ i x, ‖A (insW i x) - insE i (a i x)‖ ≤ ε * ‖x‖)
    (hres : ∀ i w, ‖resE i (A w) - a i (resW i w)‖ ≤ ε * ‖w‖)
    (hsmall : Fintype.card ι * c * M * ε ≤ 1 / 2) :
    ∃ e : W ≃L[ℝ] E, (e : W →L[ℝ] E) = A ∧
      ‖(e.symm : E →L[ℝ] W)‖ ≤ 2 * Fintype.card ι * c * c * M := by
  set P : E →L[ℝ] W :=
    ∑ i, (insW i).comp (((a i).symm : Y i →L[ℝ] X i).comp (resE i)) with hP
  have hPapply : ∀ y, P y = ∑ i, insW i ((a i).symm (resE i y)) := fun y => by
    simp [hP, sum_apply]
  have hl : ‖P.comp A - ContinuousLinearMap.id ℝ W‖ ≤ 1 / 2 := by
    refine opNorm_le_bound _ (by norm_num) fun w => ?_
    calc ‖(P.comp A - ContinuousLinearMap.id ℝ W) w‖
        = ‖∑ i, insW i ((a i).symm (resE i (A w) - a i (resW i w)))‖ := by
          simp [hPapply, map_sub, Finset.sum_sub_distrib, hW]
      _ ≤ Fintype.card ι * (c * (M * (ε * ‖w‖))) := norm_sum_le_card fun i =>
          ((insW i).le_of_opNorm_le (hiW i) _).trans <| mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_of_opNorm_le _ (ha i) _).trans
              (mul_le_mul_of_nonneg_left (hres i w) hM)) hc
      _ = Fintype.card ι * c * M * ε * ‖w‖ := by ring
      _ ≤ 1 / 2 * ‖w‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg w)
  have hr : ‖A.comp P - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
    refine opNorm_le_bound _ (by norm_num) fun y => ?_
    calc ‖(A.comp P - ContinuousLinearMap.id ℝ E) y‖
        = ‖∑ i, (A (insW i ((a i).symm (resE i y))) -
            insE i (a i ((a i).symm (resE i y))))‖ := by
          simp [hPapply, map_sum, Finset.sum_sub_distrib, hE]
      _ ≤ Fintype.card ι * (ε * (M * (c * ‖y‖))) := norm_sum_le_card fun i =>
          (hins i _).trans <| mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_of_opNorm_le _ (ha i) _).trans
              (mul_le_mul_of_nonneg_left ((resE i).le_of_opNorm_le (hrE i) _) hM)) hε
      _ = Fintype.card ι * c * M * ε * ‖y‖ := by ring
      _ ≤ 1 / 2 * ‖y‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg y)
  obtain ⟨e, he, heb⟩ := exists_inverse_of_norm_comp_sub_id A P hl hr
  refine ⟨e, he, heb.trans ?_⟩
  have hPn : ‖P‖ ≤ Fintype.card ι * c * c * M := by
    refine opNorm_le_bound _ (by positivity) fun y => ?_
    rw [hPapply]
    calc _ ≤ Fintype.card ι * (c * (M * (c * ‖y‖))) := norm_sum_le_card fun i =>
          ((insW i).le_of_opNorm_le (hiW i) _).trans <| mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.le_of_opNorm_le _ (ha i) _).trans
              (mul_le_mul_of_nonneg_left ((resE i).le_of_opNorm_le (hrE i) _) hM)) hc
      _ = Fintype.card ι * c * c * M * ‖y‖ := by ring
  linarith

/-- Patching of augmented operators: each piece carries a Fredholm operator `d i` made square by
a map `l i` to a complete space, for example one functional, and on the glued space the map `L i`
sees only the piece `i`.  Then `w ↦ (D w, (L i w)_i)` is invertible, with a bound uniform in the
gluing. -/
theorem exists_inverse_of_augmented_patching {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y] {ι : Type*} [Fintype ι]
    {X Z G : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]
    (D : W →L[ℝ] Y) (L : ∀ i, W →L[ℝ] G i) (d : ∀ i, X i →L[ℝ] Z i) (l : ∀ i, X i →L[ℝ] G i)
    (a : ∀ i, X i ≃L[ℝ] Z i × G i) (hal : ∀ i x, a i x = (d i x, l i x))
    (insW : ∀ i, X i →L[ℝ] W) (resW : ∀ i, W →L[ℝ] X i)
    (insY : ∀ i, Z i →L[ℝ] Y) (resY : ∀ i, Y →L[ℝ] Z i) {c M ε : ℝ} (hc : 1 ≤ c)
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hW : ∀ w, ∑ i, insW i (resW i w) = w) (hY : ∀ y, ∑ i, insY i (resY i y) = y)
    (ha : ∀ i, ‖((a i).symm : Z i × G i →L[ℝ] X i)‖ ≤ M)
    (hiW : ∀ i, ‖insW i‖ ≤ c) (hrY : ∀ i, ‖resY i‖ ≤ c)
    (hins : ∀ i x, ‖D (insW i x) - insY i (d i x)‖ ≤ ε * ‖x‖)
    (hres : ∀ i w, ‖resY i (D w) - d i (resW i w)‖ ≤ ε * ‖w‖)
    (hLins : ∀ i x, L i (insW i x) = l i x) (hLne : ∀ i j x, i ≠ j → L j (insW i x) = 0)
    (hLres : ∀ i w, l i (resW i w) = L i w)
    (hsmall : Fintype.card ι * c * M * ε ≤ 1 / 2) :
    ∃ e : W ≃L[ℝ] Y × (∀ i, G i), (∀ w, e w = (D w, fun i => L i w)) ∧
      ‖(e.symm : Y × (∀ i, G i) →L[ℝ] W)‖ ≤ 2 * Fintype.card ι * c * c * M := by
  classical
  set A : W →L[ℝ] Y × (∀ i, G i) := D.prod (ContinuousLinearMap.pi L)
  let insE : ∀ i, Z i × G i →L[ℝ] Y × (∀ i, G i) := fun i =>
    (insY i).prodMap (ContinuousLinearMap.single ℝ G i)
  let resE : ∀ i, Y × (∀ i, G i) →L[ℝ] Z i × G i := fun i =>
    (resY i).prodMap (ContinuousLinearMap.proj i)
  have hE : ∀ y, ∑ i, insE i (resE i y) = y := fun y => by
    simp only [insE, resE, ContinuousLinearMap.coe_prodMap', Prod.map, Prod.ext_iff,
      Prod.fst_sum, Prod.snd_sum]
    exact ⟨hY _, Finset.univ_sum_single y.2⟩
  have hrE : ∀ i, ‖resE i‖ ≤ c := fun i => by
    refine opNorm_le_bound _ (zero_le_one.trans hc) fun y => ?_
    simp only [resE, ContinuousLinearMap.coe_prodMap', Prod.map, Prod.norm_def,
      ContinuousLinearMap.proj_apply, sup_le_iff]
    exact ⟨((resY i).le_of_opNorm_le (hrY i) _).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hc)),
      (norm_le_pi_norm y.2 i).trans ((le_max_right _ _).trans
        (le_mul_of_one_le_left (by positivity) hc))⟩
  have hinsE : ∀ i x, ‖A (insW i x) - insE i (a i x)‖ ≤ ε * ‖x‖ := fun i x => by
    have : (fun j => L j (insW i x)) = Pi.single i (l i x) := by
      funext j
      rcases eq_or_ne i j with rfl | h
      · simp [hLins]
      · simp [hLne i j x h, h.symm]
    simpa [A, insE, hal, Prod.norm_def, this, ContinuousLinearMap.coe_pi'] using hins i x
  have hresE : ∀ i w, ‖resE i (A w) - a i (resW i w)‖ ≤ ε * ‖w‖ := fun i w => by
    simpa [A, resE, hal, Prod.norm_def, hLres] using hres i w
  obtain ⟨e, he, heb⟩ := exists_inverse_of_patching A a insW resW insE resE
    (zero_le_one.trans hc) hM hε hW hE ha hiW hrE hinsE hresE hsmall
  exact ⟨e, fun w => by simpa [A] using! congrArg (fun f => f w) he, heb⟩

end FloerAnalysis.GLUB
