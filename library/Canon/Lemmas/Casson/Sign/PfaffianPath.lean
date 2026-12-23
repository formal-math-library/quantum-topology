import Canon.Lemmas.Casson.Sign.PairSumSkew
import Canon.Lemmas.Casson.Sign.RelatorFormDet
import Canon.Lemmas.SU2Rep.CoordinateRing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The sign of the Pfaffian of the skew matrix on the relation

Along an analytic path of tuples from the trivial one, the pair sum of the skew matrix is a
constant times half the trace of the value of the relator, as both have proportional squares and
are positive at the start. On the relation that half trace is one, so the pair sum is positive.

## Main results

* `Casson.HeegaardSign.pairSum_skewMatrix_pos`
-/

noncomputable section

open Matrix SU2Rep Filter Topology Casson.IsCassonOrientation

namespace Casson.HeegaardSign

variable {g : ℕ}

/-- The slots listed in pairs, at each place the second member of a handle before the first. -/
def pairSlot (g : ℕ) : Fin (g * 3 * 2) ≃ Slot g :=
  finProdFinEquiv.symm.trans ((finProdFinEquiv.symm.prodCongr Fin.revPerm).trans
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

/-- The position of a slot in the list of pairs. -/
theorem val_pairSlot_symm (p : Slot g) :
    ((pairSlot g).symm p : ℕ) = (1 - (p.1.2 : ℕ)) + 2 * ((p.2 : ℕ) + 3 * p.1.1) := by
  obtain ⟨⟨i, c⟩, l⟩ := p
  fin_cases c <;> simp [pairSlot, finProdFinEquiv, Fin.rev]

/-- The pair sum of the skew matrix in the list of pairs. -/
def pfaffian (x : ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ)) : ℝ :=
  ((skewMatrix x).submatrix (pairSlot g) (pairSlot g)).pairSum

/-- The letters of the free group at the trivial tuple. -/
theorem lift_one : FreeGroup.lift (1 : ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ)) = 1 :=
  FreeGroup.ext_hom _ _ fun k => by simp

/-- At the trivial tuple the differential of the relator vanishes. -/
theorem relatorLin_one (ξ : Slot g → ℝ) :
    relatorLin (1 : ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ)) ξ = 0 := by
  have hadd : ∀ v w, tangent 1 ξ (v * w) =
      tangent (1 : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) ξ v + tangent 1 ξ w := fun v w => by
    rw [tangent_mul, lift_one]
    simp
  have hinv : ∀ v,
      tangent 1 ξ v⁻¹ = -tangent (1 : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) ξ v := fun v => by
    rw [eq_neg_iff_add_eq_zero, ← hadd, inv_mul_cancel, tangent_one]
  have hk : ∀ k ≤ g, tangent 1 ξ (commutatorProd (letterA (g := g)) letterB k) = 0 := by
    intro k hk
    induction k with
    | zero => simpa [commutatorProd] using tangent_one 1 ξ
    | succ k ih =>
      rw [show k + 1 = ((⟨k, hk⟩ : Fin g) : ℕ) + 1 from rfl, commutatorProd_letters_succ, hadd,
        hadd, hadd, hadd, hinv, hinv, ih (by omega)]
      abel
  funext t
  rw [relatorLin_apply, relator, hk g le_rfl, map_zero]
  rfl

/-- At the trivial tuple the skew matrix pairs the two members of each handle, with value two. -/
theorem skewMatrix_one_submatrix :
    (skewMatrix (1 : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)).submatrix
        (pairSlot g) (pairSlot g) =
      (2 : ℝ) • symplecticMatrix (g * 3 * 2) := by
  ext a b
  obtain ⟨p, rfl⟩ := (pairSlot g).symm.surjective a
  obtain ⟨q, rfl⟩ := (pairSlot g).symm.surjective b
  simp only [submatrix_apply, Equiv.apply_symm_apply, Matrix.smul_apply, smul_eq_mul]
  have h := dotProduct_skewMatrix (1 : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
    (Pi.single p 1) (Pi.single q 1)
  simp only [single_one_dotProduct, mulVec_single_one, col_apply, relatorLin_one,
    zero_dotProduct, zero_sub] at h
  rw [h]
  have hs : ∀ r s : Slot g, s.1.1 ≠ r.1.1 → Pi.single (M := fun _ => ℝ) r 1 s = 0 := fun r s hrs =>
    Pi.single_eq_of_ne (ne_of_apply_ne (fun p : Slot g => p.1.1) hrs) _
  simp only [symplecticMatrix, of_apply, val_pairSlot_symm]
  have := p.2.isLt
  have := q.2.isLt
  have := p.1.2.isLt
  have := q.1.2.isLt
  rcases eq_or_ne p.1.1 q.1.1 with e | e
  · rw [foxForm_handle 1 (i := p.1.1) (hs p) (e ▸ hs q)]
    obtain ⟨⟨i, c⟩, l⟩ := p
    obtain ⟨⟨j, d⟩, m⟩ := q
    cases e
    simp only [handleBlock, letterRot, Pi.one_apply, adMatrix_one, transpose_one, mul_one,
      sub_self, transpose_zero, sub_zero, neg_zero]
    fin_cases c <;> fin_cases d <;> fin_cases l <;> fin_cases m <;>
      simp [Pi.single_apply, dotProduct, mulVec, fromBlocks, Matrix.one_apply,
        Fintype.sum_sum_type] <;> first | omega | (split_ifs <;> first | rfl | omega)
  · have h0 : foxForm (1 : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
        (Pi.single p 1) (Pi.single q 1) = 0 := by
      rcases lt_or_gt_of_ne e with hlt | hlt
      · have h1 := foxForm_add_swap (1 : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
          (Pi.single p 1)
          (Pi.single q 1)
        rw [foxForm_eq_zero_of_lt 1 hlt (hs q) (hs p), relatorLin_one, relatorLin_one] at h1
        simpa using h1
      · exact foxForm_eq_zero_of_lt 1 hlt (hs p) (hs q)
    have hval : (p.1.1 : ℕ) ≠ q.1.1 := fun h => e (Fin.ext h)
    rw [h0, if_neg (by omega), if_neg (by omega), mul_zero, neg_zero]

/-- The cup product of two tangents depends polynomially on the representation. -/
theorem cupForm_mem_coordinateRing {ι : Type*} (U V : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (z y : FreeGroup ι) :
    (fun ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ =>
      cupForm ρ (freeCocycle ρ U) (freeCocycle ρ V) z y) ∈ coordinateRing (FreeGroup ι) := by
  have hM := (isPolyMat_freeCocycle (MonoidHom.id (FreeGroup ι)) U z).mul
    (((isPolyMat_apply z).mul (isPolyMat_freeCocycle (MonoidHom.id (FreeGroup ι)) V y)).mul
      (isPolyMat_apply z⁻¹))
  convert Subalgebra.neg_mem _ (Subalgebra.add_mem _ (hM 0 0).1 (hM 1 1).1) using 1
  funext ρ
  simp [cupForm, trace_fin_two]

/-- The skew matrix depends polynomially on the representation. -/
theorem skewMatrix_mem_coordinateRing (p q : Slot g) :
    (fun ρ : FreeGroup (Fin g × Fin 2) →* specialUnitaryGroup (Fin 2) ℂ =>
      skewMatrix (fun k => ρ (FreeGroup.of k)) p q) ∈ coordinateRing _ := by
  set U := su2Family (Fin g × Fin 2) (Pi.single p 1) with hU
  set V := su2Family (Fin g × Fin 2) (Pi.single q 1) with hV
  have key : ∀ ρ : FreeGroup (Fin g × Fin 2) →* specialUnitaryGroup (Fin 2) ℂ,
      skewMatrix (fun k => ρ (FreeGroup.of k)) p q =
        (∑ t : Fin 3, su2CoordLin t (freeCocycle ρ U (relator g)) *
          su2CoordLin t (freeCocycle ρ V (relator g))) -
          goldmanForm letterA letterB ρ (freeCocycle ρ U) (freeCocycle ρ V) := by
    intro ρ
    have hl : FreeGroup.lift (fun k => ρ (FreeGroup.of k)) = ρ :=
      FreeGroup.ext_hom _ _ fun k => by simp
    have h := dotProduct_skewMatrix (fun k => ρ (FreeGroup.of k)) (Pi.single p 1) (Pi.single q 1)
    simp only [single_one_dotProduct, mulVec_single_one, col_apply] at h
    simp only [h, dotProduct, relatorLin_apply, foxForm_apply, tangent, hl, hU, hV]
  simp only [key]
  have hc : ∀ (W : Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (t : Fin 3),
      (fun ρ : FreeGroup (Fin g × Fin 2) →* specialUnitaryGroup (Fin 2) ℂ =>
        su2CoordLin t (freeCocycle ρ W (relator g))) ∈ coordinateRing _ := fun W t =>
    (isPolyMat_freeCocycle (MonoidHom.id _) W (relator g)).su2CoordLin_mem t
  convert Subalgebra.sub_mem _
    (Subalgebra.sum_mem _ (t := Finset.univ) fun t _ => Subalgebra.mul_mem _ (hc U t) (hc V t))
    (Subalgebra.sum_mem _ (t := (Finset.univ : Finset (Fin g))) fun i _ =>
      Subalgebra.sub_mem _ (Subalgebra.add_mem _ (Subalgebra.sub_mem _
        (cupForm_mem_coordinateRing U V (commutatorProd letterA letterB i) (letterA i))
        (cupForm_mem_coordinateRing U V
          (commutatorProd letterA letterB i * letterA i * letterB i * (letterA i)⁻¹) (letterA i)))
        (cupForm_mem_coordinateRing U V (commutatorProd letterA letterB i * letterA i) (letterB i)))
        (cupForm_mem_coordinateRing U V (commutatorProd letterA letterB i *
          (letterA i * letterB i * (letterA i)⁻¹ * (letterB i)⁻¹)) (letterB i))) using 1
  funext ρ
  simp [goldmanForm]

/-- The pair sum depends polynomially on the representation. -/
theorem pfaffian_mem_coordinateRing :
    (fun ρ : FreeGroup (Fin g × Fin 2) →* specialUnitaryGroup (Fin 2) ℂ =>
      pfaffian fun k => ρ (FreeGroup.of k)) ∈ coordinateRing _ := by
  convert Subalgebra.sum_mem _ (t := (Finset.univ : Finset (Equiv.Perm (Fin (g * 3 * 2)))))
    fun σ _ => Subalgebra.mul_mem _
      (Subalgebra.algebraMap_mem (coordinateRing (FreeGroup (Fin g × Fin 2)))
        ((Equiv.Perm.sign σ : ℤ) : ℝ))
      (Subalgebra.prod_mem _ (t := (Finset.univ : Finset (Fin (g * 3 * 2 / 2)))) fun i _ =>
        skewMatrix_mem_coordinateRing (pairSlot g (σ ⟨2 * i, by omega⟩))
          (pairSlot g (σ ⟨2 * i + 1, by omega⟩))) using 1
  funext ρ
  simp [pfaffian, pairSum]

/-- The angle and the axis of an element of `SU(2)`. -/
theorem exists_angle (k : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ (θ : ℝ) (a : Fin 3 → ℝ), a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 ∧
      k.1 0 0 = (Real.cos θ : ℂ) + (Real.sin θ * a 0 : ℝ) * Complex.I ∧
      k.1 0 1 = (Real.sin θ * a 1 : ℝ) + (Real.sin θ * a 2 : ℝ) * Complex.I := by
  obtain ⟨-, -, hn⟩ := su2_normal_form k
  simp only [Complex.normSq_apply] at hn
  set w := (k.1 0 0).re with hw
  have h1 : -1 ≤ w := by nlinarith
  have h2 : w ≤ 1 := by nlinarith
  set r := Real.sqrt (1 - w ^ 2) with hr
  have hr2 : r ^ 2 = 1 - w ^ 2 := Real.sq_sqrt (by nlinarith)
  refine ⟨Real.arccos w, if r = 0 then ![1, 0, 0] else
    ![(k.1 0 0).im / r, (k.1 0 1).re / r, (k.1 0 1).im / r], ?_⟩
  rw [Real.cos_arccos h1 h2, Real.sin_arccos, ← hr]
  split_ifs with h
  · rw [h] at hr2
    have e1 : (k.1 0 0).im = 0 := by nlinarith
    have e2 : (k.1 0 1).re = 0 := by nlinarith
    have e3 : (k.1 0 1).im = 0 := by nlinarith
    refine ⟨by simp, ?_, ?_⟩ <;> apply Complex.ext <;> simp [h, e1, e2, e3, hw]
  · refine ⟨?_, ?_, ?_⟩
    · simp
      field_simp
      nlinarith
    · apply Complex.ext <;> simp [hw, mul_div_cancel₀ _ h]
    · apply Complex.ext <;> simp [mul_div_cancel₀ _ h]

/-- A polynomial function of the representation is analytic along a family of tuples whose first
rows are analytic. -/
theorem analyticAt_of_mem_coordinateRing {ι : Type*}
    (c : ℝ → (ι → specialUnitaryGroup (Fin 2) ℂ)) (s : ℝ)
    (hc : ∀ k, AnalyticAt ℝ (fun t => (c t k).1 0 0) s ∧ AnalyticAt ℝ (fun t => (c t k).1 0 1) s)
    {f : (FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ) → ℝ}
    (hf : f ∈ coordinateRing (FreeGroup ι)) :
    AnalyticAt ℝ (fun t => f (FreeGroup.lift (c t))) s := by
  have hstar : ∀ {u : ℝ → ℂ}, AnalyticAt ℝ u s → AnalyticAt ℝ (fun t => star (u t)) s :=
    fun hu => (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hu
  have hrow : ∀ (w : FreeGroup ι) (i j : Fin 2),
      AnalyticAt ℝ (fun t => (FreeGroup.lift (c t) w).1 i j) s := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 =>
      intro i j
      simp only [map_one]
      exact analyticAt_const
    | of k =>
      intro i j
      simp only [FreeGroup.lift_apply_of]
      fin_cases i <;> fin_cases j
      · exact (hc k).1
      · exact (hc k).2
      · refine (hstar (hc k).2).neg.congr (Eventually.of_forall fun t => ?_)
        exact (su2_normal_form (c t k)).2.1.symm
      · refine (hstar (hc k).1).congr (Eventually.of_forall fun t => ?_)
        exact (su2_normal_form (c t k)).1.symm
    | inv_of k ih =>
      intro i j
      simp only [map_inv, coe_inv, star_apply]
      exact hstar (ih j i)
    | mul v w hv hw =>
      intro i j
      simp only [map_mul, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hv i 0).mul (hw 0 j)).add ((hv i 1).mul (hw 1 j))
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨w, i, j, rfl | rfl⟩ := hf
    · exact (Complex.reCLM.analyticAt _).comp (hrow w i j)
    · exact (Complex.imCLM.analyticAt _).comp (hrow w i j)
  | algebraMap r => exact analyticAt_const
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

/-- An analytic path of tuples from the trivial one. -/
theorem exists_path (x : ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ)) :
    ∃ c : ℝ → ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ), c 0 = 1 ∧ c 1 = x ∧ ∀ s k,
      AnalyticAt ℝ (fun t => (c t k).1 0 0) s ∧ AnalyticAt ℝ (fun t => (c t k).1 0 1) s := by
  choose θ a ha h00 h01 using fun k => exists_angle (x k)
  refine ⟨fun t k => su2Mk ((Real.cos (t * θ k) : ℂ) + (Real.sin (t * θ k) * a k 0 : ℝ) * Complex.I)
    ((Real.sin (t * θ k) * a k 1 : ℝ) + (Real.sin (t * θ k) * a k 2 : ℝ) * Complex.I) ?_,
    ?_, ?_, ?_⟩
  · rw [← Complex.ofReal_add, Complex.ofReal_eq_one]
    simp [Complex.normSq_apply, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_mul]
    have := ha k
    linear_combination Real.sin (t * θ k) ^ 2 * this + Real.sin_sq_add_cos_sq (t * θ k)
  · funext k
    refine su2_ext ?_ ?_ <;> simp [su2Mk]
  · funext k
    refine su2_ext ?_ ?_ <;> simp [su2Mk, h00, h01]
  · intro s k
    have hlin : AnalyticAt ℝ (fun t : ℝ => t * θ k) s := analyticAt_id.mul analyticAt_const
    have hcos := Real.analyticAt_cos.comp hlin
    have hsin := Real.analyticAt_sin.comp hlin
    have hof : ∀ {u : ℝ → ℝ}, AnalyticAt ℝ u s → AnalyticAt ℝ (fun t => (u t : ℂ)) s :=
      fun hu => (Complex.ofRealCLM.analyticAt _).comp hu
    exact ⟨(hof hcos).add ((hof (hsin.mul analyticAt_const)).mul analyticAt_const),
      (hof (hsin.mul analyticAt_const)).add
        ((hof (hsin.mul analyticAt_const)).mul analyticAt_const)⟩

/-- On the relation the pair sum of the skew matrix is positive. -/
theorem pairSum_skewMatrix_pos {x : ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ)}
    (hx : FreeGroup.lift x (relator g) = 1) : 0 < pfaffian x := by
  obtain ⟨c, hc0, hc1, hc⟩ := exists_path x
  have hn : Even (g * 3 * 2) := even_two.mul_left _
  set u : ℝ → ℝ := fun s => pfaffian (c s) with hu
  set t : ℝ → ℝ := fun s => ((FreeGroup.lift (c s) (relator g)).1 0 0).re with ht
  have hua : AnalyticOnNhd ℝ u Set.univ := fun s _ => by
    simpa [hu] using
      analyticAt_of_mem_coordinateRing c s (fun k => hc s k) pfaffian_mem_coordinateRing
  have hta : AnalyticOnNhd ℝ t Set.univ := fun s _ =>
    analyticAt_of_mem_coordinateRing c s (fun k => hc s k)
      (re_mem_coordinateRing (relator g) 0 0)
  set P₀ := pfaffian (1 : ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ)) with hP₀
  have hP₀pos : 0 < P₀ := by
    rw [hP₀, pfaffian, skewMatrix_one_submatrix, pairSum_smul]
    exact mul_pos (pow_pos two_pos _) (pairSum_symplecticMatrix_pos hn)
  have ht0 : t 0 = 1 := by simp [ht, hc0, lift_one]
  have hu0 : u 0 = P₀ := by simp [hu, hc0, hP₀]
  have hskew : ∀ y : ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ),
      ((skewMatrix y).submatrix (pairSlot g) (pairSlot g))ᵀ =
        -(skewMatrix y).submatrix (pairSlot g) (pairSlot g) := fun y => by
    rw [transpose_submatrix, transpose_skewMatrix]
    rfl
  have hev : u =ᶠ[𝓝 0] fun s => P₀ * t s := by
    have h1 : ∀ᶠ s in 𝓝 0, 0 < t s :=
      (hta 0 trivial).continuousAt.eventually (lt_mem_nhds (ht0 ▸ one_pos))
    have h2 : ∀ᶠ s in 𝓝 0, 0 < u s :=
      (hua 0 trivial).continuousAt.eventually (lt_mem_nhds (hu0 ▸ hP₀pos))
    filter_upwards [h1, h2] with s hts hus
    have hd : ∀ y, ((skewMatrix y).submatrix (pairSlot g) (pairSlot g)).det =
        64 ^ g * ((FreeGroup.lift y (relator g)).1 0 0).re ^ 2 := fun y => by
      rw [det_submatrix_equiv_self, det_skewMatrix]
    have hd1 : ((skewMatrix (1 : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)).submatrix
        (pairSlot g)
        (pairSlot g)).det = 64 ^ g := by
      rw [hd, lift_one]
      simp
    have h := pairSum_sq_mul_det hn (hskew (c s)) (hskew 1)
      (by rw [hd]; exact mul_ne_zero (by positivity) (pow_ne_zero _ hts.ne'))
      (by rw [hd1]; positivity)
    rw [hd1, hd] at h
    change u s ^ 2 * 64 ^ g = P₀ ^ 2 * (64 ^ g * t s ^ 2) at h
    have h' : u s ^ 2 = (P₀ * t s) ^ 2 := by
      rw [mul_pow]
      exact mul_right_cancel₀ (pow_ne_zero g (show (64 : ℝ) ≠ 0 by norm_num)) (h.trans (by ring))
    exact (sq_eq_sq₀ hus.le (mul_pos hP₀pos hts).le).1 h'
  have hg : AnalyticOnNhd ℝ (fun s => P₀ * t s) Set.univ := fun s hs =>
    analyticAt_const.mul (hta s hs)
  have h := congrFun (hua.eq_of_eventuallyEq hg hev) 1
  have hu1 : u 1 = pfaffian x := by simp [hu, hc1]
  rw [← hu1, h]
  simpa [ht, hc1, hx] using hP₀pos

end Casson.HeegaardSign

end
