/-
Stokes' formula on the affine simplex of dimension three.
-/
import Canon.Lemmas.Analysis.AffineSimplex
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stokes' formula on the simplex of dimension three

For a smooth two-form `ω` near the simplex of `ℝ³` with vertices the origin and the coordinate
unit vectors, the integral of `dω` over the simplex is the alternating sum of the integrals of
`ω` over the four faces, each parametrised by the simplex of `ℝ²` with its vertices in order.
The proof is the fundamental theorem of calculus along each coordinate.

## Main definitions

* `AffineSimplex.faceMap`: the affine parametrisations of the four faces.

## Main results

* `AffineSimplex.setIntegral_extDeriv_three`: Stokes' formula.
-/

open MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace AffineSimplex

/-- The affine simplex of dimension `k` as a set, written out. -/
abbrev simplexSet (k : ℕ) : Set (Fin k → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

/-- The parametrisations of the faces of the simplex of dimension three by that of dimension two:
for `i = 0` the slanted face, for `i = j + 1` the face where the coordinate `j` is `0`. -/
def faceMap (i : Fin 4) (a : Fin 2 → ℝ) : Fin 3 → ℝ :=
  Fin.cases (motive := fun _ => Fin 3 → ℝ) (Fin.cons (1 - ∑ l, a l) a)
    (fun j => j.insertNth 0 a) i

/-- The point with coordinate `t` inserted in place `j` lies in the simplex exactly when `a` does
and `t` is between `0` and what is left. -/
theorem insertNth_mem_iff (j : Fin 3) (t : ℝ) (a : Fin 2 → ℝ) :
    j.insertNth t a ∈ simplexSet 3 ↔ a ∈ simplexSet 2 ∧ t ∈ Icc 0 (1 - ∑ l, a l) := by
  simp only [mem_ofPred_eq, mem_Icc, Fin.sum_univ_succAbove _ j, Fin.forall_iff_succAbove j,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h2, by linarith⟩, h1, by linarith⟩
  · rintro ⟨⟨h1, -⟩, h3, h4⟩
    exact ⟨⟨h3, h1⟩, by linarith⟩

/-- Integration over the simplex of dimension three, one coordinate first. -/
theorem setIntegral_three_eq (j : Fin 3) {F : (Fin 3 → ℝ) → ℝ} (hF : ContinuousOn F (simplexSet 3))
    :
    ∫ y in simplexSet 3, F y = ∫ a in simplexSet 2, ∫ t in (0 : ℝ)..(1 - ∑ l, a l), F
        (j.insertNth t a) := by
  have hint : Integrable ((simplexSet 3).indicator F) :=
    (hF.integrableOn_compact (isCompact 3)).integrable_indicator (isClosed 3).measurableSet
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j).symm
  have hint' : Integrable (fun q : ℝ × (Fin 2 → ℝ) =>
      (simplexSet 3).indicator F (j.insertNth q.1 q.2)) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hint
  have h0 : ∫ y, (simplexSet 3).indicator F y =
      ∫ q : ℝ × (Fin 2 → ℝ), (simplexSet 3).indicator F (j.insertNth q.1 q.2) :=
    (hmp.integral_comp' (fun y => (simplexSet 3).indicator F y)).symm
  rw [← integral_indicator (isClosed 3).measurableSet, h0]
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint',
    ← integral_indicator (isClosed 2).measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ simplexSet 2
  · have hle : (0 : ℝ) ≤ 1 - ∑ l, a l := by linarith [ha.2]
    have e : (fun t => (simplexSet 3).indicator F (j.insertNth t a)) =
        (Icc 0 (1 - ∑ l, a l)).indicator fun t => F (j.insertNth t a) := by
      funext t
      by_cases ht : t ∈ Icc 0 (1 - ∑ l, a l)
      · rw [indicator_of_mem ht, indicator_of_mem ((insertNth_mem_iff j t a).2 ⟨ha, ht⟩)]
      · rw [indicator_of_notMem ht,
          indicator_of_notMem fun h => ht ((insertNth_mem_iff j t a).1 h).2]
    rw [indicator_of_mem ha]
    simp only [e]
    rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hle,
      integral_Icc_eq_integral_Ioc]
  · rw [indicator_of_notMem ha]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
    exact indicator_of_notMem (fun h => ha ((insertNth_mem_iff j t a).1 h).1) _

/-- A map of the plane that is an affine involution of the simplex of dimension two preserves
integrals over it. -/
theorem setIntegral_two_comp {T : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hT : ∀ a, HasFDerivAt T L a) (hdet : |L.det| = 1)
    (hinj : InjOn T (simplexSet 2)) (himage : T '' simplexSet 2 = simplexSet 2)
        (F : (Fin 2 → ℝ) → ℝ) :
    ∫ a in simplexSet 2, F (T a) = ∫ a in simplexSet 2, F a := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume (isClosed 2).measurableSet
    (fun x _ => (hT x).hasFDerivWithinAt) hinj F
  rw [himage] at h
  simp only [hdet, one_smul] at h
  exact h.symm

/-- The affine involution `(a, b) ↦ (1 - a - b, b)` of the simplex of dimension two preserves
integrals over it. -/
theorem setIntegral_two_reflect (F : (Fin 2 → ℝ) → ℝ) :
    ∫ a in simplexSet 2, F ![1 - a 0 - a 1, a 1] = ∫ a in simplexSet 2, F a := by
  let T : (Fin 2 → ℝ) → Fin 2 → ℝ := fun a => ![1 - a 0 - a 1, a 1]
  let L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ := LinearMap.toContinuousLinearMap
    (Matrix.toLin' !![(-1 : ℝ), -1; 0, 1])
  have hL : T = fun a => ![1, 0] + L a := by
    funext a i
    fin_cases i <;> simp [T, L, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  have hi : ∀ a, T (T a) = a := fun a => by
    funext i
    fin_cases i
    · show 1 - (1 - a 0 - a 1) - a 1 = a 0
      ring
    · rfl
  have hm : MapsTo T (simplexSet 2) (simplexSet 2) := fun a ha => by
    obtain ⟨h1, h2⟩ := ha
    have := h1 0
    have := h1 1
    simp only [Fin.sum_univ_two] at h2
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [T] <;> linarith
    · simp [T, Fin.sum_univ_two]
      linarith
  exact setIntegral_two_comp (T := T) (L := L)
    (fun a => by rw [hL]; exact L.hasFDerivAt.const_add _)
    (by simp [L, LinearMap.det_toLin', Matrix.det_fin_two])
    (fun a _ b _ hab => by rw [← hi a, hab, hi b])
    (Subset.antisymm hm.image_subset fun a ha => ⟨T a, hm ha, hi a⟩) F

/-- The affine rotation `(a, b) ↦ (b, 1 - a - b)` of the simplex of dimension two preserves
integrals over it. -/
theorem setIntegral_two_rotate (F : (Fin 2 → ℝ) → ℝ) :
    ∫ a in simplexSet 2, F ![a 1, 1 - a 0 - a 1] = ∫ a in simplexSet 2, F a := by
  let T : (Fin 2 → ℝ) → Fin 2 → ℝ := fun a => ![a 1, 1 - a 0 - a 1]
  let T' : (Fin 2 → ℝ) → Fin 2 → ℝ := fun a => ![1 - a 0 - a 1, a 0]
  let L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ := LinearMap.toContinuousLinearMap
    (Matrix.toLin' !![(0 : ℝ), 1; -1, -1])
  have hL : T = fun a => ![0, 1] + L a := by
    funext a i
    fin_cases i <;> simp [T, L, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  have hi : ∀ a, T' (T a) = a := fun a => by
    funext i
    fin_cases i
    · show 1 - a 1 - (1 - a 0 - a 1) = a 0
      ring
    · rfl
  have hi' : ∀ a, T (T' a) = a := fun a => by
    funext i
    fin_cases i
    · rfl
    · show 1 - (1 - a 0 - a 1) - a 0 = a 1
      ring
  have hm : MapsTo T (simplexSet 2) (simplexSet 2) := fun a ha => by
    obtain ⟨h1, h2⟩ := ha
    have := h1 0
    have := h1 1
    simp only [Fin.sum_univ_two] at h2
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [T] <;> linarith
    · simp [T, Fin.sum_univ_two]
      linarith
  have hm' : MapsTo T' (simplexSet 2) (simplexSet 2) := fun a ha => by
    obtain ⟨h1, h2⟩ := ha
    have := h1 0
    have := h1 1
    simp only [Fin.sum_univ_two] at h2
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [T'] <;> linarith
    · simp [T', Fin.sum_univ_two]
      linarith
  exact setIntegral_two_comp (T := T) (L := L)
    (fun a => by rw [hL]; exact L.hasFDerivAt.const_add _)
    (by simp [L, LinearMap.det_toLin', Matrix.det_fin_two])
    (fun a _ b _ hab => by rw [← hi a, hab, hi b])
    (Subset.antisymm hm.image_subset fun a ha => ⟨T' a, hm' ha, hi' a⟩) F

/-- The slanted face read with a coordinate solved for the other two. -/
theorem setIntegral_insertNth_slanted (j : Fin 3) (h : (Fin 3 → ℝ) → ℝ) :
    ∫ a in simplexSet 2, h (j.insertNth (1 - ∑ l, a l) a) = ∫ a in simplexSet 2, h (faceMap 0 a) :=
        by
  fin_cases j
  · refine setIntegral_congr_fun (isClosed 2).measurableSet fun a _ => congrArg h ?_
    simp [faceMap]
  · refine Eq.trans ?_ (setIntegral_two_reflect fun a => h (faceMap 0 a))
    refine setIntegral_congr_fun (isClosed 2).measurableSet fun a _ => congrArg h ?_
    funext i
    fin_cases i
    · show a 0 = 1 - ∑ l, ![1 - a 0 - a 1, a 1] l
      simp [Fin.sum_univ_two]
    · show 1 - ∑ l, a l = 1 - a 0 - a 1
      simp [Fin.sum_univ_two]
      ring
    · rfl
  · refine Eq.trans ?_ (setIntegral_two_rotate fun a => h (faceMap 0 a))
    refine setIntegral_congr_fun (isClosed 2).measurableSet fun a _ => congrArg h ?_
    funext i
    fin_cases i
    · show a 0 = 1 - ∑ l, ![a 1, 1 - a 0 - a 1] l
      simp [Fin.sum_univ_two]
    · rfl
    · show 1 - ∑ l, a l = 1 - a 0 - a 1
      simp [Fin.sum_univ_two]
      ring

/-- The integral of a partial derivative over the simplex of dimension three. -/
theorem setIntegral_fderiv_three (j : Fin 3) {h : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hsub : simplexSet 3 ⊆ V) (hh : ContDiffOn ℝ ∞ h V) :
    ∫ y in simplexSet 3, fderiv ℝ h y (Pi.single j 1) =
      (∫ a in simplexSet 2, h (faceMap 0 a)) - ∫ a in simplexSet 2, h (faceMap j.succ a) := by
  have hd : ContinuousOn (fun y => fderiv ℝ h y (Pi.single j 1)) V :=
    (hh.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const
  rw [setIntegral_three_eq j (hd.mono hsub)]
  have hins : Continuous fun q : ℝ × (Fin 2 → ℝ) => j.insertNth (α := fun _ => ℝ) q.1 q.2 :=
    continuous_pi fun i => by
      induction i using Fin.succAboveCases j with
      | x => simp only [Fin.insertNth_apply_same]; exact continuous_fst
      | p l => simp only [Fin.insertNth_apply_succAbove]; fun_prop
  have hint : ∀ s : (Fin 2 → ℝ) → ℝ, Continuous s →
      (∀ a ∈ simplexSet 2, s a ∈ Icc 0 (1 - ∑ l, a l)) →
        IntegrableOn (fun a => h (j.insertNth (s a) a)) (simplexSet 2) := fun s hs hmem =>
    ((hh.continuousOn.mono hsub).comp (hins.comp (hs.prodMk continuous_id)).continuousOn
      fun a ha => (insertNth_mem_iff j _ a).2 ⟨ha, hmem a ha⟩).integrableOn_compact (isCompact 2)
  have hle : ∀ a ∈ simplexSet 2, (0 : ℝ) ≤ 1 - ∑ l, a l := fun a ha => by linarith [ha.2]
  have key : ∀ a ∈ simplexSet 2, ∫ t in (0 : ℝ)..(1 - ∑ l, a l),
      fderiv ℝ h (j.insertNth t a) (Pi.single j 1) =
        h (j.insertNth (1 - ∑ l, a l) a) - h (j.insertNth 0 a) := by
    intro a ha
    have hmem : ∀ t ∈ uIcc (0 : ℝ) (1 - ∑ l, a l), j.insertNth t a ∈ V := fun t ht => by
      rw [uIcc_of_le (hle a ha)] at ht
      exact hsub ((insertNth_mem_iff j t a).2 ⟨ha, ht⟩)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => h (j.insertNth t a))
      (fun t ht => ?_) ?_
    · have hc : HasDerivAt (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s a)
          (Pi.single j 1) t := hasDerivAt_pi.2 fun i => by
        induction i using Fin.succAboveCases j with
        | x => simpa using hasDerivAt_id' t
        | p l => simpa [Pi.single_eq_of_ne (Fin.succAbove_ne j l)] using hasDerivAt_const t (a l)
      exact ((hh.differentiableOn (by simp)).differentiableAt
        (hV.mem_nhds (hmem t ht))).hasFDerivAt.comp_hasDerivAt t hc
    · exact (hd.comp (hins.comp (Continuous.prodMk continuous_id continuous_const)).continuousOn
        hmem).intervalIntegrable
  rw [setIntegral_congr_fun (isClosed 2).measurableSet key, integral_sub
    (hint (fun a => 1 - ∑ l, a l)
      (continuous_const.sub (continuous_finsetSum _ fun l _ => continuous_apply l))
      fun a ha => ⟨hle a ha, le_rfl⟩)
    (hint (fun _ => 0) continuous_const fun a ha => ⟨le_rfl, hle a ha⟩),
    setIntegral_insertNth_slanted]
  rfl

/-- The vectors of a coordinate plane: the unit vectors in the places other than `j`. -/
def planeFrame (j : Fin 3) (l : Fin 2) : Fin 3 → ℝ := Pi.single (j.succAbove l) 1

/-- **Stokes' formula** on the simplex of dimension three: the integral of `dω` is the
alternating sum of the integrals of `ξ` over the faces. -/
theorem setIntegral_extDeriv_three {ξ : (Fin 3 → ℝ) → (Fin 3 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ}
    {V : Set (Fin 3 → ℝ)} (hV : IsOpen V) (hsub : simplexSet 3 ⊆ V) (hξ : ContDiffOn ℝ ∞ ξ V) :
    ∫ y in simplexSet 3, extDeriv ξ y (fun l => Pi.single l (1 : ℝ)) =
      (∫ a in simplexSet 2, ξ (faceMap 0 a) ![planeFrame 0 0 - Pi.single 0 1,
          planeFrame 0 1 - Pi.single 0 1]) +
        ∑ j : Fin 3, (-1 : ℝ) ^ ((j : ℕ) + 1) * ∫ a in simplexSet 2, ξ (faceMap j.succ a)
            (planeFrame j) := by
  let ev : (Fin 2 → Fin 3 → ℝ) → ((Fin 3 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun v => ContinuousAlternatingMap.apply ℝ (Fin 3 → ℝ) ℝ v
  have hh : ∀ j, ContDiffOn ℝ ∞ (fun y => ξ y (planeFrame j)) V := fun j =>
    (ev (planeFrame j)).contDiff.comp_contDiffOn hξ
  have hd : ∀ y ∈ simplexSet 3, extDeriv ξ y (fun l => Pi.single l (1 : ℝ)) =
      ∑ j : Fin 3, (-1 : ℝ) ^ (j : ℕ) *
        fderiv ℝ (fun z => ξ z (planeFrame j)) y (Pi.single j 1) := by
    intro y hy
    have hdiff : DifferentiableAt ℝ ξ y :=
      (hξ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hsub hy))
    rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : fderiv ℝ (fun z => ξ z (planeFrame j)) y =
        (ev (planeFrame j)).comp (fderiv ℝ ξ y) :=
      ((ev (planeFrame j)).hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
    rw [e, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl
  rw [setIntegral_congr_fun (isClosed 3).measurableSet hd]
  rw [integral_finsetSum _ fun j _ => ((((hh j).continuousOn_fderiv_of_isOpen hV
    (by simp)).clm_apply continuousOn_const).mono hsub |>.integrableOn_compact
      (isCompact 3)).const_mul _]
  simp only [integral_const_mul, setIntegral_fderiv_three _ hV hsub (hh _)]
  have hf0 : ∀ a ∈ simplexSet 2, faceMap 0 a ∈ simplexSet 3 := fun a ha => by
    have h := (insertNth_mem_iff 0 (1 - ∑ l, a l) a).2 ⟨ha, by linarith [ha.2], le_rfl⟩
    simpa [faceMap, Fin.insertNth_zero] using h
  have hc0 : Continuous (faceMap 0) :=
    (AffineSimplex.contDiff_cons 2).continuous
  have hi : ∀ j, IntegrableOn (fun a => ξ (faceMap 0 a) (planeFrame j)) (simplexSet 2) := fun j =>
    (((hh j).continuousOn.mono hsub).comp hc0.continuousOn hf0).integrableOn_compact (isCompact 2)
  have hlin : ∀ a, ξ (faceMap 0 a) ![planeFrame 0 0 - Pi.single 0 1,
      planeFrame 0 1 - Pi.single 0 1] = ξ (faceMap 0 a) (planeFrame 0) -
        ξ (faceMap 0 a) (planeFrame 1) + ξ (faceMap 0 a) (planeFrame 2) := by
    intro a
    let β := ξ (faceMap 0 a)
    let e : Fin 3 → Fin 3 → ℝ := fun i => Pi.single i 1
    have hpf : ∀ j : Fin 3, planeFrame j = ![e (j.succAbove 0), e (j.succAbove 1)] := fun j => by
      funext l; fin_cases l <;> rfl
    have hsub2 : ∀ u v w : Fin 3 → ℝ, β ![u - v, w] = β ![u, w] - β ![v, w] := fun u v w => by
      have h := β.toAlternatingMap.map_update_sub ![0, w] 0 u v
      have e' : ∀ x : Fin 3 → ℝ, Function.update ![(0 : Fin 3 → ℝ), w] 0 x = ![x, w] := fun x => by
        funext l; fin_cases l <;> simp
      rw [e', e', e'] at h
      exact h
    have hsub3 : ∀ u v w : Fin 3 → ℝ, β ![u, v - w] = β ![u, v] - β ![u, w] := fun u v w => by
      have h := β.toAlternatingMap.map_update_sub ![u, 0] 1 v w
      have e' : ∀ x : Fin 3 → ℝ, Function.update ![u, (0 : Fin 3 → ℝ)] 1 x = ![u, x] := fun x => by
        funext l; fin_cases l <;> simp
      rw [e', e', e'] at h
      exact h
    have hz : ∀ u : Fin 3 → ℝ, β ![u, u] = 0 := fun u =>
      β.map_eq_zero_of_eq _ (i := 0) (j := 1) (by simp) (by simp)
    have hswap : β ![e 1, e 0] = -β ![e 0, e 1] := by
      have h := β.toAlternatingMap.map_swap ![e 0, e 1] (i := 0) (j := 1) (by simp)
      have e' : ![e 0, e 1] ∘ Equiv.swap (0 : Fin 2) 1 = ![e 1, e 0] := by
        funext l; fin_cases l <;> simp
      rw [e'] at h
      exact h
    show β ![e 1 - e 0, e 2 - e 0] = β (planeFrame 0) - β (planeFrame 1) + β (planeFrame 2)
    rw [hsub2, hsub3, hsub3, hz, hswap, hpf, hpf, hpf]
    simp only [show (0 : Fin 3).succAbove 0 = 1 from rfl, show (0 : Fin 3).succAbove 1 = 2 from rfl,
      show (1 : Fin 3).succAbove 0 = 0 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl,
      show (2 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl]
    ring
  rw [setIntegral_congr_fun (isClosed 2).measurableSet (fun a _ => hlin a),
    integral_add ?_ (hi 2), integral_sub (hi 0) (hi 1)]
  · simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  · exact (hi 0).sub (hi 1)

end AffineSimplex
