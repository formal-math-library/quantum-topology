/-
Nearly complex pairs of tangent vectors, in coordinates.
-/
import Canon.Lemmas.BareCurves.TameCurves
import Canon.Lemmas.BareCurves.WeightedPrimitive

/-!
# Nearly complex pairs of tangent vectors

The derivatives of a nearly holomorphic map are pairs `a`, `b` of tangent vectors for which `a` is
near `J b`.  Near a point this is so for the constant structure of coordinates, too.

## Main results

* `BareCurves.exists_eventually_forall_le`: the estimates, with constants.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **Nearly complex pairs of tangent vectors** near a point, in coordinates. -/
theorem exists_eventually_forall_le (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {F : X → E}
    (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F) {x₀ : X}
    (hF₀ : ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x₀ : E →L[ℝ] E) v = v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x₀, ∀ a b : TangentSpace 𝓘(ℝ, E) y,
      4 * σ.toFun y ![a - J y b, J y (a - J y b)] ≤ σ.toFun y ![b, J y b] →
      σ.toFun y ![b, J y b] ≤ 4 * σ.toFun y ![b, a] →
        let B : E [⋀^Fin 2]→L[ℝ] ℝ := σ.toFun x₀
        let A : E →L[ℝ] E := J x₀
        let a' : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F y a
        let b' : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F y b
        49 * B ![a' - A b', A (a' - A b')] ≤ 16 * B ![b', A b'] ∧
          σ.toFun y ![b, a] ≤ M * B ![b', A b'] ∧ ‖a'‖ ^ 2 + ‖b'‖ ^ 2 ≤ M * σ.toFun y ![b, a] := by
  obtain ⟨S, D, A', T, hS, hD, hA', hT, hnear'⟩ := exists_tangentCoordinates σ (t₀ := ())
    (J := fun _ => J) (ContinuousAt.comp (f := Prod.snd) (x := ((), x₀))
      (hJ.contMDiff x₀).continuousAt continuousAt_snd) hF
  obtain ⟨A, hA, hnear⟩ : ∃ A : X → E →L[ℝ] E, ContinuousAt A x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ v v' : TangentSpace 𝓘(ℝ, E) x, σ.toFun x ![v, v'] = S x ![T x v, T x v'] ∧
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x v = D x (T x v) ∧ T x (J x v) = A x (T x v) :=
    ⟨fun x => A' ((), x), hA'.comp (f := fun x => ((), x)) (by fun_prop), hnear'.mono
      fun x hx v v' => ⟨(hx v v').1, (hx v v').2.1, (hx v v').2.2 ()⟩⟩
  have h0 (v v' : E) : (σ.toFun x₀ : E [⋀^Fin 2]→L[ℝ] ℝ) ![v, v'] = S x₀ ![v, v'] ∧ D x₀ v = v ∧
      (J x₀ : E →L[ℝ] E) v = A x₀ v := by
    obtain ⟨h1, h2, h3⟩ := hnear.self_of_nhds v v'
    exact ⟨h1.trans (congrArg (S x₀) (congrArg₂ (fun a b : E => ![a, b]) (hT v) (hT v'))),
      (congrArg (D x₀) (hT v)).symm.trans (h2.symm.trans (hF₀ v)),
      (hT _).symm.trans (h3.trans (congrArg (A x₀) (hT v)))⟩
  have hSx : (σ.toFun x₀ : E [⋀^Fin 2]→L[ℝ] ℝ) = S x₀ := by
    ext v
    have h1 : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
    rw [h1]
    exact (h0 _ _).1
  have hAx : (J x₀ : E →L[ℝ] E) = A x₀ := ContinuousLinearMap.ext fun v => (h0 v v).2.2
  have hDx (v : E) : D x₀ v = v := (h0 v v).2.1
  have hpos (v : E) (hv : v ≠ 0) : 0 < S x₀ ![v, A x₀ v] := by
    rw [← hSx, ← hAx]
    exact ht x₀ v hv
  obtain ⟨c, hc, C, hC, hcC⟩ := exists_eventually_mul_sq_le hS hA hpos
  -- the quadratic forms near `x₀`
  have heval {f g : X × E × E → E} {z : E × E} (hf : ContinuousAt f (x₀, z))
      (hg : ContinuousAt g (x₀, z)) : ContinuousAt (fun q => S q.1 ![f q, g q]) (x₀, z) :=
    (ContinuousAt.comp (f := Prod.fst) (x := (x₀, z)) hS continuousAt_fst).eval
      (continuousAt_pi.2 (Fin.forall_fin_two.2 ⟨hf, hg⟩))
  have hA1 {f : X × E × E → E} {z : E × E} (hf : ContinuousAt f (x₀, z)) :
      ContinuousAt (fun q => A q.1 (f q)) (x₀, z) :=
    (ContinuousAt.comp (f := Prod.fst) (x := (x₀, z)) hA continuousAt_fst).clm_apply hf
  have hD1 {f : X × E × E → E} {z : E × E} (hf : ContinuousAt f (x₀, z)) :
      ContinuousAt (fun q => D q.1 (f q)) (x₀, z) :=
    (ContinuousAt.comp (f := Prod.fst) (x := (x₀, z)) hD continuousAt_fst).clm_apply hf
  let Q (v : E) : ℝ := S x₀ ![v, A x₀ v]
  have hQ {f : X × E × E → E} {z : E × E} (hf : ContinuousAt f (x₀, z)) :
      ContinuousAt (fun q => Q (f q)) (x₀, z) :=
    (S x₀).cont.continuousAt.comp (continuousAt_pi.2 (Fin.forall_fin_two.2
      ⟨hf, (A x₀).continuous.continuousAt.comp hf⟩))
  set R := C / c + 1
  have key : ∀ᶠ y in 𝓝 x₀, ∀ z ∈ closedBall (0 : E) R ×ˢ sphere (0 : E) 1,
      4 * S y ![z.1, A y z.1] ≤ S y ![z.2, A y z.2] →
        49 * Q (D y (z.1 + A y z.2) - A x₀ (D y z.2)) ≤ 16 * Q (D y z.2) := by
    refine IsCompact.eventually_forall_of_forall_eventually
      ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)) fun z hz => ?_
    have h1 : ContinuousAt (fun q : X × E × E => q.2.1) (x₀, z) := by fun_prop
    have h2 : ContinuousAt (fun q : X × E × E => q.2.2) (x₀, z) := by fun_prop
    have hz2 : z.2 ≠ 0 := fun h => by simpa [h] using hz.2
    rcases lt_or_ge (S x₀ ![z.2, A x₀ z.2]) (4 * S x₀ ![z.1, A x₀ z.1]) with h3 | h3
    · filter_upwards [(heval h2 (hA1 h2)).eventually_lt ((heval h1 (hA1 h1)).const_mul 4) h3] with q
        hq hq' using absurd hq' hq.not_ge
    · have h4 := ((hQ ((hD1 (h1.add (hA1 h2))).sub
        ((A x₀).continuous.continuousAt.comp (hD1 h2)))).const_mul 49).eventually_lt
          ((hQ (hD1 h2)).const_mul 16) (by
            simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, hDx,
              add_sub_cancel_right, Q]
            linarith [hpos _ hz2])
      exact h4.mono fun q hq _ => hq.le
  have hsc (B : E [⋀^Fin 2]→L[ℝ] ℝ) (A : E →L[ℝ] E) (t : ℝ) (v : E) :
      B ![t • v, A (t • v)] = t ^ 2 * B ![v, A v] := by
    rw [map_smul, smul_apply_two, apply_two_smul]
    ring
  have hQ0 := fun v => (hcC.self_of_nhds v).1
  have hR : 0 ≤ R := by positivity
  refine ⟨max ((‖S x₀‖ + 1) * (R + (‖A x₀‖ + 1)) * (4 / c))
    ((‖D x₀‖ + 1) ^ 2 * ((R + (‖A x₀‖ + 1)) ^ 2 + 1) * (4 / c)), by positivity, ?_⟩
  filter_upwards [hnear, hcC, key, hS.norm.eventually_lt continuousAt_const (lt_add_one ‖S x₀‖),
    hA.norm.eventually_lt continuousAt_const (lt_add_one ‖A x₀‖),
    hD.norm.eventually_lt continuousAt_const (lt_add_one ‖D x₀‖),
    (hD.sub_const (D x₀)).norm.eventually_lt continuousAt_const (by simp : ‖D x₀ - D x₀‖ < 1 / 2)]
      with y hy hcy hky hSy hAy hDy hDy' a b h1 h2
  set α := T y a
  set β := T y b
  set γ := α - A y β
  have hσy (v : TangentSpace 𝓘(ℝ, E) y) : σ.toFun y ![v, J y v] = S y ![T y v, A y (T y v)] := by
    rw [(hy v (J y v)).1, (hy v v).2.2]
  have hγT : T y (a - J y b) = γ := by rw [map_sub, (hy b b).2.2]
  rw [hσy, hσy, hγT] at h1
  rw [hσy] at h2
  have hγ : ‖γ‖ ≤ R * ‖β‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have h3 : c * ‖γ‖ ^ 2 ≤ C * ‖β‖ ^ 2 := by
      linarith [(hcy γ).1, (hcy β).2, (by positivity : 0 ≤ c * ‖γ‖ ^ 2)]
    have h4 : ‖γ‖ ^ 2 ≤ C / c * ‖β‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
      exact h3
    refine h4.trans ((mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans_eq (mul_pow _ _ _).symm)
    have h5 : 0 ≤ C / c := by positivity
    nlinarith
  have hαβ : α = γ + A y β := (sub_add_cancel _ _).symm
  have hα : ‖α‖ ≤ (R + (‖A x₀‖ + 1)) * ‖β‖ := by
    rw [hαβ, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hγ (((A y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hAy.le (norm_nonneg _))))
  have hβ : ‖β‖ ^ 2 ≤ 4 / c * Q (D y β) := by
    have h3 : ‖β‖ ≤ 2 * ‖D y β‖ := by
      have h4 : ‖β - D y β‖ ≤ 1 / 2 * ‖β‖ := by
        rw [norm_sub_rev]
        refine le_trans (le_of_eq ?_) (((D y - D x₀).le_opNorm β).trans
          (mul_le_mul_of_nonneg_right hDy'.le (norm_nonneg _)))
        rw [sub_apply, hDx]
      linarith [norm_le_norm_sub_add β (D y β)]
    have h4 := hQ0 (D y β)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2]
  rw [hSx, hAx]
  have ha : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F y a : E) = D y α := (hy a a).2.1
  have hb : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F y b : E) = D y β := (hy b b).2.1
  have hba : σ.toFun y ![b, a] = S y ![β, α] := (hy b a).1
  rw [hba] at h2 ⊢
  simp only [ha, hb]
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_ne β 0 with h3 | h3
    · have h4 : α = 0 := norm_le_zero_iff.1 (by simpa [h3] using hα)
      simp [h3, h4, (S x₀).map_coord_zero (m := ![0, 0]) 0 rfl]
    have h4 : ‖β‖ ≠ 0 := norm_ne_zero_iff.2 h3
    have h5 := hky (‖β‖⁻¹ • γ, ‖β‖⁻¹ • β) ⟨?_, ?_⟩ ?_
    · have h6 : D y (‖β‖⁻¹ • γ + A y (‖β‖⁻¹ • β)) - A x₀ (D y (‖β‖⁻¹ • β)) =
          ‖β‖⁻¹ • (D y α - A x₀ (D y β)) := by
        rw [hαβ]
        simp only [map_add, map_smul, smul_add, smul_sub]
      dsimp only at h5
      rw [h6, map_smul (D y)] at h5
      simp only [Q, hsc] at h5
      have h7 : 0 < ‖β‖⁻¹ ^ 2 := by positivity
      nlinarith
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (by positivity)]
      exact hγ.trans_eq (mul_comm _ _)
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4]
    · simp only [hsc]
      have h7 : 0 < ‖β‖⁻¹ ^ 2 := by positivity
      nlinarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) ((by positivity :
      0 ≤ c * ‖D y β‖ ^ 2).trans (hQ0 _)))
    calc _ ≤ ‖S y‖ * ‖β‖ * ‖α‖ := (le_abs_self _).trans (abs_apply_two_le _ _ _)
      _ ≤ (‖S x₀‖ + 1) * ‖β‖ * ((R + (‖A x₀‖ + 1)) * ‖β‖) := by gcongr
      _ = (‖S x₀‖ + 1) * (R + (‖A x₀‖ + 1)) * ‖β‖ ^ 2 := by ring
      _ ≤ _ := by
        rw [mul_assoc _ (4 / c)]
        gcongr
  · have h3 : ‖β‖ ^ 2 ≤ 4 / c * S y ![β, α] := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [(hcy β).1]
    have h4 (v : E) : ‖D y v‖ ≤ (‖D x₀‖ + 1) * ‖v‖ :=
      ((D y).le_opNorm v).trans (mul_le_mul_of_nonneg_right hDy.le (norm_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
    · calc _ ≤ ((‖D x₀‖ + 1) * ((R + (‖A x₀‖ + 1)) * ‖β‖)) ^ 2 + ((‖D x₀‖ + 1) * ‖β‖) ^ 2 := by
            gcongr
            · exact (h4 α).trans (by gcongr)
            · exact h4 β
        _ = (‖D x₀‖ + 1) ^ 2 * ((R + (‖A x₀‖ + 1)) ^ 2 + 1) * ‖β‖ ^ 2 := by ring
        _ ≤ _ := by
          rw [mul_assoc _ (4 / c)]
          gcongr
    · linarith [(hcy β).1, (by positivity : 0 ≤ c * ‖β‖ ^ 2)]

end BareCurves
