/-
Differences of complex planes that converge.
-/
import Canon.Lemmas.BareCurves.Unique.Limits

/-!
# Differences of complex planes

Two linear maps near `U`, whose images are complex for near complex structures, have a difference
that solves the linearised equation of holomorphic maps, up to vectors of the image of `U` and terms
that are small compared with the differences.

## Main results

* `BareCurves.isLittleO_of_planes`: the equation for the difference of the maps.
* `BareCurves.isLittleO_of_isLittleO_sub`: the same for near fields and coefficients that converge.
-/

open Asymptotics Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Bilinear

variable {Q V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 : Filter Q} {f : V × W → G}
  {g : Q → V} {g₀ : V} {h : Q → W} {h₀ : W} {k : Q → ℝ}

/-- Products with a factor that tends to zero. -/
theorem isLittleO_of_tendsto_zero_left (hf : IsBoundedBilinearMap ℝ f) (hg : Tendsto g 𝓕 (𝓝 0))
    (hh : h =O[𝓕] k) : (fun q => f (g q, h q)) =o[𝓕] k := by
  simpa using hf.isBigO_comp.trans_isLittleO
    (((isLittleO_one_iff ℝ).2 hg).norm_left.mul_isBigO hh.norm_left)

/-- Products with a factor that tends to zero. -/
theorem isLittleO_of_tendsto_zero_right (hf : IsBoundedBilinearMap ℝ f) (hg : g =O[𝓕] k)
    (hh : Tendsto h 𝓕 (𝓝 0)) : (fun q => f (g q, h q)) =o[𝓕] k := by
  simpa using hf.isBigO_comp.trans_isLittleO
    (hg.norm_left.mul_isLittleO ((isLittleO_one_iff ℝ).2 hh).norm_left)

/-- Products with a factor that converges. -/
theorem isBigO_of_tendsto_left (hf : IsBoundedBilinearMap ℝ f) (hg : Tendsto g 𝓕 (𝓝 g₀))
    (hh : h =O[𝓕] k) : (fun q => f (g q, h q)) =O[𝓕] k := by
  simpa using hf.isBigO_comp.trans ((hg.isBigO_one ℝ).norm_left.mul hh.norm_left)

/-- Products with a factor that converges. -/
theorem isBigO_of_tendsto_right (hf : IsBoundedBilinearMap ℝ f) (hg : g =O[𝓕] k)
    (hh : Tendsto h 𝓕 (𝓝 h₀)) : (fun q => f (g q, h q)) =O[𝓕] k := by
  simpa using hf.isBigO_comp.trans (hg.norm_left.mul (hh.isBigO_one ℝ).norm_left)

/-- Products with a factor that converges. -/
theorem isLittleO_of_tendsto_left (hf : IsBoundedBilinearMap ℝ f) (hg : Tendsto g 𝓕 (𝓝 g₀))
    (hh : h =o[𝓕] k) : (fun q => f (g q, h q)) =o[𝓕] k := by
  simpa using hf.isBigO_comp.trans_isLittleO
    ((hg.isBigO_one ℝ).norm_left.mul_isLittleO hh.norm_left)

/-- Products with a factor that converges. -/
theorem isLittleO_of_tendsto_right (hf : IsBoundedBilinearMap ℝ f) (hg : g =o[𝓕] k)
    (hh : Tendsto h 𝓕 (𝓝 h₀)) : (fun q => f (g q, h q)) =o[𝓕] k := by
  simpa using hf.isBigO_comp.trans_isLittleO
    (hg.norm_left.mul_isBigO (hh.isBigO_one ℝ).norm_left)

end Bilinear

variable {Q P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {𝓕 : Filter Q}
  {U : P →L[ℝ] E} {T : P →L[ℝ] P} {A B : Q → P →L[ℝ] E} {J K : Q → E →L[ℝ] E} {J₀ : E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- A complex structure of planes that converge. -/
private theorem exists_planeStructure {Λ : E →L[ℝ] P} (hΛ : Λ.comp U = .id ℝ P)
    (hA : Tendsto A 𝓕 (𝓝 U)) (hJ : Tendsto J 𝓕 (𝓝 J₀)) (hU : ∀ v, J₀ (U v) = U (T v))
    (hr : ∀ᶠ q in 𝓕, ∀ v, ∃ v', J q (A q v) = A q v') :
    ∃ j : Q → P →L[ℝ] P, Tendsto j 𝓕 (𝓝 T) ∧ ∀ᶠ q in 𝓕, (A q).comp (j q) = (J q).comp (A q) := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have h1 : Tendsto (fun q => Λ.comp (A q)) 𝓕 (𝓝 (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P)) := by
    have h2 := ((ContinuousLinearMap.compL ℝ P E P Λ).continuous.tendsto U).comp hA
    rwa [ContinuousLinearMap.compL_apply, hΛ] at h2
  have h2 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0)
    (ContinuousLinearEquiv.refl ℝ P)).continuousAt.tendsto.comp h1
  rw [ContinuousLinearMap.inverse_equiv] at h2
  refine ⟨fun q => (Λ.comp (A q)).inverse.comp (Λ.comp ((J q).comp (A q))), ?_, ?_⟩
  · have h3 := (isBoundedBilinearMap_comp.continuous.tendsto (J₀, U)).comp (hJ.prodMk_nhds hA)
    have h4 := (isBoundedBilinearMap_comp.continuous.tendsto _).comp (h2.prodMk_nhds
      ((isBoundedBilinearMap_comp.continuous.tendsto (Λ, J₀.comp U)).comp
        (tendsto_const_nhds.prodMk_nhds h3)))
    refine (show _ = T from ?_) ▸ h4
    ext1 v
    exact (congrArg Λ (hU v)).trans (congrArg (fun L : P →L[ℝ] P => L (T v)) hΛ)
  · filter_upwards [hr, h1.eventually (ContinuousLinearEquiv.nhds _)] with q h3 h4
    replace h4 : (Λ.comp (A q)).IsInvertible := h4
    ext v
    obtain ⟨v', hv'⟩ := h3 v
    simp only [ContinuousLinearMap.comp_apply, hv']
    exact congrArg (A q) (h4.inverse_apply_self v')

/-- **Complex planes.** The difference of two planes near `U` that are complex for near structures
solves the linearised equation up to vectors of `U` and small terms. -/
theorem isLittleO_of_planes {δ : Q → E} {J' : E →L[ℝ] E →L[ℝ] E} {N : Q → E →L[ℝ] E}
    {N₀ : E →L[ℝ] E} (hUi : Function.Injective U) (hT : ∀ v, T (T v) = -v)
    (hU : ∀ v, J₀ (U v) = U (T v)) (hA : Tendsto A 𝓕 (𝓝 U)) (hB : Tendsto B 𝓕 (𝓝 U))
    (hJ : Tendsto J 𝓕 (𝓝 J₀)) (hK : Tendsto K 𝓕 (𝓝 J₀))
    (hJK : (fun q => K q - J q - J' (δ q)) =o[𝓕] δ)
    (hAr : ∀ᶠ q in 𝓕, ∀ v, ∃ v', J q (A q v) = A q v')
    (hBr : ∀ᶠ q in 𝓕, ∀ v, ∃ v', K q (B q v) = B q v') (hN : Tendsto N 𝓕 (𝓝 N₀))
    (hN₀ : ∀ v, N₀ (U v) = 0) :
    (fun q => (N q).comp (B q - A q + J₀.comp ((B q - A q).comp T) + (J' (δ q)).comp (U.comp T)))
      =o[𝓕] fun q => ‖δ q‖ + ‖B q - A q‖ := by
  obtain ⟨Λ', hΛ'⟩ := U.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hUi)
  let Λ : E →L[ℝ] P := Λ'.toContinuousLinearMap
  have hΛ : Λ.comp U = .id ℝ P := ContinuousLinearMap.ext fun v => DFunLike.congr_fun hΛ' v
  obtain ⟨j, hj, hjA⟩ := exists_planeStructure hΛ hA hJ hU hAr
  obtain ⟨k, hk, hkB⟩ := exists_planeStructure hΛ hB hK hU hBr
  set g : Q → ℝ := fun q => ‖δ q‖ + ‖B q - A q‖
  have hδ : δ =O[𝓕] g := .of_bound 1 (.of_forall fun q => by
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_right (norm_nonneg _))
  have hΔ : (fun q => B q - A q) =O[𝓕] g := .of_bound 1 (.of_forall fun q => by
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (norm_nonneg _))
  have hJδ : (fun q => J' (δ q)) =O[𝓕] g := (J'.isBigO_comp δ 𝓕).trans hδ
  have hJK' : (fun q => K q - J q) =O[𝓕] g :=
    ((hJK.trans_isBigO hδ).isBigO.add hJδ).congr_left fun q => sub_add_cancel _ _
  have hAD : ∀ᶠ q in 𝓕, (A q).comp (k q - j q) =
      (K q).comp (B q - A q) - (B q - A q).comp (k q) + (K q - J q).comp (A q) := by
    filter_upwards [hjA, hkB] with q h1 h2
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, h1, h2]
    abel
  have hAD' : (fun q => (A q).comp (k q - j q)) =O[𝓕] g :=
    (((isBigO_of_tendsto_left isBoundedBilinearMap_comp hK hΔ).sub
      (isBigO_of_tendsto_right isBoundedBilinearMap_comp hΔ hk)).add
        (isBigO_of_tendsto_right isBoundedBilinearMap_comp hJK' hA)).congr'
          (hAD.mono fun q hq => hq.symm) .rfl
  have hD : (fun q => k q - j q) =O[𝓕] g := by
    have h1 : Tendsto (fun q => ContinuousLinearMap.id ℝ P - Λ.comp (A q)) 𝓕 (𝓝 0) := by
      have h2 := tendsto_const_nhds (x := ContinuousLinearMap.id ℝ P) |>.sub
        (((ContinuousLinearMap.compL ℝ P E P Λ).continuous.tendsto U).comp hA)
      rwa [ContinuousLinearMap.compL_apply, hΛ, sub_self] at h2
    have h2 := isLittleO_of_tendsto_zero_left isBoundedBilinearMap_comp h1
      (isBigO_refl (fun q => k q - j q) 𝓕).norm_right
    refine (h2.of_norm_right.right_isBigO_sub).trans ((isBigO_of_tendsto_left
      isBoundedBilinearMap_comp (tendsto_const_nhds (x := Λ)) hAD').congr_left fun q => ?_)
    ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub]
    abel
  have hNA : Tendsto (fun q => (N q).comp (A q)) 𝓕 (𝓝 0) := by
    have h1 := (isBoundedBilinearMap_comp.continuous.tendsto (N₀, U)).comp (hN.prodMk_nhds hA)
    rwa [show N₀.comp U = 0 from ContinuousLinearMap.ext hN₀] at h1
  have hcT {L : Q → P →L[ℝ] E} (hL : L =o[𝓕] g) : (fun q => (L q).comp T) =o[𝓕] g :=
    isLittleO_of_tendsto_right isBoundedBilinearMap_comp hL (tendsto_const_nhds (x := T))
  have hkT : Tendsto (fun q => ContinuousLinearMap.id ℝ P + (k q).comp T) 𝓕 (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ P)).add
      ((isBoundedBilinearMap_comp.continuous.tendsto (T, T)).comp (hk.prodMk_nhds
        (tendsto_const_nhds (x := T))))
    refine (show _ = (0 : P →L[ℝ] P) from ?_) ▸ h1
    ext1 v
    simp [hT]
  have hKJ₀ : Tendsto (fun q => J₀ - K q) 𝓕 (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := J₀)).sub hK
  have hAU : Tendsto (fun q => A q - U) 𝓕 (𝓝 0) := by
    simpa using hA.sub (tendsto_const_nhds (x := U))
  have h1 := hcT (isLittleO_of_tendsto_zero_left isBoundedBilinearMap_comp hNA hD)
  have h2 := isLittleO_of_tendsto_left isBoundedBilinearMap_comp hN
    (isLittleO_of_tendsto_zero_right isBoundedBilinearMap_comp hΔ hkT)
  have h3 := isLittleO_of_tendsto_left isBoundedBilinearMap_comp hN
    (hcT (isLittleO_of_tendsto_zero_left isBoundedBilinearMap_comp hKJ₀ hΔ))
  have h4 := isLittleO_of_tendsto_left isBoundedBilinearMap_comp hN
    (hcT (isLittleO_of_tendsto_right isBoundedBilinearMap_comp (hJK.trans_isBigO hδ) hA))
  have h5 := isLittleO_of_tendsto_left isBoundedBilinearMap_comp hN
    (hcT (isLittleO_of_tendsto_zero_right isBoundedBilinearMap_comp hJδ hAU))
  refine ((((h1.add h2).add h3).sub h4).sub h5).congr' ?_ .rfl
  filter_upwards [hAD] with q hq
  ext v
  have h6 := congrArg (fun L : P →L[ℝ] E => N q (L (T v))) hq
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_sub, map_add] at h6 ⊢
  rw [h6]
  abel

section Coordinates

variable {δ ν : Q → E} {Δ D : Q → P →L[ℝ] E}

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
/-- Fields that are close to each other with their derivatives have the same size. -/
theorem isBigO_of_isLittleO_sub (hν : (fun q => ν q - δ q) =o[𝓕] δ)
    (hD : (fun q => D q - Δ q) =o[𝓕] fun q => ‖δ q‖ + ‖Δ q‖) :
    (fun q => ‖δ q‖ + ‖Δ q‖) =O[𝓕] fun q => ‖ν q‖ + ‖D q‖ := by
  have h1 : δ =O[𝓕] ν := hν.right_isBigO_add.congr_right fun q => sub_add_cancel _ _
  obtain ⟨C, hC, h2⟩ := h1.exists_pos
  refine .of_bound (2 * (C + 1)) ?_
  filter_upwards [h2.bound, isLittleO_iff.1 hD (c := 1 / 2) (by norm_num)] with q h3 h4
  have h5 := norm_le_norm_add_norm_sub' (Δ q) (D q)
  rw [norm_sub_rev] at h5
  rw [Real.norm_of_nonneg (by positivity)] at h4 ⊢
  rw [Real.norm_of_nonneg (by positivity)]
  have h6 := mul_nonneg hC.le (norm_nonneg (D q))
  have h7 := norm_nonneg (ν q)
  linarith

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
/-- The linearised equation of a difference in other coordinates, with coefficients that
converge. -/
theorem isLittleO_of_isLittleO_sub {N : Q → E →L[ℝ] E} {N₀ : E →L[ℝ] E}
    {J' : Q → E →L[ℝ] E →L[ℝ] E} {J₀' : E →L[ℝ] E →L[ℝ] E}
    (hν : (fun q => ν q - δ q) =o[𝓕] δ)
    (hD : (fun q => D q - Δ q) =o[𝓕] fun q => ‖δ q‖ + ‖Δ q‖) (hN : Tendsto N 𝓕 (𝓝 N₀))
    (hJ : Tendsto J 𝓕 (𝓝 J₀)) (hJ' : Tendsto J' 𝓕 (𝓝 J₀')) (hA : Tendsto A 𝓕 (𝓝 U))
    (h : (fun q => (N q).comp (Δ q + J₀.comp ((Δ q).comp T) + (J₀' (δ q)).comp (U.comp T)))
      =o[𝓕] fun q => ‖δ q‖ + ‖Δ q‖) :
    (fun q => (N q).comp (D q + (J q).comp ((D q).comp T) + (J' q (ν q)).comp ((A q).comp T)))
      =o[𝓕] fun q => ‖ν q‖ + ‖D q‖ := by
  refine IsLittleO.trans_isBigO ?_ (isBigO_of_isLittleO_sub hν hD)
  set g : Q → ℝ := fun q => ‖δ q‖ + ‖Δ q‖
  have hδ : δ =O[𝓕] g := .of_bound 1 (.of_forall fun q => by
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_right (norm_nonneg _))
  have hΔ : Δ =O[𝓕] g := .of_bound 1 (.of_forall fun q => by
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (norm_nonneg _))
  have hcT {L : Q → P →L[ℝ] E} (hL : L =o[𝓕] g) : (fun q => (L q).comp T) =o[𝓕] g :=
    isLittleO_of_tendsto_right isBoundedBilinearMap_comp hL (tendsto_const_nhds (x := T))
  have hJ₀ : Tendsto (fun q => J q - J₀) 𝓕 (𝓝 0) := by
    simpa using hJ.sub (tendsto_const_nhds (x := J₀))
  have hJ₀' : Tendsto (fun q => J' q - J₀') 𝓕 (𝓝 0) := by
    simpa using hJ'.sub (tendsto_const_nhds (x := J₀'))
  have hU : Tendsto (fun q => A q - U) 𝓕 (𝓝 0) := by
    simpa using hA.sub (tendsto_const_nhds (x := U))
  have h1 := isLittleO_of_tendsto_left isBoundedBilinearMap_comp hJ (hcT hD)
  have h2 := hcT (isLittleO_of_tendsto_zero_left isBoundedBilinearMap_comp hJ₀ hΔ)
  have h3 := hcT (isLittleO_of_tendsto_right isBoundedBilinearMap_comp
    (isLittleO_of_tendsto_left (V := E →L[ℝ] E →L[ℝ] E) isBoundedBilinearMap_apply hJ'
      (hν.trans_isBigO hδ)) hA)
  have h4 := hcT (isLittleO_of_tendsto_right isBoundedBilinearMap_comp
    (isLittleO_of_tendsto_zero_left (V := E →L[ℝ] E →L[ℝ] E) isBoundedBilinearMap_apply hJ₀' hδ) hA)
  have h5 := hcT (isLittleO_of_tendsto_zero_right isBoundedBilinearMap_comp
    ((J₀'.isBigO_comp δ 𝓕).trans hδ) hU)
  refine (h.add (isLittleO_of_tendsto_left isBoundedBilinearMap_comp hN
    ((((hD.add h1).add h2).add (h3.add h4)).add h5))).congr_left fun q => ?_
  ext v
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub, map_add]
  abel

end Coordinates

end BareCurves
