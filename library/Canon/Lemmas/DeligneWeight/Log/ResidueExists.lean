/-
The residues of a logarithmic form are holomorphic forms.
-/
import Canon.Lemmas.DeligneWeight.Log.Monomial
import Canon.Lemmas.DeligneWeight.Log.Residue

/-!
# Existence of residues

A logarithmic form with no poles is holomorphic: one can divide its values on the vector fields
`z_i ∂/∂z_i` by the coordinates.  So a logarithmic form with at most `m` poles at a time has a
holomorphic residue on each intersection of `m` hyperplanes.

## Main results

* `FurtherNotions.DeligneWeight.exists_comp_anchor`: division by the coordinates.
* `FurtherNotions.DeligneWeight.IsLogAt.exists_isResidueAt`: existence of residues.
-/

open Topology Filter

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d m k n : ℕ}

/-- A holomorphic map that vanishes on a coordinate hyperplane is a multiple of the coordinate. -/
theorem exists_eq_coordinate_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (i : Fin d) {x : Fin d → ℂ} {g : (Fin d → ℂ) → F}
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z) (h0 : ∀ᶠ z in 𝓝 x, z i = 0 → g z = 0) :
    ∃ q : (Fin d → ℂ) → F, (∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z) ∧
      ∀ᶠ z in 𝓝 x, g z = z i • q z := by
  by_cases hx : x i = 0
  · have hadd : Tendsto (fun z => x + z) (𝓝 0) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) _ _ (add_zero x)
    have hsub : Tendsto (fun z => z - x) (𝓝 x) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (sub_self x)
    obtain ⟨q, hq, hgq⟩ := exists_eq_add_smul (g := fun z => g (x + z))
      (ContinuousLinearMap.proj i) (Pi.single i 1)
      ((hadd.eventually hg).mono fun z hz => hz.comp z (by fun_prop))
    have h1 : Tendsto (fun z : Fin d → ℂ => x + (z - z i • Pi.single i (1 : ℂ))) (𝓝 0) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    refine ⟨fun z => q (z - x), (hsub.eventually hq).mono fun z hz => hz.comp z (by fun_prop), ?_⟩
    filter_upwards [hsub.eventually (hgq.and (h1.eventually h0))] with z hz
    have h2 := hz.1
    simp only [ContinuousLinearMap.proj_apply, Pi.sub_apply, hx, sub_zero,
      add_sub_cancel] at h2
    have h3 := hz.2
    simp only [Pi.sub_apply, hx, sub_zero] at h3
    rw [h2, h3 (by simp [hx]), zero_add]
  · have h1 := (continuous_apply i).continuousAt.eventually_ne hx
    refine ⟨fun z => (z i)⁻¹ • g z, (hg.and h1).mono fun z hz => DifferentiableAt.smul
      (DifferentiableAt.inv (by fun_prop) hz.2) hz.1, h1.mono fun z hz => ?_⟩
    rw [smul_inv_smul₀ hz]

/-- An alternating map is the sum of a part that does not depend on the coordinate `i` and a
multiple of this coordinate. -/
theorem eq_comp_add_alternatize (i : Fin d) (h : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ) :
    h = h.compContinuousLinearMap (anchor {i} 0) +
      .alternatizeUncurryFin ((ContinuousLinearMap.proj i).smulRight
        ((h.curryLeft (Pi.single i 1)).compContinuousLinearMap (anchor {i} 0))) := by
  have hP (l : Fin d) : anchor {i} 0 (Pi.single l 1) =
      if l = i then 0 else (Pi.single l 1 : Fin d → ℂ) := by
    ext j
    rw [anchor_apply]
    by_cases hl : l = i
    · subst hl
      by_cases hj : j = l <;> simp [hj]
    · rw [if_neg hl]
      by_cases hj : j = i
      · subst hj
        simp [Ne.symm hl]
      · simp [hj]
  refine ContinuousAlternatingMap.toAlternatingMap_injective <|
    (Pi.basisFun ℂ (Fin d)).ext_alternating fun κ hκ => ?_
  simp only [Pi.basisFun_apply]
  show h (fun j => Pi.single (κ j) 1) = h (fun j => anchor {i} 0 (Pi.single (κ j) 1)) +
    ContinuousAlternatingMap.alternatizeUncurryFin _ fun j => Pi.single (κ j) 1
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have h0 (j : Fin (n + 1)) (hj : κ j ≠ i) (w : Fin n → Fin d → ℂ) :
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).smulRight
        ((h.curryLeft (Pi.single i 1)).compContinuousLinearMap (anchor {i} 0))
          (Pi.single (κ j) 1) w = 0 := by
    show (Pi.single (κ j) 1 : Fin d → ℂ) i * _ = 0
    rw [Pi.single_eq_of_ne hj.symm, zero_mul]
  by_cases hi : ∃ j, κ j = i
  · obtain ⟨j, rfl⟩ := hi
    have h1 : h (fun l => anchor {κ j} 0 (Pi.single (κ l) 1)) = 0 :=
      h.map_coord_zero j (by rw [hP, if_pos rfl])
    rw [h1, zero_add, Finset.sum_eq_single j (fun l _ hl => by
      rw [h0 l fun h => hl (hκ h), smul_zero]) fun h => absurd (Finset.mem_univ j) h]
    refine (congrArg h (Fin.insertNth_self_removeNth j
      fun l => (Pi.single (κ l) 1 : Fin d → ℂ))).symm.trans ((h.map_insertNth j (Pi.single (κ j) 1)
        fun l => Pi.single (κ (j.succAbove l)) 1).trans (congrArg _ ?_))
    show _ = (Pi.single (κ j) 1 : Fin d → ℂ) (κ j) * h (Matrix.vecCons (Pi.single (κ j) 1) fun l =>
      anchor {κ j} 0 (Pi.single (κ (j.succAbove l)) 1))
    rw [Pi.single_eq_same, one_mul]
    refine congrArg (fun w => h (Matrix.vecCons _ w)) (funext fun l => ?_)
    rw [hP, if_neg fun h => j.succAbove_ne l (hκ h)]
  · push Not at hi
    rw [Finset.sum_eq_zero fun j _ => by rw [h0 j (hi j), smul_zero], add_zero]
    exact congrArg h (funext fun j => by rw [hP, if_neg (hi j)])

section

variable {x : Fin d → ℂ} {h : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ}

/-- Division of the values on the vector fields by one coordinate. -/
theorem exists_comp_anchor_singleton (i : Fin d) (hh : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ h z)
    (h0 : ∀ᶠ z in 𝓝 x, z i = 0 → ∀ v j, v j = Pi.single i 1 → h z v = 0) :
    ∃ a : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ, (∀ᶠ z in 𝓝 x, DifferentiableAt ℂ a z) ∧
      ∀ᶠ z in 𝓝 x, ∀ v : Fin n → Fin d → ℂ, a z (fun j => anchor {i} z (v j)) = h z v := by
  rcases n with _ | n
  · exact ⟨h, hh, Eventually.of_forall fun z v => congrArg (h z) (Subsingleton.elim _ _)⟩
  let C : ((Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ) →L[ℂ] (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ :=
    (ContinuousLinearMap.apply ℂ _ (Pi.single i 1)).comp
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℂ) (E := Fin d → ℂ) (F := ℂ)
        (n := n)).toContinuousLinearMap
  obtain ⟨q, hq, hhq⟩ := exists_eq_coordinate_smul i (g := fun z => C (h z))
    (hh.mono fun z hz => C.differentiableAt.comp z hz) (h0.mono fun z hz hzi => by
      ext v
      exact hz hzi _ 0 rfl)
  let P : (Fin d → ℂ) →L[ℂ] Fin d → ℂ := anchor {i} 0
  refine ⟨fun z => (h z).compContinuousLinearMap P + .alternatizeUncurryFin
    ((ContinuousLinearMap.proj i).smulRight ((q z).compContinuousLinearMap P)), ?_, ?_⟩
  · filter_upwards [hh, hq] with z hz hqz
    exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM P).differentiableAt.comp z hz).add
      (((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (Fin d → ℂ) ℂ).comp
        ((ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) _ (ContinuousLinearMap.proj i)).comp
          (ContinuousAlternatingMap.compContinuousLinearMapCLM P))).differentiableAt.comp z hqz)
  · filter_upwards [hhq] with z hz v
    have hP (v : Fin d → ℂ) : P (anchor {i} z v) = P v := by
      ext l
      by_cases hl : l = i <;> simp [P, anchor_apply, hl]
    conv_rhs => rw [eq_comp_add_alternatize i (h z)]
    show h z (fun j => P (anchor {i} z (v j))) +
      ContinuousAlternatingMap.alternatizeUncurryFin _ _ =
      h z (fun j => P (v j)) + ContinuousAlternatingMap.alternatizeUncurryFin _ v
    simp only [hP, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine congrArg (h z (fun j => P (v j)) + ·) (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
    have h1 := DFunLike.congr_fun hz fun l => P (j.removeNth v l)
    show anchor {i} z (v j) i * q z (fun l => P (anchor {i} z (j.removeNth v l))) =
      v j i * C (h z) fun l => P (j.removeNth v l)
    rw [h1, anchor_apply, if_pos (Finset.mem_singleton_self i), ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    simp only [hP]
    ring

/-- **Division by the coordinates**: if the values on the vector fields of the hyperplanes vanish
where one of these fields does, they are those of a holomorphic form. -/
theorem exists_comp_anchor (T : Finset (Fin d)) (hh : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ h z)
    (h0 : ∀ i ∈ T, ∀ᶠ z in 𝓝 x, z i = 0 → ∀ v j, v j = Pi.single i 1 → h z v = 0) :
    ∃ a : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ, (∀ᶠ z in 𝓝 x, DifferentiableAt ℂ a z) ∧
      ∀ᶠ z in 𝓝 x, ∀ v : Fin n → Fin d → ℂ, a z (fun j => anchor T z (v j)) = h z v := by
  induction T using Finset.induction_on generalizing h with
  | empty => exact ⟨h, hh, by simp⟩
  | insert i T hi ih =>
    obtain ⟨b, hb, hbh⟩ := exists_comp_anchor_singleton i hh (h0 i (Finset.mem_insert_self i T))
    obtain ⟨a, ha, hab⟩ := ih hb fun l hl => by
      have hli : l ≠ i := fun h => hi (h ▸ hl)
      filter_upwards [(h0 l (Finset.mem_insert_of_mem hl)).eventually_nhds, hbh.eventually_nhds, hb]
        with z hz hbz hbd hzl v j hv
      have hc : Tendsto (fun t : ℂ => z + t • (Pi.single i 1 : Fin d → ℂ)) (𝓝[≠] 0) (𝓝 z) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
      refine tendsto_nhds_unique_of_eventuallyEq
        ((hbd.continuousAt.eval_const v).tendsto.comp hc) tendsto_const_nhds ?_
      filter_upwards [hc.eventually hz, hc.eventually hbz, eventually_add_ne_zero (z i)]
        with t h1 h2 h3
      have h4 : ∀ i' ∈ ({i} : Finset (Fin d)), (z + t • (Pi.single i 1 : Fin d → ℂ)) i' ≠ 0 := by
        simpa using h3
      have h5 := h2 fun j => frame {i} (z + t • (Pi.single i 1 : Fin d → ℂ)) (v j)
      simp only [anchor_frame h4] at h5
      refine h5.trans (h1 (by simp [hli, hzl]) _ j ?_)
      rw [hv]
      ext l'
      rw [frame_apply]
      by_cases hl' : l' = l
      · simp [hl', hli]
      · simp [hl']
    refine ⟨a, ha, (hab.and hbh).mono fun z hz v => ?_⟩
    rw [← hz.2, ← hz.1]
    refine congrArg (a z) (funext fun j => funext fun l => ?_)
    simp only [anchor_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases hl : l = i
    · simp [hl, hi]
    · simp [hl]

end

/-- **Existence of residues**: a logarithmic form with at most `m` poles at a time has a holomorphic
residue on each intersection of `m` hyperplanes. -/
theorem IsLogAt.exists_isResidueAt {T : Finset (Fin d)} {J : Fin m ↪ Fin d} (hJ : ∀ i, J i ∈ T)
    {ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℝ] ℂ} {u₀ : Fin (d - m) → ℂ}
    (h : IsLogAt T m ω (extendCoord J u₀)) :
    ∃ a : (Fin (d - m) → ℂ) → (Fin (d - m) → ℂ) [⋀^Fin k]→L[ℂ] ℂ,
      (∀ᶠ u in 𝓝 u₀, DifferentiableAt ℂ a u) ∧
        IsResidueAt T J ω (fun u => (a u).restrictScalars ℝ) u₀ := by
  obtain ⟨f, hf⟩ := h
  have hf' := (extendCoord J).continuous.continuousAt.eventually hf
  obtain ⟨a, ha, hav⟩ := exists_comp_anchor (otherIndex T J) (h := residueCoeff J f)
    (hf'.mono fun u hu => (hasFDerivAt_residueCoeff hu.1).differentiableAt) fun i hi => by
      filter_upwards [hf'] with u hu hui v j hv
      have hv' : anchor (otherIndex T J) u (v j) = 0 := by
        rw [hv]
        ext l
        rw [anchor_apply]
        by_cases hl : l = i
        · simp [hl, hi, hui]
        · simp [hl]
      rw [residueCoeff_apply, hu.2.2 _ (insert (Fin.natAdd m j) (Finset.univ.map
        (Fin.castAddEmb k))), mul_zero]
      · rw [Finset.card_insert_of_notMem fun h => ?_]
        · simp
        · obtain ⟨l, -, hl⟩ := Finset.mem_map.1 h
          have := congrArg Fin.val hl
          simp at this
          omega
      · intro l hl
        rcases Finset.mem_insert.1 hl with rfl | hl
        · rw [Fin.append_right, ← extendCoord_anchor, hv', map_zero]
        · obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hl
          rw [Fin.castAddEmb_apply, Fin.append_left, anchor_single hJ]
  exact ⟨a, ha, f, hf, hav⟩

end FurtherNotions.DeligneWeight

end
