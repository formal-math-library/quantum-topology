/-
Almost complex structures near a tame one are tame, up to a change far from a given compact set.
-/
import Canon.Lemmas.BareCurves.Linear.EndoFields
import Canon.Lemmas.BareCurves.NearlyHolomorphic

/-!
# Structures near a tame one

An almost complex structure that is close to a tame one in a compact set agrees near this set with
an almost complex structure that is tame everywhere.

## Main result

* `BareCurves.exists_forall_isTamed_of_isWithin`.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The change of the complex structure `A` that leads to the complex structure `B`. -/
private def structureChange (A B : E →L[ℝ] E) : E →L[ℝ] E :=
  (2 : ℝ) • (A * (Ring.inverse (A + B) * (B - A)))

/-- **A complex structure near `A`** is a change of `A` by a small antilinear map. -/
private theorem structureChange_spec [FiniteDimensional ℝ E] {f : E [⋀^Fin 2]→L[ℝ] ℝ}
    {A B : E →L[ℝ] E} (hA : ∀ v, A (A v) = -v) (hB : ∀ v, B (B v) = -v)
    (hf : ∀ v, v ≠ 0 → 0 < f ![v, A v]) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : 2 * ε ≤ 1)
    (h : ∀ v, f ![(B - A) v, A ((B - A) v)] ≤ ε ^ 2 * f ![v, A v]) :
    IsUnit (A + B) ∧ (∀ v, structureChange A B (A v) = -A (structureChange A B v)) ∧
      (∀ v, f ![structureChange A B v, A (structureChange A B v)] ≤ (2 * ε) ^ 2 * f ![v, A v]) ∧
      changedStructure A (structureChange A B) = B := by
  have := FiniteDimensional.complete ℝ E
  have h0 (v : E) : 0 ≤ f ![v, A v] := by
    rcases eq_or_ne v 0 with rfl | hv
    · exact (f.map_coord_zero (m := ![0, A 0]) 0 rfl).ge
    · exact (hf v hv).le
  have hAA (v : E) : f ![A v, A (A v)] = f ![v, A v] := by
    rw [hA, apply_two_neg, ← apply_two_swap]
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hu : IsUnit (A + B) := by
    have hi : Function.Injective ((A + B : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => by_contra fun hw0 => ?_
      have h2 : (B - A) w = (-2 : ℝ) • A w := by
        have h3 : B w = -A w := eq_neg_of_add_eq_zero_right hw
        rw [sub_apply, h3]
        module
      have h3 := h w
      rw [h2, apply_two_smul_smul, hAA] at h3
      nlinarith [hf w hw0]
    exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hi, LinearMap.surjective_of_injective hi⟩
  set S : E →L[ℝ] E := Ring.inverse (A + B) * (B - A)
  have hK (v : E) : structureChange A B v = (2 : ℝ) • A (S v) := rfl
  have hS (v : E) : A (S v) + B (S v) = B v - A v :=
    congrArg (· v) (Ring.mul_inverse_cancel_left _ (B - A) hu)
  have hinj : Function.Injective (A + B) := (ContinuousLinearMap.isUnit_iff_bijective.1 hu).1
  have hSA (v : E) : S (A v) = -A (S v) := by
    refine hinj ?_
    have h1 := congrArg B (hS v)
    have h2 := hS (A v)
    simp only [map_add, map_sub, hA, hB] at h1 h2
    simp only [add_apply, map_neg, hA]
    linear_combination (norm := module) h1 + h2
  have hKA (v : E) : structureChange A B (A v) = -A (structureChange A B v) := by
    rw [hK, hK, hSA, map_neg, map_smul, smul_neg]
  have hb (v : E) : f ![structureChange A B v, A (structureChange A B v)] ≤
      (2 * ε) ^ 2 * f ![v, A v] := by
    have h1 : structureChange A B v = (B - A) v - (B - A) (S v) := by
      rw [hK, sub_apply, sub_apply, ← hS]
      module
    have h2 := apply_two_sub_le h0 ((B - A) v) ((B - A) (S v))
    rw [← h1] at h2
    have h3 : f ![structureChange A B v, A (structureChange A B v)] = 4 * f ![S v, A (S v)] := by
      rw [hK, apply_two_smul_smul, hAA]
      norm_num
    nlinarith [h v, h (S v), h0 v, h0 (S v)]
  refine ⟨hu, hKA, hb, ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨h1, -⟩ := changedStructure_spec hA hf hKA (by positivity) hε1 hb
  obtain ⟨w, rfl⟩ : ∃ w, w + (1 / 2 : ℝ) • A (structureChange A B w) = v :=
    (ContinuousLinearMap.isUnit_iff_bijective.1 h1).2 v
  rw [changedStructure_apply h1, hK, map_smul, hA, map_add, map_smul, map_smul, map_neg]
  linear_combination (norm := module) hS w

/-- Changes between conjugate structures. -/
private theorem structureChange_conj (T : E ≃L[ℝ] E) (A B : E →L[ℝ] E) :
    structureChange ((T : E →L[ℝ] E) ∘L A ∘L (T.symm : E →L[ℝ] E))
      ((T : E →L[ℝ] E) ∘L B ∘L (T.symm : E →L[ℝ] E)) =
    (T : E →L[ℝ] E) ∘L structureChange A B ∘L (T.symm : E →L[ℝ] E) := by
  show structureChange (T.conjContinuousAlgEquiv A) (T.conjContinuousAlgEquiv B) =
    T.conjContinuousAlgEquiv (structureChange A B)
  simp only [structureChange, map_mul, map_smul, map_sub, map_ringInverse, map_add]

/-- The change depends smoothly on the two structures. -/
private theorem contDiffAt_structureChange [CompleteSpace E] {A B : E →L[ℝ] E} (h : IsUnit (A + B))
    (T : E ≃L[ℝ] E) :
    ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => structureChange p.1 p.2)
      ((T : E →L[ℝ] E) ∘L A ∘L (T.symm : E →L[ℝ] E),
        (T : E →L[ℝ] E) ∘L B ∘L (T.symm : E →L[ℝ] E)) := by
  obtain ⟨u, hu⟩ := h.map T.conjContinuousAlgEquiv
  rw [map_add] at hu
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (T.conjContinuousAlgEquiv A +
      T.conjContinuousAlgEquiv B) := hu ▸ contDiffAt_ringInverse ℝ u
  exact ContDiffAt.const_smul (2 : ℝ) (contDiffAt_fst.mul ((ContDiffAt.comp
    (T.conjContinuousAlgEquiv A, T.conjContinuousAlgEquiv B)
      (f := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1 + p.2) h1 (by fun_prop)).mul
        (contDiffAt_snd.sub contDiffAt_fst)))

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **Structures near a tame one**: an almost complex structure that is close to `J` in a closed
subset `C` of the compact set `K` agrees near `C` with a tame one. -/
theorem exists_forall_isTamed_of_isWithin (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    {K : Set X} (hK : IsCompact K) :
    ∃ ε > 0, ∀ J₁ : EndoField E X, IsAlmostComplexStructure J₁ → ∀ C ⊆ K, IsClosed C →
      (∀ x ∈ C, IsWithin σ J ε x (J₁ x) (J x)) → ∃ J₂ : EndoField E X,
        IsAlmostComplexStructure J₂ ∧ σ.IsTamed J₂ ∧ ∀ᶠ x in 𝓝ˢ C, J₂ x = J₁ x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  have := FiniteDimensional.complete ℝ E
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  obtain ⟨r, hr, hrK⟩ := exists_forall_pos_of_isWithin hJ hσ hK'
  set δ := min (1 / 8) (r / 8)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun J₁ hJ₁ C hCK hC h => ?_⟩
  have h1 : ∀ᶠ x in 𝓝ˢ C, x ∈ K' ∧ IsWithin σ J (2 * δ) x (J₁ x) (J x) := by
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    have h2 := eventually_isWithin_two_mul (P := ℝ) hJ hσ (A := fun _ => J₁) (q₀ := (0, x))
      ((hJ₁.contMDiff.comp contMDiff_snd) _) hδ (h x hx)
    exact Eventually.and (mem_interior_iff_mem_nhds.1 (hKK (hCK hx)))
      ((Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually h2)
  obtain ⟨U, hU, hCU, hUK⟩ := mem_nhdsSet_iff_exists.1 h1
  obtain ⟨t, ht, hCt, htU⟩ := exists_compact_between (hK.of_isClosed_subset hC hCK) hU hCU
  obtain ⟨θ, hθ1, hθ0, hθ⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, E) hC hCt
  have hJJ {J : EndoField E X} (hJ : IsAlmostComplexStructure J) (x) (v : TangentSpace 𝓘(ℝ, E) x) :
      J x (J x v) = -v := congrArg (· v) (hJ.comp_self x)
  have hs (x) (hx : x ∈ U) := structureChange_spec (E := E) (hJJ hJ x) (hJJ hJ₁ x) (hσ x)
    (ε := 2 * δ) (by positivity) (by linarith [min_le_left (1 / 8 : ℝ) (r / 8)]) (hUK hx).2
  let L : EndoField E X := fun x => θ x • structureChange (E := E) (J x) (J₁ x)
  have hL0 (x) (hx : x ∉ t) : L x = 0 := by
    show θ x • structureChange (E := E) (J x) (J₁ x) = 0
    rw [hθ0 x hx, zero_smul]
  have h2 (x) : IsSmoothEndoAt L x := by
    by_cases hx : x ∈ U
    · exact IsSmoothEndoAt.smul (StatementNotions.OpenModuli.contMDiffAt_of_conj
        (Φ := structureChange) structureChange_conj (contDiffAt_structureChange (hs x hx).1)
          (hJ.contMDiff x) (hJ₁.contMDiff x)) (θ.contMDiff x)
    · refine ContMDiffAt.congr_of_eventuallyEq isSmoothEndoAt_zero ?_
      filter_upwards [ht.isClosed.isOpen_compl.mem_nhds fun h => hx (htU h)] with y hy
      exact congrArg _ (hL0 y hy)
  have h3 (x) (v) : L x (J x v) = -J x (L x v) := by
    by_cases hx : x ∈ t
    · exact (congrArg (θ x • ·) ((hs x (htU hx)).2.1 v)).trans ((smul_neg _ _).trans
        (congrArg Neg.neg (map_smul (J x) _ _).symm))
    · rw [hL0 x hx]
      simp
  have h4 (x) (v) : σ.toFun x ![L x v, J x (L x v)] ≤
      (2 * (2 * δ)) ^ 2 * σ.toFun x ![v, J x v] := by
    refine (apply_two_smul_smul (E := E) (σ.toFun x) (J x) (θ x) _).trans_le ?_
    by_cases hx : x ∈ t
    · exact (mul_le_of_le_one_left (apply_nonneg_of_isTamed σ hσ x _)
        (pow_le_one₀ (hθ x).1 (hθ x).2)).trans ((hs x (htU hx)).2.2.1 v)
    · rw [hθ0 x hx, zero_pow two_ne_zero, zero_mul]
      exact mul_nonneg (sq_nonneg _) (apply_nonneg_of_isTamed σ hσ x v)
  obtain ⟨h5, h6, -⟩ := isAlmostComplexStructure_changedStructure hJ hσ h2 h3 (by positivity)
    (by linarith [min_le_left (1 / 8 : ℝ) (r / 8)]) h4
  refine ⟨_, h5, ⟨h5, fun x v hv => ?_⟩, ?_⟩
  · by_cases hx : x ∈ t
    · exact hrK x (hUK (htU hx)).1 _ (isWithin_mono hσ (by positivity)
        (by linarith [min_le_right (1 / 8 : ℝ) (r / 8)]) (h6 x)) v hv
    · have h7 : changedStructure (E := E) (J x) (L x) = J x :=
        (congrArg (changedStructure (E := E) (J x)) (hL0 x hx)).trans (changedStructure_zero _)
      exact (hσ x v hv).trans_eq (congrArg (fun A : E →L[ℝ] E => σ.toFun x ![v, A v]) h7.symm)
  · filter_upwards [hθ1, hU.mem_nhdsSet.2 hCU] with x hx hxU
    have h7 : L x = structureChange (E := E) (J x) (J₁ x) :=
      (congrArg (· • structureChange (E := E) (J x) (J₁ x)) hx).trans (one_smul _ _)
    exact (congrArg (changedStructure (E := E) (J x)) h7).trans (hs x hxU).2.2.2

end BareCurves
