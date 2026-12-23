/-
Lemmas only: paths of perturbations with given ends.
-/
import Canon.Lemmas.BareCurves.Exact.Changes
import Canon.Lemmas.BareCurves.NearbyFamily
import Canon.Lemmas.BareCurves.PathLevel.EndFamily
import Canon.Lemmas.BareCurves.PathLevel.Stage

/-!
# Paths between two perturbations

## Main definition

* `BareCurves.HasEnd`: near the end of a path its branches are those of a given perturbation.

## Main result

* `BareCurves.exists_hasEnd`: paths with two given ends exist.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {L : Set X}

theorem isRepeated_fst (m n : ℕ) : IsRepeated fun k : Fin (m * n) => (finProdFinEquiv.symm k).1 :=
  ⟨n, finProdFinEquiv.symm, fun _ => rfl⟩

theorem isRepeated_snd (m n : ℕ) : IsRepeated fun k : Fin (m * n) => (finProdFinEquiv.symm k).2 :=
  ⟨m, finProdFinEquiv.symm.trans (.prodComm _ _), fun _ => rfl⟩

/-- **The end of a path.**  At times within `d` of `t₀` the form and the structure `J t` are
constant, and the branches of the path `Γ` are those of `Λ`, carried to the structures `J₀ t`.  Each
branch of `Λ` gives the same number of branches of `Γ`. -/
def HasEnd (Γ : Family σ J J₀ L) (t₀ : ℝ) (Λ : StaticFamily (σ t₀) (J t₀) L) (d : ℝ) : Prop :=
  ∃ c : Fin Γ.number → Fin Λ.number, IsRepeated c ∧ ∀ t, |t - t₀| ≤ d → (σ t = σ t₀ ∧ J t = J t₀) ∧
    ∀ u k p, Γ.branch t u k p = carriedField (J₀ t) (J t₀) (Λ.branch () u (c k) p) 1

variable [FiniteDimensional ℝ E]

/-- The path `J₀` of almost complex structures as a path of perturbations. -/
def pathFamily (σ : ℝ → SymplecticForm 𝓘(ℝ, E) X) (J : ℝ → EndoField E X) (L : Set X)
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hJ₀ : ∀ t, IsSmoothFamily J₀ t) : Family σ J J₀ L where
  number := 1
  number_pos := one_pos
  branch t _ _ _ := J₀ t
  comp_self t _ _ _ := (hJ₀ t).isAlmostComplexStructure.comp_self
  contMDiff t _ _ := (hJ₀ t).isAlmostComplexStructure.contMDiff.comp contMDiff_snd
  exists_support := ⟨∅, isClosed_empty, empty_disjoint _, fun _ _ _ _ _ _ => rfl⟩
  continuity t _ _ _ _ _ _ hK _ hε := (tendsto_fst.eventually
    ((hJ₀ t).eventually_forall_isWithin (hJ t) (hσ t) hK hε)).mono fun _ hq => ⟨1, fun _ _ _ => hq⟩

section Within

variable {σ : SymplecticForm 𝓘(ℝ, E) X} {J A C : EndoField E X} {x : X} {δ η s : ℝ}
  (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 20)
  (hC : IsWithin σ J δ x (C x) (J x))
include hJ hσ hδ hδ' hC

/-- Carried structures are near `J`. -/
theorem isWithin_carriedField (hA : IsWithin σ J δ x (A x) (J x)) (hs : s ∈ Icc (0 : ℝ) 1) :
    IsWithin σ J (4 * δ) x (carriedField A J C s x) (J x) := by
  have h1 := isWithin_smul_coefficient hJ hσ hδ (by linarith) hC hs
  have h2 : IsWithin σ J (3 * δ) x (carriedField A J C s x) (A x) :=
    (isWithin_iff_structureNorm hσ (by positivity)).2 (apply_conjugateStructure_sub_le
      (structureNorm_apply hσ hJ) (isUnit_one_add_smul_coefficient hJ hσ hδ (by linarith) hC hs) hδ'
        ((isWithin_iff_structureNorm hσ hδ).1 hA) hδ (by linarith)
          ((isWithin_zero_iff_structureNorm hσ hδ).1 h1))
  exact (by ring : 3 * δ + δ = 4 * δ) ▸ isWithin_add hσ (by positivity) hδ h2 hA

/-- The structure `C`, carried to `J` itself. -/
theorem carriedField_self
    (hC' : (C x).comp (C x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    carriedField J J C 1 x = C x := by
  rw [carriedField, one_smul]
  exact conjugateStructure_coefficient (hJ.comp_self x) hC'
    (isUnit_structureAt_add_of_isWithin hJ hσ hδ (by linarith) hC)

/-- Near `J` the carried structures are near the given one. -/
theorem isWithin_carriedField_one
    (hC' : (C x).comp (C x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) (hη : 0 ≤ η)
    (hA : IsWithin σ J η x (A x) (J x)) :
    IsWithin σ J (2 * η) x (carriedField A J C 1 x) (C x) := by
  let c : E →L[ℝ] E := coefficient (structureAt J x) (structureAt C x)
  have hc : IsUnit (1 + c) := by
    simpa using isUnit_one_add_smul_coefficient hJ hσ hδ (by linarith) hC (s := 1) (by simp)
  have hc' (v : E) : structureNorm hσ x (c v) ≤ δ * structureNorm hσ x v := by
    simpa using (isWithin_zero_iff_structureNorm hσ hδ).1
      (isWithin_smul_coefficient hJ hσ hδ (by linarith) hC (s := 1) (by simp)) v
  rw [← carriedField_self hJ hσ hδ hδ' hC hC']
  refine (isWithin_iff_structureNorm hσ (by positivity)).2 fun v => ?_
  let w : E := Ring.inverse (1 + c) v
  have h1 : (1 + c) w = v := congrArg (· v) (Ring.mul_inverse_cancel _ hc)
  have h2 : (carriedField A J C 1 x - carriedField J J C 1 x) v =
      (structureAt A x - structureAt J x) w + c ((structureAt A x - structureAt J x) w) := by
    simp only [carriedField, one_smul]
    show (1 + c) (structureAt A x w) - (1 + c) (structureAt J x w) = _
    rw [← map_sub]
    rfl
  have h3 : structureNorm hσ x ((structureAt A x - structureAt J x) w) ≤ η * structureNorm hσ x w :=
    (isWithin_iff_structureNorm hσ hη).1 hA w
  have h4 := hc' ((structureAt A x - structureAt J x) w)
  have h5 := map_sub_le_add (structureNorm hσ x) (w + c w) (c w)
  rw [add_sub_cancel_right, show w + c w = v from h1] at h5
  have h6 := apply_nonneg (structureNorm hσ x) w
  rw [h2]
  refine (map_add_le_add (structureNorm hσ x) _ _).trans ?_
  nlinarith [hc' w, mul_le_mul_of_nonneg_left h3 hδ, mul_nonneg hη h6]

end Within

/-- **Paths with two given ends** exist. -/
theorem exists_hasEnd (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hJ₀ : ∀ t, IsSmoothFamily J₀ t) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    (hσJ : ∀ t₀ ∈ ({0, 1} : Set ℝ), ∀ t, |t - t₀| ≤ 2 * d → σ t = σ t₀ ∧ J t = J t₀) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 20)
    (hJJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsWithin (σ t) (J t) δ x (J₀ t x) (J t x))
    (Λ₀ : StaticFamily (σ 0) (J 0) L) (hΛ₀ : Λ₀.IsSmall δ) (Λ₁ : StaticFamily (σ 1) (J 1) L)
    (hΛ₁ : Λ₁.IsSmall δ) :
    ∃ Γ : Family σ J J₀ L, HasEnd Γ 0 Λ₀ d ∧ HasEnd Γ 1 Λ₁ d ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
        IsWithin (σ t) (J t) (4 * δ) x (Γ.branch t u k p x) (J t x)) ∧
      ∀ x, (∀ u k p, Λ₀.branch () u k p x = J 0 x) → (∀ u k p, Λ₁.branch () u k p x = J 1 x) →
        ∀ t u k p, Γ.branch t u k p x = J₀ t x := by
  let χ (t₀ t : ℝ) : ℝ := max 0 (min 1 (2 - |t - t₀| / d))
  have hχ (t₀) : Continuous (χ t₀) := by fun_prop
  have hχ' (t₀ t) : χ t₀ t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ0 {t₀ t} (h : 2 * d ≤ |t - t₀|) : χ t₀ t = 0 :=
    max_eq_left ((min_le_right _ _).trans (by
      rw [sub_nonpos, le_div_iff₀ hd]
      exact h))
  have hχ1 {t₀ t} (h : |t - t₀| ≤ d) : χ t₀ t = 1 := by
    show max 0 (min 1 (2 - |t - t₀| / d)) = 1
    rw [min_eq_left (by linarith [(div_le_one hd).2 h]), max_eq_right zero_le_one]
  have hor {t₀} (ht₀ : t₀ ∈ ({0, 1} : Set ℝ)) (t) :
      (∀ᶠ s in 𝓝 t, χ t₀ s = 0) ∨ σ t = σ t₀ ∧ J t = J t₀ := by
    by_cases h : |t - t₀| ≤ 2 * d
    · exact .inr (hσJ t₀ ht₀ t h)
    · exact .inl (((continuous_id.sub continuous_const).abs.continuousAt.eventually
        (lt_mem_nhds (not_le.1 h))).mono fun s hs => hχ0 hs.le)
  let Γ₀ := (pathFamily σ J L hJ hσ hJ₀).withEnd Λ₀ (hJ 0) (hσ 0) (hχ 0) (hχ' 0) (hor (by simp)) hδ
    (by linarith) hΛ₀
  let Γ := Γ₀.withEnd Λ₁ (hJ 1) (hσ 1) (hχ 1) (hχ' 1) (hor (by simp)) hδ (by linarith) hΛ₁
  let c₁ (k : Fin Γ.number) : Fin Λ₁.number := (finProdFinEquiv.symm k).2
  let c₀ (k : Fin Γ.number) : Fin Λ₀.number := (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2
  have hc₁ : IsRepeated c₁ := isRepeated_snd _ _
  have hc₀ : IsRepeated c₀ := (isRepeated_snd _ _).comp (isRepeated_fst _ _)
  have h2 {t} (ht : χ 1 t = 0) (u k p) : Γ.branch t u k p =
      carriedField (J₀ t) (J 0) (Λ₀.branch () u (c₀ k) p) (χ 0 t) := by
    show carriedField _ _ _ (χ 1 t) = _
    rw [ht, carriedField_zero]
    rfl
  have h3 {t} (ht : χ 0 t = 0) (u k p) : Γ.branch t u k p =
      carriedField (J₀ t) (J 1) (Λ₁.branch () u (c₁ k) p) (χ 1 t) := by
    show carriedField (carriedField (J₀ t) _ _ (χ 0 t)) _ _ _ = _
    rw [ht, carriedField_zero]
  have h4 {t} (ht : |t - 0| ≤ 2 * d) : χ 1 t = 0 := hχ0 (by
    rw [sub_zero, abs_le] at ht
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith)
  have h5 {t} (ht : |t - 1| ≤ 2 * d) : χ 0 t = 0 := hχ0 (by
    rw [abs_le] at ht
    rw [sub_zero, abs_of_pos (by linarith)]
    linarith)
  refine ⟨Γ, ⟨c₀, hc₀, fun t ht => ⟨hσJ 0 (by simp) t (by linarith), fun u k p => ?_⟩⟩,
    ⟨c₁, hc₁, fun t ht => ⟨hσJ 1 (by simp) t (by linarith), fun u k p => ?_⟩⟩,
    fun t ht u k p x => ?_, fun x h0 h1 t u k p => ?_⟩
  · rw [h2 (h4 (by linarith)), hχ1 ht]
  · rw [h3 (h5 (by linarith)), hχ1 ht]
  · have h6 := hJJ t ht x
    by_cases h7 : |t - 0| ≤ 2 * d
    · rw [h2 (h4 h7)]
      rw [(hσJ 0 (by simp) t h7).1, (hσJ 0 (by simp) t h7).2] at h6 ⊢
      exact isWithin_carriedField (hJ 0) (hσ 0) hδ hδ' (hΛ₀ () u _ p x) h6 (hχ' 0 t)
    rw [h3 (hχ0 (not_le.1 h7).le)]
    by_cases h8 : |t - 1| ≤ 2 * d
    · rw [(hσJ 1 (by simp) t h8).1, (hσJ 1 (by simp) t h8).2] at h6 ⊢
      exact isWithin_carriedField (hJ 1) (hσ 1) hδ hδ' (hΛ₁ () u _ p x) h6 (hχ' 1 t)
    · rw [hχ0 (not_le.1 h8).le, carriedField_zero]
      exact isWithin_mono (hσ t) hδ (by linarith) h6
  · show carriedField (carriedField (J₀ t) _ _ _) _ _ _ x = _
    rw [carriedField_of_eq (h1 u _ p), carriedField_of_eq (h0 u _ p)]

end BareCurves
