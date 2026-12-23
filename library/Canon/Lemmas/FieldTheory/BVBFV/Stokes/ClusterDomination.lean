/-
Domination of products against covectors at a contracting cluster.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.TameFactors
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterStrata

/-!
# Domination at a cluster which is alone at its point

On a compact set of straight coordinates, near a configuration where a cluster is alone at its
point, a covector times a product of regular factors, pulled back by the contraction of the
cluster at a small scale and evaluated on the standard frame, is dominated by one locally
integrable function, in proportion to the bound of the pulled-back covector.

* `BVBFV.exists_boundaryScaling_bound`, `BVBFV.exists_interiorScaling_bound`: the domination.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Module
open scoped Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}

/-- A covector bounded on a set of vectors times forms bounded there. -/
theorem exists_wedgeValue_cons_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : Type*} (L : List J) (q : J → ℕ) (R : ℝ) (N : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (s : Set V) (a : ∀ i, V [⋀^Fin (q i)]→L[ℝ] ℝ) (α : V [⋀^Fin 1]→L[ℝ] ℝ)
      (A : ℝ), 0 ≤ A → (∀ i ∈ L, ∀ u : Fin (q i) → V, (∀ j, u j ∈ s) → |a i u| ≤ R) →
      (∀ y ∈ s, |α fun _ => y| ≤ A) →
      ∀ w : Fin N → V, (∀ j, w j ∈ s) →
        |wedgeValue (⟨1, α⟩ :: L.map fun i => (⟨q i, a i⟩ : HomForm V)) w| ≤ A * c := by
  obtain ⟨C, hC0, hC⟩ := exists_wedgeValue_bound (V := V) L q |R| (abs_nonneg R) (L.map q).sum
  refine ⟨((1 : ℝ) * ((L.map q).sum).factorial)⁻¹ *
      ∑ _σ : Equiv.Perm (Fin (1 + (L.map q).sum)), C,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hC0), fun s a α A hA ha hα w hw => ?_⟩
  by_cases hN : 1 + (L.map q).sum = N
  · rw [wedgeValue_cons _ _ (degreeSum_map L q a) hN, abs_mul, abs_of_nonneg (by positivity),
      ← mul_assoc, mul_comm A, mul_assoc, Finset.mul_sum (Finset.univ) _ A,
      Nat.factorial_one, Nat.cast_one]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun σ _ => ?_)) (by positivity)
    have hσ : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hσ, one_mul, abs_mul]
    refine mul_le_mul ?_ (hC s a (fun i hi u hu => (ha i hi u hu).trans (le_abs_self R)) _
      fun j => hw _) (abs_nonneg _) hA
    refine le_trans (le_of_eq (congrArg (fun u => |α u|) (funext fun i => ?_)))
      (hα _ (hw (Fin.cast hN (σ (Fin.castAdd (L.map q).sum 0)))))
    rw [Subsingleton.elim i 0]
    rfl
  · rw [wedgeValue_of_degree_ne _ (by
        show 1 + degreeSum _ ≠ N
        rwa [degreeSum_map]), abs_zero]
    exact mul_nonneg hA (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hC0))

variable {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}
  {G : GaugeData n P.M P.N} {K : Set (ConfigurationVector n k m)}
  {S : List (PointFactor n k m P.M P.N)}

/-- **Domination for a change of scale.** Maps which send the tame vectors at `M z` to tame vectors
at configurations in a compact set pull products against covectors back to dominated forms. -/
theorem exists_pulledProduct_bound (heta : IsSmoothOnTwoPoints P G.eta) (hK : IsCompact K)
    (hKs : K ⊆ straightRegion P x₀ y₀) (hKap : ∀ v ∈ K, IsApart P x₀ y₀ v)
    (hS : ∀ j ∈ S, j.IsRegular) (M : ConfigurationVector n k m ≃L[ℝ] ConfigurationVector n k m)
    (C' : ℝ → ℝ) :
    ∃ g : ConfigurationVector n k m → ℝ,
      (∀ B : Set (ConfigurationVector n k m), Bornology.IsBounded B → IntegrableOn g B) ∧
      ∀ (T : ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m) z, T z ∈ K →
        T z ∈ straightInterior P x₀ y₀ → IsSeparated (straightCentre P x₀ y₀) (M z) →
        (∀ C ξ, IsClusterTame (straightCentre P x₀ y₀) C (M z) (M ξ) →
          IsClusterTame (straightCentre P x₀ y₀) (C' C) (T z) (T ξ)) →
        ∀ (α : ConfigurationVector n k m [⋀^Fin 1]→L[ℝ] ℝ) (A : ℝ), 0 ≤ A →
          (∀ ξ, |α fun _ => T ξ| ≤ A * ‖ξ‖) →
          |wedgeValue ((⟨1, α⟩ : HomForm (ConfigurationVector n k m)) ::
              S.map fun j => ⟨j.degree, straightValue P x₀ y₀ G (T z) j⟩)
            (T ∘ configurationBasis n k m)| ≤ A * g z := by
  classical
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  let e : Basis (Fin (k * (n + 1) + m * n)) ℝ (ConfigurationVector n k m) :=
    (configurationBasis n k m).map M.symm.toLinearEquiv
  obtain ⟨C, g, hg, hbound⟩ := exists_linearCoordinates_bound (straightCentre P x₀ y₀) volume
    (M : ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m) e (fun i => by simp [e])
  obtain ⟨R, hR0, hR⟩ :=
    exists_straightValue_uniform_bound (G := G) hK hKs hKap heta (C' C) S hS
  obtain ⟨c, hc, hwedge⟩ := exists_wedgeValue_cons_bound (V := ConfigurationVector n k m) S
    (fun j => j.degree) R (k * (n + 1) + m * n)
  let L : ℝ := ‖(M.symm : ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m)‖ * |C|
  refine ⟨fun z => |e.det (configurationBasis n k m)| * (L * c * g z),
    fun B hB => ((hg B hB).const_mul _).const_mul _, fun T z hz hint hsep htame α A hA hα => ?_⟩
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue
    ((⟨1, α⟩ : HomForm (ConfigurationVector n k m)) ::
      S.map fun j => ⟨j.degree, straightValue P x₀ y₀ G (T z) j⟩) (k * (n + 1) + m * n)
  have hb : |Ω (T ∘ e)| ≤ A * L * c * g z := by
    refine hbound z hsep T.toLinearMap Ω (A * L * c) fun ξ hξ => ?_
    rw [hΩ]
    refine hwedge {y | ∃ ξ, ‖ξ‖ ≤ L ∧ y = T ξ ∧
        IsClusterTame (straightCentre P x₀ y₀) (C' C) (T z) y}
      (fun j => straightValue P x₀ y₀ G (T z) j) α (A * L) (mul_nonneg hA (by positivity))
      (fun j hj u hu => hR j hj (T z) ⟨hz, hint⟩ u fun i => ?_) (fun y hy => ?_)
      _ fun i => ⟨ξ i, ?_, rfl, htame C _ (hξ i)⟩
    · obtain ⟨_, -, -, h⟩ := hu i
      exact h
    · obtain ⟨η, hη, rfl, -⟩ := hy
      exact (hα η).trans (mul_le_mul_of_nonneg_left hη hA)
    · have h := (M.symm : ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m).le_opNorm
        (M (ξ i))
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
      exact h.trans (mul_le_mul_of_nonneg_left ((hξ i).1.trans (le_abs_self C)) (norm_nonneg _))
  have hdet : Ω (T ∘ configurationBasis n k m) =
      Ω (T ∘ e) * e.det (configurationBasis n k m) := by
    have h := congrArg (fun f => f (configurationBasis n k m))
      ((Ω.compLinearMap T.toLinearMap).eq_smul_basis_det e)
    simpa [Function.comp_def] using h
  rw [← hΩ, hdet, abs_mul]
  calc |Ω (T ∘ e)| * |e.det (configurationBasis n k m)|
      ≤ A * L * c * g z * |e.det (configurationBasis n k m)| :=
        mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    _ = A * (|e.det (configurationBasis n k m)| * (L * c * g z)) := by ring

section Boundary

variable {k' kOut m' mOut : ℕ} {σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k}
  {π : Fin m' ⊕ Fin mOut ≃ Fin m}

/-- At a configuration where only the cluster meets, no centre is shared with the outside. -/
theorem boundaryClusterSet_iff_of_generic (h : (x₀, y₀) ∈ boundaryGenericLocus P σ π) {p q}
    (hpq : straightCentre P x₀ y₀ p = straightCentre P x₀ y₀ q) :
    p ∈ boundaryClusterSet σ π ↔ q ∈ boundaryClusterSet σ π := by
  have hin : ∀ r ∈ boundaryClusterSet σ π,
      straightCentre P x₀ y₀ r = x₀ (σ (Sum.inl 0)) := by
    rintro _ ⟨i | i, rfl⟩
    · exact h.1.2.1 i
    · exact h.1.2.2 i
  have hout : ∀ r ∉ boundaryClusterSet σ π,
      straightCentre P x₀ y₀ r ≠ x₀ (σ (Sum.inl 0)) := by
    intro r hr
    rcases r with v | b
    · obtain ⟨i | i, rfl⟩ := σ.surjective v
      · exact absurd ⟨Sum.inl i, rfl⟩ hr
      · exact h.2.1 i
    · obtain ⟨i | i, rfl⟩ := π.surjective b
      · exact absurd ⟨Sum.inr i, rfl⟩ hr
      · exact h.2.2 i
  exact ⟨fun hp => by_contra fun hq => hout q hq (hpq ▸ hin p hp),
    fun hq => by_contra fun hp => hout p hp (hpq.symm ▸ hin q hq)⟩

/-- A configuration is separated when its contraction is. -/
theorem isSeparated_of_boundaryScaling
    (hcl : ∀ p q, straightCentre P x₀ y₀ p = straightCentre P x₀ y₀ q →
      (p ∈ boundaryClusterSet σ π ↔ q ∈ boundaryClusterSet σ π))
    {t : ℝ} (ht : 0 < t) {z : BoundaryModel n k' kOut m' mOut}
    (h : IsSeparated (straightCentre P x₀ y₀) (boundaryModelMap σ π t z)) :
    IsSeparated (straightCentre P x₀ y₀) (boundaryModelMap σ π 1 z) := by
  refine ⟨fun v => ?_, fun p q hpq hne he => h.2 p q hpq hne ?_⟩
  · have hv : 0 < configurationPosition (Sum.inl v) (boundaryModelMap σ π t z) 0 := h.1 v
    show 0 < configurationPosition (Sum.inl v) (boundaryModelMap σ π 1 z) 0
    by_cases hp : Sum.inl v ∈ boundaryClusterSet σ π
    · rw [configurationPosition_boundaryModelMap_of_mem σ π hp t] at hv
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, horizontalLift_apply_zero,
        smul_eq_mul, zero_add, sub_zero] at hv
      exact pos_of_mul_pos_right hv ht.le
    · rwa [configurationPosition_boundaryModelMap_of_notMem σ π hp t] at hv
  · by_cases hp : p ∈ boundaryClusterSet σ π
    · rw [configurationPosition_boundaryModelMap_of_mem σ π hp t,
        configurationPosition_boundaryModelMap_of_mem σ π ((hcl p q hpq).1 hp) t, he]
    · rw [configurationPosition_boundaryModelMap_of_notMem σ π hp t,
        configurationPosition_boundaryModelMap_of_notMem σ π
          (fun hq => hp ((hcl p q hpq).2 hq)) t, he]

/-- **Domination at a cluster at the boundary**, uniformly in the scale. -/
theorem exists_boundaryScaling_bound (heta : IsSmoothOnTwoPoints P G.eta)
    (hgen : (x₀, y₀) ∈ boundaryGenericLocus P σ π) (hK : IsCompact K)
    (hKs : K ⊆ straightRegion P x₀ y₀) (hKap : ∀ v ∈ K, IsApart P x₀ y₀ v)
    (hS : ∀ j ∈ S, j.IsRegular) :
    ∃ g : ConfigurationVector n k m → ℝ,
      (∀ B : Set (ConfigurationVector n k m), Bornology.IsBounded B → IntegrableOn g B) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ v, boundaryScaling σ π t v ∈ K →
        boundaryScaling σ π t v ∈ straightInterior P x₀ y₀ →
        ∀ (α : ConfigurationVector n k m [⋀^Fin 1]→L[ℝ] ℝ) (A : ℝ), 0 ≤ A →
          (∀ ξ, |α fun _ => boundaryScaling σ π t ξ| ≤ A * ‖ξ‖) →
          |wedgeValue ((⟨1, α⟩ : HomForm (ConfigurationVector n k m)) ::
              S.map fun j => ⟨j.degree, straightValue P x₀ y₀ G (boundaryScaling σ π t v) j⟩)
            (boundaryScaling σ π t ∘ configurationBasis n k m)| ≤ A * g v := by
  have hcl := fun p q => boundaryClusterSet_iff_of_generic (p := p) (q := q) hgen
  choose C' hC' using exists_boundaryModelMap_tame (n := n) σ π
    (cl := straightCentre P x₀ y₀) hcl
  obtain ⟨g, hg, hbound⟩ := exists_pulledProduct_bound (G := G) heta hK hKs hKap hS
    (ContinuousLinearEquiv.refl ℝ _) C'
  refine ⟨g, hg, fun t ht ht1 v hv hint => ?_⟩
  have hM : ∀ w : ConfigurationVector n k m,
      boundaryModelMap σ π 1 (boundaryModelCoordinates σ π w) = w :=
    boundaryModelMap_coordinates σ π
  have hsep : IsSeparated (straightCentre P x₀ y₀) v :=
    hM v ▸ isSeparated_of_boundaryScaling hcl ht (z := boundaryModelCoordinates σ π v)
      (isSeparated_of_mem_straightInterior hint)
  refine hbound (boundaryScaling σ π t) v hv hint hsep fun C ξ hξ => ?_
  refine hC' C t ht ht1 (boundaryModelCoordinates σ π v) (boundaryModelCoordinates σ π ξ)
    (fun p => ?_) ?_
  · rw [hM]
    rcases p with i | b
    · exact (hsep.1 i).le
    · simp [configurationPosition_inr, horizontalLift_apply_zero]
  · rw [hM, hM]
    exact hξ

end Boundary

section Interior

variable {j kOut : ℕ} {σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k}

/-- At a configuration where only the cluster meets, off the boundary, no centre is shared with
the outside. -/
theorem interiorClusterSet_iff_of_generic (h : (x₀, y₀) ∈ interiorGenericLocus P σ) {p q}
    (hpq : straightCentre P x₀ y₀ p = straightCentre P x₀ y₀ q) :
    p ∈ interiorClusterSet (m := m) σ ↔ q ∈ interiorClusterSet (m := m) σ := by
  have hin : ∀ r ∈ interiorClusterSet (m := m) σ,
      straightCentre P x₀ y₀ r = x₀ (σ (Sum.inl 0)) := by
    rintro _ ⟨i, rfl⟩
    exact h.1 i
  have hout : ∀ r ∉ interiorClusterSet (m := m) σ,
      straightCentre P x₀ y₀ r ≠ x₀ (σ (Sum.inl 0)) := by
    intro r hr
    rcases r with v | b
    · obtain ⟨i | i, rfl⟩ := σ.surjective v
      · exact absurd ⟨i, rfl⟩ hr
      · exact h.2.2 i
    · intro he
      refine ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 h.2.1 ?_
      show (𝓡∂ (n + 1)).IsBoundaryPoint (x₀ (σ (Sum.inl 0)))
      rw [← he]
      exact isBoundaryPoint_incl P (y₀ b)
  exact ⟨fun hp => by_contra fun hq => hout q hq (hpq ▸ hin p hp),
    fun hq => by_contra fun hp => hout p hp (hpq.symm ▸ hin q hq)⟩

/-- Scaling the relative positions by a nonzero number is invertible. -/
def interiorScalingEquiv (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k) {t : ℝ} (ht : t ≠ 0) :
    ConfigurationVector n k m ≃L[ℝ] ConfigurationVector n k m :=
  ContinuousLinearEquiv.equivOfInverse (interiorScaling σ t) (interiorScaling σ t⁻¹)
    (fun w => by
      have h := interiorModelMap_smul σ 1 t (interiorModelCoordinates σ w).1
        (interiorModelCoordinates σ w).2
      rw [one_mul] at h
      simp only [interiorScaling, ContinuousLinearMap.comp_apply]
      rw [← h, interiorModelCoordinates_modelMap, interiorModelMap_smul, inv_mul_cancel₀ ht]
      exact interiorModelMap_coordinates σ w)
    fun w => by
      have h := interiorModelMap_smul σ 1 t⁻¹ (interiorModelCoordinates σ w).1
        (interiorModelCoordinates σ w).2
      rw [one_mul] at h
      simp only [interiorScaling, ContinuousLinearMap.comp_apply]
      rw [← h, interiorModelCoordinates_modelMap, interiorModelMap_smul, mul_inv_cancel₀ ht]
      exact interiorModelMap_coordinates σ w

/-- **Domination at a cluster in the interior**, uniformly in small scales, where the relative
positions are bounded and the point of collapse keeps away from the boundary. -/
theorem exists_interiorScaling_bound (heta : IsSmoothOnTwoPoints P G.eta)
    (hgen : (x₀, y₀) ∈ interiorGenericLocus P σ) (hK : IsCompact K)
    (hKs : K ⊆ straightRegion P x₀ y₀) (hKap : ∀ v ∈ K, IsApart P x₀ y₀ v)
    (hS : ∀ j ∈ S, j.IsRegular) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ (t₀ : ℝ) (g : ConfigurationVector n k m → ℝ), 0 < t₀ ∧
      (∀ B : Set (ConfigurationVector n k m), Bornology.IsBounded B → IntegrableOn g B) ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ v, interiorScaling σ t v ∈ K →
        interiorScaling σ t v ∈ straightInterior P x₀ y₀ →
        ‖(interiorModelCoordinates σ v).2‖ ≤ R →
        δ ≤ configurationPosition (Sum.inl (σ (Sum.inl 0))) v 0 →
        ∀ (α : ConfigurationVector n k m [⋀^Fin 1]→L[ℝ] ℝ) (A : ℝ), 0 ≤ A →
          (∀ ξ, |α fun _ => interiorScaling σ t ξ| ≤ A * ‖ξ‖) →
          |wedgeValue ((⟨1, α⟩ : HomForm (ConfigurationVector n k m)) ::
              S.map fun i => ⟨i.degree, straightValue P x₀ y₀ G (interiorScaling σ t v) i⟩)
            (interiorScaling σ t ∘ configurationBasis n k m)| ≤ A * g v := by
  have hcl := fun p q => interiorClusterSet_iff_of_generic (p := p) (q := q) hgen
  choose C' hC' using fun C => exists_interiorModelMap_tame (n := n) σ
    (cl := straightCentre P x₀ y₀) hcl C (half_pos hδ)
  set t₀ := δ / (2 * (|R| + 1))
  have ht₀ : 0 < t₀ := div_pos hδ (by positivity)
  obtain ⟨g, hg, hbound⟩ := exists_pulledProduct_bound (G := G) heta hK hKs hKap hS
    (interiorScalingEquiv σ ht₀.ne') C'
  refine ⟨t₀, g, ht₀, hg, fun t ht htt v hv hint hR hfoot => ?_⟩
  set b := (interiorModelCoordinates σ v).1
  set s := (interiorModelCoordinates σ v).2
  have hscale : ∀ (a : ℝ) (w : ConfigurationVector n k m), interiorScaling σ a w =
      interiorModelMap σ (a / t₀) ((interiorModelCoordinates σ w).1,
        t₀ • (interiorModelCoordinates σ w).2) := fun a w => by
    rw [interiorModelMap_smul, div_mul_cancel₀ a ht₀.ne']
    rfl
  have hM : ∀ w : ConfigurationVector n k m, interiorScalingEquiv σ ht₀.ne' w =
      interiorModelMap σ 1 ((interiorModelCoordinates σ w).1,
        t₀ • (interiorModelCoordinates σ w).2) := fun w => by
    rw [← div_self ht₀.ne', ← hscale]
    rfl
  have hb0 : δ ≤ b.1 0 0 := by
    have h := interiorModelMap_fst_first σ 1 (interiorModelCoordinates σ v)
    rw [interiorModelMap_coordinates] at h
    rwa [configurationPosition_inl, h] at hfoot
  have hhigh : ∀ i, δ / 2 ≤ (interiorModelMap σ 1 (b, t₀ • s)).1 (σ (Sum.inl i)) 0 := fun i => by
    rw [interiorModelMap_fst_inl, one_smul]
    have hn : ‖interiorModelBulk i (b, t₀ • s)‖ ≤ t₀ * |R| := by
      rw [interiorModelBulk_apply]
      have hts : ‖t₀ • s‖ ≤ t₀ * |R| := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht₀]
        exact mul_le_mul_of_nonneg_left (hR.trans (le_abs_self R)) ht₀.le
      obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
      · simpa using mul_nonneg ht₀.le (abs_nonneg R)
      · exact ((norm_le_pi_norm (t₀ • s) i).trans hts)
    have hsmall : t₀ * |R| ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [abs_nonneg R]
    have := ((PiLp.norm_apply_le (interiorModelBulk i (b, t₀ • s)) 0).trans hn).trans hsmall
    rw [Real.norm_eq_abs, abs_le] at this
    simp only [PiLp.add_apply]
    linarith [this.1]
  have hts : t / t₀ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht ht₀, (div_le_one ht₀).2 htt⟩
  have hsepT := isSeparated_of_mem_straightInterior hint
  rw [hscale] at hsepT
  have hsep : IsSeparated (straightCentre P x₀ y₀) (interiorModelMap σ 1 (b, t₀ • s)) := by
    refine ⟨fun w => ?_, fun p q hpq hne he => hsepT.2 p q hpq hne ?_⟩
    · obtain ⟨i | i, rfl⟩ := σ.surjective w
      · exact (half_pos hδ).trans_le (hhigh i)
      · have h := hsepT.1 (σ (Sum.inr i))
        rwa [interiorModelMap_fst_inr] at h ⊢
    · by_cases hp : p ∈ interiorClusterSet (m := m) σ
      · rw [configurationPosition_interiorModelMap_of_mem σ hp,
          configurationPosition_interiorModelMap_of_mem σ ((hcl p q hpq).1 hp), he]
      · rw [configurationPosition_interiorModelMap_of_notMem σ hp,
          configurationPosition_interiorModelMap_of_notMem σ
            (fun hq => hp ((hcl p q hpq).2 hq)), he]
  refine hbound (interiorScaling σ t) v hv hint (by rw [hM]; exact hsep) fun C ξ hξ => ?_
  rw [hM, hM] at hξ
  rw [hscale, hscale]
  refine hC' C _ hts.1 hts.2 _ _ (fun p => ?_) hhigh hξ
  rcases p with w | c
  · exact (hsep.1 w).le
  · simp [configurationPosition_inr, horizontalLift_apply_zero]

end Interior

end BVBFV
