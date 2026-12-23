/-
Perturbations of almost complex structures, moved by fields of endomorphisms.
-/
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.Coefficient

/-!
# Perturbations moved by templates

A perturbation is conjugated by the sum of the identity and a combination of smooth fields of
endomorphisms with compact support.  The result is a perturbation, and it is small for small
coefficients.

## Main definition

* `BareCurves.Family.move`: the moved perturbation.

## Main result

* `BareCurves.Family.exists_forall_isWithin`: it is small.
-/

open Bundle Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A A' B B' : E →L[ℝ] E}

/-- Conjugates by products. -/
private theorem conjugateStructure_conjugateStructure (A : E →L[ℝ] E) (hB : IsUnit (1 + B))
    (hB' : IsUnit (1 + B')) : IsUnit (1 + (B' - B) * Ring.inverse (1 + B)) ∧
      conjugateStructure (conjugateStructure A B) ((B' - B) * Ring.inverse (1 + B)) =
        conjugateStructure A B' := by
  obtain ⟨g, hg⟩ := hB
  obtain ⟨g', hg'⟩ := hB'
  have h1 : 1 + (B' - B) * Ring.inverse (1 + B) = ↑(g' * g⁻¹) := by
    rw [← hg, Ring.inverse_unit, Units.val_mul, hg', show B' - B = 1 + B' - g by rw [hg]; abel,
      sub_mul, Units.mul_inv, add_sub_cancel]
  refine ⟨h1 ▸ Units.isUnit _, ?_⟩
  rw [conjugateStructure, conjugateStructure, conjugateStructure, h1, ← hg, ← hg',
    Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev, inv_inv]
  simp [mul_assoc]

/-- Sums of the identity and a map that are invertible are so in other coordinates. -/
private theorem isUnit_one_add_conj (hB : IsUnit (1 + B)) (T : E ≃L[ℝ] E) :
    IsUnit (1 + (T : E →L[ℝ] E) ∘L B ∘L (T.symm : E →L[ℝ] E)) := by
  have h := (MulEquiv.isUnit_map T.conjContinuousAlgEquiv).2 hB
  rwa [map_add, map_one] at h

variable {p : Seminorm ℝ E} {a η : ℝ}

/-- Conjugation by a map that is close to the identity moves a bounded map little. -/
private theorem conjugateStructure_sub_le (hB : IsUnit (1 + B)) (ha : 0 ≤ a) (h0 : 0 ≤ η)
    (h1 : η ≤ 1 / 2) (hA : ∀ v, p (A v) ≤ a * p v) (hB' : ∀ v, p (B v) ≤ η * p v) (v : E) :
    p ((conjugateStructure A B - A) v) ≤ 4 * a * η * p v := by
  have h2 := mul_conjugateStructure_sub_le hB ha h0 (h1.trans one_half_lt_one.le) hA hB' v
  nlinarith [apply_nonneg p ((conjugateStructure A B - A) v)]

/-- Conjugates of maps near a bounded map. -/
private theorem conjugateStructure_sub_le_of_le {M ε ε' : ℝ} (hB : IsUnit (1 + B)) (hM : 0 ≤ M)
    (hε : 0 ≤ ε) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) (h : 4 * (ε + M) * η ≤ ε' - ε)
    (hA : ∀ v, p (A v) ≤ M * p v) (hA' : ∀ v, p ((A' - A) v) ≤ ε * p v)
    (hB' : ∀ v, p (B v) ≤ η * p v) (v : E) :
    p ((conjugateStructure A' B - A) v) ≤ ε' * p v := by
  have h2 := conjugateStructure_sub_le (A := A') hB (add_nonneg hε hM) h0 h1 (fun v => by
    have h3 := map_add_le_add p ((A' - A) v) (A v)
    rw [← add_apply, sub_add_cancel] at h3
    linarith [hA v, hA' v]) hB' v
  have h3 := map_add_le_add p ((conjugateStructure A' B - A') v) ((A' - A) v)
  rw [← add_apply, sub_add_sub_cancel] at h3
  have h4 := mul_le_mul_of_nonneg_right h (apply_nonneg p v)
  linarith [hA' v]

/-- Conjugates of nearby maps by nearby maps are close to each other. -/
theorem conjugateStructure_sub_conjugateStructure_le {M δ : ℝ} (hB : IsUnit (1 + B))
    (hB' : IsUnit (1 + B')) (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hδM : M * δ ≤ 1 / 2)
    (h1 : ∀ v, p (B v) ≤ M * p v) (h2 : ∀ v, p (Ring.inverse (1 + B) v) ≤ M * p v)
    (h3 : ∀ v, p (A v) ≤ M * p v) (h4 : ∀ v, p ((A' - A) v) ≤ δ * p v)
    (h5 : ∀ v, p ((B' - B) v) ≤ δ * p v) (v : E) :
    p ((conjugateStructure A' B' - conjugateStructure A B) v) ≤ 18 * M ^ 4 * δ * p v := by
  obtain ⟨h6, h7⟩ := conjugateStructure_conjugateStructure A' hB hB'
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have h8 (C : E →L[ℝ] E) {b : ℝ} (hb : 0 ≤ b) (hC : ∀ v, p (C v) ≤ b * p v) (v : E) :
      p (((1 + B) * C * Ring.inverse (1 + B)) v) ≤ 2 * M ^ 2 * b * p v := by
    have h9 (v : E) : p ((1 + B) v) ≤ 2 * M * p v := by
      have h10 : p ((1 + B) v) ≤ p v + p (B v) := map_add_le_add p v (B v)
      have h11 := mul_le_mul_of_nonneg_right hM (apply_nonneg p v)
      linarith [h1 v]
    calc _ ≤ 2 * M * (b * (M * p v)) := (h9 _).trans (mul_le_mul_of_nonneg_left ((hC _).trans
          (mul_le_mul_of_nonneg_left (h2 v) hb)) (by positivity))
      _ = _ := by ring
  have h9 (v : E) : p (A' v) ≤ 2 * M * p v := by
    have h10 := map_add_le_add p (A' v - A v) (A v)
    rw [sub_add_cancel] at h10
    have h11 : p (A' v - A v) ≤ M * p v := (h4 v).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (apply_nonneg p v))
    linarith [h3 v]
  have h10 := conjugateStructure_sub_le h6 (by positivity) (by positivity) hδM
    (h8 A' (by positivity) h9) (fun v => by
      calc _ ≤ δ * (M * p v) := (h5 _).trans (mul_le_mul_of_nonneg_left (h2 v) hδ)
        _ = M * δ * p v := by ring) v
  have h11 : p ((conjugateStructure A' B - conjugateStructure A B) v) ≤ 2 * M ^ 2 * δ * p v := by
    have h12 := h8 (A' - A) hδ h4 v
    rwa [mul_sub, sub_mul] at h12
  rw [← conjugateStructure, h7] at h10
  have h12 := map_add_le_add p ((conjugateStructure A' B' - conjugateStructure A' B) v)
    ((conjugateStructure A' B - conjugateStructure A B) v)
  rw [← add_apply, sub_add_sub_cancel] at h12
  have h13 : M ^ 2 * δ * p v ≤ M ^ 4 * δ * p v := by
    gcongr
    norm_num
  linarith

/-- Combinations of bounded maps with small coefficients are small. -/
private theorem sum_smul_apply_le {N : ℕ} {R : Fin N → E →L[ℝ] E} {M : ℝ}
    (h : ∀ j v, p (R j v) ≤ M * p v) (c : Fin N → ℝ) (v : E) :
    p ((∑ j, c j • R j) v) ≤ N * ‖c‖ * M * p v := by
  rw [sum_apply]
  refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (‖c‖ * (M * p v)) fun j _ => ?_).trans_eq ?_)
  · rw [smul_apply, map_smul_eq_mul]
    exact mul_le_mul (norm_le_pi_norm c j) (h j v) (apply_nonneg _ _) (norm_nonneg _)
  · simp
    ring

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

variable [FiniteDimensional ℝ E]

/-- Continuous fields of endomorphisms are bounded on compact sets. -/
private theorem eventually_forall_isWithin (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    {P : Type} [TopologicalSpace P] {D : P → EndoField E X} {Q : Set (P × X)} (hQ : IsCompact Q)
    (hD : ∀ q ∈ Q, ContinuousAt (fun q : P × X => TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
      (D q.1 q.2)) q) :
    ∀ᶠ M : ℝ in atTop, ∀ q ∈ Q, IsWithin σ J M q.2 (D q.1 q.2) 0 := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q ∈ Q,
      IsWithin σ J 1 q.2 (J q.2 + s • D q.1 q.2) (J q.2) := by
    refine hQ.eventually_forall_of_forall_eventually fun q hq => ?_
    obtain ⟨p₀, x₀⟩ := q
    let J' (s : ℝ × P) : EndoField E X := fun x => J x + s.1 • D s.2 x
    have h2 : J' (0, p₀) = J := funext fun x => by simp [J']
    have h3 : ContinuousAt (fun q : (ℝ × P) × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J' q.1 q.2)) ((0, p₀), x₀) := by
      have h4 := ((continuousAt_hom_bundle _ _).1 (hD _ hq)).2
      have h5 := ((continuousAt_hom_bundle _ _).1 (hJ.contMDiff x₀).continuousAt).2
      refine (continuousAt_hom_bundle _ _).2 ⟨continuousAt_snd, ((ContinuousAt.comp
        (f := fun q : (ℝ × P) × X => q.2) h5 continuousAt_snd).add ((continuousAt_fst.comp
          continuousAt_fst).smul (ContinuousAt.comp (f := fun q : (ℝ × P) × X => (q.1.2, q.2)) h4
            (by fun_prop)))).congr (.of_forall fun q => ?_)⟩
      ext v
      simp [ContinuousLinearMap.inCoordinates, J']
    have h4 := eventually_isWithin_of_continuousAt (σ := σ) h3 (h2 ▸ hσ) one_pos
    rw [h2] at h4
    have h5 : Tendsto (fun z : ℝ × (P × X) => ((z.1, z.2.1), z.2.2)) (𝓝 (0, (p₀, x₀)))
        (𝓝 ((0, p₀), x₀)) := Continuous.tendsto (by fun_prop) _
    exact h5.eventually h4
  filter_upwards [tendsto_inv_atTop_zero.eventually h1, eventually_gt_atTop 0] with M hM h0 q hq
  let p := structureNorm hσ q.2
  refine (isWithin_iff_structureNorm hσ h0.le).2 fun v => ?_
  have h2 := (isWithin_iff_structureNorm hσ zero_le_one).1 (hM q hq) v
  rw [add_sub_cancel_left, one_mul] at h2
  have h3 : M⁻¹ * p (D q.1 q.2 v) ≤ p v := by
    have h4 := map_smul_eq_mul p M⁻¹ (D q.1 q.2 v)
    rw [Real.norm_of_nonneg (inv_nonneg.2 h0.le)] at h4
    exact h4.symm.trans_le h2
  rw [sub_zero]
  exact (inv_mul_le_iff₀ h0).1 h3

/-- Smooth fields of endomorphisms are bounded on compact sets. -/
private theorem eventually_forall_isWithin_zero (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) {D : EndoField E X} (hD : ∀ x, IsSmoothEndoAt D x) {K : Set X}
    (hK : IsCompact K) : ∀ᶠ M : ℝ in atTop, ∀ x ∈ K, IsWithin σ J M x (D x) 0 := by
  filter_upwards [eventually_forall_isWithin hJ hσ (D := fun _ : Unit => D)
    (isCompact_singleton (x := ()).prod hK) fun q _ => ContinuousAt.comp (f := Prod.snd)
      (hD q.2).continuousAt continuousAt_snd] with M hM x hx
  exact hM ((), x) ⟨rfl, hx⟩

variable {N : ℕ} {L : Set X} {R : Fin N → EndoField E X}

/-- **Conjugates are uniformly continuous** on compact sets. -/
theorem eventually_forall_isWithin_conjugateStructure {F H P : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace P]
    [ChartedSpace H P] (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    {A B : P → EndoField E X} {Q : Set (P × X)} (hQ : IsCompact Q)
    (hA : ∀ q ∈ Q, ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A q.1 q.2)) q)
    (hB : ∀ q ∈ Q, ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (B q.1 q.2)) q)
    (hu : ∀ q ∈ Q, IsUnit (1 + structureAt (B q.1) q.2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Q,
      ∀ A' B' : TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2, IsUnit (1 + B') →
        IsWithin σ J δ q.2 A' (A q.1 q.2) → IsWithin σ J δ q.2 B' (B q.1 q.2) →
          IsWithin σ J ε q.2 (conjugateStructure (E := E) A' B')
            (conjugateStructure (E := E) (A q.1 q.2) (B q.1 q.2)) := by
  have := FiniteDimensional.complete ℝ E
  let B₁ (y : P) : EndoField E X := fun x => Ring.inverse (1 + structureAt (B y) x : E →L[ℝ] E)
  have hB₁ (q) (hq : q ∈ Q) : ContinuousAt (fun q : P × X => TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (B₁ q.1 q.2)) q := by
    refine (StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := fun _ b => Ring.inverse (1 + b))
      (fun T a b => ?_) (fun T => ?_) (hB q hq) (hB q hq)).continuousAt
    · show Ring.inverse (1 + T.conjContinuousAlgEquiv b) =
        T.conjContinuousAlgEquiv (Ring.inverse (1 + b))
      rw [map_ringInverse, map_add, map_one]
    · obtain ⟨g, hg⟩ := isUnit_one_add_conj (hu q hq) T
      exact ContDiffAt.comp (g := Ring.inverse) (f := fun p : (E →L[ℝ] E) × (E →L[ℝ] E) =>
        1 + p.2) _ (hg ▸ contDiffAt_ringInverse ℝ g) (by fun_prop)
  obtain ⟨M, hM, h1, h2, h3⟩ := ((eventually_ge_atTop 1).and
    ((eventually_forall_isWithin hJ hσ hQ fun q hq => (hA q hq).continuousAt).and
      ((eventually_forall_isWithin hJ hσ hQ fun q hq => (hB q hq).continuousAt).and
        (eventually_forall_isWithin hJ hσ hQ hB₁)))).exists
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have h4 : ∀ᶠ δ in 𝓝 (0 : ℝ), M * δ < 1 / 2 ∧ 18 * M ^ 4 * δ < ε :=
    (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)).and
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))
  filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with δ hδ hδ0 q hq A' B' hB' hA'' hB''
  let p := structureNorm hσ q.2
  have h5 {D : TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2}
      (h : IsWithin σ J M q.2 D 0) (v : E) : p (D v) ≤ M * p v := by
    have h6 := (isWithin_iff_structureNorm hσ hM0.le).1 h v
    rwa [sub_zero] at h6
  have hδ0 : 0 < δ := hδ0
  exact (isWithin_iff_structureNorm hσ hε.le).2 fun v =>
    (conjugateStructure_sub_conjugateStructure_le (hu q hq) hB' hM hδ0.le hδ.1.le (h5 (h2 q hq))
      (h5 (h3 q hq)) (h5 (h1 q hq)) ((isWithin_iff_structureNorm hσ hδ0.le).1 hA'')
      ((isWithin_iff_structureNorm hσ hδ0.le).1 hB'') v).trans
        (mul_le_mul_of_nonneg_right hδ.2.le (apply_nonneg p v))

/-- Combinations of templates are uniformly continuous functions of the coefficients. -/
theorem IsTemplate.exists_forall_isWithin_sum (hR : IsTemplate L R)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ c c' : Fin N → ℝ, ‖c' - c‖ ≤ η → ∀ x,
      IsWithin σ J δ x (∑ j, c' j • R j x) (∑ j, c j • R j x) := by
  obtain ⟨C, hC, -, hRC⟩ := hR.exists_support
  obtain ⟨M, hM, h1⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun j =>
    eventually_forall_isWithin_zero hJ hσ (hR.isSmoothEndoAt j) hC)).exists
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), N * η * M < δ :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  obtain ⟨η, h2, hη⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨η, hη, fun c c' hc x => ?_⟩
  let p := structureNorm hσ x
  refine (isWithin_iff_structureNorm hσ hδ.le).2 fun v => ?_
  have h3 : p ((∑ j, (c' - c) j • structureAt (R j) x) v) ≤ δ * p v := by
    by_cases hx : x ∈ C
    · refine (sum_smul_apply_le (M := M) (fun j v => ?_) _ v).trans
        (mul_le_mul_of_nonneg_right (h2.le.trans' ?_) (apply_nonneg p v))
      · have h4 := (isWithin_iff_structureNorm hσ hM).1 (h1 j x hx) v
        rwa [sub_zero] at h4
      · gcongr
    · have h (j) : structureAt (R j) x = 0 := hRC j x hx
      simp only [h, smul_zero, Finset.sum_const_zero, zero_apply, map_zero]
      exact mul_nonneg hδ.le (apply_nonneg p v)
  refine Eq.trans_le ?_ h3
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rfl

variable [T2Space X] {T : Type} [TopologicalSpace T]

/-- The perturbation `Λ`, moved by combinations of the fields `R` with the coefficients `c t`. -/
def Family.move (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (Λ : StaticFamily σ J L)
    (hR : IsTemplate L R) {c : T → Fin N → ℝ} (hc : Continuous c)
    (hu : ∀ t x, IsUnit (1 + ∑ j, c t j • structureAt (R j) x : E →L[ℝ] E)) :
    Family (T := T) (fun _ => σ) (fun _ => J) (fun _ => J) L where
  number := Λ.number
  number_pos := Λ.number_pos
  branch t u k p := movedField R (Λ.branch () u k p) (c t)
  comp_self t u k p x := conjugateStructure_mul_self (E := E) (hu t x) (Λ.comp_self () u k p x)
  contMDiff t u k q := contMDiffAt_conjugateStructure (A := Λ.branch () u k) contMDiffAt_const
    (fun j => hR.isSmoothEndoAt j q.2) (Λ.contMDiff () u k q) (hu t q.2)
  exists_support := by
    obtain ⟨K, hK, hKL, h⟩ := Λ.exists_support
    obtain ⟨C, hC, hCL, hRC⟩ := hR.exists_support
    refine ⟨K ∪ C, hK.union hC.isClosed, disjoint_union_left.2 ⟨hKL, hCL⟩, fun t u k p x hx => ?_⟩
    rw [mem_union, not_or] at hx
    exact (movedField_eq fun j => .inr (hRC j x hx.2)).trans (h () u k p x hx.1)
  continuity t u P O hO hPO K hK ε hε := by
    have h1 := eventually_all.2 fun k => eventually_forall_isWithin_conjugateStructure hJ hσ
      (A := Λ.branch () u k) (B := fun _ x => ∑ j, c t j • R j x)
      (hO.isClosed_compl.isCompact.prod hK) (fun q _ => Λ.contMDiff () u k q)
      (fun q _ => contMDiffAt_sum_smul (c := fun _ => c t) contMDiffAt_const
        fun j => hR.isSmoothEndoAt j q.2) (fun q _ => hu t q.2) hε
    obtain ⟨δ, h1, hδ⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨η, hη, h2⟩ := hR.exists_forall_isWithin_sum hJ hσ hδ
    have h3 : ∀ᶠ s in 𝓝 t, ‖c s - c t‖ ≤ η := by
      simpa [dist_eq_norm] using hc.continuousAt.eventually (Metric.closedBall_mem_nhds (c t) hη)
    have h4 : Tendsto (fun q : T × Σ v : BareMap L, u.carrier → v.carrier => ((), q.2))
        (𝓝 t ×ˢ nearly σ J u P) (𝓝 () ×ˢ nearly σ J u P) :=
      (tendsto_const_nhds (x := ())).prodMk tendsto_snd
    filter_upwards [h4.eventually (Λ.continuity () u P O hO hPO K hK δ hδ),
      tendsto_fst.eventually h3] with q ⟨τ, hτ⟩ hq
    exact ⟨τ, fun k y hy x hx => h1 k (y, x) ⟨hy, hx⟩ _ _ (hu q.1 x) (hτ k y hy x hx) (h2 _ _ hq x)⟩

omit [T2Space X] in
/-- **Small coefficients** move the perturbation little. -/
theorem Family.exists_forall_isWithin (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (Λ : StaticFamily σ J L) (hR : IsTemplate L R) {ε ε' : ℝ} (hε : 0 < ε) (hεε : ε < ε')
    (h : Λ.IsSmall ε) :
    ∃ r > 0, ∀ c, ‖c‖ < r →
      (∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E)) ∧
        ∀ u k p x, IsWithin σ J ε' x (movedField R (Λ.branch () u k p) c x) (J x) := by
  obtain ⟨C, hC, -, hRC⟩ := hR.exists_support
  obtain ⟨M, hM, h1⟩ := ((eventually_ge_atTop 0).and
    (eventually_forall_isWithin_zero hJ hσ (fun x => hJ.contMDiff x) hC)).exists
  obtain ⟨η, hη, hη1, hηε⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ 4 * (ε + M) * η ≤ ε' - ε := by
    have := sub_pos.2 hεε
    exact ⟨min (1 / 2) ((ε' - ε) / (4 * (ε + M))), by positivity, min_le_left _ _,
      (le_div_iff₀' (by positivity)).1 (min_le_right _ _)⟩
  obtain ⟨r, hr, h2⟩ := hR.exists_forall_isWithin_sum hJ hσ hη
  refine ⟨r, hr, fun c hc => ?_⟩
  have h3 (x : X) (v : E) : structureNorm hσ x ((∑ j, c j • structureAt (R j) x) v) ≤
      η * structureNorm hσ x v := by
    have h4 := (isWithin_iff_structureNorm hσ hη.le).1 (h2 0 c (by simpa using hc.le) x) v
    rwa [show ∑ j, (0 : Fin N → ℝ) j • R j x = 0 by simp, sub_zero] at h4
  have h4 (x : X) : IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E) :=
    isUnit_one_add_of_le (fun _ => eq_zero_of_structureNorm_eq_zero hσ)
      (hη1.trans_lt one_half_lt_one) (h3 x)
  refine ⟨h4, fun u k y x => ?_⟩
  by_cases hx : x ∈ C
  · refine (isWithin_iff_structureNorm hσ (hε.trans hεε).le).2 (conjugateStructure_sub_le_of_le
      (h4 x) hM hε.le hη.le hη1 hηε (fun v => ?_) ((isWithin_iff_structureNorm hσ hε.le).1
        (h () u k y x)) (h3 x))
    have h6 := (isWithin_iff_structureNorm hσ hM).1 (h1 x hx) v
    rwa [sub_zero] at h6
  · rw [movedField_eq fun j => .inr (hRC j x hx)]
    exact isWithin_mono hσ hε.le hεε.le (h () u k y x)

end BareCurves
