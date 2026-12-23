/-
Lemmas only: families of perturbations that are given by labels get new labels.
-/
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.Exact.MovedFields
import Canon.Lemmas.BareCurves.Exact.NewLabels
import Canon.Lemmas.BareCurves.LabelOrders

/-!
# New coefficients

## Main results

* `BareCurves.Family.IsGivenBy.exists_forall_isChange`: the labels may change a little.
* `BareCurves.Family.IsGivenBy.exists_isChange`: the coefficients of labels may change a little.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {N : ℕ}

/-- Labels times continuous functions of the map are labels. -/
theorem Labels.exists_mul {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
    {J : T → EndoField E X} {L : Set X} {m : ℕ} (a : Labels σ J L m (Fin N → ℝ))
    {κ : T → BareMap L → Fin N → ℝ} (hκ : IsMapContinuous σ J L κ) :
    ∃ D : Labels σ J L m (Fin N → ℝ), ∀ t u k p, D.label t u k p = κ t u * a.label t u k p :=
  a.exists_linear (h := fun t u _ => .mul ℝ (Fin N → ℝ) (κ t u)) fun t u _ P =>
    ((ContinuousLinearMap.mul ℝ (Fin N → ℝ)).continuous.tendsto _).comp
      (((hκ t u P).comp tendsto_fst).mono_left inf_le_left)

variable [FiniteDimensional ℝ E] [T2Space X] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {O : Set X} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V} {A : Set T}
  {R : Fin N → EndoField E X} {W : Fin N → Set X}

/-- **New labels** near the old ones give a family of perturbations near the old one.  There may be
other templates `R'`, whose combinations are combinations of the old ones, with coefficients `S`. -/
theorem Family.IsGivenBy.exists_forall_isChange (h : IsTamedFamily w σ J J₀ i) (hA : IsCompact A)
    {Λ : Family σ J J₀ (range i)} {ρ : T → BareMap (range i) → ℝ}
    (hρ : IsMapContinuous σ J (range i) ρ) {D : Labels σ J (range i) Λ.number (Fin N → ℝ)}
    (hg : Λ.IsGivenBy O ρ R W D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {N' : ℕ} {R' : Fin N' → EndoField E X} {W' : Fin N' → Set X}
      (S : (Fin N' → ℝ) →L[ℝ] Fin N → ℝ) (D₁ : Labels σ J (range i) Λ.number (Fin N' → ℝ)),
      IsWindowed (range i) O R' W' → (∀ c x, ∑ l, c l • R' l x = ∑ j, S c j • R j x) →
      (∃ C, ∀ t u k p, ‖D₁.label t u k p‖ ≤ C) →
      (∀ t u k p, ‖S (D₁.label t u k p) - D.label t u k p‖ ≤ δ) →
      (∀ t u, ρ t u ≤ 1 → ∀ k p, S (D₁.label t u k p) = D.label t u k p) →
      ∃ (Λ' : Family σ J J₀ (range i)) (e : Fin Λ'.number ≃ Fin Λ.number),
        ∀ D' : Labels σ J (range i) Λ'.number (Fin N' → ℝ),
          (∀ t u k p, D'.label t u k p = D₁.label t u (e k) p) →
            Λ'.IsGivenBy O ρ R' W' D' ∧ Λ.IsChange Λ' A O ρ ε R D R' D' := by
  obtain ⟨r, hr, hu⟩ := hg.exists_isUnit
  obtain ⟨η, hη, h1⟩ := h.exists_forall_isWithin_movedField hA hg.isWindowed.isTemplate
    (S := {c | ∃ t u k p, D.label t u k p = c}) hr (by
      rintro _ ⟨t, u, k, p, rfl⟩ c hc
      exact hu t u k p c hc) hε
  refine ⟨min (r / 2) η, by positivity, fun {N' R' W'} S D₁ hR' hS ⟨C, hC⟩ h2 h3 => ?_⟩
  set r' := min (r / 2 / (‖S‖ + 1)) (|C| + 1)⁻¹
  have hr' : 0 < r' := by positivity
  have hunit (t u k p) (c : Fin N' → ℝ) (hc : ‖c - D₁.label t u k p‖ ≤ r') :
      ‖c‖ ≤ r'⁻¹ ∧ ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R' j) x : E →L[ℝ] E) := by
    refine ⟨?_, fun x => ?_⟩
    · have h4 : (|C| + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg C])
      refine (norm_le_norm_add_norm_sub' c (D₁.label t u k p)).trans
        (.trans ?_ ((le_inv_comm₀ hr' (by positivity)).1 (min_le_right _ _)))
      linarith [hC t u k p, le_abs_self C, hc.trans (min_le_right _ _)]
    · have h4 := hS c x
      have h5 := (le_div_iff₀' (by positivity)).1 (hc.trans (min_le_left _ _))
      have h6 := norm_sub_le_norm_sub_add_norm_sub (S c) (S (D₁.label t u k p)) (D.label t u k p)
      rw [← map_sub] at h6
      exact h4 ▸ (hu t u k p (S c) (by
        linarith [S.le_opNorm (c - D₁.label t u k p), (h2 t u k p).trans (min_le_left _ _),
          norm_nonneg (c - D₁.label t u k p)])).2 x
  have hmoved (t c) : movedField R' (J₀ t) c = movedField R (J₀ t) (S c) := funext fun x =>
    congrArg (conjugateStructure (E := E) (structureAt (J₀ t) x)) (hS c x)
  refine ⟨Λ.withLabels D₁ hR'.isTemplate h.isTamed
    (fun t => (h.isSmoothFamily t).isAlmostComplexStructure)
    (fun t => (h.isSmoothFamily' t).isAlmostComplexStructure)
    (fun t K hK ε hε => (h.isSmoothFamily' t).eventually_forall_isWithin
      (h.isSmoothFamily t).isAlmostComplexStructure (h.isTamed t) hK hε)
    (fun t u k p => (hunit t u k p _ (by simpa using hr'.le)).2) hρ
    (fun t u h0 h1 k p => by rw [hmoved, h3 t u h1.le, hg.branch_eq t u h0]), .refl _,
    fun D' hD' => ?_⟩
  refine ⟨⟨hR', ⟨r', hr', fun t u k p c hc => hunit t u k p c (hD' t u k p ▸ hc)⟩,
    fun t u h0 k p => (if_pos h0).trans (hD' t u k p ▸ rfl)⟩, 1, (Equiv.prodUnique _ _).symm,
      fun t u (k : Fin Λ.number) p x => ?_⟩
  have h6 (B : EndoField E X) (hB : B = if 0 < ρ t u then movedField R' (J₀ t) (D₁.label t u k p)
      else Λ.branch t u k p) : (ρ t u ≤ 1 ∨ x ∉ O → B x = Λ.branch t u k p x) ∧ (t ∈ A →
        IsWithin (σ t) (J t) ε x (B x) (Λ.branch t u k p x) ∧ IsWithin (σ t) (J t) ε x
          (∑ l, D'.label t u k p l • R' l x) (∑ j, D.label t u k p j • R j x)) := by
    have h7 (ht : t ∈ A) := h1 t ht _ ⟨t, u, k, p, rfl⟩ _ ((h2 t u k p).trans (min_le_right _ _)) x
    rw [hS, hD' t u k p]
    split_ifs at hB with h0
    · rw [hB, hg.branch_eq t u h0, hmoved]
      refine ⟨?_, h7⟩
      rintro (h8 | hx)
      · rw [h3 t u h8]
      · have h8 (j) : R j x = 0 := by
          obtain ⟨C, -, hC, hRC⟩ := hg.isWindowed.exists_support j
          exact hRC x fun h => hx (hC h).2
        rw [movedField_eq fun j => .inr (h8 j), movedField_eq fun j => .inr (h8 j)]
    · rw [hB]
      exact ⟨fun _ => rfl, fun ht => ⟨isWithin_self (h.isTamed t) _ _ _, (h7 ht).2⟩⟩
  exact h6 _ rfl

/-- **New coefficients** for the same labels, near the old ones, give a family of perturbations near
the old one. -/
theorem Family.IsGivenBy.exists_isChange (h : IsTamedFamily w σ J J₀ i) (hA : IsCompact A)
    {Λ : Family σ J J₀ (range i)} {ρ : T → BareMap (range i) → ℝ}
    (hρ : IsMapContinuous σ J (range i) ρ) {D a : Labels σ J (range i) Λ.number (Fin N → ℝ)}
    (hg : Λ.IsGivenBy O ρ R W D) {κ : T → BareMap (range i) → Fin N → ℝ}
    (hD : ∀ t u k p, D.label t u k p = κ t u * a.label t u k p)
    (ha : ∃ C, ∀ t u k p, ‖a.label t u k p‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ κ' : T → BareMap (range i) → Fin N → ℝ, IsMapContinuous σ J (range i) κ' →
      (∀ t u j, |κ' t u j - κ t u j| ≤ δ) → (∀ t u, ρ t u ≤ 1 → κ' t u = κ t u) →
      ∃ (Λ' : Family σ J J₀ (range i)) (D' a' : Labels σ J (range i) Λ'.number (Fin N → ℝ))
        (e : Fin Λ'.number ≃ Fin Λ.number),
        (∀ t u k p, a'.label t u k p = a.label t u (e k) p) ∧
        (∀ t u k p, D'.label t u k p = κ' t u * a'.label t u k p) ∧
        Λ'.IsGivenBy O ρ R W D' ∧ Λ.IsChange Λ' A O ρ ε R D R D' := by
  obtain ⟨r, hr, hu⟩ := hg.exists_isUnit
  obtain ⟨C, hC⟩ := ha
  obtain ⟨η, hη, h1⟩ := hg.exists_forall_isChange h hA hρ hε
  have hC' : 0 < |C| + 1 := by positivity
  refine ⟨η / (|C| + 1), by positivity, fun κ' hκ' hκκ hκρ => ?_⟩
  obtain ⟨D₁, hD₁⟩ := a.exists_mul hκ'
  have h2 (t u k p) : ‖D₁.label t u k p - D.label t u k p‖ ≤ η := by
    rw [hD₁, hD, ← sub_mul]
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ η / (|C| + 1) * (|C| + 1) := by
          gcongr
          · exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => hκκ t u j
          · linarith [hC t u k p, le_abs_self C]
      _ = η := div_mul_cancel₀ _ hC'.ne'
  obtain ⟨Λ', e, h3⟩ := h1 (.id ℝ _) D₁ hg.isWindowed (fun _ _ => rfl) ⟨r⁻¹ + η, fun t u k p =>
    (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hu t u k p _ (by simpa using hr.le)).1
      (h2 t u k p))⟩ h2 fun t u h k p => by rw [ContinuousLinearMap.id_apply, hD₁, hD, hκρ t u h]
  obtain ⟨a', ha'⟩ : ∃ a' : Labels σ J (range i) Λ'.number (Fin N → ℝ),
      ∀ t u k p, a'.label t u k p = a.label t u (e k) p := by
    refine ⟨⟨fun t u k => a.label t u (e k), fun t u k => a.contMDiff t u _,
      fun t u P O hO hP ε hε => ?_⟩, fun _ _ _ _ => rfl⟩
    filter_upwards [a.continuity t u P O hO hP ε hε] with q ⟨π, hπ⟩
    exact ⟨e.symm.permCongr π, fun k p hp => by
      simpa [Equiv.permCongr_apply] using hπ (e k) p hp⟩
  obtain ⟨D', hD'⟩ := a'.exists_mul hκ'
  exact ⟨Λ', D', a', e, ha', hD', h3 D' fun t u k p => by rw [hD', ha', hD₁]⟩

end BareCurves
