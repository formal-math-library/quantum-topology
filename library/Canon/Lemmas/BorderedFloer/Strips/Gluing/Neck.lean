/-
Gluing along a long neck.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.CutAction
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Ends
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Zero

/-!
# Gluing along a long neck

The end `+∞` of the first level and the end `-∞` of the second are moved by `R` towards each other
along a neck that has translations and cut-offs.  If the operators of both levels have the same
translation invariant limit there, the hypotheses of gluing hold for all long necks, so every long
neck carries exactly one zero near the pregluing.

## Main definitions

* `BorderedFloer.Strips.Gluing.IsNeck`: translations and cut-offs of a neck.
* `BorderedFloer.Strips.Gluing.IsEndLimit`: an operator tends to one of the neck at an end.
* `BorderedFloer.Strips.Gluing.IsNeck.leftEnd`, `IsNeck.rightEnd`: the moved ends.

## Main results

* `BorderedFloer.Strips.Gluing.exists_zero_long_neck`: the theorem.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace BorderedFloer.Strips.Gluing

variable {W V X Z X₁ X₂ Z₁ Z₂ F₁ F₂ : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {ρ : slowFunctions →ₐ[ℝ] W →L[ℝ] W} {σ : slowFunctions →ₐ[ℝ] V →L[ℝ] V}
  {S : ℝ → W ≃ₗᵢ[ℝ] W} {Sv : ℝ → V ≃ₗᵢ[ℝ] V}

/-- The translations `S c`, which send `w` to `w (· + c)`, and the cut-offs make a neck. -/
structure IsNeck (ρ : slowFunctions →ₐ[ℝ] W →L[ℝ] W) (S : ℝ → W ≃ₗᵢ[ℝ] W) : Prop where
  cut_shift : ∀ c a w, ρ a (S c w) = S c (ρ (timeTranslate (-c) a) w)
  norm_cut_le : ∀ (a : slowFunctions) (D : ℝ), (∀ t, |(a : ℝ → ℝ) t| ≤ 1) →
    (∀ t, |deriv (a : ℝ → ℝ) t| ≤ D) → ‖ρ a‖ ≤ 1 + D

/-- At the end whose times from `r` on are `far r` the operator `d` tends to `T`: cut off far out
by a function of small slope, it is near `T`. -/
def IsEndLimit {U : Ideal slowFunctions} (e : End ρ U X) (f : End σ U Z) (T : W →L[ℝ] V)
    (d : X →L[ℝ] Z) (far : ℝ → Set ℝ) : Prop :=
  ∀ ε > 0, ∃ r, ∃ η > 0, ∀ a ∈ supportedIn (far r), (∀ t, |(a : ℝ → ℝ) t| ≤ 1) →
    (∀ t, |deriv (a : ℝ → ℝ) t| ≤ η) → IsEndOperator e f T d {a} ε

theorem timeTranslate_mem_Ici {r R : ℝ} (hR : 2 * r ≤ R) :
    ∀ a ∈ supportedIn (Ici (-R / 2)), timeTranslate (-R) a ∈ supportedIn (Ici r) := by
  intro a ha t ht
  rw [mem_Ici, not_le] at ht
  rw [coe_timeTranslate]
  exact ha _ (by rw [mem_Ici, not_le]; linarith)

theorem timeTranslate_mem_Iic {r R : ℝ} (hR : 2 * r ≤ R) :
    ∀ a ∈ supportedIn (Iic (R / 2)), timeTranslate (-(-R)) a ∈ supportedIn (Iic (-r)) := by
  intro a ha t ht
  rw [mem_Iic, not_le] at ht
  rw [coe_timeTranslate, neg_neg]
  exact ha _ (by rw [mem_Iic, not_le]; linarith)

/-- The end `+∞` of the first level in the coordinates of the neck of length `R`. -/
def IsNeck.leftEnd (hρ : IsNeck ρ S) {r R : ℝ} (e : End ρ (supportedIn (Ici r)) X)
    (hR : 2 * r ≤ R) : End ρ (supportedIn (Ici (-R / 2))) X :=
  e.moved (timeTranslate (-R)) (S R) (hρ.cut_shift R) (timeTranslate_mem_Ici hR)

/-- The end `-∞` of the second level in the coordinates of the neck of length `R`. -/
def IsNeck.rightEnd (hρ : IsNeck ρ S) {r R : ℝ} (e : End ρ (supportedIn (Iic (-r))) X)
    (hR : 2 * r ≤ R) : End ρ (supportedIn (Iic (R / 2))) X :=
  e.moved (timeTranslate (-(-R))) (S (-R)) (hρ.cut_shift (-R)) (timeTranslate_mem_Iic hR)

/-- Agreement with a translation invariant operator moves with the end. -/
theorem isEndOperator_moved (hρ : IsNeck ρ S) (hσ : IsNeck σ Sv) {T : W →L[ℝ] V} {c : ℝ}
    (hT : ∀ w, T (S c w) = Sv c (T w)) {U U' : Ideal slowFunctions} {e : End ρ U X}
    {f : End σ U Z} (hU : ∀ a ∈ U', timeTranslate (-c) a ∈ U) {d : X →L[ℝ] Z}
    {s : Set slowFunctions} {ε : ℝ}
    (h : ∀ a ∈ s, IsEndOperator e f T d {timeTranslate (-c) a} ε) :
    IsEndOperator (e.moved (timeTranslate (-c)) (S c) (hρ.cut_shift c) hU)
      (f.moved (timeTranslate (-c)) (Sv c) (hσ.cut_shift c) hU) T d s ε := by
  refine ⟨fun a ha x => ?_, fun a ha w => ?_⟩
  · simp only [End.moved, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [hT, hσ.cut_shift, hσ.cut_shift, ← map_sub, LinearIsometryEquiv.norm_map]
    exact (h a ha).norm_out_sub_le _ rfl x
  · simp only [End.moved, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    have hw : (S c).symm (ρ a w) = ρ (timeTranslate (-c) a) ((S c).symm w) := (S c).injective (by
      rw [LinearIsometryEquiv.apply_symm_apply, ← hρ.cut_shift,
        LinearIsometryEquiv.apply_symm_apply])
    have hv : (Sv c).symm (σ a (T w)) = σ (timeTranslate (-c) a) (T ((S c).symm w)) :=
      (Sv c).injective (by
        rw [LinearIsometryEquiv.apply_symm_apply, ← hσ.cut_shift, ← hT,
          LinearIsometryEquiv.apply_symm_apply])
    rw [hw, hv]
    exact ((h a ha).norm_inn_sub_le _ rfl _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- The functions that gluing multiplies by are supported at their end, with small slope. -/
theorem mem_cutSet_props :
    ∃ C, 0 ≤ C ∧ ∀ R > 0, ∀ a : slowFunctions,
      (a ∈ cutSet (neckWeight R) (neckLeft R) (neckRight R) → a ∈ supportedIn (Ici (-R / 2))) ∧
      (a ∈ cutSet (1 - neckWeight R) (neckRight R) (neckLeft R) → a ∈ supportedIn (Iic (R / 2))) ∧
      (a ∈ cutSet (neckWeight R) (neckLeft R) (neckRight R) ∪
          cutSet (1 - neckWeight R) (neckRight R) (neckLeft R) →
        ∀ t, |(a : ℝ → ℝ) t| ≤ 1 ∧ |deriv (a : ℝ → ℝ) t| ≤ C / R) := by
  obtain ⟨C, hC₀, hC⟩ := exists_slope_cutSet
  refine ⟨C, hC₀, fun R hR a => ⟨fun ha => ?_, fun ha => ?_, fun ha t => ?_⟩⟩
  · have h := isSplit_neck hR
    simp only [cutSet, mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    exacts [h.compl_mem, h.left_cross_mem.1, h.right_cross_mem.1]
  · have h := isSplit_neck hR
    simp only [cutSet, sub_sub_cancel, mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    exacts [h.mem, h.right_cross_mem.2, h.left_cross_mem.2]
  · have hb := hC R a (by
      simp only [cutSet, sub_sub_cancel, mem_union, mem_insert_iff, mem_singleton_iff] at ha ⊢
      tauto) t
    rwa [abs_of_pos hR] at hb

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Z₁] [CompleteSpace Z₂]
  [CompleteSpace F₁] [CompleteSpace F₂]

/-- **Gluing along a long neck.**  Two levels with derivatives that are isomorphisms after
completion and have one translation invariant limit at the joined ends: for every long neck the
glued equation at the pregluing has exactly one small zero on which both normalisations vanish. -/
theorem exists_zero_long_neck (hρ : IsNeck ρ S) (hσ : IsNeck σ Sv) {T : W →L[ℝ] V}
    (hT : ∀ c w, T (S c w) = Sv c (T w)) {r : ℝ}
    (e₁ : End ρ (supportedIn (Ici r)) X₁) (e₂ : End ρ (supportedIn (Iic (-r))) X₂)
    (f₁ : End σ (supportedIn (Ici r)) Z₁) (f₂ : End σ (supportedIn (Iic (-r))) Z₂)
    {d₁ : X₁ →L[ℝ] Z₁} {d₂ : X₂ →L[ℝ] Z₂} {l₁ : X₁ →L[ℝ] F₁} {l₂ : X₂ →L[ℝ] F₂}
    (a₁ : X₁ ≃L[ℝ] Z₁ × F₁) (a₂ : X₂ ≃L[ℝ] Z₂ × F₂)
    (ha₁ : ∀ x, a₁ x = (d₁ x, l₁ x)) (ha₂ : ∀ x, a₂ x = (d₂ x, l₂ x))
    (hd₁ : IsEndLimit e₁ f₁ T d₁ Ici) (hd₂ : IsEndLimit e₂ f₂ T d₂ fun s => Iic (-s))
    (hl₁ : ∀ a ∈ supportedIn (Ici r), ∀ w, l₁ (e₁.inn (ρ a w)) = 0)
    (hl₂ : ∀ a ∈ supportedIn (Iic (-r)), ∀ w, l₂ (e₂.inn (ρ a w)) = 0)
    {N : X₁ × X₂ → Z₁ × Z₂} (hN : HasStrictFDerivAt N (d₁.prodMap d₂) 0) (hN0 : N 0 = 0)
    {p : ℝ → X₁ × X₂} (hp : Tendsto p atTop (𝓝 0)) :
    ∃ κ > 0, ∀ δ > 0, ∃ R₀ : ℝ, ∀ R > R₀, ∀ (hR : 2 * r ≤ R) (hR₀ : 0 < R),
      ∃ η : gluedSpace (neckWeight R) (neckLeft R) (neckRight R) (hρ.leftEnd e₁ hR)
          (hρ.rightEnd e₂ hR), ‖η‖ ≤ δ ∧
        (gluedMap (hρ.leftEnd e₁ hR) (hρ.rightEnd e₂ hR) (hσ.leftEnd f₁ hR) (hσ.rightEnd f₂ hR)
            (isSplit_neck hR₀) N (p R) η = 0 ∧
          l₁ (η : X₁ × X₂).1 = 0 ∧ l₂ (η : X₁ × X₂).2 = 0) ∧
        ∀ ζ : gluedSpace (neckWeight R) (neckLeft R) (neckRight R) (hρ.leftEnd e₁ hR)
            (hρ.rightEnd e₂ hR),
          gluedMap (hρ.leftEnd e₁ hR) (hρ.rightEnd e₂ hR) (hσ.leftEnd f₁ hR) (hσ.rightEnd f₂ hR)
            (isSplit_neck hR₀) N (p R) ζ = 0 →
          l₁ (ζ : X₁ × X₂).1 = 0 → l₂ (ζ : X₁ × X₂).2 = 0 →
          ‖N (p R + ζ) - N (p R) - d₁.prodMap d₂ ζ‖ ≤ κ * ‖ζ‖ → ζ = η := by
  obtain ⟨C, hC₀, hC⟩ := mem_cutSet_props
  set c : ℝ := 2 + ‖e₁.out‖ + ‖e₁.inn‖ + ‖e₂.out‖ + ‖e₂.inn‖ + ‖f₁.out‖ + ‖f₁.inn‖ + ‖f₂.out‖ +
    ‖f₂.inn‖ with hc
  -- the levels are near `T` at the ends of long necks
  have hlim : ∀ ε > 0, ∃ R₁, ∀ R > R₁, 0 < R ∧ C / R ≤ 1 ∧
      (∀ a ∈ cutSet (neckWeight R) (neckLeft R) (neckRight R),
        IsEndOperator e₁ f₁ T d₁ {timeTranslate (-R) a} ε) ∧
      ∀ a ∈ cutSet (1 - neckWeight R) (neckRight R) (neckLeft R),
        IsEndOperator e₂ f₂ T d₂ {timeTranslate (-(-R)) a} ε := fun ε hε => by
    obtain ⟨r₁, η₁, hη₁, h₁⟩ := hd₁ ε hε
    obtain ⟨r₂, η₂, hη₂, h₂⟩ := hd₂ ε hε
    have hη : 0 < min (min η₁ η₂) 1 := lt_min (lt_min hη₁ hη₂) one_pos
    refine ⟨max (max (2 * r₁) (2 * r₂)) (C / min (min η₁ η₂) 1), fun R hR => ?_⟩
    simp only [gt_iff_lt, max_lt_iff] at hR
    obtain ⟨⟨hR₁, hR₂⟩, hRC⟩ := hR
    have hpos : 0 < R := (div_nonneg hC₀ hη.le).trans_lt hRC
    have hCR : C / R ≤ min (min η₁ η₂) 1 := by
      rw [div_lt_iff₀ hη] at hRC
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨hpos, hCR.trans (min_le_right _ _), fun a ha => ?_, fun a ha => ?_⟩
    · refine h₁ _ (timeTranslate_mem_Ici hR₁.le a ((hC R hpos a).1 ha))
        (fun t => ((hC R hpos a).2.2 (Or.inl ha) _).1) fun t => ?_
      show |deriv (fun t => (a : ℝ → ℝ) (t + -R)) t| ≤ η₁
      rw [deriv_comp_add_const]
      exact ((hC R hpos a).2.2 (Or.inl ha) _).2.trans
        (hCR.trans ((min_le_left _ _).trans (min_le_left _ _)))
    · refine h₂ _ (timeTranslate_mem_Iic hR₂.le a ((hC R hpos a).2.1 ha))
        (fun t => ((hC R hpos a).2.2 (Or.inr ha) _).1) fun t => ?_
      show |deriv (fun t => (a : ℝ → ℝ) (t + -(-R))) t| ≤ η₂
      rw [deriv_comp_add_const]
      exact ((hC R hpos a).2.2 (Or.inr ha) _).2.trans
        (hCR.trans ((min_le_left _ _).trans (min_le_right _ _)))
  choose B hB using hlim
  set ι := {R : ℝ // 2 * r ≤ R ∧ 0 < R}
  set l : Filter ι := comap Subtype.val atTop
  obtain ⟨κ, hκ, h⟩ := exists_glued_zero (ι := ι) (l := l)
    (fun i => hρ.leftEnd e₁ i.2.1) (fun i => hρ.rightEnd e₂ i.2.1) (fun i => hσ.leftEnd f₁ i.2.1)
    (fun i => hσ.rightEnd f₂ i.2.1) (fun i => isSplit_neck i.2.2) (T := fun _ => T) a₁ a₂ ha₁ ha₂
    hN hN0 (p := fun i => p i.1) (hp.comp tendsto_comap) (c := c) (fun ε hε => by
      filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (B ε hε))] with i hi
      obtain ⟨-, hCi, h₁, h₂⟩ := hB ε hε _ hi
      have hn₁ := norm_nonneg e₁.out
      have hn₂ := norm_nonneg e₁.inn
      have hn₃ := norm_nonneg e₂.out
      have hn₄ := norm_nonneg e₂.inn
      have hn₅ := norm_nonneg f₁.out
      have hn₆ := norm_nonneg f₁.inn
      have hn₇ := norm_nonneg f₂.out
      have hn₈ := norm_nonneg f₂.inn
      have hprop := fun a => hC i.1 i.2.2 a
      refine ⟨?_, ?_, ?_, ?_, isEndOperator_moved hρ hσ (hT _) _ h₁,
        isEndOperator_moved hρ hσ (hT _) _ h₂, fun a ha w => ?_, fun a ha w => ?_⟩
      iterate 4
        refine End.IsBoundedOn.moved (by linarith) (by linarith) fun a ha => ?_
        refine ((IsNeck.norm_cut_le ‹IsNeck _ _› a (C / i.1) (fun t => (((hprop a).2.2 (by
          first | exact Or.inl ha | exact Or.inr ha)) t).1) fun t => (((hprop a).2.2 (by
          first | exact Or.inl ha | exact Or.inr ha)) t).2)).trans ?_
        linarith
      · show l₁ (e₁.inn ((S i.1).symm (ρ a w))) = 0
        have hw : (S i.1).symm (ρ a w) = ρ (timeTranslate (-i.1) a) ((S i.1).symm w) :=
          (S i.1).injective (by rw [LinearIsometryEquiv.apply_symm_apply, ← hρ.cut_shift,
            LinearIsometryEquiv.apply_symm_apply])
        rw [hw]
        exact hl₁ _ (timeTranslate_mem_Ici i.2.1 a ((hprop a).1 ha)) _
      · show l₂ (e₂.inn ((S (-i.1)).symm (ρ a w))) = 0
        have hw : (S (-i.1)).symm (ρ a w) =
            ρ (timeTranslate (-(-i.1)) a) ((S (-i.1)).symm w) :=
          (S (-i.1)).injective (by rw [LinearIsometryEquiv.apply_symm_apply, ← hρ.cut_shift,
            LinearIsometryEquiv.apply_symm_apply])
        rw [hw]
        exact hl₂ _ (timeTranslate_mem_Iic i.2.1 a ((hprop a).2.1 ha)) _)
  refine ⟨κ, hκ, fun δ hδ => ?_⟩
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (eventually_comap.1 (h δ hδ))
  exact ⟨R₀, fun R hR hRr hRp => hR₀ R hR.le ⟨R, hRr, hRp⟩ rfl⟩

end BorderedFloer.Strips.Gluing
