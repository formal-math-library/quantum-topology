/-
The next stage of a path of perturbations, from an exact path.
-/
import Canon.Lemmas.BareCurves.PathLevel.Honest
import Canon.Lemmas.BareCurves.PathLevel.LevelChange

/-!
# The next stage of a path

A path of perturbations is exact at one level, and the solutions of this level are clean or fixed.
Then it changes into a path whose structures do not depend on the point of the domain, with the
labels of the next stage.

## Main result

* `BareCurves.IsTamedFamily.exists_forall_isStage_of_isExact`
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The second of two lists of templates alone. -/
theorem movedField_zero_append {N N' : ℕ} (R : Fin N → EndoField E X) (R' : Fin N' → EndoField E X)
    (J' : EndoField E X) (c : Fin N' → ℝ) :
    movedField (Fin.append R R') J' (Fin.append 0 c) = movedField R' J' c := by
  funext x
  simp [movedField, Fin.sum_univ_add]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The windows may be larger. -/
theorem IsWindowed.univ {L O : Set X} {N : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
    (h : IsWindowed L O R W) : IsWindowed L O R fun _ => univ where
  isTemplate := h.isTemplate
  isOpen _ := isOpen_univ
  exists_support j := (h.exists_support j).imp fun _ h => ⟨h.1, fun _ hx => ⟨trivial, (h.2.1 hx).2⟩,
    h.2.2⟩

/-- Small endomorphisms, both multiplied by numbers up to one, and added. -/
theorem isWithin_smul_add_smul {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} (hσ : σ.IsTamed J)
    {x : X} {A B : E →L[ℝ] E} {c c' ε ε' : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hc' : c' ∈ Icc (0 : ℝ) 1)
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hA : IsWithin σ J ε x A 0) (hB : IsWithin σ J ε' x B 0) :
    IsWithin σ J (ε + ε') x (c • A + c' • B) 0 := by
  refine isWithin_smul_add hσ hc hε hε' hA ((isWithin_zero_iff_structureNorm hσ hε').2 fun v => ?_)
  refine (map_smul_eq_mul (structureNorm hσ x) c' (B v)).trans_le ?_
  rw [Real.norm_of_nonneg hc'.1]
  exact (mul_le_of_le_one_left (apply_nonneg _ _) hc'.2).trans
    ((isWithin_zero_iff_structureNorm hσ hε').1 hB v)

variable [FiniteDimensional ℝ E] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

/-- **The next stage.**  The path `Γ'` comes from a stage `Γ` by a change at the level `m`; there it
is exact, and its solutions are clean or fixed.  It changes as little as one likes into a path `Γ''`
that is a stage at this level. -/
theorem IsTamedFamily.exists_forall_isStage_of_isExact (h : IsTamedFamily w σ J J i)
    (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ J₀ : ℝ → EndoField E X, IsTamedFamily w σ J J₀ i → ∀ (Γ : Family σ J J₀ (range i))
      {N : ℕ} (R : Fin N → EndoField E X) (D : Labels σ J (range i) Γ.number (Fin N → ℝ)),
      Γ.IsNear R D δ → ∀ O : Set X, ∀ m ≥ n, IsStage closes O 𝒜 n K Γ R D (m + 1) →
      ∀ f, IsStageCut closes O 𝒜 Γ R D m f →
      ∀ (Γ' : Family σ J J₀ (range i)) (c : Fin Γ'.number → Fin Γ.number)
        (ρ : ℝ → BareMap (range i) → ℝ) {N' : ℕ} (R' : Fin N' → EndoField E X) (W' : Fin N' → Set X)
        (D' : Labels σ J (range i) Γ'.number (Fin N' → ℝ)), IsMapContinuous σ J (range i) ρ →
      Γ'.IsExact 𝒜 m (Icc 0 1) O ρ R' W' D' → IsLevelChange O 𝒜 m Γ R D f Γ' c ρ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) δ x (Γ'.branch t u k p x) (J t x) ∧
        IsWithin (σ t) (J t) δ x (∑ j, D'.label t u k p j • R' j x) 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ'.solutions 𝒜 m t, 1 ≤ ρ t u → ¬ IsClean E u →
        IsFlat J₀ i K t ∧ IsFixed closes O Γ' (fun _ _ => True) t u) →
      {t ∈ Icc (0 : ℝ) 1 | ∃ u ∈ Γ'.solutions 𝒜 m t, 1 ≤ ρ t u ∧ ¬ IsClean E u}.Finite → ∀ r > 0,
      ∃ (Γ'' : Family σ J J₀ (range i)) (h : Γ''.number = Γ'.number) (N'' : ℕ)
        (R'' : Fin N'' → EndoField E X) (D'' : Labels σ J (range i) Γ''.number (Fin N'' → ℝ)),
        Γ''.IsNear R'' D'' ε ∧ IsStage closes O 𝒜 n K Γ'' R'' D'' m ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u, IsNearlyHolomorphic (σ t) (J t) u → ∀ k,
          IsMeanWithin (σ t) (J t) r u (Γ''.branch t u k) (Γ'.branch t u (Fin.cast h k))) ∧
        ∀ t u, ρ t u ≤ 0 → ∀ k, Γ''.branch t u k = Γ'.branch t u (Fin.cast h k) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_forall_isGivenBy h.isSmoothEmbedding h.isSmoothFamily h.isTamed
    h.isContinuousFamily h.isLagrangianEmbedding h.isClosed_range hK hε₀ hA (half_pos hε)
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_solutions h.isSmoothEmbedding h.isSmoothFamily h.isTamed
    h.isContinuousFamily h.isLagrangianEmbedding h.isClosed_range hK hε₀ hA
  have hσ := h.isTamed
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ ε₂ ∧ δ ≤ ε / 2 :=
    ⟨min δ₁ (min ε₂ (ε / 2)), by positivity, by simp, by simp, by simp⟩
  refine ⟨δ, hδ, fun J₀ h₀ Γ N R D hΓ O m hm hs f hf Γ' c ρ N' R' W' D' hρ hex hc hΓ' hfix hfin r hr
    => ?_⟩
  let := mapTopology σ J (range i)
  have hρc := isMapContinuous_iff.1 hρ
  have hfc := isMapContinuous_iff.1 hf.isMapContinuous
  have hρ0 {t u} (hft : f t u ≤ 1 / 2) : ρ t u ≤ 0 :=
    not_lt.1 fun h1 => (hc.half_lt t u h1).not_ge hft
  -- where the change fades out the solutions are the old ones
  have hold {t} (ht : t ∈ Icc (0 : ℝ) 1) {u} (hu : u ∈ Γ'.solutions 𝒜 m t) (hρu : ρ t u ≤ 1) :
      u ∈ Γ.solutions 𝒜 m t ∧ f t u ≤ 3 / 4 := by
    obtain ⟨h4, h5⟩ := hc.branch_eq_of_mem t ht u hu hρu
    obtain ⟨⟨k, hk⟩, hu⟩ := hu
    exact ⟨⟨⟨c k, (isHolomorphic_congr fun p => h5 k hk p _ mem_connectedComponent).1 hk⟩, hu⟩, h4⟩
  have hends {t} (ht : t ∈ ({0, 1} : Set ℝ)) (u) : f t u = 0 :=
    (hf.eventually_eq_zero t ht).self_of_nhds u
  obtain ⟨G, hG, hSG, h3⟩ := h₁ J₀ h₀.isSmoothFamily' (fun t ht x => isWithin_mono (hσ t) hδ.le hδ1
      (hΓ.isWithin t ht x)) Γ' (fun t ht u k p x => isWithin_mono (hσ t) hδ.le hδ1
        (hΓ' t ht u k p x).1) m O ρ N' R' W' D' hm hρ hex (fun t ht u k p x => isWithin_mono (hσ t)
          hδ.le hδ1 (hΓ' t ht u k p x).2) {q | ρ q.1 q.2 < 1} (isOpen_lt hρc continuous_const)
      fun t ht u hu => by
    refine or_iff_not_imp_left.2 fun h4 => ?_
    have h4 : 1 ≤ ρ t u := not_lt.1 h4
    have h5 (h6 : t ∈ ({0, 1} : Set ℝ)) : False := by
      linarith [hρ0 (t := t) (u := u) (by rw [hends h6]; norm_num)]
    refine ⟨⟨ht.1.lt_of_ne fun h6 => h5 (.inl h6.symm), ht.2.lt_of_ne fun h6 => h5 (.inr h6)⟩,
      by linarith, fun p q hpq => ?_⟩
    by_cases hu' : IsClean E u
    · exact .inl (hu'.2.1 hpq)
    · exact (hfix t ht u hu h4 hu').2.eq_or_mem hu.1.choose_spec hpq
  obtain ⟨Γ'', hN, ρ₁, N₁, R₁, W₁, D₁, hΓ'', hmean, hsol, hρ'', ⟨C₁, hC₁, hC₁O, hsupp⟩, hρ₁, hg,
    hD₁, hlab, hU, hfroz⟩ := h3 r hr
  obtain ⟨m', e, he⟩ := hc.isRepeated.comp (isRepeated_cast hN)
  have hrep : IsRepeated fun k => (e k).1 := ⟨m', e, fun _ => rfl⟩
  have hcopy {t u} (hft : f t u ≤ 1 / 4) (k) : Γ''.branch t u k = Γ.branch t u (e k).1 := by
    rw [hρ'' t u (hρ0 (by linarith)), hc.branch_eq t u hft, he]
    rfl
  -- the set of maps with new labels
  let q (t : ℝ) (u : BareMap (range i)) : ℝ := min (ρ₁ t u) (ρ t u)
  have hq : IsMapContinuous σ J (range i) q := fun t u P => (hρ₁ t u P).min (hρ t u P)
  have hgq : Γ''.IsGivenBy O q R₁ W₁ D₁ := ⟨hg.isWindowed, hg.exists_isUnit, fun t u h4 =>
    hg.branch_eq t u (h4.trans_le (min_le_left _ _))⟩
  have hqf {t u} (h4 : 0 < q t u) : 1 / 2 < f t u := hc.half_lt t u (h4.trans_le (min_le_right _ _))
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_pos_forall_lt
    (S := {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Γ'.solutions 𝒜 m x.1}) (fun g hg => by
      obtain ⟨t, ht, u, hu, hgu⟩ := (h₂ J₀ Γ' (fun t ht u k p x => isWithin_mono (hσ t) hδ.le hδ2
        (hΓ' t ht u k p x).1) m hm).1 g hg
      exact ⟨(t, u), ⟨ht, hu⟩, hgu⟩) hq hρ (c := 1) fun x hx hx' =>
        lt_min ((hU x.1 hx.1 x.2 hx.2).resolve_left hx'.not_gt) (zero_lt_one.trans_le hx')
  -- the labels
  obtain ⟨B, hB⟩ := hs.exists_bound
  let b (t : ℝ) (u : BareMap (range i)) : ℝ := max 0 (min 1 (2 - 16 * f t u))
  let b' (t : ℝ) (u : BareMap (range i)) : ℝ := max 0 (min 1 (2 / c₀ * q t u - 1))
  have hb : IsMapContinuous σ J (range i) b := fun t u P => tendsto_const_nhds.max
    (tendsto_const_nhds.min (((hf.isMapContinuous t u P).const_mul 16).const_sub 2))
  have hb' : IsMapContinuous σ J (range i) b' := fun t u P => tendsto_const_nhds.max
    (tendsto_const_nhds.min (((hq t u P).const_mul _).sub_const 1))
  have hb1 (t u) : b t u ∈ Icc (0 : ℝ) 1 ∧ b' t u ∈ Icc (0 : ℝ) 1 :=
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hb0 (t u) (h4 : 1 / 8 ≤ f t u) : b t u = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hb0' (t u) (h4 : q t u ≤ c₀ / 2) : b' t u = 0 := by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 / c₀ by positivity)
    rw [show 2 / c₀ * (c₀ / 2) = 1 by field_simp] at h5
    linarith
  obtain ⟨D₂, hD₂, hD₂'⟩ := Family.exists_isLabelledBy_append
    (fun t => (h.isSmoothFamily t).isAlmostComplexStructure) hσ
    (fun t => (h₀.isSmoothFamily' t).isAlmostComplexStructure)
    (fun t K hK ε hε => (h₀.isSmoothFamily' t).eventually_forall_isWithin
      (h.isSmoothFamily t).isAlmostComplexStructure (hσ t) hK hε) e hΓ.isLabelledBy hB
    hf.isMapContinuous (fun t u h4 => hcopy h4.le) hq hgq (fun t u h4 => by linarith [hqf h4]) hb
    hb' hb1 hb0 (half_pos hc₀) hb0'
  have hlab₁ {x : ℝ × BareMap (range i)} (hx : f x.1 x.2 ≤ 1 / 16) (k)
      (hk : Γ.IsLabelledAt R D x (e k).1) : Γ''.IsLabelledAt (Fin.append R R₁) D₂ x k := by
    have h4 : b x.1 x.2 = 1 := by
      show max 0 (min 1 (2 - 16 * f x.1 x.2)) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have h5 : b' x.1 x.2 = 0 := hb0' _ _ (((min_le_right _ _).trans (hρ0 (by linarith))).trans
      (half_pos hc₀).le)
    intro p y hy
    rw [hcopy (by linarith), hD₂', h4, h5, one_smul, zero_smul, movedField_append_zero]
    exact hk p y hy
  have hlab₂ {x : ℝ × BareMap (range i)} (hx : c₀ < q x.1 x.2) (k) :
      Γ''.IsLabelledAt (Fin.append R R₁) D₂ x k := by
    have h4 : b x.1 x.2 = 0 := hb0 _ _ (by linarith [hqf (hc₀.trans hx)])
    have h5 : b' x.1 x.2 = 1 := by
      show max 0 (min 1 (2 / c₀ * q x.1 x.2 - 1)) = 1
      have h6 := mul_le_mul_of_nonneg_left hx.le (show 0 ≤ 2 / c₀ by positivity)
      rw [div_mul_cancel₀ _ hc₀.ne'] at h6
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    intro p y _
    rw [hgq.branch_eq _ _ (hc₀.trans hx), hD₂', h4, h5, one_smul, zero_smul, movedField_zero_append]
  refine ⟨Γ'', hN, N + N₁, Fin.append R R₁, D₂, ⟨hΓ.isTemplate.append hg.isWindowed.isTemplate, hD₂,
    h₀.isSmoothFamily', fun t ht x => isWithin_mono (hσ t) hδ.le (by linarith) (hΓ.isWithin t ht x),
    fun t ht u k p x => isWithin_mono (hσ t) (by positivity) (by linarith) (hΓ'' t ht u k p x),
    fun t ht u k p x => ?_⟩, ?_, hmean, hρ''⟩
  · have h4 : ∑ j, D₂.label t u k p j • Fin.append R R₁ j x =
        b t u • ∑ j, D.label t u (e k).1 p j • R j x +
          b' t u • ∑ j, D₁.label t u k p j • R₁ j x := by
      rw [hD₂', Fin.sum_univ_add, Finset.smul_sum, Finset.smul_sum]
      simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [h4]
    exact isWithin_mono (hσ t) (by positivity) (by linarith) (isWithin_smul_add_smul (hσ t)
      (hb1 t u).1 (hb1 t u).2 hδ.le (half_pos hε).le (hΓ.isWithin_label t ht u _ p x)
        (hlab t ht u k p x))
  have hcopies {t u} {Q : ℝ × BareMap (range i) → Fin Γ.number → Prop}
      {Q' : ℝ × BareMap (range i) → Fin Γ''.number → Prop}
      (h4 : ∀ᶠ x in 𝓝 ((t, u) : ℝ × BareMap (range i)), f x.1 x.2 = 0)
      (hQ : ∀ x, f x.1 x.2 = 0 → ∀ k, Q x (e k).1 → Q' x k) (h5 : IsFixed closes O Γ Q t u) :
      IsFixed closes O Γ'' Q' t u := h5.copies hrep (h4.mono fun x hx k =>
    ⟨hcopy (by rw [hx]; norm_num) k, hQ x hx k⟩)
  have hfst : Continuous (Prod.fst : ℝ × BareMap (range i) → ℝ) :=
    (isMapContinuous_iff (f := fun t _ => t)).1 fun _ _ _ => tendsto_fst
  have hnew {t} (ht : t ∈ Icc (0 : ℝ) 1) {u} (hu : u ∈ Γ'.solutions 𝒜 m t) (hρu : ρ t u ≤ 1)
      (hu' : ¬ IsClean E u) : u ∈ Γ.solutions 𝒜 (m + 1) t := by
    obtain ⟨h4, h5⟩ := hold ht hu hρu
    refine ⟨h4.1, hu.2.1.lt_of_ne fun h6 => ?_, h4.2.2⟩
    have h7 := (hf.isFixed_or t ht u h4 h6.symm).resolve_left fun h7 => hu' h7.1
    rw [h7] at h5
    norm_num at h5
  refine ⟨(hs.isWindowed.append hg.isWindowed).univ, fun t u k p p' => ?_, ?_, ?_,
    fun t ht u hu => ?_, fun t ht u hu hu' => ?_, ?_, fun m₁ hm₁ => ?_⟩
  · rw [hD₂', hD₂', hs.label_eq t u _ p p']
    by_cases h4 : q t u ≤ c₀ / 2
    · rw [hb0' t u h4, zero_smul, zero_smul]
    · rw [hD₁ t u (((half_pos hc₀).trans (not_le.1 h4)).trans_le (min_le_left _ _)) k p p']
  · obtain ⟨r', hr', h4⟩ := hg.exists_isUnit
    refine ⟨|B| + r'⁻¹, fun t u k p => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_⟩
    rw [hD₂']
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hb1 t u).1.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hb1 t u).1.2).trans ?_
      linarith [(norm_le_pi_norm _ j).trans (hB t u (e k).1 p), le_abs_self B, inv_pos.2 hr']
    | right j =>
      rw [Fin.append_right, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hb1 t u).2.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hb1 t u).2.2).trans ?_
      linarith [(norm_le_pi_norm _ j).trans (h4 t u k p (D₁.label t u k p)
        (by simpa using hr'.le)).1, abs_nonneg B]
  · obtain ⟨C, hC, hCO, hΓC⟩ := hc.exists_support
    exact ⟨C ∪ C₁, hC.union hC₁, union_subset hCO hC₁O, fun t u k p x hx =>
      (hsupp t u k p x fun h4 => hx (.inr h4)).trans (hΓC t u _ p x fun h4 => hx (.inl h4))⟩
  · obtain ⟨⟨k, hk⟩, hu⟩ := hu
    rw [hcopy (by rw [hends ht]; norm_num)] at hk
    exact (hs.isClean t ht u ⟨⟨_, hk⟩, hu⟩).imp_right (hcopies
      (((hfst.tendsto (t, u)).eventually (hf.eventually_eq_zero t ht)).mono fun x hx => hx x.2)
        fun x hx => hlab₁ (by rw [hx]; norm_num))
  · rw [hsol t ht] at hu
    by_cases hρu : ρ t u ≤ 1
    · have h4 := hnew ht hu hρu hu'
      exact (hs.isFixed t ht u h4 hu').imp_right (hcopies (hf.eventually_eq_zero_of_mem t ht u h4)
        fun x hx => hlab₁ (by rw [hx]; norm_num))
    · have h4 := (not_le.1 hρu).le
      refine (hfix t ht u hu h4 hu').imp_right fun h5 => h5.change (isRepeated_cast hN)
        (fun k => (isHolomorphic_congr ((hfroz (t, u) (hSG t ht u hu) k).1 hu.2.1)).1) ?_
      filter_upwards [hG.mem_nhds (hSG t ht u hu), ((isMapContinuous_iff.1 hq).tendsto
        (t, u)).eventually (lt_mem_nhds (hc₀' (t, u) ⟨ht, hu⟩ h4))] with x hx hx' k _ J₁ hJ₁
        using ⟨hlab₂ hx' k, (hfroz x hx k).2 J₁ hJ₁⟩
  · refine (hs.finite.union hfin).subset fun t ⟨ht, u, hu, hu'⟩ => ?_
    rw [hsol t ht] at hu
    rcases le_total (ρ t u) 1 with hρu | hρu
    exacts [.inl ⟨ht, u, hnew ht hu hρu hu', hu'⟩, .inr ⟨ht, u, hu, hρu, hu'⟩]
  rcases eq_or_lt_of_le hm₁ with rfl | hm₁
  · refine ⟨ρ₁, N₁, R₁, W₁, D₁, hρ₁, hg, hD₁, fun t ht u hu hum hu' => ?_⟩
    rw [hsol t ht] at hu
    refine (hU t ht u hu).symm.imp_right fun hρu => ?_
    obtain ⟨h4, h5⟩ := hold ht hu (le_of_lt hρu)
    have h6 := (hf.isFixed_or t ht u h4 hum).resolve_right fun h6 => by
      rw [h6] at h5
      norm_num at h5
    refine h6.2.change hrep (fun k hk => ?_) ?_
    · have h7 := (isHolomorphic_congr ((hfroz (t, u) (hSG t ht u hu) k).1 hu.2.1)).1 hk
      rw [he]
      exact (isHolomorphic_congr fun p => (hc.branch_eq_of_mem t ht u hu (le_of_lt hρu)).2 _ h7 p _
        mem_connectedComponent).1 h7
    · filter_upwards [hG.mem_nhds (hSG t ht u hu), (hρc.tendsto (t, u)).eventually
        (gt_mem_nhds hρu)] with x hx hx' k hk J₁ hJ₁
      refine ⟨trivial, (hfroz x hx k).2 J₁ fun p y hy => ?_⟩
      rw [he] at hk hJ₁
      exact (hc.branch_eq_of_isLabelledAt _ _ (le_of_lt hx') _ hk p y hy).trans (hJ₁ p y hy)
  · obtain ⟨ρ₂, N₂, R₂, W₂, D₃, hρ₂, hg₂, hD₃, h4⟩ := hs.exists_isGivenBy m₁ hm₁
    refine ⟨fun t u => min (ρ₂ t u) (1 / 4 - f t u), N₂, R₂, W₂, D₃.copies e, fun t u P =>
      (hρ₂ t u P).min ((hf.isMapContinuous t u P).const_sub _), ⟨hg₂.isWindowed,
        hg₂.exists_isUnit.imp fun r hr => ⟨hr.1, fun t u k => hr.2 t u (e k).1⟩,
        fun t u h5 k p => ?_⟩, fun t u h5 k => hD₃ t u (h5.trans_le (min_le_left _ _)) (e k).1,
      fun t ht u hu hum hu' => ?_⟩
    · rw [hcopy (by linarith [h5.trans_le (min_le_right _ _)])]
      exact hg₂.branch_eq t u (h5.trans_le (min_le_left _ _)) _ p
    · rw [hsol t ht] at hu
      have h5 : ρ t u ≤ 0 := not_lt.1 fun h5 =>
        hm₁.ne' (hum.symm.trans (hex.eulerCharacteristic_eq t ht u hu h5))
      have h6 := (hold ht hu (h5.trans zero_le_one)).1
      have h7 : u ∈ Γ.solutions 𝒜 (m + 1) t := ⟨h6.1, hum ▸ hm₁, h6.2.2⟩
      have h8 := hf.eventually_eq_zero_of_mem t ht u h7
      refine (h4 t ht u h7 hum hu').imp (fun h9 => lt_min h9 ?_) (hcopies h8 fun _ _ _ _ => trivial)
      rw [h8.self_of_nhds]
      norm_num

end BareCurves
