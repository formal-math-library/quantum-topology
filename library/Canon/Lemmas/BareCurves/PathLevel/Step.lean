/-
One step of the proof that paths of perturbations become generic.
-/
import Canon.Lemmas.BareCurves.Exact.GeneralPosition
import Canon.Lemmas.BareCurves.PathLevel.Freeze
import Canon.Lemmas.BareCurves.PathLevel.NextStage

/-!
# One step for a path

## Main definitions

* `BareCurves.IsQuietChange`: changes that are small at given times.
* `BareCurves.IsQuiet`: at the given times the curves have no nodes, also after such changes.

## Main result

* `BareCurves.IsTamedFamily.exists_forall_isStage`: from one stage to the next.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X}

section Quiet

variable {L : Set X} {A : Set ℝ} {K : Set X} {r : ℝ} {Γ Γ' Γ'' : Family σ J J₀ L}

/-- The path `Γ'` is **a quiet change** of `Γ`: at the times in `A` it is small, at most `r` in the
mean, and near the ends each branch is repeated. -/
def IsQuietChange (A : Set ℝ) (K : Set X) (r : ℝ) (Γ Γ' : Family σ J J₀ L) : Prop :=
  ∃ c : Fin Γ'.number → Fin Γ.number, IsRepeated c ∧
    (∀ t ∈ A, ∀ u, IsNearlyHolomorphic (σ t) (J t) u → (∀ p, u.toFun p ∈ K) → ∀ k,
      IsMeanWithin (σ t) (J t) r u (Γ'.branch t u k) (Γ.branch t u (c k))) ∧
    ∀ t₀ ∈ ({0, 1} : Set ℝ), ∀ᶠ t in 𝓝 t₀, ∀ u k, Γ'.branch t u k = Γ.branch t u (c k)

theorem IsQuietChange.mono (h : IsQuietChange A K r Γ Γ') (hr : 0 ≤ r) {r' : ℝ} (hrr : r ≤ r') :
    IsQuietChange A K r' Γ Γ' := by
  obtain ⟨c, hc, h1, h2⟩ := h
  exact ⟨c, hc, fun t ht u hu huK k => (h1 t ht u hu huK k).mono hr hrr, h2⟩

theorem IsQuietChange.trans (hσ : ∀ t, (σ t).IsTamed (J t)) (h : IsQuietChange A K r Γ Γ')
    (h' : IsQuietChange A K r Γ' Γ'') : IsQuietChange A K (2 * r) Γ Γ'' := by
  obtain ⟨c, hc, h1, h2⟩ := h
  obtain ⟨c', hc', h1', h2'⟩ := h'
  refine ⟨c ∘ c', hc.comp hc', fun t ht u hu huK k => (h1' t ht u hu huK k).symm.two_mul (hσ t)
    (h1 t ht u hu huK (c' k)), fun t₀ ht₀ => ?_⟩
  filter_upwards [h2 t₀ ht₀, h2' t₀ ht₀] with t h3 h4 u k
  exact (h4 u k).trans (h3 u _)

end Quiet

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

/-- The path `Γ` **is quiet** at the times in `A`: its curves at these times have no nodes on the
threefold, and this stays true after small changes in `O`. -/
def IsQuiet (𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)) (n : ℤ)
    (A : Set ℝ) (K O : Set X) (ε r : ℝ) (Γ : Family σ J J₀ (range i)) : Prop :=
  ∀ Γ', IsQuietChange A K r Γ Γ' → (∀ t u k p, ∀ x ∉ O, Γ'.branch t u k p x = J₀ t x) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ'.branch t u k p x) (J t x)) →
    ∀ t ∈ A, ∀ u ∈ Γ'.solutions 𝒜 n t, InjOn u.toFun ((𝓡∂ 2).boundary u.carrier) ∧
      ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range i

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Curves without nodes on the threefold and without double points elsewhere have no nodes. -/
theorem nodes_eq_empty {u : BareMap (range i)} (hu : InjOn u.toFun ((𝓡∂ 2).boundary u.carrier))
    (hu' : ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range i)
    (h : ∀ k < 6, defects (E := E) i u.toFun k = ∅) : nodes i u.toFun = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨q, hqp, hpq⟩ | ⟨hp, hpi⟩ := hp
  · obtain hp | hp := (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p <;>
      obtain hq | hq := (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint q
    · exact (h 4 (by norm_num)).subset ⟨p, hp, q, hq, rfl, hpq.symm, fun h => (hqp h.symm).elim⟩
    · exact (h 3 (by norm_num)).subset ⟨p, hp, q, hq, rfl, hpq.symm⟩
    · exact (h 3 (by norm_num)).subset ⟨q, hq, p, hp, rfl, hpq⟩
    · exact hqp (hu hq hp hpq)
  · exact hu' p hp hpi

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

/-- **From one stage to the next.** -/
theorem IsTamedFamily.exists_forall_isStage (h : IsTamedFamily w σ J J i) (hcl : IsSpinTest closes)
    (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀)
    (hlim : ∀ m ≥ n, HasCurveLimits σ J 𝒜 m (Icc 0 1) ε₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ O, IsRoom σ J (range i) 𝒜 n O ε₀ → ∀ A : Set ℝ, IsClosed A → A ⊆ Icc 0 1 →
      {0, 1} ⊆ A → ∀ J₀ : ℝ → EndoField E X, IsTamedFamily w σ J J₀ i →
      (∀ t ∈ Icc (0 : ℝ) 1, t ∉ A → IsFlat J₀ i K t) → ∀ (Γ : Family σ J J₀ (range i)) {N : ℕ}
      (R : Fin N → EndoField E X) (D : Labels σ J (range i) Γ.number (Fin N → ℝ)), Γ.IsNear R D δ →
      ∀ m ≥ n, IsStage closes O 𝒜 n K Γ R D (m + 1) → ∀ r > 0, IsQuiet 𝒜 n A K O ε₀ r Γ →
      ∃ (Γ' : Family σ J J₀ (range i)) (N' : ℕ) (R' : Fin N' → EndoField E X)
        (D' : Labels σ J (range i) Γ'.number (Fin N' → ℝ)), Γ'.IsNear R' D' ε ∧
        IsStage closes O 𝒜 n K Γ' R' D' m ∧ IsQuietChange A K (r / 2) Γ Γ' := by
  have hσ := h.isTamed
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.exists_forall_isStage_of_isExact (closes := closes) hK hε₀ hA hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := h.exists_forall_isFrozenCrossing hcl hK hε₀ hA hδ₁
  obtain ⟨ε₃, hε₃, hε3, hε3', hε3''⟩ : ∃ ε₃ > 0, 2 * ε₃ ≤ δ₂ ∧ 8 * ε₃ ≤ ε₀ ∧ ε₃ ≤ 1 / 4 :=
    ⟨min (δ₂ / 2) (min (ε₀ / 8) (1 / 4)), by positivity, by
      linarith [min_le_left (δ₂ / 2) (min (ε₀ / 8) (1 / 4))], by
      linarith [(min_le_right (δ₂ / 2) (min (ε₀ / 8) (1 / 4))).trans (min_le_left _ _)], by simp⟩
  obtain ⟨δ₃, hδ₃, h₃⟩ := h.exists_forall_isLevelChange (closes := closes) hK hε₀ hA hε₃
  obtain ⟨δ₄, hδ₄, h₄⟩ := h.exists_forall_isStageCut hcl hK hε₀ hA
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3, hδ4, hδ0⟩ :
      ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ ∧ δ ≤ ε₀ :=
    ⟨min δ₁ (min δ₂ (min δ₃ (min δ₄ ε₀))), by positivity, by simp, by simp, by simp, by simp,
      by simp⟩
  refine ⟨δ, hδ, fun O hO A hAc hA1 hA0 J₀ h₀ hflat Γ N R D hΓ m hm hs r hr hq => ?_⟩
  -- the part of the path that may change
  obtain ⟨C, -, hCO, hC⟩ := hs.exists_support
  obtain ⟨f, hf⟩ := h₄ J₀ h₀ Γ (hΓ.mono hσ hδ.le hδ4).isWithin_branch (hO.isTamed_branch h₀.isTamed'
    (hΓ.mono hσ hδ.le hδ0).isWithin_branch fun t u k p x hx => hC t u k p x fun h => hx (hCO h))
    O R D m hm hs
  -- exact perturbations
  obtain ⟨Γ₁, hN₁, N₁, R₁, W₁, D₁, ρ, hρ, hex₁, hc₁, hclean, hΓ₁, hmean₁⟩ := h₃ J₀ h₀ Γ R D
    (hΓ.mono hσ hδ.le hδ3) O hO.isOpen hO.disjoint m hm hs f hf (r / 16) (by positivity)
  have hρ0 (t₀) (ht₀ : t₀ ∈ ({0, 1} : Set ℝ)) : ∀ᶠ t in 𝓝 t₀, ∀ u, f t u = 0 ∧ ρ t u ≤ 0 := by
    filter_upwards [hf.eventually_eq_zero t₀ ht₀] with t ht u
    refine ⟨ht u, not_lt.1 fun h5 => ?_⟩
    have h6 := hc₁.half_lt t u h5
    rw [ht] at h6
    norm_num at h6
  have hq₁ : IsQuietChange A K (r / 16) Γ Γ₁ := ⟨_, hc₁.isRepeated, fun t ht => hmean₁ t (hA1 ht),
    fun t₀ ht₀ => (hρ0 t₀ ht₀).mono fun t ht u => hc₁.branch_eq t u (by
      rw [(ht u).1]
      norm_num)⟩
  -- general position
  obtain ⟨δ', hδ', hδ'1, hδ'2, hδ'3⟩ : ∃ δ' > 0, 2 * δ' ≤ δ₂ ∧ 2 * δ' ≤ ε₀ ∧ δ' ≤ r / 16 :=
    ⟨min (δ₂ / 2) (min (ε₀ / 2) (r / 16)), by positivity, by
      linarith [min_le_left (δ₂ / 2) (min (ε₀ / 2) (r / 16))], by
      linarith [(min_le_right (δ₂ / 2) (min (ε₀ / 2) (r / 16))).trans (min_le_left _ _)], by simp⟩
  obtain ⟨Γ₂, N₂, R₂, W₂, D₂, ⟨m₂, e₂, he₂⟩, hex₂, htr⟩ := Family.IsExact.exists_isTransverseWith h₀
    (hlim m hm) isCompact_Icc h.finrank_le_one hε₃.le (show 4 * ε₃ < ε₀ by linarith) hε3''
    (fun t ht u k p x => (hΓ₁ t ht u k p x).1) hρ hO.isOpen hO.disjoint
    (fun t u J' hu => hO.nonempty t u J' ⟨hu.mem, hu.comp_self, hu.isWithin, hu.isHolomorphic,
      hm.le.trans hu.le_eulerCharacteristic, hu.exists_hasClass⟩) hex₁
    (fun t ht u k p x => (hΓ₁ t ht u k p x).2) one_lt_two hclean hδ'
  have hr₂ : IsRepeated fun k => (e₂ k).1 := ⟨m₂, e₂, fun _ => rfl⟩
  have hb₂ {t u} (h5 : ρ t u ≤ 1) (k) : Γ₂.branch t u k = Γ₁.branch t u (e₂ k).1 :=
    funext₂ fun p x => (he₂ t u k p x).1 (.inl h5)
  have hw₂ (t) (ht : t ∈ Icc (0 : ℝ) 1) (u k p x) :
      IsWithin (σ t) (J t) (δ' + ε₃) x (Γ₂.branch t u k p x) (J t x) ∧
        IsWithin (σ t) (J t) (δ' + ε₃) x (∑ j, D₂.label t u k p j • R₂ j x) 0 := by
    obtain ⟨h5, h6⟩ := (he₂ t u k p x).2 ht
    obtain ⟨h7, h8⟩ := hΓ₁ t ht u (e₂ k).1 p x
    exact ⟨isWithin_add (hσ t) hδ'.le hε₃.le h5 h7, isWithin_add (hσ t) hδ'.le hε₃.le h6 h8⟩
  have hq₂ : IsQuietChange A K (2 * (r / 16)) Γ Γ₂ := hq₁.trans hσ ⟨_, hr₂, fun t ht u _ _ k =>
    (IsMeanWithin.of_isWithin fun p => ((he₂ t u k p _).2 (hA1 ht)).1).mono hδ'.le hδ'3,
    fun t₀ ht₀ => (hρ0 t₀ ht₀).mono fun t ht u => hb₂ ((ht u).2.trans zero_le_one)⟩
  have hO₂ (t u k p x) (hx : x ∉ O) : Γ₂.branch t u k p x = J₀ t x := by
    obtain ⟨C, -, hCO, hC⟩ := hc₁.exists_support
    rw [(he₂ t u k p x).1 (.inr hx), hC t u _ p x fun h => hx (hCO h)]
  have hnode (t) (ht : t ∈ Icc (0 : ℝ) 1) (u) (hu : u ∈ Γ₂.solutions 𝒜 m t) (h5 : 1 ≤ ρ t u)
      (hu' : ¬ IsClean E u) : (1 < ρ t u ∧ t ∉ A) ∧ (∀ k < 6, defects (E := E) i u.toFun k = ∅) ∧
        (nodes i u.toFun).Nonempty ∧ IsTransverseWith Γ₂ R₂ D₂ O t u
          {v | (nodes i v.toFun).Nonempty} (IsMovingNode i u.toFun) := by
    obtain ⟨-, h6⟩ := (htr t ht u hu h5).resolve_left fun h => hu' h.1
    refine ⟨⟨h5.lt_of_ne fun h7 => hu' ?_, fun h7 => ?_⟩, h6⟩
    swap
    · obtain ⟨h8, h9⟩ := hq Γ₂ (hq₂.mono (by positivity) (by linarith)) hO₂ (fun t ht u k p x =>
        isWithin_mono (hσ t) (by positivity) (by linarith) (hw₂ t ht u k p x).1) t h7 u
          ⟨hu.1, hm.le.trans hu.2.1, hu.2.2⟩
      exact h6.2.1.ne_empty (nodes_eq_empty h8 h9 h6.1)
    obtain ⟨⟨k, hk⟩, hu⟩ := hu
    rw [hb₂ h7.ge] at hk
    exact hclean t ht u ⟨⟨_, hk⟩, hu⟩ ⟨h5, by linarith⟩
  -- the crossings
  let g (t : ℝ) (u : BareMap (range i)) : ℝ := min (ρ t u - 1) (Metric.infDist t A)
  have hg : IsMapContinuous σ J (range i) g := fun t u P => ((hρ t u P).sub_const 1).min
    ((Metric.continuous_infDist_pt A).continuousAt.tendsto.comp tendsto_fst)
  obtain ⟨Γ₃, hN₃, N₃, R₃, W₃, D₃, hb₃, -, hex₃, hw₃, hfin, hfix⟩ := h₂ O hO J₀ h₀
    (hΓ.mono hσ hδ.le hδ2).isWithin Γ₂ m hm ρ N₂ R₂ W₂ D₂ hρ hex₂
    (fun t ht u k p x => ⟨isWithin_mono (hσ t) (by positivity) (by linarith) (hw₂ t ht u k p x).1,
      isWithin_mono (hσ t) (by positivity) (by linarith) (hw₂ t ht u k p x).2⟩)
    (fun t ht u hu h5 => or_iff_not_imp_left.2 fun hu' => by
      obtain ⟨⟨h6, h7⟩, h8⟩ := hnode t ht u hu h5 hu'
      exact ⟨⟨⟨ht.1.lt_of_ne fun h => h7 (hA0 (.inl h.symm)), ht.2.lt_of_ne fun h =>
        h7 (hA0 (.inr h))⟩, h6, hflat t ht h7⟩, h8⟩) g hg fun t ht u hu h5 hu' => by
      obtain ⟨h6, h7⟩ := (hnode t ht u hu h5 hu').1
      exact lt_min (sub_pos.2 h6) ((hAc.notMem_iff_infDist_pos ⟨0, hA0 (.inl rfl)⟩).1 h7)
  have hb₃' {t u} (h5 : ρ t u ≤ 1) (k) : Γ₃.branch t u k = Γ₂.branch t u (Fin.cast hN₃ k) :=
    hb₃ t u ((min_le_left _ _).trans (sub_nonpos.2 h5)) k
  have hq₃ : IsQuietChange A K (2 * (2 * (r / 16))) Γ Γ₃ := hq₂.trans hσ ⟨_, isRepeated_cast hN₃,
    fun t ht u _ _ k => by
      rw [hb₃ t u ((min_le_right _ _).trans (Metric.infDist_zero_of_mem ht).le)]
      exact .of_isWithin fun p => isWithin_self (hσ t) _ _ _,
    fun t₀ ht₀ => (hρ0 t₀ ht₀).mono fun t ht u => hb₃' ((ht u).2.trans zero_le_one)⟩
  -- the next stage
  obtain ⟨Γ₄, hN₄, N₄, R₄, D₄, hnear, hst, hmean₄, hb₄⟩ := h₁ J₀ h₀ Γ R D (hΓ.mono hσ hδ.le hδ1) O m
    hm hs f hf Γ₃ _ ρ R₃ W₃ D₃ hρ hex₃ ((hc₁.comp hr₂ (fun t u h5 k => hb₂ h5 k)
      hex₂.toIsGivenBy).comp (isRepeated_cast hN₃) (fun t u h5 k => hb₃' h5 k) hex₃.toIsGivenBy) hw₃
    (fun t ht u hu h5 hu' => ((hfix t ht u hu h5).resolve_left hu').2.2) hfin (2 * (2 * (r / 16)))
    (by positivity)
  have hq₄ := hq₃.trans hσ ⟨_, isRepeated_cast hN₄, fun t ht u hu _ k => hmean₄ t (hA1 ht) u hu k,
    fun t₀ ht₀ => (hρ0 t₀ ht₀).mono fun t ht u => hb₄ t u (ht u).2⟩
  exact ⟨Γ₄, N₄, R₄, D₄, hnear, hst, by
    rwa [show 2 * (2 * (2 * (r / 16))) = r / 2 by ring] at hq₄⟩

end BareCurves
