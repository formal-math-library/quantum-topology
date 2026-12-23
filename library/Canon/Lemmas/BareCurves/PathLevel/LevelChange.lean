/-
A stage of a path of perturbations becomes exact at the next level.
-/
import Canon.Lemmas.BareCurves.Exact.ExactFamily
import Canon.Lemmas.BareCurves.PathLevel.KeptBranches
import Canon.Lemmas.BareCurves.PathLevel.StageCut

/-!
# Changes at one level

## Main definition

* `BareCurves.IsLevelChange`: changes of a path near the solutions of one level.

## Main result

* `BareCurves.IsTamedFamily.exists_forall_isLevelChange`: a stage becomes exact at the next level.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {L : Set X}

/-- **A change at the level `m`** of the path `Γ` with the labels `D`.  The path `Γ'` is new where
`ρ` is larger than one, and elsewhere its solutions solve the branches of `Γ`. -/
structure IsLevelChange (O : Set X)
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ _) 2)) (m : ℤ) (Γ : Family σ J J₀ L)
    {N : ℕ} (R : Fin N → EndoField E X) (D : Labels σ J L Γ.number (Fin N → ℝ))
    (f : ℝ → BareMap L → ℝ) (Γ' : Family σ J J₀ L) (c : Fin Γ'.number → Fin Γ.number)
    (ρ : ℝ → BareMap L → ℝ) : Prop where
  isRepeated : IsRepeated c
  half_lt : ∀ t u, 0 < ρ t u → 1 / 2 < f t u
  branch_eq : ∀ t u, f t u ≤ 1 / 4 → ∀ k, Γ'.branch t u k = Γ.branch t u (c k)
  branch_eq_of_isLabelledAt : ∀ t u, ρ t u ≤ 1 → ∀ k, Γ.IsLabelledAt R D (t, u) (c k) →
    ∀ p, ∀ x ∈ connectedComponent (u.toFun p), Γ'.branch t u k p x = Γ.branch t u (c k) p x
  branch_eq_of_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ'.solutions 𝒜 m t, ρ t u ≤ 1 →
    f t u ≤ 3 / 4 ∧ ∀ k, u.IsHolomorphic (Γ'.branch t u k) →
      ∀ p, ∀ x ∈ connectedComponent (u.toFun p), Γ'.branch t u k p x = Γ.branch t u (c k) p x
  exists_support : ∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ t u k p, ∀ x ∉ C, Γ'.branch t u k p x = J₀ t x

/-- A change where `ρ` is larger than one is a change at this level. -/
theorem IsLevelChange.comp {O : Set X}
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ _) 2)} {m : ℤ}
    {Γ Γ' Γ'' : Family σ J J₀ L} {N : ℕ} {R : Fin N → EndoField E X}
    {D : Labels σ J L Γ.number (Fin N → ℝ)} {f : ℝ → BareMap L → ℝ}
    {c : Fin Γ'.number → Fin Γ.number} {ρ : ℝ → BareMap L → ℝ}
    (h : IsLevelChange O 𝒜 m Γ R D f Γ' c ρ) {c' : Fin Γ''.number → Fin Γ'.number}
    (hc' : IsRepeated c')
    (hΓ : ∀ t u, ρ t u ≤ 1 → ∀ k, Γ''.branch t u k = Γ'.branch t u (c' k)) {N' : ℕ}
    {R' : Fin N' → EndoField E X} {W : Fin N' → Set X} {D' : Labels σ J L Γ''.number (Fin N' → ℝ)}
    (hg : Γ''.IsGivenBy O ρ R' W D') : IsLevelChange O 𝒜 m Γ R D f Γ'' (c ∘ c') ρ where
  isRepeated := h.isRepeated.comp hc'
  half_lt := h.half_lt
  branch_eq t u hf k := by
    have h1 : ρ t u ≤ 0 := not_lt.1 fun h1 => by linarith [h.half_lt t u h1]
    rw [hΓ t u (h1.trans zero_le_one), h.branch_eq t u hf]
    rfl
  branch_eq_of_isLabelledAt t u hρ k hk p x hx := by
    rw [hΓ t u hρ]
    exact h.branch_eq_of_isLabelledAt t u hρ _ hk p x hx
  branch_eq_of_mem t ht u hu hρ := by
    obtain ⟨⟨k, hk⟩, hu⟩ := hu
    rw [hΓ t u hρ] at hk
    refine (h.branch_eq_of_mem t ht u ⟨⟨_, hk⟩, hu⟩ hρ).imp_right fun h1 k hk p x hx => ?_
    rw [hΓ t u hρ] at hk ⊢
    exact h1 _ hk p x hx
  exists_support := by
    obtain ⟨C, hC, hCO, hΓC⟩ := h.exists_support
    choose CR hCR hCRO hCR0 using hg.isWindowed.exists_support
    refine ⟨C ∪ ⋃ j, CR j, hC.union (isCompact_iUnion hCR), union_subset hCO (iUnion_subset
      fun j x hx => (hCRO j hx).2), fun t u k p x hx => ?_⟩
    by_cases hρ : 0 < ρ t u
    · rw [hg.branch_eq t u hρ]
      exact movedField_eq fun j => .inr (hCR0 j x fun h1 => hx (.inr (mem_iUnion.2 ⟨j, h1⟩)))
    · rw [hΓ t u (by linarith)]
      exact hΓC t u _ p x fun h1 => hx (.inl h1)

/-- **Positive functions of maps** have a positive bound on closed parts of compact sets. -/
theorem exists_pos_forall_lt {S : Set (ℝ × BareMap L)}
    (hS : ∀ l : Ultrafilter (ℝ × BareMap L), S ∈ l → ∃ x ∈ S, ↑l ≤ nearbyAt σ J x.1 x.2)
    {f g : ℝ → BareMap L → ℝ} (hf : IsMapContinuous σ J L f) (hg : IsMapContinuous σ J L g) {c : ℝ}
    (h : ∀ x ∈ S, c ≤ g x.1 x.2 → 0 < f x.1 x.2) :
    ∃ r > 0, ∀ x ∈ S, c ≤ g x.1 x.2 → r < f x.1 x.2 := by
  let := mapTopology σ J L
  rcases (S ∩ {x | c ≤ g x.1 x.2}).eq_empty_or_nonempty with h1 | h1
  · exact ⟨1, one_pos, fun x hx hx' => (h1.subset ⟨hx, hx'⟩).elim⟩
  obtain ⟨x, hx, hx'⟩ := ((isCompact_of_forall_ultrafilter hS).inter_right
    (isClosed_le continuous_const (isMapContinuous_iff.1 hg))).exists_isMinOn h1
      (isMapContinuous_iff.1 hf).continuousOn
  have h2 := h x hx.1 hx.2
  exact ⟨f x.1 x.2 / 2, half_pos h2, fun y hy hy' => (half_lt_self h2).trans_le (hx' ⟨hy, hy'⟩)⟩

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

/-- **A stage becomes exact at the next level.**  It changes as little as one likes, in the mean.
The solutions in the zone where the change fades out are clean. -/
theorem IsTamedFamily.exists_forall_isLevelChange (h : IsTamedFamily w σ J J i) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ J₀ : ℝ → EndoField E X, IsTamedFamily w σ J J₀ i → ∀ (Γ : Family σ J J₀ (range i))
      {N : ℕ} (R : Fin N → EndoField E X) (D : Labels σ J (range i) Γ.number (Fin N → ℝ)),
      Γ.IsNear R D δ → ∀ O : Set X, IsOpen O → Disjoint O (range i) → ∀ m ≥ n,
      IsStage closes O 𝒜 n K Γ R D (m + 1) → ∀ f, IsStageCut closes O 𝒜 Γ R D m f → ∀ r > 0,
      ∃ (Γ' : Family σ J J₀ (range i)) (h : Γ'.number = Γ.number) (N' : ℕ)
        (R' : Fin N' → EndoField E X) (W' : Fin N' → Set X)
        (D' : Labels σ J (range i) Γ'.number (Fin N' → ℝ)) (ρ : ℝ → BareMap (range i) → ℝ),
        IsMapContinuous σ J (range i) ρ ∧ Γ'.IsExact 𝒜 m (Icc 0 1) O ρ R' W' D' ∧
        IsLevelChange O 𝒜 m Γ R D f Γ' (Fin.cast h) ρ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ'.solutions 𝒜 m t, ρ t u ∈ Icc 1 2 → IsClean E u) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ'.branch t u k p x) (J t x) ∧
          IsWithin (σ t) (J t) ε x (∑ j, D'.label t u k p j • R' j x) 0) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, IsNearlyHolomorphic (σ t) (J t) u → (∀ p, u.toFun p ∈ K) →
          ∀ k, IsMeanWithin (σ t) (J t) r u (Γ'.branch t u k) (Γ.branch t u (Fin.cast h k)) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_branch_eq h.isSmoothEmbedding h.isSmoothFamily h.isTamed
    h.isContinuousFamily h.isLagrangianEmbedding h.isClosed_range hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_solutions h.isSmoothEmbedding h.isSmoothFamily h.isTamed
    h.isContinuousFamily h.isLagrangianEmbedding h.isClosed_range hK hε₀ hA
  obtain ⟨ε₃, hε₃, hε1, hε2, hε3⟩ : ∃ ε₃ > 0, ε₃ ≤ ε₁ ∧ ε₃ ≤ ε₂ ∧ ε₃ ≤ ε :=
    ⟨min ε₁ (min ε₂ ε), by positivity, by simp, by simp, by simp⟩
  obtain ⟨δ, hδ, h₃⟩ := exists_forall_isExact h.isSmoothEmbedding h.isSmoothFamily h.isTamed
    h.isContinuousFamily h.isLagrangianEmbedding h.isClosed_range hK hε₀ hA hε₃
  have hσ := h.isTamed
  refine ⟨min δ ε₁, lt_min hδ hε₁, fun J₀ h₀ Γ N R D hΓ O hO hOi m hm hs f hf r hr => ?_⟩
  have hΓ₁ := (hΓ.mono hσ (lt_min hδ hε₁).le (min_le_right _ _)).isWithin_branch
  have hf0 (t) (ht : t ∈ Icc (0 : ℝ) 1) (u) (hu : u ∈ Γ.solutions 𝒜 (m + 1) t) : f t u = 0 :=
    let := mapTopology σ J (range i)
    (hf.eventually_eq_zero_of_mem t ht u hu).self_of_nhds
  -- labels give the branches near the solutions where the change fades out
  obtain ⟨r₁, hr₁, h₄⟩ := h₁ Γ hΓ₁ R D m hm f hf.isMapContinuous fun t ht u hu => by
    rcases hu.2.1.eq_or_lt with hum | hum
    · rcases hf.isFixed_or t ht u hu hum.symm with ⟨-, -, N', R', c, hR', hc, hnear, hk⟩ | h5
      · exact .inr (.inr ⟨_, fun k hk' => ⟨hR'.isTemplate.isSmoothFamily_movedPath
          (h₀.isSmoothFamily' t) (hc k) (hk k hk').1, (hk k hk').2.2.1.choose_spec.isHolomorphic⟩,
          hnear⟩)
      · exact .inr (.inl h5)
    · exact .inl (hf0 t ht u ⟨hu.1, hum, hu.2.2⟩)
  -- the exact path
  obtain ⟨C, hC, hCO, hΓC⟩ := hs.exists_support
  choose CR hCR hCRO hCR0 using hs.isWindowed.exists_support
  have hC' : IsCompact (C ∪ ⋃ j, CR j) := hC.union (isCompact_iUnion hCR)
  obtain ⟨Γ', hN, N', R', W', D', ρ', hρ', hex, hρf, hfρ, hf4, hcorr, hsupp, hwithin, hmean⟩ :=
    h₃ Γ R D (hΓ.mono hσ (lt_min hδ hε₁).le (min_le_left _ _)) hs.label_eq hs.exists_bound O
      (C ∪ ⋃ j, CR j) _ hs.isWindowed hO hOi hC'.isClosed
      (union_subset hCO (iUnion_subset fun j x hx => (hCRO j hx).2))
      (fun t u k p x hx => Family.correctionAt_eq_zero ((hΓC t u k p x fun h5 =>
        hx (.inl h5)).trans (movedField_eq fun j => .inr (hCR0 j x fun h5 =>
          hx (.inr (mem_iUnion.2 ⟨j, h5⟩)))).symm)) m hm f hf.isMapContinuous hf.mem_Icc hf.eq_zero
      hf0 (min r r₁) (lt_min hr hr₁)
  have hsmall {ε' : ℝ} (hε' : ε₃ ≤ ε') (t) (ht : t ∈ Icc (0 : ℝ) 1) (u k p x) :
      IsWithin (σ t) (J t) ε' x (Γ'.branch t u k p x) (J t x) :=
    isWithin_mono (hσ t) hε₃.le hε' (hwithin t ht u k p x).1
  have hsolved := h₄ Γ' hN (hsmall hε1) (fun t ht u hu huK k => (hmean t ht u hu huK k).mono
    (lt_min hr hr₁).le (min_le_right _ _)) hf4 hcorr
  -- the solutions near which everything is new
  obtain ⟨c, hc, hcρ⟩ := exists_pos_forall_lt
    (S := {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Γ'.solutions 𝒜 m x.1}) (fun g hg => by
      obtain ⟨t, ht, u, hu, hgu⟩ := (h₂ J₀ Γ' (hsmall hε2) m hm).1 g hg
      exact ⟨(t, u), ⟨ht, hu⟩, hgu⟩) hρ' hf.isMapContinuous (c := 3 / 4)
    fun x hx hx' => hfρ _ hx.1 _ hx.2 (by linarith)
  let ρ (t : ℝ) (u : BareMap (range i)) : ℝ := 4 / c * ρ' t u
  have hρ0 {t u} : 0 < ρ t u ↔ 0 < ρ' t u := mul_pos_iff_of_pos_left (by positivity)
  have hρ2 {t} (ht : t ∈ Icc (0 : ℝ) 1) {u} (hu : u ∈ Γ'.solutions 𝒜 m t) (h5 : ρ t u ≤ 2) :
      f t u ≤ 3 / 4 := by
    by_contra! h6
    have h7 : 4 ≤ ρ t u := by
      have h8 := mul_le_mul_of_nonneg_left (hcρ (t, u) ⟨ht, hu⟩ h6.le).le
        (show 0 ≤ 4 / c by positivity)
      rwa [div_mul_cancel₀ _ hc.ne'] at h8
    linarith
  refine ⟨Γ', hN, N', R', W', D', ρ, fun t u P => (hρ' t u P).const_mul _, ⟨⟨hex.isWindowed,
    hex.exists_isUnit, fun t u h5 => hex.branch_eq t u (hρ0.1 h5)⟩, fun t ht u hu h5 =>
      hex.eulerCharacteristic_eq t ht u hu (hρ0.1 h5), fun t ht u hu h5 =>
        hex.exists_isMapOpen t ht u hu (hρ0.1 h5)⟩, ⟨isRepeated_cast hN, fun t u h5 =>
      hρf t u (hρ0.1 h5), hf4, fun t u _ k h5 p x hx => hcorr t u k (fun p =>
        Family.correctionAt_eq_zero (h5 p _ mem_connectedComponent)) p x
          (Family.correctionAt_eq_zero (h5 p x hx)), fun t ht u hu h5 =>
      ⟨hρ2 ht hu (by linarith), hsolved t ht u hu (hρ2 ht hu (by linarith))⟩, ?_⟩,
    fun t ht u hu h5 => ?_, fun t ht u k p x => ⟨hsmall hε3 t ht u k p x, isWithin_mono (hσ t)
      hε₃.le hε3 (hwithin t ht u k p x).2⟩, fun t ht u hu huK k => (hmean t ht u hu huK k).mono
        (lt_min hr hr₁).le (min_le_left _ _)⟩
  · choose CR' hCR' hCRO' hCR0' using hex.isWindowed.exists_support
    refine ⟨C ∪ ⋃ j, CR' j, hC.union (isCompact_iUnion hCR'), union_subset hCO
      (iUnion_subset fun j x hx => (hCRO' j hx).2), fun t u k p x hx => hsupp x (fun j =>
        hCR0' j x fun h5 => hx (.inr (mem_iUnion.2 ⟨j, h5⟩))) t u k p
          (hΓC t u _ p x fun h5 => hx (.inl h5))⟩
  · have h6 : f t u ≤ 3 / 4 := hρ2 ht hu h5.2
    obtain ⟨⟨k, hk⟩, hu'⟩ := id hu
    have h7 : u.IsHolomorphic (Γ.branch t u (Fin.cast hN k)) :=
      (isHolomorphic_congr fun p => hsolved t ht u hu h6 k hk p _ mem_connectedComponent).1 hk
    have h8 := hex.eulerCharacteristic_eq t ht u hu (hρ0.1 (by linarith [h5.1]))
    refine ((hf.isFixed_or t ht u ⟨⟨_, h7⟩, hu'⟩ h8).resolve_right fun h9 => ?_).1
    rw [h9] at h6
    norm_num at h6

end BareCurves
