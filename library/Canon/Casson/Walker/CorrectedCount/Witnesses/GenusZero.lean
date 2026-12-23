/-
Walker's corrected count for the splitting of the 3-sphere into two balls.
-/
import Canon.Casson.Walker.CorrectedCount
import Canon.Lemmas.Casson.BallSplitting
import Canon.Lemmas.Casson.CliffordSplitting
import Canon.Lemmas.Published5.CassonConventions
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Walker.Perturbation.SmoothFamily

/-!
# The corrected count of the 3-sphere

The groups of a splitting into two balls are trivial, so the only common representation is the
trivial one, and its correction term is zero.

## Main results

* `ComparisonTheorems.Walker.isCorrectedCount_sphere_iff`
-/

open Casson Set
open IsCassonOrientation
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

section Groups

variable {F : Type*} [Group F] {c : FreeGroupBasis (Fin (2 * 0)) F}

/-- At a representation of the trivial group the only normal tangent vector is zero. -/
theorem normalVectors_of_subsingleton [Subsingleton F]
    {Q : Set (F →* Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hQ : Q.Nonempty) (χ : F →* Circle) :
    normalVectors Q χ = {0} := by
  obtain ⟨ρ, hρ⟩ := hQ
  ext z
  constructor
  · rintro ⟨σ, X, -, -, hX, hz⟩
    funext γ
    have h := hX γ 0 1
    simp only [Subsingleton.elim (σ _) 1] at h
    exact (hz γ).trans (h.unique (hasDerivAt_const _ _))
  · rintro rfl
    exact ⟨fun _ => ρ, fun _ => 0, fun _ => hρ, Subsingleton.elim _ _,
      fun γ i j => hasDerivAt_const _ _, fun _ => rfl⟩

/-- In genus zero the correction term is zero. -/
theorem isCorrectionTerm_zero_iff {Q₁ : ℝ → Set (F →* Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* Matrix.specialUnitaryGroup (Fin 2) ℂ)} (h₁ : ∀ s, (Q₁ s).Nonempty)
    (h₂ : Q₂.Nonempty) {χ : F →* Circle} {r : ℝ} :
    IsCorrectionTerm c Q₁ Q₂ χ r ↔ r = 0 := by
  have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
  have : Subsingleton F := c.repr.injective.subsingleton
  constructor
  · rintro ⟨v₁, v₂, N, -, -, -, -, ⟨e, U₀, U₁, θ, -, -, -, -, hθ, hN⟩, rfl⟩
    have hθ' : ∀ s, ∃ n : ℤ, θ s = n := fun s => by
      have := hθ s
      simp only [Matrix.det_isEmpty, mul_one] at this
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (Circle.ext this.symm)
      exact ⟨n, by field_simp at hn; linarith⟩
    choose n hn using hθ'
    have hc : Continuous n := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2
      (by simpa only [Function.comp_def, ← hn] using θ.continuous)
    have h0 : (N : ℝ) = 0 := by
      rw [hN, hn, hn, PreconnectedSpace.constant inferInstance hc (y := 0), sub_self]
    simp [intersectionForm, h0]
  · rintro rfl
    have hg : ∀ {Q : Set (F →* Matrix.specialUnitaryGroup (Fin 2) ℂ)} (_ : Q.Nonempty)
        (χ : F →* Circle) (e : Fin 0 ⊕ Fin 0 → F → ℂ), IsGraph e 1 (normalVectors Q χ) :=
      fun hQ χ e => by simp [normalVectors_of_subsingleton hQ, IsGraph]
    refine ⟨0, 0, 0, fun _ => ?_, Subsingleton.elim _ _, fun _ => ?_, Subsingleton.elim _ _,
      ⟨0, 1, 1, 0, fun _ _ => ⟨isEmptyElim, Subsingleton.elim _ _⟩,
        fun _ => ⟨hg h₂ _ _, hg h₂ _ _⟩, fun _ => ⟨hg (h₁ _) _ _, hg (h₁ _) _ _⟩, ?_, ?_, ?_⟩, ?_⟩
    · simp [Subsingleton.eq_univ_of_nonempty (h₁ 0)]
    · simp [Subsingleton.eq_univ_of_nonempty h₂]
    all_goals simp [intersectionForm]

/-- In genus zero the corrected intersection number is zero. -/
theorem isCorrectedIntersection_zero_iff {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂]
    [Subsingleton Γ] [SU2Rep.HasTraceCharts G₁ (3 * 0 - 3)]
    [SU2Rep.HasTraceCharts G₂ (3 * 0 - 3)] [SU2Rep.HasTraceCharts Γ (6 * 0 - 6)]
    {p : F →* Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    {x₁ : FreeGroupBasis (Fin 0) G₁} {x₂ : FreeGroupBasis (Fin 0) G₂}
    {Φ : ℝ → Equiv.Perm (Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)} {w : ℝ} :
    IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w ↔ w = 0 := by
  have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
  have : Subsingleton F := c.repr.injective.subsingleton
  have : Subsingleton G₁ := x₁.repr.injective.subsingleton
  have : Subsingleton G₂ := x₂.repr.injective.subsingleton
  have hΓ := SU2Rep.isEmpty_irreducibleLocus_of_subsingleton Γ
  have h₁ := SU2Rep.isEmpty_irreducibleLocus_of_subsingleton G₁
  have h₂ := SU2Rep.isEmpty_irreducibleLocus_of_subsingleton G₂
  have hQ₁ : ∀ s, (movedRestrictions p j₁ (Φ s)).Nonempty := fun s => range_nonempty _
  have hQ₂ : (movedRestrictions p j₂ id).Nonempty := range_nonempty _
  constructor
  · rintro ⟨o₁, o₂, oS, r₁, r₂, J, -, -, -, -, -, -, hJ, rfl⟩
    rw [finsum_mem_eq_zero_of_forall_eq_zero fun χ hχ =>
      (isCorrectionTerm_zero_iff hQ₁ hQ₂).1 (hJ χ hχ).2, Manifold.intersectionNumber,
      finsum_of_isEmpty]
    simp
  · rintro rfl
    refine ⟨⟨isEmptyElim, isEmptyElim⟩, ⟨isEmptyElim, isEmptyElim⟩, ⟨isEmptyElim, isEmptyElim⟩,
      isEmptyElim, isEmptyElim, 0, CliffordSplitting.isPresentationOrientation_of_isEmpty _ _,
      CliffordSplitting.isPresentationOrientation_of_isEmpty _ _,
      ⟨isStandardGenerators_of_ker_eq c p (fun _ => ⟨1, Subsingleton.elim _ _⟩) ?_,
        fun ρ hρ => (hΓ.false ⟨_, hρ⟩).elim⟩, fun σ hσ => (h₁.false ⟨_, hσ⟩).elim,
      fun σ hσ => (h₂.false ⟨_, hσ⟩).elim, isEmptyElim,
      fun χ _ => ⟨?_, (isCorrectionTerm_zero_iff hQ₁ hQ₂).2 rfl⟩, ?_⟩
    · ext γ
      rw [Subsingleton.elim γ 1]
      exact ⟨fun _ => one_mem _, fun _ => one_mem _⟩
    · rw [MeetCleanly, normalVectors_of_subsingleton (hQ₁ 1), normalVectors_of_subsingleton hQ₂,
        inter_self]
      ext z
      constructor
      · rintro rfl
        exact ⟨0, by simp [funext_iff]⟩
      · rintro ⟨a, rfl⟩
        exact funext fun γ => by simp [Subsingleton.elim γ 1]
    · simp [Manifold.intersectionNumber, finsum_of_isEmpty]

end Groups

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {W₁ W₂ : Set M}

/-- The corrected count of a splitting into two balls is zero. -/
theorem isCorrectedCount_genusZero_iff (hs : Manifold3.IsHeegaardSplitting 0 W₁ W₂)
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hd : IsDiscChart o W₁ W₂ ψ) {v : ℝ} :
    IsCorrectedCount o hs v ↔ v = 0 := by
  have hS : SimplyConnectedSpace ↥(W₁ ∩ W₂) := by
    obtain ⟨e⟩ := hs.nonempty_homeomorph_inter_standard
    have : SimplyConnectedSpace (Surface.standard 0) := by
      rw [Surface.standard_zero_eq_sphere]
      exact EuclideanSpace.simplyConnectedSpace_sphere (n := 2) (by norm_num)
    exact e.toHomotopyEquiv.simplyConnectedSpace
  have := hs.connectedSpace
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨⟨x₀, hx₀⟩⟩ := (inferInstance : Nonempty ↥(W₁ ∩ W₂))
  have hM : Manifold3.firstHomologyOrder M = 1 := by
    have : Subsingleton (FundamentalGroup M x₀) :=
      (FarTopology.SkeinFloer.Splitting.surjective_map_surface hs ⟨x₀, hx₀⟩).subsingleton
    have : Subsingleton (Abelianization (FundamentalGroup M x₀)) :=
      QuotientGroup.mk_surjective.subsingleton
    exact (Nat.card_congr (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv x₀).toEquiv).symm.trans
      (Nat.card_congr Additive.toMul |>.trans Nat.card_unique)
  constructor
  · rintro ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, Φ, -, -, h⟩
    have := hs.hasTraceCharts_fst hx₀.1
    have := hs.hasTraceCharts_snd hx₀.2
    have := hs.hasTraceCharts_inter hx₀
    simpa [hM] using isCorrectedIntersection_zero_iff.1 h
  · rintro rfl
    obtain ⟨ψ, hψ, hP⟩ := Published5.exists_isDiscChart_mem_puncturedSurface hd hx₀
    obtain ⟨ℓ, c, x₁, x₂, hm, -⟩ := Published5.exists_isMarking_genus_zero hs hψ hx₀ hP
    have := hs.hasTraceCharts_fst hx₀.1
    have := hs.hasTraceCharts_snd hx₀.2
    have := hs.hasTraceCharts_inter hx₀
    exact ⟨x₀, hx₀, ψ, hP, ℓ, c, x₁, x₂, fun _ => 1, hm, .one,
      isCorrectedIntersection_zero_iff.2 (mul_zero _)⟩

/-- **The 3-sphere has the value zero**, by its splitting into two hemispheres. -/
theorem isCorrectedCount_sphere_iff {v : ℝ} :
    IsCorrectedCount (Manifold.sphereOrientation 3)
      (Manifold3.isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
        (-EuclideanSpace.single 3 1) (by simp)) v ↔ v = 0 :=
  isCorrectedCount_genusZero_iff _ (ψ := sphereChart)
    ⟨isOpenEmbedding_sphereChart, fun v => by
      simpa [EuclideanSpace.inner_single_right] using sphereChart_apply_three_nonpos_iff v,
      fun v => by
      simpa [EuclideanSpace.inner_single_right] using sphereChart_apply_three_nonneg_iff v,
      fun v _ => ⟨contMDiff_sphereChart.contMDiffAt, preserves_sphereChart v⟩⟩

end ComparisonTheorems.Walker

end
