/-
Curves that solve a perturbation in the mean are near its solutions.
-/
import Canon.Lemmas.BareCurves.CompactSolutions
import Canon.Lemmas.BareCurves.MeanDistance

/-!
# Solutions in the mean

Curves may be holomorphic for almost complex structures that are near those of a perturbation in the
mean.  Then they are near its solutions.

## Main results

* `BareCurves.exists_forall_exists_mem_solutions`: limits of such curves are solutions.
* `BareCurves.exists_forall_of_isMeanWithin`: such curves are near solutions.
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A nearly holomorphic map is near itself. -/
theorem pure_le_nearly {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {L : Set X}
    {u : BareMap L} (hu : IsNearlyHolomorphic σ J u) (P : Finset u.carrier) :
    pure ⟨u, id⟩ ≤ nearly σ J u P :=
  le_inf (BareMap.pure_le_exactApproach BorderedRiemannSurface.isBiholomorphism_refl rfl P)
    (le_principal_iff.2 (mem_pure.2 hu))

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {i : M → X}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ} {w : X → V}
  (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
  (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
  (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
  (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀)

include hw hJ hσ hσ' hi hc hK hε₀ hA

/-- **Limits of curves whose structures tend to those of the perturbation `Λ` in the mean** are
solutions. -/
theorem exists_forall_exists_mem_solutions.{v} :
    ∃ ε > 0, ∀ {J₀ : ℝ → EndoField E X} (Λ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x)) →
      ∀ {α : Type v} (l : Ultrafilter α) (t : α → ℝ) (u : α → BareMap (range i))
        [∀ m, Nonempty (u m).carrier] (J' : ∀ m, (u m).carrier → EndoField E X)
        (k : α → Fin Λ.number) (η : α → ℝ), Tendsto η l (𝓝 0) →
        (∀ m, IsNearCurve σ J 𝒜 n ε (t m) (u m) (J' m)) →
        (∀ m, IsMeanWithin (σ (t m)) (J (t m)) (η m) (u m) (J' m)
          (Λ.branch (t m) (u m) (k m))) →
        ∃ t₀ ∈ Icc (0 : ℝ) 1, ∃ v ∈ Λ.solutions 𝒜 n t₀, ∃ (P : Finset v.carrier)
          (ψ : ∀ m, v.carrier → (u m).carrier),
          Tendsto (fun m => (t m, (⟨u m, ψ m⟩ : Σ v' : BareMap (range i), v.carrier → v'.carrier)))
            l (𝓝 t₀ ×ˢ nearly (σ t₀) (J t₀) v P) ∧
          (∀ᶠ m in (l : Filter α),
            eulerCharacteristic (u m).carrier ≤ eulerCharacteristic v.carrier) ∧
          ∀ k₀, (∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0, ∀ᶠ m in (l : Filter α), ∀ p ∉ O, ∀ x ∈ K,
              IsWithin (σ t₀) (J t₀) ε x (Λ.branch (t m) (u m) (k m) (ψ m p) x)
                (Λ.branch t₀ v k₀ p x)) → v.IsHolomorphic (Λ.branch t₀ v k₀) := by
  obtain ⟨ε₁, hε₁, hlim⟩ := exists_forall_exists_isCurveLimit.{v} hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, hnh⟩ := exists_forall_isNearlyHolomorphic_of_isNearCurve hJ hσ hσ' hK hε₀ hA
  obtain ⟨ε, hε, hε₁', hε₂', hε₀'⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₀ :=
    ⟨min ε₁ (min ε₂ ε₀), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ε, hε, fun {J₀} Λ hΛ {α} l t u _ J' k η hη hu hJ' => ?_⟩
  have hnh (m : α) := hnh _ _ _ ((hu m).mono hσ hε.le hε₂')
  obtain ⟨t₀, ht₀, v, P, ψ, hv, -⟩ := hlim l t u J' fun m => (hu m).mono hσ hε.le hε₁'
  obtain ⟨m, hvn, hvA⟩ := hv.eventually_hasClass.exists
  replace hvn := (hu m).le_eulerCharacteristic.trans hvn
  replace hvA := (hu m).exists_hasClass.imp fun A hA => And.intro hA.1 (hvA A hA.2)
  choose μ hμ using fun m => (isTameMap_zero (hnh m).1.1 fun p =>
    (hnh m).1.areaDensity_nonneg (hJ _).isAlmostComplexStructure (hσ _) p).exists_isAreaMeasure
  choose g hg hgμ hgw using fun m => hJ' m (μ m) (hμ m)
  have hgl : Tendsto (fun m => ∫ p, g m p ^ 2 ∂μ m) l (𝓝 0) := by
    refine squeeze_zero (fun m => integral_nonneg fun p => sq_nonneg _)
      (fun m => (hgμ m).trans (mul_le_mul_of_nonneg_left (add_le_add_right (hA _ (hu m).mem_Icc
        (u m) _ (fun p => isWithin_mono (hσ _) hε.le hε₀' ((hu m).isWithin p)) (hu m).isHolomorphic
          (hu m).le_eulerCharacteristic (hu m).exists_hasClass).2 1) (sq_nonneg _))) ?_
    simpa using (hη.pow 2).mul_const (1 + a)
  have h1 (k₀) (hk₀ : ∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0, ∀ᶠ m in (l : Filter α), ∀ p ∉ O, ∀ x ∈ K,
      IsWithin (σ t₀) (J t₀) ε x (Λ.branch (t m) (u m) (k m) (ψ m p) x) (Λ.branch t₀ v k₀ p x)) :
      v.IsHolomorphic (Λ.branch t₀ v k₀) := hv.isHolomorphic
    (fun m => Λ.branch (t m) (u m) (k m)) g μ _ (fun m p => isWithin_mono (hσ _) hε.le hε₁'
      (hΛ _ (hu m).mem_Icc _ _ _ _)) hμ hg hgw hgl (Λ.comp_self _ _ _) (Λ.contMDiff _ _ _)
      fun O hO hPO η hη => (hk₀ O hO hPO η hη).mono fun m h p hp => h p hp _ ((hnh m).2 _)
  obtain ⟨k₀, hk₀⟩ := Λ.exists_forall_eventually_isWithin (hσ t₀) l
    (fun m => (t m, ⟨u m, ψ m⟩)) hv.tendsto k hK
  exact ⟨t₀, ht₀, v, ⟨⟨k₀, h1 k₀ hk₀⟩, hvn, hvA⟩, P, ψ, hv.tendsto,
    hv.eventually_hasClass.mono fun m h => h.1, h1⟩

/-- **Solutions in the mean**: a condition that holds near the solutions of the perturbation `Λ`
holds for curves whose structures are near those of `Λ` in the mean. -/
theorem exists_forall_of_isMeanWithin :
    ∃ ε > 0, ∀ {J₀ : ℝ → EndoField E X} (Λ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x)) →
      ∀ Q : ℝ → BareMap (range i) → Prop, (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Λ.solutions 𝒜 n t, ∀ P,
        ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
          eulerCharacteristic q.2.1.carrier ≤ eulerCharacteristic u.carrier → Q q.1 q.2.1) →
      ∃ η > 0, ∀ t u J' k, IsNearCurve σ J 𝒜 n ε t u J' →
        IsMeanWithin (σ t) (J t) η u J' (Λ.branch t u k) → Q t u := by
  obtain ⟨ε₁, hε₁, hlim⟩ :=
    exists_forall_exists_mem_solutions.{0} hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, hnh⟩ := exists_forall_isNearlyHolomorphic_of_isNearCurve hJ hσ hσ' hK hε₀ hA
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {J₀} Λ hΛ Q hQ => ?_⟩
  have hε := (lt_min hε₁ hε₂).le
  by_contra! h
  choose t u J' k hu hJ' hQu using fun m : ℕ => h (1 / (m + 1)) (by positivity)
  have hne (m : ℕ) : Nonempty (u m).carrier := by
    by_contra h
    have := not_nonempty_iff.1 h
    have h1 : u m ∈ Λ.solutions 𝒜 n (t m) :=
      ⟨⟨k m, (hu m).isHolomorphic.1, fun p => isEmptyElim p⟩, (hu m).le_eulerCharacteristic,
        (hu m).exists_hasClass⟩
    have h2 := (hQ _ (hu m).mem_Icc _ h1 ∅).filter_mono (prod_mono (pure_le_nhds _)
      (pure_le_nearly (hnh _ _ _ ((hu m).mono hσ hε (min_le_right _ _))).1 ∅))
    rw [prod_pure_pure, eventually_pure] at h2
    exact hQu m (h2 le_rfl)
  obtain ⟨t₀, ht₀, v, hv, P, ψ, h1, h2, -⟩ := hlim Λ (fun t ht u k p x => isWithin_mono (hσ t) hε
    (min_le_left _ _) (hΛ t ht u k p x)) (hyperfilter ℕ) t u J' k (fun m => 1 / (m + 1))
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)
    (fun m => (hu m).mono hσ hε (min_le_left _ _)) hJ'
  obtain ⟨m, h3, h4⟩ := ((h1.eventually (hQ t₀ ht₀ v hv P)).and h2).exists
  exact hQu m (h3 h4)

end BareCurves
