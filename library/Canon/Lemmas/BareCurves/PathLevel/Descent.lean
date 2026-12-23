/-
All steps of the proof that paths of perturbations become generic.
-/
import Canon.Lemmas.BareCurves.Exact.LimitsMono
import Canon.Lemmas.BareCurves.PathLevel.Step

/-!
# All steps for a path

The Euler characteristics of the curves are bounded.  So finitely many steps lead from a path with
labels at its ends to a generic path.

## Main results

* `BareCurves.HasCurveLimits.exists_forall_lt`: the Euler characteristics are bounded.
* `BareCurves.IsTamedFamily.exists_forall_isStage_of_le`: from one stage to the last one.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Limits

variable {T : Type} [NormedAddCommGroup T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J : T → EndoField E X} {L : Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ _) 2)} {m : ℤ} {A : Set T} {ε : ℝ}

/-- **The Euler characteristics** of the curves for structures near `J` are bounded. -/
theorem HasCurveLimits.exists_forall_lt (h : HasCurveLimits σ J 𝒜 m A ε) :
    ∃ m₁ : ℤ, ∀ t u J', IsCurveWithin σ J 𝒜 m A ε t u J' → eulerCharacteristic u.carrier < m₁ := by
  by_contra! hne
  choose s v J' hv hm using fun k : ULift.{1} ℕ => hne k.down
  obtain ⟨t, ht, u, P, l', hl', hu, -⟩ :=
    h.exists_tendsto ((hyperfilter ℕ).map ULift.up) s v J' (.of_forall hv)
  have h1 : ∀ᶠ q : Σ k, u.carrier → (v k).carrier in (l' : Filter _),
      (q.1.down : ℤ) ≤ eulerCharacteristic u.carrier :=
    (hu.eventually (h.eulerCharacteristic_le t ht u P)).mono fun q hq => (hm _).trans (hq _ (hv _))
  have h2 : ∀ᶠ k : ℕ in (hyperfilter ℕ : Filter ℕ), (k : ℤ) ≤ eulerCharacteristic u.carrier := by
    have h3 : ∀ᶠ k in (l'.map Sigma.fst : Filter (ULift.{1} ℕ)),
        (k.down : ℤ) ≤ eulerCharacteristic u.carrier := h1
    rw [hl'] at h3
    exact h3
  obtain ⟨k, h3, h4⟩ := (h2.and (Nat.hyperfilter_le_atTop (eventually_gt_atTop
    (eulerCharacteristic u.carrier).toNat))).exists
  omega

end Limits

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} [FiniteDimensional ℝ E] [T2Space X]
  [SecondCountableTopology X] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

/-- **From one stage to the last one.** -/
theorem IsTamedFamily.exists_forall_isStage_of_le (h : IsTamedFamily w σ J J i)
    (hcl : IsSpinTest closes) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀)
    (hlim : ∀ m ≥ n, HasCurveLimits σ J 𝒜 m (Icc 0 1) ε₀) {ε : ℝ} (hε : 0 < ε) {m : ℤ}
    (hm : n ≤ m) :
    ∃ δ > 0, ∀ O, IsRoom σ J (range i) 𝒜 n O ε₀ → ∀ A : Set ℝ, IsClosed A → A ⊆ Icc 0 1 →
      {0, 1} ⊆ A → ∀ J₀ : ℝ → EndoField E X, IsTamedFamily w σ J J₀ i →
      (∀ t ∈ Icc (0 : ℝ) 1, t ∉ A → IsFlat J₀ i K t) → ∀ (Γ : Family σ J J₀ (range i)) {N : ℕ}
      (R : Fin N → EndoField E X) (D : Labels σ J (range i) Γ.number (Fin N → ℝ)), Γ.IsNear R D δ →
      IsStage closes O 𝒜 n K Γ R D m → ∀ r > 0, IsQuiet 𝒜 n A K O ε₀ r Γ →
      ∃ (Γ' : Family σ J J₀ (range i)) (N' : ℕ) (R' : Fin N' → EndoField E X)
        (D' : Labels σ J (range i) Γ'.number (Fin N' → ℝ)), Γ'.IsNear R' D' ε ∧
        IsStage closes O 𝒜 n K Γ' R' D' n ∧ IsQuietChange A K r Γ Γ' := by
  have hσ := h.isTamed
  induction m, hm using Int.leInduction with
  | base => exact ⟨ε, hε, fun O _ A _ _ _ J₀ _ _ Γ N R D hΓ hs r hr _ => ⟨Γ, N, R, D, hΓ, hs,
      id, isRepeated_cast rfl, fun t _ u _ _ k => .of_isWithin fun p => isWithin_self (hσ t) _ _ _,
      fun t _ => .of_forall fun s u k => rfl⟩⟩
  | succ m hm ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih
    obtain ⟨δ, hδ, h₂⟩ := h.exists_forall_isStage (closes := closes) hcl hK hε₀ hA hlim hδ₁
    refine ⟨δ, hδ, fun O hO A hAc hA1 hA0 J₀ h₀ hflat Γ N R D hΓ hs r hr hq => ?_⟩
    obtain ⟨Γ₁, N₁, R₁, D₁, hΓ₁, hs₁, hq₁⟩ :=
      h₂ O hO A hAc hA1 hA0 J₀ h₀ hflat Γ R D hΓ m hm hs r hr hq
    obtain ⟨Γ₂, N₂, R₂, D₂, hΓ₂, hs₂, hq₂⟩ := h₁ O hO A hAc hA1 hA0 J₀ h₀ hflat Γ₁ R₁ D₁ hΓ₁ hs₁
      (r / 2) (half_pos hr) fun Γ' hΓ' => hq Γ' (by
        simpa [mul_div_cancel₀] using hq₁.trans hσ hΓ')
    exact ⟨Γ₂, N₂, R₂, D₂, hΓ₂, hs₂, by simpa [mul_div_cancel₀] using hq₁.trans hσ hq₂⟩

end BareCurves
