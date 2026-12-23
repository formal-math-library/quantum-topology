/-
The part of a stage of a path of perturbations that may change.
-/
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.PathLevel.Cut
import Canon.Lemmas.BareCurves.PathLevel.Models
import Canon.Lemmas.BareCurves.PathLevel.Stage
import Canon.Lemmas.BareCurves.SteadyValues

/-!
# What may change at a stage

## Main definition

* `BareCurves.IsStageCut`: functions of maps that are zero near the solutions that must stay.

## Main result

* `BareCurves.IsTamedFamily.exists_forall_isStageCut`: they exist.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

variable (closes) in
/-- **What may change at a stage.**  The function `f` of maps is zero near the solutions with Euler
characteristics above `m` and near the ends, and one near the solutions with Euler characteristic
`m`, up to clean ones that are fixed. -/
structure IsStageCut {J₀ : ℝ → EndoField E X} (O : Set X)
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2))
    (Γ : Family σ J J₀ (range i)) {N : ℕ} (R : Fin N → EndoField E X)
    (D : Labels σ J (range i) Γ.number (Fin N → ℝ)) (m : ℤ) (f : ℝ → BareMap (range i) → ℝ) :
    Prop where
  isMapContinuous : IsMapContinuous σ J (range i) f
  mem_Icc : ∀ t u, f t u ∈ Icc (0 : ℝ) 1
  eq_zero : ∀ t ∉ Icc (0 : ℝ) 1, ∀ u, f t u = 0
  eventually_eq_zero : ∀ t ∈ ({0, 1} : Set ℝ), ∀ᶠ s in 𝓝 t, ∀ u, f s u = 0
  eventually_eq_zero_of_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 (m + 1) t,
    ∀ᶠ q in @nhds _ (mapTopology σ J (range i)) (t, u), f q.1 q.2 = 0
  isFixed_or : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, eulerCharacteristic u.carrier = m →
    IsClean E u ∧ IsFixed closes O Γ (Γ.IsLabelledAt R D) t u ∨ f t u = 1

/-- The solutions that must stay **can be cut off**. -/
theorem IsTamedFamily.exists_forall_isStageCut (h : IsTamedFamily w σ J J i)
    (hcl : IsSpinTest closes) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ J₀ : ℝ → EndoField E X, IsTamedFamily w σ J J₀ i → ∀ Γ : Family σ J J₀ (range i),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p, (σ t).IsTamed (Γ.branch t u k p)) →
      ∀ (O : Set X) {N : ℕ} (R : Fin N → EndoField E X)
        (D : Labels σ J (range i) Γ.number (Fin N → ℝ)), ∀ m ≥ n,
      IsStage closes O 𝒜 n K Γ R D (m + 1) → ∃ f, IsStageCut closes O 𝒜 Γ R D m f := by
  choose Ω hΩ using h.exists_isRealVolumeForm
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_cut h.isSmoothEmbedding h.isSmoothFamily h.isTamed
    h.isContinuousFamily h.isLagrangianEmbedding h.isClosed_range hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_eventually_isFixed hcl h.isSmoothFamily h.isTamed
    h.isContinuousFamily h.isLagrangianEmbedding h.isClosed_range hΩ hK hε₀ hA
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_forall_eventually_eulerCharacteristic_eq h.isSmoothFamily
    h.isTamed h.isContinuousFamily h.isLagrangianEmbedding h.isClosed_range hK hε₀ hA
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ :=
    ⟨min ε₁ (min ε₂ ε₃), by positivity, by simp, by simp, by simp⟩
  refine ⟨ε, hε, fun J₀ h₀ Γ hΓ hΓσ O N R D m hm hs => ?_⟩
  have hsmall {δ : ℝ} (hδ : ε ≤ δ) : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
      IsWithin (σ t) (J t) δ x (Γ.branch t u k p x) (J t x) := fun t ht u k p x =>
    isWithin_mono (h.isTamed t) hε.le hδ (hΓ t ht u k p x)
  let Z : Set (ℝ × BareMap (range i)) := {q | IsClean E q.2 ∧
    IsFixed closes O Γ (Γ.IsLabelledAt R D) q.1 q.2 ∨
      ¬ IsClean E q.2 ∧ m < eulerCharacteristic q.2.carrier}
  have hZ (t) (ht : t ∈ Icc (0 : ℝ) 1) (u) (hu : u ∈ Γ.solutions 𝒜 m t) (huZ : (t, u) ∈ Z) :
      ∀ᶠ q in near (Γ.solutions 𝒜 m) t u, q ∈ Z := by
    rcases huZ with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · filter_upwards [h₂ J₀ Γ h₀.isSmoothFamily' h₀.isTamed' h₀.apply_eq (hsmall hε2) m hm O _ t ht
        u hu hu2 fun h5 => absurd hu1 h5] with q hq
      exact .inl (hq.resolve_right fun h5 => h5.1 hu1)
    obtain ⟨h5, h6⟩ := hs.isFixed t ht u ⟨hu.1, hu2, hu.2.2⟩ hu1
    have h7 : ∀ᶠ s in 𝓝[≠] t, ∀ v ∈ Γ.solutions 𝒜 (eulerCharacteristic u.carrier) s,
        IsClean E v := by
      have h8 : t ∈ Ioo (0 : ℝ) 1 := by
        have h9 (h : t ∈ ({0, 1} : Set ℝ)) : False :=
          hu1 (hs.isClean t h u ⟨hu.1, hm.le.trans hu.2.1, hu.2.2⟩).1
        exact ⟨ht.1.lt_of_ne fun h => h9 (.inl h.symm), ht.2.lt_of_ne fun h => h9 (.inr h)⟩
      filter_upwards [nhdsNE_le_cofinite t hs.finite.compl_mem_cofinite,
        mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h8.1 h8.2)] with s h9 h10 v hv
      exact not_not.1 fun h11 => h9 ⟨h10, v, ⟨hv.1, hu2.trans_le hv.2.1, hv.2.2⟩, h11⟩
    filter_upwards [h₂ J₀ Γ h₀.isSmoothFamily' h₀.isTamed' h₀.apply_eq (hsmall hε2) m hm O _ t ht u
      hu h6 fun _ => ⟨h5, h7⟩] with q hq
    refine hq.imp_right fun ⟨_, _, e, he, heq⟩ => ⟨fun h8 => hu1 (h8.comp_diffeomorph (e := e.symm)
      ?_), hu2.trans_eq (eulerCharacteristic_eq_of_homeomorph e.toHomeomorph).symm⟩
    rw [← heq]
    exact funext fun p => congrArg u.toFun (e.apply_symm_apply p)
  obtain ⟨f, hf, hf1, hf0, hf0', hfm, h4⟩ := h₁ J₀ Γ (hsmall hε1) m hm Z hZ
    (fun t ht u hu => .inl (hs.isClean t ht u ⟨hu.1, hm.le.trans hu.2.1, hu.2.2⟩))
    fun t ht u hu => by
      by_cases hu1 : IsClean E u
      · right
        obtain ⟨ρ, N', R', W, D', hρ, hg, hD', h5⟩ := hs.exists_isGivenBy _ hu.2.1
        have h6 : HasModel Γ t u := (h5 t ht u hu rfl hu1).elim
          (hg.hasModel (h.isSmoothFamily t) (h₀.isSmoothFamily' t) (h.isTamed t) (hΓσ t ht u) hρ
            hD') (IsFixed.hasModel (h₀.isSmoothFamily' t))
        have h7 : near (Γ.solutions 𝒜 m) t u ≤ near (Γ.solutions 𝒜 n) t u := inf_le_inf_left _
          (principal_mono.2 fun q hq => ⟨hq.1, hm.le.trans hq.2.1, hq.2.2⟩)
        filter_upwards [h7 (h₃ J₀ Γ (hsmall hε3) t ht u
          ⟨hu.1, (hm.le.trans (lt_add_one m).le).trans hu.2.1, hu.2.2⟩ hu1 h6)] with q hq
        exact hq ▸ hu.2.1
      · exact .inl (.inr ⟨hu1, hu.2.1⟩)
  let := mapTopology σ J (range i)
  exact ⟨f, hf, hf1, hf0, hf0', hfm, fun t ht u hu hum => (h4 t ht u hu hum).imp
    (fun h5 => h5.resolve_right fun h6 => h6.2.ne' hum) fun h5 => h5.self_of_nhds⟩

end BareCurves
