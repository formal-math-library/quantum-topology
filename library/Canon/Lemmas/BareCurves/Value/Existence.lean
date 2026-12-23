/-
Functions of curves have a value, which does not depend on the time.
-/
import Canon.Lemmas.BareCurves.GenericSum
import Canon.Lemmas.BareCurves.PathLevel.GenericPaths
import Canon.Lemmas.BareCurves.Static.Existence
import Canon.Lemmas.BareCurves.Value.CutFamily
import Canon.Lemmas.BareCurves.Value.MapValue

/-!
# The value of a function of curves

Two small regular perturbations at any two times are the ends of a generic path, so the sums over
their solutions are equal.

## Main result

* `BareCurves.exists_isValue`: **the value exists and does not depend on the time**.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Two times are joined by a smooth path that rests at its ends. -/
private theorem exists_times {t₀ t₁ : ℝ} (h₀ : t₀ ∈ Icc (0 : ℝ) 1) (h₁ : t₁ ∈ Icc (0 : ℝ) 1) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ s, τ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s₀ ∈ ({0, 1} : Set ℝ), ∀ᶠ s in 𝓝 s₀, τ s = τ s₀) ∧ τ 0 = t₀ ∧ τ 1 = t₁ := by
  let φ (s : ℝ) : ℝ := (3 * s - 1).smoothTransition
  have hφ0 {s : ℝ} (hs : s < 1 / 3) : φ s = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hφ1 {s : ℝ} (hs : 2 / 3 < s) : φ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨fun s => (1 - φ s) * t₀ + φ s * t₁, ?_, fun s => ?_, fun s₀ hs₀ => ?_, ?_, ?_⟩
  · have : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (by fun_prop)
    fun_prop
  · exact convex_Icc 0 1 h₀ h₁ (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (by ring)
  · rcases hs₀ with rfl | rfl
    · filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with s hs
      rw [hφ0 hs, hφ0 (by norm_num)]
    · filter_upwards [lt_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with s hs
      rw [hφ1 hs, hφ1 (by norm_num)]
  · simp [hφ0 (show (0 : ℝ) < 1 / 3 by norm_num)]
  · simp [hφ1 (show (2 / 3 : ℝ) < 1 by norm_num)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {w : X → V'}
  {K : Set X} {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ}
  {a ε₀ : ℝ} {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **The sums at both ends of a path are equal**, for all small regular perturbations there. -/
private theorem exists_forall_sum_smul_eq [T2Space X] [SecondCountableTopology X]
    (hcl : IsSpinTest closes) {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    {J : ℝ → EndoField E X} (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {d : M → EuclideanSpace ℝ (Fin 3)}
    (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ d)
    {Ω : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : ∀ t, IsRealVolumeForm (J t) i (Ω t)) (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V') ∞ w)
    (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀)
    (hend : ∀ t₀ ∈ ({0, 1} : Set ℝ), ∀ᶠ t in 𝓝 t₀, σ t = σ t₀ ∧ J t = J t₀)
    {T : ℝ × BareMap (range i) → V} (hT : IsCurveValue J i o T)
    (hn : ∀ q, eulerCharacteristic q.2.carrier < n → T q = 0) :
    ∃ δ > 0, ∀ (Λ₀ : StaticFamily (σ 0) (J 0) (range i)) (Λ₁ : StaticFamily (σ 1) (J 1) (range i)),
      Λ₀.IsSmall δ → Λ₁.IsSmall δ → IsRegularFor closes 𝒜 n Λ₀ → IsRegularFor closes 𝒜 n Λ₁ →
      ∀ {m m' : ℕ} {u : Fin m → BareMap (range i)} {v : Fin m' → BareMap (range i)} {c : Fin m → ℚ}
        {c' : Fin m' → ℚ}, IsListFor (Λ₀.solutions 𝒜 n ()) u → IsListFor (Λ₁.solutions 𝒜 n ()) v →
        (∀ k, HasWeight closes Λ₀ () (u k) (c k)) → (∀ k, HasWeight closes Λ₁ () (v k) (c' k)) →
          ∑ k, c k • T (0, u k) = ∑ k, c' k • T (1, v k) := by
  obtain ⟨ε, hε, h₁⟩ := exists_forall_sum_eq_sum hw hcl hJ hσ hσ' hi hc hΩ hK hε₀ hA
  have hcut (t) (ht : t ∈ Icc (0 : ℝ) 1) :=
    exists_forall_exists_cut (closes := closes) (hJ t).isAlmostComplexStructure (hσ t) hK hε₀
      (hA t ht)
  obtain ⟨C₀, hC₀, h₂⟩ := hcut 0 (by simp)
  obtain ⟨C₁, hC₁, h₃⟩ := hcut 1 (by simp)
  obtain ⟨δ, hδ, h₄⟩ := exists_forall_exists_isGenericTo hw hcl hJ hσ hσ' hi hc hΩ hK hε₀ hA hend hd
    (hC₀.union hC₁) hε
  obtain ⟨δ₀, hδ₀, h₂⟩ := h₂ δ hδ
  obtain ⟨δ₁, hδ₁, h₃⟩ := h₃ δ hδ
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun Λ₀ Λ₁ hΛ₀ hΛ₁ hr₀ hr₁ m m' u v c c' hu hv hcu hcv => ?_⟩
  obtain ⟨Λ₀', hΛ₀', ⟨C₀', hC₀', hΛC₀⟩, hs₀, hw₀⟩ := h₂ Λ₀ fun t u k p x =>
    isWithin_mono (hσ 0) (lt_min hδ₀ hδ₁).le (min_le_left _ _) (hΛ₀ t u k p x)
  obtain ⟨Λ₁', hΛ₁', ⟨C₁', hC₁', hΛC₁⟩, hs₁, hw₁⟩ := h₃ Λ₁ fun t u k p x =>
    isWithin_mono (hσ 1) (lt_min hδ₀ hδ₁).le (min_le_right _ _) (hΛ₁ t u k p x)
  obtain ⟨J₀, Γ, O, hJ₀, hσ₀, hJJ, hΓ, hgen, hflat, hΓ₀, hΓ₁, hw₀', hw₁'⟩ := h₄ Λ₀' Λ₁' hΛ₀' hΛ₁'
    (fun u hu => (hr₀ u (hs₀ ▸ hu)).imp_right fun ⟨c, hc⟩ => ⟨c, hw₀ u (hs₀ ▸ hu) c hc⟩)
    (fun u hu => (hr₁ u (hs₁ ▸ hu)).imp_right fun ⟨c, hc⟩ => ⟨c, hw₁ u (hs₁ ▸ hu) c hc⟩)
    ⟨C₀', hC₀'.trans subset_union_left, hΛC₀⟩ ⟨C₁', hC₁'.trans subset_union_right, hΛC₁⟩
  rw [hs₀] at hΓ₀
  rw [hs₁] at hΓ₁
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  have h5 := h₁ J₀ Γ O hJ₀ hσ₀ hJJ (fun t ht u k p => (hΓ t ht u k p).2)
    (fun t ht u k p => (hΓ t ht u k p).1) hgen hflat (fun q => φ (T q)) (hT.map φ.toAddMonoidHom)
    (fun q hq => by rw [hn q hq, map_zero]) (hΓ₀ ▸ hu) (hΓ₁ ▸ hv)
    (fun k => hw₀' _ _ (hw₀ _ (hu.1 k) _ (hcu k))) fun k => hw₁' _ _ (hw₁ _ (hv.1 k) _ (hcv k))
  simpa [sub_eq_zero] using h5

/-- **The value exists and does not depend on the time.** -/
theorem exists_isValue (hcl : IsSpinTest closes) {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    {J : ℝ → EndoField E X} (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {d : M → EuclideanSpace ℝ (Fin 3)}
    (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ d)
    {Ω : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : ∀ t, IsRealVolumeForm (J t) i (Ω t)) (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V') ∞ w)
    (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀)
    {T : ℝ × BareMap (range i) → V} (hT : ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ →
      IsCurveValue (fun s => J (τ s)) i o fun q => T (τ q.1, q.2))
    (hn : ∀ q, eulerCharacteristic q.2.carrier < n → T q = 0) :
    ∃ x, ∀ t ∈ Icc (0 : ℝ) 1, IsValue closes 𝒜 n (σ t) (J t) (fun u => T (t, u)) x := by
  have := hw.isEmbedding.t2Space
  have := hw.isEmbedding.secondCountableTopology
  have hJa (t) := (hJ t).isAlmostComplexStructure
  have hmono {t : ℝ} {Λ : StaticFamily (σ t) (J t) (range i)} {δ ε : ℝ} (hδ : 0 < δ) (h : δ ≤ ε)
      (hΛ : Λ.IsSmall δ) : Λ.IsSmall ε := fun s u k p x =>
    isWithin_mono (hσ t) hδ.le h (hΛ s u k p x)
  -- small regular perturbations, and their solutions
  have hreg (t) (ht : t ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
      ∃ Λ : StaticFamily (σ t) (J t) (range i), Λ.IsSmall ε ∧ IsRegularFor closes 𝒜 n Λ := by
    obtain ⟨Λ, h1, -, h2⟩ := exists_isRegularNear hcl (hJa t) (hσ t) (hi t) hc (hΩ t) hw hK hε₀
      (hA t ht) isOpen_univ (fun _ _ _ _ p => ⟨p, mem_connectedComponent, trivial⟩) hε
    exact ⟨Λ, h1, fun u hu => ⟨(h2 u hu).1, (h2 u hu).2.exists_hasWeight hu.1⟩⟩
  have hlist (t) (ht : t ∈ Icc (0 : ℝ) 1) := exists_forall_isListFor (closes := closes) hw (hJa t)
    (hσ t) (hi t) hc hK hε₀ (hA t ht)
  -- the sums at any two times are equal
  have hsum (t₀) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (t₁) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) :
      ∃ δ > 0, ∀ (Λ₀ : StaticFamily (σ t₀) (J t₀) (range i))
        (Λ₁ : StaticFamily (σ t₁) (J t₁) (range i)), Λ₀.IsSmall δ → Λ₁.IsSmall δ →
        IsRegularFor closes 𝒜 n Λ₀ → IsRegularFor closes 𝒜 n Λ₁ →
        ∀ {m m' : ℕ} {u : Fin m → BareMap (range i)} {v : Fin m' → BareMap (range i)}
          {c : Fin m → ℚ} {c' : Fin m' → ℚ}, IsListFor (Λ₀.solutions 𝒜 n ()) u →
          IsListFor (Λ₁.solutions 𝒜 n ()) v → (∀ k, HasWeight closes Λ₀ () (u k) (c k)) →
          (∀ k, HasWeight closes Λ₁ () (v k) (c' k)) →
            ∑ k, c k • T (t₀, u k) = ∑ k, c' k • T (t₁, v k) := by
    obtain ⟨τ, hτ, hτ1, hτe, rfl, rfl⟩ := exists_times ht₀ ht₁
    exact exists_forall_sum_smul_eq (σ := fun s => σ (τ s)) (J := fun s => J (τ s)) hcl
      (fun s => (hJ (τ s)).comp univ_mem hτ.contDiffOn) (fun s => hσ (τ s))
      (fun s K hK ε hε => hτ.continuous.continuousAt.eventually (hσ' (τ s) K hK ε hε))
      (fun s => hi (τ s)) hc hd (fun s => hΩ (τ s)) hw hK hε₀ (fun s _ => hA _ (hτ1 s))
      (fun s₀ hs₀ => (hτe s₀ hs₀).mono fun s hs => by rw [hs]; exact ⟨rfl, rfl⟩) (hT τ hτ)
      fun q => hn (τ q.1, q.2)
  obtain ⟨δ₀, hδ₀, h₀⟩ := hsum 0 (by simp) 0 (by simp)
  obtain ⟨δ₁, hδ₁, h₁⟩ := hlist 0 (by simp)
  obtain ⟨Λ, hΛ, hr⟩ := hreg 0 (by simp) (lt_min hδ₀ hδ₁)
  obtain ⟨m, u, hu⟩ := h₁ Λ (hmono (lt_min hδ₀ hδ₁) (min_le_right _ _) hΛ) hr
  choose c hc' using fun k => (hr (u k) (hu.1 k)).2
  refine ⟨∑ k, c k • T (0, u k), fun t ht => ?_⟩
  obtain ⟨δ₂, hδ₂, h₂⟩ := hsum 0 (by simp) t ht
  obtain ⟨δ₃, hδ₃, h₃⟩ := hlist t ht
  filter_upwards [Ioc_mem_nhdsGT (lt_min hδ₂ hδ₃)] with ε ⟨hε, hε'⟩
  refine ⟨hreg t ht hε, fun Λ' hΛ' hr' => ⟨h₃ Λ' (hmono hε (hε'.trans (min_le_right _ _)) hΛ') hr',
    fun m' v c' hv hcv => ?_⟩⟩
  -- a smaller perturbation at the time zero
  have hδ : 0 < min δ₀ (min δ₁ δ₂) := by positivity
  obtain ⟨Λ'', hΛ'', hr''⟩ := hreg 0 (by simp) hδ
  obtain ⟨m'', u'', hu''⟩ := h₁ Λ'' (hmono hδ (by simp) hΛ'') hr''
  choose c'' hc'' using fun k => (hr'' (u'' k) (hu''.1 k)).2
  rw [h₀ Λ Λ'' (hmono (lt_min hδ₀ hδ₁) (min_le_left _ _) hΛ) (hmono hδ (by simp) hΛ'') hr hr'' hu
    hu'' hc' hc'']
  exact (h₂ Λ'' Λ' (hmono hδ (by simp) hΛ'') (hmono hε (hε'.trans (min_le_left _ _)) hΛ') hr'' hr'
    hu'' hv hc'' hcv).symm

end BareCurves
