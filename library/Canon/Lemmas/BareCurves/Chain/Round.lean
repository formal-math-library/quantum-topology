/-
A small change of a regular perturbation gives its solutions a generic property.
-/
import Canon.Lemmas.BareCurves.Chain.Curves
import Canon.Lemmas.BareCurves.Chain.Near
import Canon.Lemmas.BareCurves.Chain.Templates
import Canon.Lemmas.BareCurves.FiniteSolutions

/-!
# Perturbations with generic solutions

The finitely many solutions of a small regular perturbation persist when templates move it a little.
For almost all coefficients of the templates they have a given generic property.

## Main result

* `BareCurves.exists_forall_of_isGeneric`
-/

open AlgebraicTopology Filter Function Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- For almost all `z` all given multiples of `z` avoid a null set. -/
theorem exists_forall_smul_mem {N : ℕ} {A : Set (Fin N → ℝ)} (hA : ∀ᵐ z, z ∈ A) {r : ℝ}
    (hr : 0 < r) {t : ℕ → ℝ} (ht : ∀ n, t n ≠ 0) : ∃ z, ‖z‖ < r ∧ ∀ n, t n • z ∈ A := by
  have h1 : ∀ᵐ z : Fin N → ℝ, ∀ n, t n • z ∈ A := ae_all_iff.2 fun n => by
    have h2 := Measure.addHaar_preimage_smul (volume : Measure (Fin N → ℝ)) (ht n) Aᶜ
    rw [show volume Aᶜ = 0 from mem_ae_iff.1 hA, mul_zero] at h2
    exact mem_ae_iff.2 h2
  have h2 : ∃ᵐ z : Fin N → ℝ, z ∈ Metric.ball 0 r := by
    rw [frequently_ae_mem_iff]
    exact (Metric.measure_ball_pos volume _ hr).ne'
  obtain ⟨z, hz, hz'⟩ := (h2.and_eventually h1).exists
  exact ⟨z, by simpa using hz, hz'⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

variable (hcl : IsSpinTest closes) (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
  (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
  {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm J i Ω)

include hJ hσ hi hc in
omit [T2Space X] [SecondCountableTopology X] in
/-- The solutions of a perturbation are curves for structures that are equal to `J` on the
threefold. -/
theorem isMapFamily_of_isHolomorphic (Λ : StaticFamily σ J (range i)) {u : BareMap (range i)}
    (hu : IsClean E u) {k : Fin Λ.number} (hk : u.IsHolomorphic (Λ.branch () u k)) :
    IsMapFamily (fun _ : Fin 0 → ℝ => J) i univ fun _ => u.toFun := by
  obtain ⟨C, -, hC, hCJ⟩ := Λ.exists_support
  exact
  { finrank_eq := by rw [hi.2.1, finrank_euclideanSpace_fin]
    isSmoothEmbedding := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
    isClosed_range := hc
    isOpen := isOpen_univ
    isSmoothFamily := fun _ _ => ⟨univ, univ_mem, fun _ _ => hJ,
      (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩
    isTotallyReal := fun _ _ _ _ _ h => eq_zero_of_threefoldDeriv_eq hi hσ h
    contMDiffOn := (hk.1.comp contMDiff_snd).contMDiffOn
    mapsTo := fun _ _ => u.mapsTo_boundary
    isHolomorphic := fun _ _ p hp => ⟨EuclideanSpace.single 0 1, by simp, (hk.2 p).trans (by
      rw [hCJ () u k p _ fun h => hC.notMem_of_mem_left h (u.mapsTo_boundary hp)]
      rfl)⟩
    injective_or := fun _ _ p => .inl (hu.2.2.1 p) }

variable {K : Set X} (hK : IsCompact K)
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}
  (hε₀ : 0 < ε₀) (hA : IsConfined σ J 𝒜 n K a ε₀)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)

include hcl hJ hσ hi hc hΩ hK hε₀ hA hw

/-- **A small change of a regular perturbation gives its solutions a generic property.**  The
perturbations change `J` in an open set `U` round the curves only. -/
theorem exists_forall_of_isGeneric {G₀ G : BareMap (range i) → Prop} (hG : IsGeneric J i G₀ G)
    {U : Set X} (hU : IsOpen U) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₁ > 0, ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε₁ →
      (∀ t u k p, ∀ x ∉ U, Λ.branch t u k p x = J x) →
      (∀ u ∈ Λ.solutions 𝒜 n (), IsClean E u ∧ IsRegularNear closes Λ u ∧ G₀ u) →
      ∃ Λ' : StaticFamily σ J (range i), Λ'.IsSmall ε ∧
        (∀ t u k p, ∀ x ∉ U, Λ'.branch t u k p x = J x) ∧
        ∀ u ∈ Λ'.solutions 𝒜 n (), IsClean E u ∧ IsRegularNear closes Λ' u ∧ G u := by
  classical
  have hJt := isSmoothFamily_const (P := ℝ) hJ
  have hσt : IsContinuousFamily (fun _ : ℝ => σ) fun _ => J := fun t K _ ε hε =>
    .of_forall fun s x _ v w => by
      rw [sub_self, abs_zero]
      exact mul_nonneg hε.le (add_nonneg (apply_nonneg_of_isTamed σ hσ x v)
        (apply_nonneg_of_isTamed σ hσ x w))
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_isCompactPath hw hJt (fun _ => hσ) hσt (fun _ => hi) hc hK
    hε₀ fun _ _ => hA
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_forall_near_move closes hJ hσ hi hK hε₀ hA
  obtain ⟨ε₄, hε₄, h₄⟩ := exists_forall_isListFor (closes := closes) hw hJ hσ hi hc hK hε₀ hA
  set δ := min (min ε₂ ε₃) (min ε₄ (min ε ε₀)) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ / 2, half_pos hδ0, fun Λ hΛ hΛU hr => ?_⟩
  -- the solutions, with templates
  have hΛ' {r : ℝ} (hr : δ ≤ r) : Λ.IsSmall r := fun t u k p x =>
    isWithin_mono hσ (half_pos hδ0).le ((half_le_self hδ0.le).trans hr) (hΛ t u k p x)
  obtain ⟨m, u, hu⟩ := h₄ Λ (hΛ' ((min_le_right _ _).trans (min_le_left _ _))) fun u hu =>
    ⟨(hr u hu).1, (hr u hu).2.1.exists_hasWeight hu.1⟩
  choose J' s hfr hJK hs using fun j => (hr (u j) (hu.1 j)).2.1
  choose T hT hT' hgen using fun j => hG (u j) (hr _ (hu.1 j)).1 (hr _ (hu.1 j)).2.2
    (isMapFamily_of_isHolomorphic hJ hσ hi hc Λ (hr _ (hu.1 j)).1 (hu.1 j).1.choose_spec)
  let κ := {q : Fin m × Fin Λ.number // (u q.1).IsHolomorphic (Λ.branch () (u q.1) q.2)}
  have : Finite κ := Subtype.finite
  have hJ' (q : κ) : IsAlmostComplexStructure (J' q.1.1 q.1.2 ()) :=
    ((hfr q.1.1).1 _ q.2).self_of_nhds
  choose N₀ R₀ hR₀ hj₀ using fun q : κ => exists_isTemplate hi hc (hJ' q) (hs q.1.1 q.1.2 q.2).1
    (hr _ (hu.1 q.1.1)).1 (hT q.1.1) (hT' q.1.1) (hs q.1.1 q.1.2 q.2).2.isHolomorphic hU fun p =>
      hKU ((hA _ _ (fun p => hΛ' (by simp [δ]) () _ _ p _) q.2 (hu.1 q.1.1).2.1
        (hu.1 q.1.1).2.2).1 p)
  obtain ⟨N, R, hR', hRR⟩ := exists_isTemplate_forall_subset hR₀
  have hR : IsTemplate (range i) R := hR'.mono subset_union_left
  choose K' hK' hKi hJK' using hJK
  have hcurves (q : κ) := exists_movedCurves hcl hJ hσ hi hc hΩ (hJ' q) (hs q.1.1 q.1.2 q.2).1
    (hr _ (hu.1 q.1.1)).1 (hT q.1.1) (hT' q.1.1) (hKi q.1.1) (hJK' q.1.1 q.1.2)
      (hs q.1.1 q.1.2 q.2).2 hR (hj₀ q N R hR (hRR q)).2
  choose U y hU hy hmap hvel hnear using hcurves
  choose U' hU' hae using fun q : κ => hgen q.1.1 N (U q) (y q) (hmap q) (hU q) (hy q) (hvel q)
  -- generic coefficients
  obtain ⟨r, hr0, hrΛ⟩ := Family.exists_forall_isWithin hJ hσ Λ hR (half_pos hδ0)
    (half_lt_self hδ0) hΛ
  have hsin (k : ℕ) : Real.sin (1 / (k + 1)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_le_one (by positivity) (by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).ne'
  obtain ⟨z, hz, hz'⟩ := exists_forall_smul_mem (ae_all_iff.2 hae) hr0 hsin
  let c (t : ℝ) : Fin N → ℝ := Real.sin t • z
  have hcc : Continuous c := by fun_prop
  have hcr (t : ℝ) : ‖c t‖ < r := by
    refine lt_of_le_of_lt ?_ hz
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t)
  have hcu (t x) := (hrΛ (c t) (hcr t)).1 x
  have hcΛ {r' : ℝ} (hr' : δ ≤ r') (t : ℝ) (u k p x) :
      IsWithin σ J r' x (movedField R (Λ.branch () u k p) (c t) x) (J x) :=
    isWithin_mono hσ hδ0.le hr' ((hrΛ (c t) (hcr t)).2 u k p x)
  let Γ := Family.move hJ hσ Λ hR hcc hcu
  have hc0 : c 0 = 0 := by simp [c]
  have hΓ0 : Γ.solutions 𝒜 n 0 = Λ.solutions 𝒜 n () := by
    have h (u k p) : Γ.branch 0 u k p = Λ.branch () u k p := by
      funext x
      exact movedField_eq fun j => .inl (congrFun hc0 j)
    have h' (u k) : Γ.branch 0 u k = Λ.branch () u k := funext (h u k)
    simp only [Family.solutions, h']
    rfl
  -- the solutions for small coefficients
  let w' (j : Fin m) (k : Fin Λ.number) (z : Fin N → ℝ) : (u j).carrier → X :=
    if h : (u j).IsHolomorphic (Λ.branch () (u j) k) then y ⟨(j, k), h⟩ z else (u j).toFun
  have hnear' := (h₂ (fun _ => J) Γ fun t _ => hcΛ ((min_le_left _ _).trans (min_le_left _ _)) t)
    |>.eventually_forall (t := 0) (by simp) (p := fun q => IsClean E q.2 ∧
      IsRegularNear closes (Family.move (T := Unit) (c := fun _ => c q.1) hJ hσ Λ hR
        continuous_const fun _ => hcu q.1) q.2 ∧ ∃ (q' : κ) (e : (u q'.1.1).carrier
          ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier), q.2.toFun ∘ e = y q' (c q.1)) fun v hv => by
    obtain ⟨j, hj, -⟩ := hu.2 v (hΓ0 ▸ hv)
    refine near_le_of_isIsomorphic hj ((h₃ Λ (u j) (hu.1 j) (J' j) (s j) (hfr j)
      ⟨K' j, hK' j, hKi j, hJK' j⟩ (fun k hk => ⟨(hs j k hk).1, (hs j k hk).2.isHolomorphic⟩) N R hR
      (w' j) (fun k hk P => ?_) c hcc hc0 hcu
      (hcΛ ((min_le_left _ _).trans (min_le_right _ _)))).mono ?_)
    · simpa only [w', dif_pos hk] using hnear ⟨(j, k), hk⟩ P
    · rintro q ⟨hq, hq', k, hk, e, he⟩
      exact ⟨hq, hq', ⟨(j, k), hk⟩, e, by simpa only [w', dif_pos hk] using he⟩
  have hcU : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), ∀ q, c t ∈ U' q := eventually_all.2 fun q =>
    mem_nhdsWithin_of_mem_nhds (hcc.continuousAt.preimage_mem_nhds (hc0 ▸ hU' q))
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun k =>
      ⟨by positivity, by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩⟩
  obtain ⟨k, hk, hk'⟩ := (hlim.eventually (hnear'.and hcU)).exists
  obtain ⟨C, -, hC, hRC⟩ := hR'.exists_support
  refine ⟨Family.move (T := Unit) (c := fun _ => c (1 / (k + 1))) hJ hσ Λ hR continuous_const
    fun _ => hcu _, fun _ => hcΛ (by simp [δ]) _, fun _ v l p x hx => ?_, fun v hv => ?_⟩
  · exact (movedField_eq fun j => .inr (hRC j x fun h => disjoint_left.1 hC h (.inr hx))).trans
      (hΛU () v l p x hx)
  · obtain ⟨h1, h2, q, e, he⟩ := hk v hv
    exact ⟨h1, h2, hz' k q (hk' q) v e he⟩

end BareCurves
