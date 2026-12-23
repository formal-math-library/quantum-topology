/-
Lemmas only: simple families of perturbations get coefficients in general position.
-/
import Canon.Lemmas.BareCurves.Exact.ChartCurves
import Canon.Lemmas.BareCurves.Exact.Functions
import Canon.Lemmas.BareCurves.Exact.HeldSolutions
import Canon.Lemmas.BareCurves.Exact.NewCoefficients
import Canon.Lemmas.BareCurves.Fibres
import Canon.Lemmas.BareCurves.MapDistance
import Canon.Lemmas.BareCurves.Thresholds

/-!
# Coefficients in general position

The coefficients of a simple family of perturbations have small changes for which all solutions lie
on charts, where the coefficients are Lipschitz functions minus constants.  So these solutions have
the properties that hold on each chart for almost all constants, if the family has enough templates.

## Main result

* `BareCurves.Family.IsRich.exists_isChange`
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X}

variable (σ J) in
/-- The nearly holomorphic maps near a given one, with nodes over finitely many points. -/
private def nearlyAt {L : Set X} (k : Σ q : T × BareMap L, Finset q.2.carrier) :
    Filter (T × BareMap L) :=
  (𝓝 k.1.1 ×ˢ nearly (σ k.1.1) (J k.1.1) k.1.2 k.2).map fun q => (q.1, q.2.1)

/-- Functions that are continuous along these filters are continuous functions of maps. -/
private theorem isContinuousAlong_iff {L : Set X} {Y : Type*} [TopologicalSpace Y]
    {G : T × BareMap L → Y} : IsContinuousAlong (nearlyAt σ J) Sigma.fst G ↔
      IsMapContinuous σ J L fun t u => G (t, u) :=
  ⟨fun h t u P => tendsto_map'_iff.1 (h ⟨(t, u), P⟩), fun h _ => tendsto_map'_iff.2 (h _ _ _)⟩

variable [FiniteDimensional ℝ E] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {w : X → V}

/-- Functions of maps separate times, and at one time the maps that are not isomorphic. -/
private theorem isSameAlong_iff (h : IsTamedFamily w σ J J₀ i) {t t' : T} {u v : BareMap (range i)}
    (hu : IsNearlyHolomorphic (σ t) (J t) u) (hv : IsNearlyHolomorphic (σ t') (J t') v)
    (hu' : ∀ p ∈ (𝓡∂ 2).interior u.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) u.toFun q))
    (hv' : ∀ p ∈ (𝓡∂ 2).interior v.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) v.toFun q)) :
    IsSameAlong (nearlyAt σ J) Sigma.fst (t, u) (t', v) ↔ t = t' ∧ u.IsIsomorphic v := by
  refine ⟨fun h1 => ?_, ?_⟩
  · obtain rfl : t = t' := by
      by_contra hne
      obtain ⟨g, hg⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
      exact hg (h1 (fun y => g y.1) (isContinuousAlong_iff.2 fun t u P =>
        (g.continuous.tendsto t).comp tendsto_fst))
    refine ⟨rfl, by_contra fun huv => ?_⟩
    obtain ⟨G, hG, hne⟩ := h.exists_isMapContinuous_ne hu hv hu' hv' huv
    exact hne (h1 (fun y => G y.1 y.2) (isContinuousAlong_iff.2 hG))
  · rintro ⟨rfl, huv⟩ G hG
    exact (isContinuousAlong_iff.1 hG).eq_of_isIsomorphic huv hv

section Charts

variable {N n : ℕ} {R : Fin N → EndoField E X} {a : Labels σ J (range i) n (Fin N → ℝ)} {k : ℕ}

/-- The curve `z` of a chart of solutions, with its time. -/
private def SolutionChart.curve (α : SolutionChart i R J₀ a k) (z : Fin α.d → ℝ) :
    T × BareMap (range i) :=
  (α.t + (α.y z).1, α.v z)

variable (J₀ R a k) in
/-- The charts of nearly holomorphic solutions. -/
private abbrev NearlyChart : Type 1 :=
  {α : SolutionChart i R J₀ a k // ∀ z ∈ ball 0 α.r, ∀ᶠ z' in 𝓝 z,
    IsNearlyHolomorphic (σ (α.t + (α.y z).1)) (J (α.t + (α.y z).1)) (α.v z')}

/-- Functions of maps do not separate curves of charts exactly if they are isomorphic. -/
private theorem isSameAlong_curve_iff (h : IsTamedFamily w σ J J₀ i)
    (α β : NearlyChart J₀ R a k) {z : Fin α.1.d → ℝ} (hz : z ∈ ball 0 α.1.r)
    {z' : Fin β.1.d → ℝ} (hz' : z' ∈ ball 0 β.1.r) :
    IsSameAlong (nearlyAt σ J) Sigma.fst (α.1.curve z) (β.1.curve z') ↔
      (α.1.curve z).1 = (β.1.curve z').1 ∧ (α.1.v z).IsIsomorphic (β.1.v z') :=
  isSameAlong_iff h (α.2 z hz).self_of_nhds (β.2 z' hz').self_of_nhds
    (fun _ => α.1.isChart.eventually_injective_curveDeriv hz)
    fun _ => β.1.isChart.eventually_injective_curveDeriv hz'

/-- Lipschitz functions separate the curves of charts that are not isomorphic. -/
private theorem exists_locallyLipschitzOn_ne (h : IsTamedFamily w σ J J₀ i)
    (α β : NearlyChart J₀ R a k) {z : Fin α.1.d → ℝ} (hz : z ∈ ball 0 α.1.r)
    {z' : Fin β.1.d → ℝ} (hz' : z' ∈ ball 0 β.1.r)
    (hne : ¬IsSameAlong (nearlyAt σ J) Sigma.fst (α.1.curve z) (β.1.curve z')) :
    ∃ g : T × BareMap (range i) → ℝ, g (α.1.curve z) ≠ g (β.1.curve z') ∧
      (∀ γ : NearlyChart J₀ R a k, LocallyLipschitzOn (ball 0 γ.1.r) (g ∘ γ.1.curve)) ∧
      ∀ γ δ : NearlyChart J₀ R a k, ∀ z ∈ ball 0 γ.1.r, ∀ z' ∈ ball 0 δ.1.r,
        IsSameAlong (nearlyAt σ J) Sigma.fst (γ.1.curve z) (δ.1.curve z') →
          g (γ.1.curve z) = g (δ.1.curve z') := by
  rw [isSameAlong_curve_iff h α β hz hz', not_and] at hne
  by_cases ht : (α.1.curve z).1 = (β.1.curve z').1
  · refine ⟨fun y => mapDist w y.2 (β.1.v z'), fun h1 => hne ht ?_, fun γ =>
      γ.1.isChart.locallyLipschitzOn_mapDist h.isSmoothEmbedding.contMDiff _,
      fun γ δ z hz z' hz' h1 => mapDist_eq_of_isIsomorphic
        ((isSameAlong_curve_iff h γ δ hz hz').1 h1).2⟩
    have h2 (γ : NearlyChart J₀ R a k) {z : Fin γ.1.d → ℝ} (hz : z ∈ ball 0 γ.1.r) (x : X) :
        IsTotallyDisconnected ((γ.1.v z).toFun ⁻¹' {x}) :=
      isTotallyDisconnected_preimage
        (fun q => ((γ.1.isChart.isSheetFamily z hz).1 _).isAlmostComplexStructure)
        (γ.1.isChart.eventually_eq_sheet hz) (γ.1.isChart.isHolomorphic z hz) x
    refine isIsomorphic_of_mapDist_eq_zero (w := w) h.isSmoothEmbedding.contMDiff.continuous
      h.isSmoothEmbedding.isEmbedding.injective (h2 α hz) (h2 β hz')
      (h1.trans ((mapDist_le le_rfl ⟨.refl _ _ _, fun p => ?_, fun p b => ?_⟩).antisymm
        mapDist_nonneg))
    · simp
    · rw [surfaceDeriv_turn BorderedRiemannSurface.isBiholomorphism_refl]
      simp
  · obtain ⟨g, hg⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) ht
    refine ⟨fun y => g y.1, hg, fun γ => ?_, fun γ δ z hz z' hz' h1 =>
      congrArg g ((isSameAlong_curve_iff h γ δ hz hz').1 h1).1⟩
    have h1 : ContDiffOn ℝ 1 (fun z => g (γ.1.t + (γ.1.y z).1)) (ball 0 γ.1.r) :=
      (g.contDiff.comp_contDiffOn (contDiffOn_const.add γ.1.isChart.contDiffOn.fst)).of_le (by simp)
    exact h1.locallyLipschitzOn (convex_ball _ _)

end Charts

variable {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ}
  {A : Set T} {ε₁ : ℝ}

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ V] in
/-- **Limits of solutions** for coefficients that tend to those of a simple family are solutions. -/
private theorem Family.IsSimple.exists_tendsto (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m A ε₁) (hA : IsCompact A) {Λ : Family σ J J₀ (range i)} {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε < ε₁)
    (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
    {ρ : T → BareMap (range i) → ℝ} (hρ : IsMapContinuous σ J (range i) ρ) {O : Set X} {c : ℝ}
    {N : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
    {D a : Labels σ J (range i) Λ.number (Fin N → ℝ)} {κ : T → BareMap (range i) → Fin N → ℝ}
    (hs : Λ.IsSimple 𝒜 m A O ρ c R W D a κ) {c' : ℝ} (hc' : 0 < c')
    (U : Ultrafilter ((Fin N → ℝ) × T × BareMap (range i)))
    (hU : Tendsto (fun x : (Fin N → ℝ) × T × BareMap (range i) => x.1 - κ x.2.1 x.2.2) U (𝓝 0))
    (hU' : ∀ᶠ x in (U : Filter ((Fin N → ℝ) × T × BareMap (range i))), ∃ l, x.2.1 ∈ A ∧
      m ≤ eulerCharacteristic x.2.2.carrier ∧ (∃ a ∈ 𝒜, HasClass (range i) x.2.2.toFun a) ∧
        c' ≤ ρ x.2.1 x.2.2 ∧ x.2.2.IsHolomorphic fun p =>
          movedField R (J₀ x.2.1) (x.1 * a.label x.2.1 x.2.2 l p)) :
    ∃ k : Σ q : T × BareMap (range i), Finset q.2.carrier, (k.1.1 ∈ A ∧
      k.1.2 ∈ Λ.solutions 𝒜 m k.1.1 ∧ c' ≤ ρ k.1.1 k.1.2) ∧
        Tendsto Prod.snd (U : Filter ((Fin N → ℝ) × T × BareMap (range i))) (nearlyAt σ J k) := by
  obtain ⟨C, hC⟩ := hs.exists_bound
  obtain ⟨l, hl⟩ := hU'.choice
  have h1 (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ x in (U : Filter ((Fin N → ℝ) × T × BareMap (range i))),
      IsCurveWithin σ J 𝒜 m A ε₁ x.2.1 x.2.2
        (fun p => movedField R (J₀ x.2.1) (x.1 * a.label x.2.1 x.2.2 (l x) p)) ∧
      ∀ p y, IsWithin (σ x.2.1) (J x.2.1) δ y
        (movedField R (J₀ x.2.1) (x.1 * a.label x.2.1 x.2.2 (l x) p) y)
          (Λ.branch x.2.1 x.2.2 (l x) p y) := by
    obtain ⟨s, hs', h2⟩ := hs.exists_forall_isCurveWithin (𝒜 := 𝒜) (m := m) h hε₀ hε hΛ hA hδ
    have h3 : 0 < s / (|C| + 1) := by positivity
    filter_upwards [hl, hU.eventually (Metric.closedBall_mem_nhds 0 h3)] with x hx hx'
    refine h2 _ hx.1 _ hx.2.1 hx.2.2.1 (hc'.trans_le hx.2.2.2.1) (l x) _ (fun p => ?_)
      hx.2.2.2.2
    rw [hs.label_eq, ← sub_mul]
    calc _ ≤ s / (|C| + 1) * (|C| + 1) := (norm_mul_le _ _).trans (by
          gcongr
          · simpa using hx'
          · linarith [hC x.2.1 x.2.2 (l x) p, le_abs_self C])
      _ = s := div_mul_cancel₀ _ (by positivity)
  obtain ⟨t, ht, u, hu, P, l', rfl, hq⟩ := hlim.exists_mem_solutions h Λ U (fun x => x.2.1)
    (fun x => x.2.2) _ l ((h1 1 one_pos).mono fun _ h => h.1) fun δ hδ =>
      (h1 δ hδ).mono fun _ h => h.2
  exact ⟨⟨(t, u), P⟩, ⟨ht, hu, ge_of_tendsto ((hρ t u P).comp hq)
    ((eventually_map.1 hl).mono fun _ h => h.2.2.2.1)⟩, tendsto_map'_iff.2 (tendsto_map.comp hq)⟩

/-- **New coefficients in general position** for a rich family.  Where `ρ` is at least `c'` they are
the positive parts of `f - τ`, and each solution lies on a chart and has the property `Q`, which
holds on each chart for almost all constants `τ`. -/
theorem Family.IsRich.exists_isChange [T2Space X] (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m A ε₁) (hA : IsCompact A) {Λ : Family σ J J₀ (range i)} {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε < ε₁)
    (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
    {ρ : T → BareMap (range i) → ℝ} (hρ : IsMapContinuous σ J (range i) ρ) {O : Set X} {c : ℝ}
    (hc : 1 < c) {N : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
    {D a : Labels σ J (range i) Λ.number (Fin N → ℝ)} {κ φ : T → BareMap (range i) → Fin N → ℝ}
    (hs : Λ.IsSimple 𝒜 m A O ρ c R W D a κ) {k : ℕ} (hr : Λ.IsRich 𝒜 m A ρ c R W a κ φ k)
    (hchart : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u → ∀ P : Finset u.carrier,
      ∃ 𝒞 : Set (SolutionChart i R J₀ a k), 𝒞.Finite ∧
        (∀ α ∈ 𝒞, ∀ z ∈ ball 0 α.r, ∀ᶠ z' in 𝓝 z, IsNearlyHolomorphic (σ (α.t + (α.y z).1))
          (J (α.t + (α.y z).1)) (α.v z')) ∧
        ∀ᶠ x in 𝓝 (κ t u) ×ˢ (𝓝 t ×ˢ nearly (σ t) (J t) u P),
          m ≤ eulerCharacteristic x.2.2.1.carrier → ∀ l, x.2.2.1.IsHolomorphic (fun p =>
            movedField R (J₀ x.2.1) (x.1 * a.label x.2.1 x.2.2.1 l p)) →
          (∀ j, κ t u j ≠ 0 ∨ φ t u j ≠ 0 → x.1 j ≠ 0) →
          (∀ j, x.1 j ≠ 0 → κ x.2.1 x.2.2.1 j ≠ 0 ∨ φ x.2.1 x.2.2.1 j ≠ 0) →
            ∃ α ∈ 𝒞, ∃ z ∈ ball 0 (α.r / 2), α.coeff z = x.1 ∧ (∀ j, j ∈ range α.β ↔ x.1 j ≠ 0) ∧
              α.IsCurve z x.2.1 x.2.2.1 l)
    {Q : ∀ α : SolutionChart i R J₀ a k, ((Fin α.d → ℝ) → Fin N → ℝ) → (Fin α.d → ℝ) →
      (Fin N → ℝ) → Prop}
    (hQ : ∀ (α : SolutionChart i R J₀ a k) (f : (Fin α.d → ℝ) → Fin N → ℝ),
      LocallyLipschitzOn (ball 0 (α.r / 2)) f → ∀ᵐ τ : Fin N → ℝ, ∀ z ∈ ball 0 (α.r / 2),
        (∀ j ∈ range α.β, α.coeff z j = f z j - τ j) → Q α f z τ)
    {c' : ℝ} (hc' : c < c') {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Λ' : Family σ J J₀ (range i)) (D' a' : Labels σ J (range i) Λ'.number (Fin N → ℝ))
      (e : Fin Λ'.number ≃ Fin Λ.number) (κ' f : T → BareMap (range i) → Fin N → ℝ) (τ : Fin N → ℝ),
      Λ.IsChange Λ' A O ρ δ R D R D' ∧ Λ'.IsSimple 𝒜 m A O ρ c R W D' a' κ' ∧
      (∀ t u l p, a'.label t u l p = a.label t u (e l) p) ∧
      (∀ t u l p, ‖D'.label t u l p - D.label t u (e l) p‖ ≤ δ) ∧
      IsMapContinuous σ J (range i) f ∧
      (∀ t u, c' ≤ ρ t u → ∀ j, κ' t u j = max 0 (f t u j - τ j)) ∧
      ∀ t ∈ A, ∀ u ∈ Λ'.solutions 𝒜 m t, c' ≤ ρ t u → ∀ l, u.IsHolomorphic (Λ'.branch t u l) →
        ∃ α : SolutionChart i R J₀ a k, (∀ z ∈ ball 0 α.r, ∀ᶠ z' in 𝓝 z,
            IsNearlyHolomorphic (σ (α.t + (α.y z).1)) (J (α.t + (α.y z).1)) (α.v z')) ∧
          ∃ z ∈ ball 0 (α.r / 2), α.coeff z = κ' t u ∧ (∀ j, j ∈ range α.β ↔ κ' t u j ≠ 0) ∧
            α.IsCurve z t u (e l) ∧ Q α (fun z => f (α.t + (α.y z).1) (α.v z)) z τ := by
  obtain ⟨C, hC⟩ := hs.exists_bound
  -- the coefficients vanish or their labels are discrete
  let P (q : T × BareMap (range i)) : Prop := ∀ j, (∀ᶠ q' in nearLevel σ J q.1 q.2,
    κ q'.1 q'.2 j = 0 ∧ φ q'.1 q'.2 j = 0) ∨ a.IsDiscreteAt W q.1 q.2 j
  obtain ⟨δ₁, hδ₁, hP⟩ := Family.exists_forall_mem_of_isWithin h hlim hε₀ hε hΛ hρ (c := c)
    (fun t ht u hu hcu => hs.eulerCharacteristic_eq t ht u hu (by linarith)) (P := P)
    fun t ht u hu hcu => eventually_all.2 fun j => by
      let := levelTopology σ J (range i)
      obtain h1 | ⟨F, hF, h1⟩ := hs.isDiscreteAt t ht u hu hcu j
      · obtain h2 | ⟨F, hF, h2⟩ := hr.isDiscreteAt t ht u hu hcu j
        · exact (eventually_eventually_nhds.2 (h1.and h2)).mono fun _ h => .inl h
        · exact (eventually_eventually_nhds.2 h2).mono fun _ h => .inr ⟨F, hF, h⟩
      · exact (eventually_eventually_nhds.2 h1).mono fun _ h => .inr ⟨F, hF, h⟩
  obtain ⟨δ₂, hδ₂, hchange⟩ := hs.toIsGivenBy.exists_isChange h hA hρ hs.label_eq hs.exists_bound
    (lt_min hδ hδ₁)
  -- the thresholds
  have hball (α : NearlyChart J₀ R a k) {z : Fin α.1.d → ℝ} (hz : z ∈ closedBall 0 (α.1.r / 2)) :
      z ∈ ball 0 α.1.r := closedBall_subset_ball (half_lt_self α.1.isChart.pos) hz
  obtain ⟨f, τ, hf, hfκ, hfφ, hsol⟩ := exists_thresholds (l := nearlyAt σ J) (y₀ := Sigma.fst)
    (A := NearlyChart J₀ R a k) (r := fun α => α.1.r / 2) (c := fun α => α.1.curve)
    (e := fun α => α.1.coeff) (κ := fun y => κ y.1 y.2) (φ := fun y => φ y.1 y.2)
    (S := fun x y l => y.1 ∈ A ∧ m ≤ eulerCharacteristic y.2.carrier ∧
      (∃ a ∈ 𝒜, HasClass (range i) y.2.toFun a) ∧ c' ≤ ρ y.1 y.2 ∧
        y.2.IsHolomorphic fun p => movedField R (J₀ y.1) (x * a.label y.1 y.2 l p))
    (I := {k | k.1.1 ∈ A ∧ k.1.2 ∈ Λ.solutions 𝒜 m k.1.1 ∧ c' ≤ ρ k.1.1 k.1.2})
    (B := fun α z y l => α.1.IsCurve z y.1 y.2 l ∧ ∀ j, j ∈ range α.1.β ↔ α.1.coeff z j ≠ 0)
    (Q := fun α f z τ => (∀ j, j ∈ range α.1.β ↔ α.1.coeff z j ≠ 0) → Q α.1 f z τ)
    (isContinuousAlong_iff.2 hs.isMapContinuous) (isContinuousAlong_iff.2 hr.isMapContinuous)
    (fun y => hs.nonneg y.1 y.2) (fun y j => ⟨(hr.mem_Icc y.1 y.2).1 j, (hr.mem_Icc y.1 y.2).2 j⟩)
    (fun U hU hU' => hs.exists_tendsto h hlim hA hε₀ hε hΛ hρ (by linarith) U hU hU')
    (fun α z hz G hG => (isContinuousAlong_iff.1 hG).continuousAt_chart α.1.isChart (hball α hz)
      (α.2 z (hball α hz)))
    (fun α β z hz z' hz' hne => by
      obtain ⟨g, h1, h2, h3⟩ := exists_locallyLipschitzOn_ne h α β (hball α hz) (hball β hz') hne
      exact ⟨g, h1, fun γ => (h2 γ).mono fun _ => hball γ, fun γ δ z hz z' hz' =>
        h3 γ δ z (hball γ hz) z' (hball δ hz')⟩)
    (fun k hk => by
      obtain ⟨𝒞, h𝒞, h𝒞', h1⟩ := hchart k.1.1 hk.1 k.1.2 hk.2.1 (hc'.le.trans hk.2.2) k.2
      refine ⟨Subtype.val ⁻¹' 𝒞, h𝒞.preimage Subtype.val_injective.injOn, ?_⟩
      rw [nearlyAt, prod_map_right, eventually_map]
      filter_upwards [h1] with x hx l hl h2 h3
      obtain ⟨α, hα, z, hz, hzx, hβ, hcurve⟩ := hx hl.2.1 l hl.2.2.2.2 h2 h3
      refine ⟨⟨α, h𝒞' α hα⟩, hα, z, hz, hzx, fun G hG => ?_, hcurve, by rwa [hzx]⟩
      obtain ⟨ht, g, hg, hgx, -⟩ := hcurve
      have h4 := (h𝒞' α hα z (hball ⟨α, h𝒞' α hα⟩ (ball_subset_closedBall hz))).self_of_nhds
      rw [ht] at h4
      exact (congrArg (fun t => G (t, α.v z)) ht).trans ((isContinuousAlong_iff.1 hG
        ).eq_of_isIsomorphic ⟨g.symm, hg.symm, hgx ▸ funext fun p =>
          congrArg x.2.2.1.toFun (g.apply_symm_apply p)⟩ h4).symm)
    (fun α f hf => (hQ α.1 f hf).mono fun τ hτ z hz h1 h2 => hτ z hz fun j hj => by
      rw [h1, max_eq_right]
      by_contra! h3
      exact (h2 j).1 hj ((h1 j).trans (max_eq_left h3.le)))
    (lt_min hδ₂ (div_pos hδ (by positivity : 0 < |C| + 1)))
  -- the new coefficients
  let ψ (t : T) (u : BareMap (range i)) : ℝ := min 1 (max 0 ((ρ t u - c) / (c' - c)))
  have hψ0 (t u) : ψ t u ∈ Icc (0 : ℝ) 1 := ⟨by positivity, min_le_left _ _⟩
  have hψc (t u) (h : ρ t u ≤ c) : ψ t u = 0 := by
    have h1 : (ρ t u - c) / (c' - c) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [ψ, max_eq_left h1]
  have hψc' (t u) (h : c' ≤ ρ t u) : ψ t u = 1 := by
    have h1 : 1 ≤ (ρ t u - c) / (c' - c) := (one_le_div (by linarith)).2 (by linarith)
    simp [ψ, max_eq_right (zero_le_one.trans h1), h1]
  let κ' (t : T) (u : BareMap (range i)) (j : Fin N) : ℝ :=
    κ t u j + ψ t u * (max 0 (f (t, u) j - τ j) - κ t u j)
  have hκ' : IsMapContinuous σ J (range i) κ' := fun t u P => tendsto_pi_nhds.2 fun j => by
    have h1 := tendsto_pi_nhds.1 (hs.isMapContinuous t u P) j
    exact h1.add ((tendsto_const_nhds.min (tendsto_const_nhds.max
      (((hρ t u P).sub_const c).div_const _))).mul ((tendsto_const_nhds.max
        ((tendsto_pi_nhds.1 (isContinuousAlong_iff.1 hf t u P) j).sub_const _)).sub h1))
  have hκκ (t u j) : |κ' t u j - κ t u j| ≤ min δ₂ (δ / (|C| + 1)) := by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (hψ0 t u).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hψ0 t u).2).trans (hfκ (t, u) j)
  have hκc (t u) (h : ρ t u ≤ c) : κ' t u = κ t u := funext fun j => by
    simp [κ', hψc t u h]
  have hκc' (t u) (h : c' ≤ ρ t u) : κ' t u = fun j => max 0 (f (t, u) j - τ j) :=
    funext fun j => by simp [κ', hψc' t u h]
  have hκφ (t u j) (h1 : κ t u j = 0) (h2 : φ t u j = 0) : κ' t u j = 0 := by
    have h3 := hfφ (t, u) j h1 h2
    simp [κ', h1, max_eq_left (sub_nonpos.2 h3.le)]
  obtain ⟨Λ', D', a', e, ha', hD', hg', hch⟩ := hchange κ' hκ'
    (fun t u j => (hκκ t u j).trans (min_le_left _ _)) fun t u h => hκc t u (by linarith)
  have hbr (t u l p) (h0 : 0 < ρ t u) :
      Λ'.branch t u l p = movedField R (J₀ t) (κ' t u * a.label t u (e l) p) := by
    rw [hg'.branch_eq t u h0, hD', ha']
  -- the new solutions
  have hold {t u} (hu : u ∈ Λ'.solutions 𝒜 m t) (h0 : 0 < ρ t u) (hcu : ρ t u ≤ c) :
      u ∈ Λ.solutions 𝒜 m t := by
    obtain ⟨⟨l, hl⟩, hu⟩ := hu
    exact ⟨⟨e l, (isHolomorphic_congr fun p => by
      rw [hbr t u l p h0, hκc t u hcu, hs.branch_eq t u h0, hs.label_eq]).1 hl⟩, hu⟩
  have hnew {t u} (ht : t ∈ A) (hu : u ∈ Λ'.solutions 𝒜 m t) (hcu : c ≤ ρ t u) :
      eulerCharacteristic u.carrier = m ∧ P (t, u) := by
    obtain ⟨_, e', hch'⟩ := hch
    exact hP Λ' (fun t ht u l => ⟨(e' l).1, fun p x => isWithin_mono (h.isTamed t) (by positivity)
      (min_le_right _ _) ((hch' t u l p x).2 ht).1⟩) t ht u hu hcu
  have hopen {t u} (ht : t ∈ A) (hu : u ∈ Λ'.solutions 𝒜 m t) (h0 : 0 < ρ t u) :
      ∀ᶠ q in nearLevel σ J t u, ∀ l j p, q.2.toFun p ∈ W j →
        ∀ᶠ p' in 𝓝 p, D'.label q.1 q.2 l p' j = D'.label q.1 q.2 l p j := by
    obtain hcu | hcu := lt_or_ge (ρ t u) c
    · have h1 := eventually_nearLevel_iff.2 (hs.exists_isMapOpen t ht u (hold hu h0 hcu.le) h0)
      filter_upwards [h1, hρ.eventually_nearLevel (gt_mem_nhds hcu)] with q h1 h2 l j p hp
      filter_upwards [h1 (e l) j p hp] with p' h3
      rwa [hD', hD', ha', ha', hκc _ _ h2.le, ← hs.label_eq, ← hs.label_eq]
    · suffices h1 : ∀ j, ∀ᶠ q in nearLevel σ J t u, ∀ l p, q.2.toFun p ∈ W j →
          ∀ᶠ p' in 𝓝 p, D'.label q.1 q.2 l p' j = D'.label q.1 q.2 l p j from
        (eventually_all.2 h1).mono fun q hq l j => hq j l
      intro j
      obtain h1 | h1 := (hnew ht hu hcu).2 j
      · filter_upwards [h1] with q hq l p _
        refine .of_forall fun p' => ?_
        simp [hD', hκφ _ _ j hq.1 hq.2]
      · filter_upwards [h1.eventually_forall_eq (hs.isWindowed.isOpen j)] with q hq l p hp
        filter_upwards [hq (e l) p hp] with p' h2
        simp [hD', ha', h2]
  refine ⟨Λ', D', a', e, κ', fun t u => f (t, u), τ, hch.mono h (by positivity) (min_le_left _ _),
    ⟨⟨hg', fun t ht u hu h0 => ?_, fun t ht u hu h0 => eventually_nearLevel_iff.1 (hopen ht hu h0)⟩,
      hD', ⟨C, fun t u l p => ha' t u l p ▸ hC t u (e l) p⟩, hκ', fun t u j => ?_,
      fun t ht u hu hcu j => ?_⟩, ha', fun t u l p => ?_, isContinuousAlong_iff.1 hf,
    fun t u h => congrFun (hκc' t u h), fun t ht u hu hcu l hl => ?_⟩
  · obtain hcu | hcu := le_total c (ρ t u)
    · exact (hnew ht hu hcu).1
    · exact hs.eulerCharacteristic_eq t ht u (hold hu h0 hcu) h0
  · have h1 := mul_nonneg (hψ0 t u).1 (le_max_left 0 (f (t, u) j - τ j))
    have h2 := mul_nonneg (sub_nonneg.2 (hψ0 t u).2) (hs.nonneg t u j)
    simp only [Pi.zero_apply, κ'] at h2 ⊢
    linarith
  · refine ((hnew ht hu hcu).2 j).imp (fun h1 => h1.mono fun q hq => hκφ _ _ j hq.1 hq.2)
      fun ⟨F, hF, h1⟩ => ⟨F, hF, h1.mono fun q hq l p hp => ?_⟩
    rw [ha']
    exact hq (e l) p hp
  · rw [hD', ha', hs.label_eq, ← sub_mul]
    calc _ ≤ δ / (|C| + 1) * (|C| + 1) := (norm_mul_le _ _).trans (by
          gcongr
          · exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
              (hκκ t u j).trans (min_le_right _ _)
          · linarith [hC t u (e l) p, le_abs_self C])
      _ = δ := div_mul_cancel₀ _ (by positivity)
  · obtain ⟨α, z, hz, -, ⟨hcurve, hβ⟩, hzc, hQz⟩ := hsol (t, u) (e l) ⟨ht, hu.2.1, hu.2.2, hcu,
      (isHolomorphic_congr fun p => by rw [hbr t u l p (by linarith), hκc' t u hcu]).1 hl⟩
    have h1 : α.1.coeff z = κ' t u := (funext hzc).trans (hκc' t u hcu).symm
    exact ⟨α.1, α.2, z, hz, h1, h1 ▸ hβ, hcurve, hQz hβ⟩

end BareCurves
