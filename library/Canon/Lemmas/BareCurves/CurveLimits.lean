/-
Limits of curves whose almost complex structures are close in the mean.
-/
import Canon.Lemmas.BareCurves.Compactness
import Canon.Lemmas.BareCurves.Invariance
import Canon.Lemmas.BareCurves.LimitClass
import Canon.Lemmas.BareCurves.MeanLimit
import Canon.Lemmas.BareCurves.NearbyTimes

/-!
# Limits of curves

Let the curves of given classes be confined along a path of almost complex structures.  Then curves
for structures near those of the path, which may depend on the point of the domain, have limits: if
the structures tend to a smooth one in the mean, the limit is holomorphic for it.

## Main definitions

* `BareCurves.IsNearCurve`: curves for structures near a path of almost complex structures.
* `BareCurves.IsCurveLimit`: their limits.

## Main result

* `BareCurves.exists_forall_exists_isCurveLimit`: **compactness**.
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open FurtherProofs.OoguriVafa (density integral_const_smul integral_le_integral)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The area of a curve for two forms of which one is bounded by the other. -/
theorem area_le_mul_area {σ σ' : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {u : BareMap L}
    {J' : u.carrier → EndoField E X} (hu : u.IsHolomorphic J') {c : ℝ}
    (h : ∀ p v, σ.toFun (u.toFun p) ![v, J' p (u.toFun p) v] ≤
      c * σ'.toFun (u.toFun p) ![v, J' p (u.toFun p) v]) : area u σ ≤ c * area u σ' := by
  have hs (σ : SymplecticForm 𝓘(ℝ, E) X) : ContinuousInCharts (𝓡∂ 2)
      (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) := fun x v =>
    ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1.pullback
      hu.1).continuousInCharts _ x v
  have hd (σ : SymplecticForm 𝓘(ℝ, E) X) (p : u.carrier) :
      density (pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) p = σ.toFun (u.toFun p)
        ![mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)),
          J' p (u.toFun p)
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)))] := by
    rw [← hu.2 p]
    exact congrArg (σ.toFun (u.toFun p)) (funext fun i => by fin_cases i <;> rfl)
  unfold area
  rw [← integral_const_smul]
  refine integral_le_integral (hs σ) (fun x v => (hs σ' x v).const_smul c) fun p => ?_
  rw [hd]
  refine (h p _).trans_eq ?_
  rw [← hd]
  rfl

/-- The integrals over the areas for two forms of which one is bounded by the other. -/
theorem integral_le_mul_integral {σ σ' : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {u : BareMap L}
    {J' : u.carrier → EndoField E X} (hu : u.IsHolomorphic J') {c : ℝ}
    (h : ∀ p v, σ.toFun (u.toFun p) ![v, J' p (u.toFun p) v] ≤
      c * σ'.toFun (u.toFun p) ![v, J' p (u.toFun p) v]) {μ μ' : Measure u.carrier}
    (hμ : IsAreaMeasure u σ μ) (hμ' : IsAreaMeasure u σ' μ') {φ : u.carrier → ℝ}
    (hφ : Continuous φ) (h0 : ∀ p, 0 ≤ φ p) : ∫ p, φ p ∂μ ≤ c * ∫ p, φ p ∂μ' := by
  have hs (σ : SymplecticForm 𝓘(ℝ, E) X) : ContinuousInCharts (𝓡∂ 2) fun p =>
      φ p • pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun p := fun x v =>
    hφ.continuousOn.smul (((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1.pullback
      hu.1).continuousInCharts _ x v)
  have hd (σ : SymplecticForm 𝓘(ℝ, E) X) (p : u.carrier) :
      density (fun p => φ p • pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun p) p =
        φ p * σ.toFun (u.toFun p)
        ![mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)),
          J' p (u.toFun p)
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)))] := by
    rw [← hu.2 p]
    exact congrArg (fun x => φ p * σ.toFun (u.toFun p) x) (funext fun i => by fin_cases i <;> rfl)
  rw [hμ.2 φ hφ, hμ'.2 φ hφ, ← integral_const_smul]
  refine integral_le_integral (hs σ) (fun x v => (hs σ' x v).const_smul c) fun p => ?_
  rw [hd]
  refine (mul_le_mul_of_nonneg_left (h p _) (h0 p)).trans_eq ?_
  rw [mul_left_comm, ← hd]
  rfl

section

variable {L : Set X} (σ : ℝ → SymplecticForm 𝓘(ℝ, E) X) (J : ℝ → EndoField E X)
  (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)) (n : ℤ) (ε : ℝ)

/-- **Curves near a path**: at the time `t` the map `u` is holomorphic for the structure `J'`, which
may depend on the point of its domain and differs from `J t` by at most `ε` along the map. -/
structure IsNearCurve (t : ℝ) (u : BareMap L) (J' : u.carrier → EndoField E X) : Prop where
  mem_Icc : t ∈ Icc (0 : ℝ) 1
  comp_self : ∀ p x, (J' p x).comp (J' p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)
  isWithin : ∀ p, IsWithin (σ t) (J t) ε (u.toFun p) (J' p (u.toFun p)) (J t (u.toFun p))
  isHolomorphic : u.IsHolomorphic J'
  le_eulerCharacteristic : n ≤ eulerCharacteristic u.carrier
  exists_hasClass : ∃ A ∈ 𝒜, HasClass L u.toFun A

/-- **The map `v` is the limit** of the curves `u k` for the structures `J' k`: they tend to it, and
it is holomorphic for each smooth structure to which the structures `J' k` tend in the mean. -/
structure IsCurveLimit {α : Type*} (l : Filter α) (s : α → ℝ) (u : α → BareMap L)
    (J' : ∀ k, (u k).carrier → EndoField E X) (t : ℝ) (v : BareMap L) (P : Finset v.carrier)
    (ψ : ∀ k, v.carrier → (u k).carrier) : Prop where
  tendsto : Tendsto (fun k => (s k, (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier))) l
    (𝓝 t ×ˢ nearly (σ t) (J t) v P)
  eventually_hasClass : ∀ᶠ k in l,
    eulerCharacteristic (u k).carrier ≤ eulerCharacteristic v.carrier ∧
      ∀ A, HasClass L (u k).toFun A → HasClass L v.toFun A
  isHolomorphic : ∀ (J'' : ∀ k, (u k).carrier → EndoField E X) (h : ∀ k, (u k).carrier → ℝ)
    (μ : ∀ k, Measure (u k).carrier) (J₀ : v.carrier → EndoField E X),
    (∀ k p, IsWithin (σ (s k)) (J (s k)) ε ((u k).toFun p) (J'' k p ((u k).toFun p))
      (J (s k) ((u k).toFun p))) → (∀ k, IsAreaMeasure (u k) (σ (s k)) (μ k)) →
    (∀ k, Continuous (h k)) → (∀ k p, IsWithin (σ (s k)) (J (s k)) (h k p) ((u k).toFun p)
      (J' k p ((u k).toFun p)) (J'' k p ((u k).toFun p))) →
    Tendsto (fun k => ∫ p, h k p ^ 2 ∂μ k) l (𝓝 0) →
    (∀ p x, (J₀ p x).comp (J₀ p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : v.carrier × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
        (E →L[ℝ] E) q.2 (J₀ q.1 q.2)) →
    (∀ O, IsOpen O → ↑P ⊆ O → ∀ δ > 0, ∀ᶠ k in l, ∀ p ∉ O,
      let x := (u k).toFun (ψ k p)
      IsWithin (σ t) (J t) δ x (J'' k (ψ k p) x) (J₀ p x)) → v.IsHolomorphic J₀

variable {σ J 𝒜 n ε}

theorem IsNearCurve.mono (hσ : ∀ t, (σ t).IsTamed (J t)) {ε' : ℝ} {t : ℝ} {u : BareMap L}
    {J' : u.carrier → EndoField E X} (h : IsNearCurve σ J 𝒜 n ε t u J') (hε : 0 ≤ ε)
    (hεε : ε ≤ ε') : IsNearCurve σ J 𝒜 n ε' t u J' :=
  ⟨h.mem_Icc, h.comp_self, fun p => isWithin_mono (hσ t) hε hεε (h.isWithin p), h.isHolomorphic,
    h.le_eulerCharacteristic, h.exists_hasClass⟩

theorem IsCurveLimit.mono (hσ : ∀ t, (σ t).IsTamed (J t)) {ε' : ℝ} {α : Type*} {l : Filter α}
    {s : α → ℝ} {u : α → BareMap L} {J' : ∀ k, (u k).carrier → EndoField E X} {t : ℝ}
    {v : BareMap L} {P : Finset v.carrier} {ψ : ∀ k, v.carrier → (u k).carrier}
    (h : IsCurveLimit σ J ε' l s u J' t v P ψ) (hε : 0 ≤ ε) (hεε : ε ≤ ε') :
    IsCurveLimit σ J ε l s u J' t v P ψ :=
  ⟨h.tendsto, h.eventually_hasClass, fun J'' g μ J₀ hJ'' => h.isHolomorphic J'' g μ J₀ fun k p =>
    isWithin_mono (hσ _) hε hεε (hJ'' k p)⟩

/-- **Curves near a path are nearly holomorphic**, and they are confined. -/
theorem exists_forall_isNearlyHolomorphic_of_isNearCurve [FiniteDimensional ℝ E] {K : Set X}
    {a ε₀ : ℝ} (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ t (u : BareMap L) J', IsNearCurve σ J 𝒜 n ε t u J' →
      IsNearlyHolomorphic (σ t) (J t) u ∧ ∀ p, u.toFun p ∈ K := by
  have h := isCompact_Icc.induction_on (s := Icc (0 : ℝ) 1) (p := fun S => ∃ ε > 0, ∀ t ∈ S,
    ∀ (u : BareMap L) J', IsNearCurve σ J 𝒜 n ε t u J' →
      IsNearlyHolomorphic (σ t) (J t) u ∧ ∀ p, u.toFun p ∈ K) ⟨1, one_pos, by simp⟩
    (fun S S' hSS ⟨ε, hε, h⟩ => ⟨ε, hε, fun t ht => h t (hSS ht)⟩) ?_ fun t₀ _ => ?_
  · obtain ⟨ε, hε, h⟩ := h
    exact ⟨ε, hε, fun t u J' hu => h t hu.mem_Icc u J' hu⟩
  · rintro S S' ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
    have h0 := (lt_min hε hε').le
    exact ⟨min ε ε', lt_min hε hε', fun t ht u J' hu => ht.elim
      (fun ht => h t ht u J' (hu.mono hσ h0 (min_le_left _ _)))
        fun ht => h' t ht u J' (hu.mono hσ h0 (min_le_right _ _))⟩
  · obtain ⟨ε, hε, N, hN, ht₀, hNK⟩ := hσ'.exists_nearby (hJ t₀) hσ hK one_pos
    refine ⟨N, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds ht₀), min ε ε₀, lt_min hε hε₀,
      fun t ht u J' hu => ?_⟩
    have hKu := (hA t hu.mem_Icc u J' (fun p => isWithin_mono (hσ _) (lt_min hε hε₀).le
      (min_le_right _ _) (hu.isWithin p)) hu.isHolomorphic hu.le_eulerCharacteristic
        hu.exists_hasClass).1
    refine ⟨isNearlyHolomorphic_of_isHolomorphic hu.isHolomorphic (fun p => hu.comp_self p _)
      fun p b => ?_, hKu⟩
    obtain ⟨h, h'⟩ := ((hNK t ht _ (hKu p)).1 (J' p (u.toFun p)) (isWithin_mono (hσ _)
      (lt_min hε hε₀).le (min_le_left _ _) (hu.isWithin p))).2.2 t ht
    have h1 := h b
    rw [sub_apply] at h1
    exact ⟨by linarith, h' b⟩

end

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {i : M → X}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ} {w : X → V}

/-- The limit of curves at times near a given one. -/
theorem exists_forall_exists_tendsto_near.{v} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) {t₀ : ℝ}
    (hJ : IsSmoothFamily J t₀) :
    ∃ ε > 0, ∃ N ∈ 𝓝 t₀, ∀ {α : Type v} (l : Ultrafilter α) (s : α → ℝ) (u : α → BareMap (range i))
      [∀ k, Nonempty (u k).carrier] (J' : ∀ k, (u k).carrier → EndoField E X), (∀ k, s k ∈ N) →
      (∀ k, IsNearCurve σ J 𝒜 n ε (s k) (u k) (J' k)) → ∀ t ∈ N, Tendsto s l (𝓝 t) →
      ∃ v P ψ, IsCurveLimit σ J ε l s u J' t v P ψ ∧ ∀ p, v.toFun p ∈ K := by
  have := hw.isEmbedding.t2Space
  have hJ₀ := hJ.isAlmostComplexStructure
  obtain ⟨ε₁, hε₁, C, hC⟩ := exists_forall_isTameMap (σ t₀) hJ₀ (hσ t₀) hw.contMDiff hK
  obtain ⟨ε₂, hε₂, hlim⟩ := isHolomorphic_of_tendsto_mean.{v} hJ₀ (hσ t₀) (hi t₀) hK
  obtain ⟨ε, hε, N, hN, ht₀, hNK⟩ := hσ'.exists_nearby hJ hσ hK (lt_min hε₁ hε₂)
  refine ⟨min ε ε₀, lt_min hε hε₀, N, hN.mem_nhds ht₀, fun l s u _ J' hs hJ' t ht hst => ?_⟩
  have hKa (k) : (∀ p, (u k).toFun p ∈ K) ∧ area (u k) (σ (s k)) ≤ a :=
    hA (s k) (hJ' k).mem_Icc (u k) (J' k) (fun p => isWithin_mono (hσ _) (lt_min hε hε₀).le
      (min_le_right _ _) ((hJ' k).isWithin p)) (hJ' k).isHolomorphic
      (hJ' k).le_eulerCharacteristic (hJ' k).exists_hasClass
  have hn (k) (p : (u k).carrier) := (hNK (s k) (hs k) _ ((hKa k).1 p)).1 (J' k p ((u k).toFun p))
    (isWithin_mono (hσ _) (lt_min hε hε₀).le (min_le_left _ _) ((hJ' k).isWithin p))
  have hut (k) : IsTameMap (σ t₀) (u k) w C := hC (u k) (J' k)
    (fun p => isWithin_mono (hσ _) (lt_min hε₁ hε₂).le (min_le_left _ _) (hn k p).1)
      (hJ' k).isHolomorphic (hKa k).1
  obtain ⟨v, P, ψ, hv, hvK⟩ := exists_tendsto_approach hw (hi t₀) hc hK C (4 * a) n l u hut
    (fun k => (hKa k).1) (fun k => (area_le_mul_area (hJ' k).isHolomorphic fun p =>
      (hn k p).2.1).trans (by linarith [(hKa k).2])) fun k => (hJ' k).le_eulerCharacteristic
  refine ⟨v, P, ψ, ⟨hst.prodMk (tendsto_inf.2 ⟨hv, tendsto_principal.2 (.of_forall fun k =>
    isNearlyHolomorphic_of_isHolomorphic (hJ' k).isHolomorphic (fun p => (hJ' k).comp_self p _)
      fun p b => ?_)⟩), hasClass_of_tendsto hw (hi t₀) hc hK C l u hut
      (fun k => (hKa k).1) hv, fun J'' h μ J₀ hJ'' hμ hh hhJ hmean hJ₁ hJ₁' hlim' => ?_⟩, hvK⟩
  · obtain ⟨h, h'⟩ := (hn k p).2.2 t ht
    have h1 := h b
    rw [sub_apply] at h1
    exact ⟨by linarith, h' b⟩
  · choose μ' hμ' using fun k => (hut k).exists_isAreaMeasure
    have h2 (k) (p) := (hNK (s k) (hs k) _ ((hKa k).1 p)).2
    refine hlim l u J' J'' (fun k p => 2 * h k p) μ' (fun k => (hJ' k).comp_self)
      (fun k p => isWithin_mono (hσ _) (lt_min hε₁ hε₂).le (min_le_right _ _) (hn k p).1)
      (fun k p => isWithin_mono (hσ _) (lt_min hε₁ hε₂).le (min_le_right _ _)
        ((hNK (s k) (hs k) _ ((hKa k).1 p)).1 _ (isWithin_mono (hσ _) (lt_min hε hε₀).le
          (min_le_left _ _) (hJ'' k p))).1) (fun k => (hJ' k).isHolomorphic) hμ'
      (fun k => (hh k).const_mul 2) (fun k p => h2 k p _ _ _ (hhJ k p)) ?_ v P ψ hv hvK J₀ hJ₁ hJ₁'
      fun O hO hPO δ hδ => ?_
    · have h3 (k) : ∫ p, (2 * h k p) ^ 2 ∂μ' k ≤ 16 * ∫ p, h k p ^ 2 ∂μ k := by
        have h4 : ∫ p, h k p ^ 2 ∂μ' k ≤ 4 * ∫ p, h k p ^ 2 ∂μ k :=
          integral_le_mul_integral (hJ' k).isHolomorphic (fun p => (hn k p).2.1) (hμ' k) (hμ k)
            ((hh k).pow 2) fun p => sq_nonneg (h k p)
        simp only [mul_pow, integral_const_mul]
        linarith
      exact squeeze_zero (fun k => integral_nonneg fun p => sq_nonneg _) h3
        (by simpa using hmean.const_mul 16)
    · filter_upwards [hlim' O hO hPO (δ / 2) (half_pos hδ)] with k hk p hp
      have h := (hNK t ht _ ((hKa k).1 (ψ k p))).2 _ _ _ (hk p hp)
      rwa [mul_div_cancel₀ _ two_ne_zero] at h

omit [FiniteDimensional ℝ E] in
/-- For the limit along an ultrafilter a large part of the curves is enough. -/
theorem exists_isCurveLimit_of_mem {L : Set X} {ε : ℝ} {α : Type*} (l : Ultrafilter α) {s : α → ℝ}
    {u : α → BareMap L} [∀ k, Nonempty (u k).carrier] {J' : ∀ k, (u k).carrier → EndoField E X}
    {t : ℝ} {A : Set α} (hA : A ∈ l) {v : BareMap L} {P : Finset v.carrier}
    {ψ : ∀ k : A, v.carrier → (u k).carrier}
    (h : IsCurveLimit σ J ε (comap (Subtype.val : A → α) l) (fun k : A => s k) (fun k : A => u k)
      (fun k => J' k) t v P ψ) : ∃ ψ, IsCurveLimit σ J ε l s u J' t v P ψ := by
  classical
  let ψ' (k : α) : v.carrier → (u k).carrier := if hk : k ∈ A then ψ ⟨k, hk⟩ else fun _ =>
    Classical.arbitrary _
  have h0 : map (Subtype.val : A → α) (comap Subtype.val l) = l := map_comap_of_mem (by
    rwa [Subtype.range_coe])
  have h1 (k : A) : ψ' k = ψ k := dif_pos k.2
  have h2 {p : α → Prop} (h : ∀ᶠ k : A in comap Subtype.val (l : Filter α), p k) :
      ∀ᶠ k in (l : Filter α), p k := by
    rw [← h0]
    exact h
  refine ⟨ψ', ⟨?_, h2 h.eventually_hasClass, fun J'' g μ J₀ hJ'' hμ hg hgJ hmean hJ₀ hJ₀' hlim =>
    h.isHolomorphic (fun k => J'' k) (fun k => g k) (fun k => μ k) J₀ (fun k => hJ'' k)
      (fun k => hμ k) (fun k => hg k) (fun k => hgJ k) (hmean.comp tendsto_comap) hJ₀ hJ₀'
        fun O hO hPO δ hδ => ?_⟩⟩
  · rw [← h0]
    refine tendsto_map'_iff.2 (h.tendsto.congr fun k => ?_)
    simp only [Function.comp_apply, h1]
  · filter_upwards [tendsto_comap.eventually (hlim O hO hPO δ hδ)] with k hk p hp
    have h3 := hk p hp
    rwa [h1] at h3

/-- **Curves near a path have limits.** -/
theorem exists_forall_exists_isCurveLimit.{v} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ {α : Type v} (l : Ultrafilter α) (s : α → ℝ) (u : α → BareMap (range i))
      [∀ k, Nonempty (u k).carrier] (J' : ∀ k, (u k).carrier → EndoField E X),
      (∀ k, IsNearCurve σ J 𝒜 n ε (s k) (u k) (J' k)) →
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ v P ψ, IsCurveLimit σ J ε l s u J' t v P ψ ∧ ∀ p, v.toFun p ∈ K := by
  have h := isCompact_Icc.induction_on (s := Icc (0 : ℝ) 1) (p := fun S => ∃ ε > 0,
    ∀ {α : Type v} (l : Ultrafilter α) (s : α → ℝ) (u : α → BareMap (range i))
      [∀ k, Nonempty (u k).carrier] (J' : ∀ k, (u k).carrier → EndoField E X),
      (∀ k, IsNearCurve σ J 𝒜 n ε (s k) (u k) (J' k)) → ∀ t ∈ S, Tendsto s l (𝓝 t) →
      ∃ v P ψ, IsCurveLimit σ J ε (l : Filter α) s u J' t v P ψ ∧ ∀ p, v.toFun p ∈ K)
    ⟨1, one_pos, by simp⟩
    (fun S S' hSS ⟨ε, hε, h⟩ => ⟨ε, hε, fun l s u _ J' hJ' t ht => h l s u J' hJ' t (hSS ht)⟩) ?_
    fun t _ => ?_
  · obtain ⟨ε, hε, h⟩ := h
    refine ⟨ε, hε, fun l s u _ J' hJ' => ?_⟩
    obtain ⟨t, ht, hst⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map s)
      (tendsto_principal.2 (.of_forall fun k => (hJ' k).mem_Icc))
    exact ⟨t, ht, h l s u J' hJ' t ht hst⟩
  · rintro S S' ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
    have h0 := (lt_min hε hε').le
    refine ⟨min ε ε', lt_min hε hε', fun l s u _ J' hJ' t ht hst => ht.elim (fun ht => ?_)
      fun ht => ?_⟩
    · obtain ⟨v, P, ψ, h1, h2⟩ := h l s u J' (fun k => (hJ' k).mono hσ h0 (min_le_left _ _)) t ht
        hst
      exact ⟨v, P, ψ, h1.mono hσ h0 (min_le_left _ _), h2⟩
    · obtain ⟨v, P, ψ, h1, h2⟩ := h' l s u J' (fun k => (hJ' k).mono hσ h0 (min_le_right _ _)) t ht
        hst
      exact ⟨v, P, ψ, h1.mono hσ h0 (min_le_right _ _), h2⟩
  · obtain ⟨ε, hε, N, hN, h⟩ :=
      exists_forall_exists_tendsto_near.{v} hw hσ hσ' hi hc hK hε₀ hA (hJ t)
    obtain ⟨N', hN', hN'o, htN'⟩ := mem_nhds_iff.1 hN
    refine ⟨N', mem_nhdsWithin_of_mem_nhds (hN'o.mem_nhds htN'), ε, hε,
      fun l s u _ J' hJ' t ht hst => ?_⟩
    have hA : s ⁻¹' N' ∈ l := hst (hN'o.mem_nhds ht)
    have hA' : range ((↑) : s ⁻¹' N' → _) ∈ l := by rwa [Subtype.range_coe]
    obtain ⟨v, P, ψ, h1, h2⟩ := h (l.comap Subtype.val_injective hA') (fun k => s k) (fun k => u k)
      (fun k => J' k) (fun k => hN' k.2) (fun k => hJ' k) t (hN' ht)
        (hst.comp ((Ultrafilter.coe_comap _ _ _).le.trans' le_rfl |> tendsto_comap.mono_left))
    rw [Ultrafilter.coe_comap] at h1
    obtain ⟨ψ, h3⟩ := exists_isCurveLimit_of_mem l hA h1
    exact ⟨v, P, ψ, h3, h2⟩

end BareCurves
