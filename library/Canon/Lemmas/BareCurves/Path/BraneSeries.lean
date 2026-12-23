/-
The value of the terms of a skein-valued count does not change along a Lagrangian path.
-/
import Canon.Lemmas.BareCurves.Chain.Good
import Canon.Lemmas.BareCurves.ClosedShrink
import Canon.Lemmas.BareCurves.ConifoldRoom
import Canon.Lemmas.BareCurves.Linear.SpinTest
import Canon.Lemmas.BareCurves.NearStructure
import Canon.Lemmas.BareCurves.OfficialValue
import Canon.Lemmas.BareCurves.Path.ClosedCurves
import Canon.Lemmas.BareCurves.Path.LineInvariant
import Canon.Lemmas.BareCurves.Path.PathConfined
import Canon.Lemmas.BareCurves.Path.PathVolume
import Canon.Lemmas.BareCurves.Value.BraneUnique
import Canon.Lemmas.BareCurves.Value.Existence
import Canon.Lemmas.BareCurves.Value.MapValue

/-!
# Skein-valued counts along a Lagrangian path

The contributions of the curves of one class to the skein-valued count have a value in the completed
skein.  Along a Lagrangian path in the resolved conifold it is the same at all times at which the
closed curves shrink to the zero section without meeting the threefold.

## Main results

* `BareCurves.IsBraneSeries.iff_eq`: the value is unique.
* `BareCurves.IsLagrangianPath.exists_isGood`: small perturbations with good solutions.
* `BareCurves.IsLagrangianPath.exists_isValue`: values in the completed skein.
* `BareCurves.IsLagrangianPath.exists_isBraneSeries`: the value.
-/

open AlgebraicTopology ConifoldTransition Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Series

variable {J : EndoField E X} {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {σ : SymplecticForm 𝓘(ℝ, E) X} {hJ : IsAlmostComplexStructure J}
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}

/-- The value of the terms of the count is known up to a power of `z` only. -/
theorem IsBraneValue.of_sub_mem {n : ℤ} {y y' : CountSkein F} (h : IsBraneValue B σ hJ A n y)
    (hy : y - y' ∈ orderSubgroup F (1 - n)) : IsBraneValue B σ hJ A n y' := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, fun V _ _ π hπ => ?_⟩
  have h1 := hπ _ hy
  rw [map_sub, sub_eq_zero] at h1
  exact h1 ▸ h V π hπ

/-- The values for all powers of `z` are one element of the completed skein. -/
theorem isBraneSeries_of_forall (hσ : σ.IsTamed J)
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hgood : ∀ n, ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u)
    {y : ℤ → CountSkein F} (hy : ∀ n, IsBraneValue B σ hJ A n (y n)) {x : CompletedSkein F}
    (hx : ∀ n, x.1 (1 - n) = (y n : CountSkein F)) : IsBraneSeries B σ hJ A x := fun n y' => by
  rw [hx, QuotientAddGroup.eq_iff_sub_mem]
  exact ⟨fun h => (hy n).sub_mem hσ hi (hgood n) h, (hy n).of_sub_mem⟩

/-- The value of the terms of the count is unique. -/
theorem IsBraneSeries.iff_eq {x x' : CompletedSkein F} (h : IsBraneSeries B σ hJ A x) :
    IsBraneSeries B σ hJ A x' ↔ x' = x := by
  refine ⟨fun h' => Subtype.ext (funext fun N => ?_), fun h' => h' ▸ h⟩
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 N)
  have h1 := (h' (1 - N) y).1 ((h (1 - N) y).2 (by rw [sub_sub_cancel]; exact hy.symm))
  rw [sub_sub_cancel] at h1
  exact h1.trans hy

end Series

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- If the form of the cone tames the structure off the zero section, the closed curves do not meet
a threefold off the zero section when they shrink. -/
theorem conifoldFlow_notMem_range {e : X → Coord} (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e)
    (hr : range e = resolvedConifold) {J : EndoField E X}
    (hJ : ∀ x v, 0 ≤ coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v)] ∧
      ((e x).2 ≠ 0 → v ≠ 0 → 0 < coneForm ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v)])) {M : Type*} {i : M → X}
    (hi : ∀ m, (e (i m)).2 ≠ 0) (u : BareMap (∅ : Set X)) (hu : u.IsHolomorphic fun _ => J)
    (p : u.carrier) (s : ℝ) (_ : s ≤ 0) : conifoldFlow s (e (u.toFun p)) ∉ range (e ∘ i) := by
  rintro ⟨m, hm⟩
  have h1 := (mem_zeroSection_of_isHolomorphic he hr (fun x v => (hJ x v).1)
    (fun x hx v hv => (hJ x v).2 hx hv) hu p).2
  refine hi m ((congrArg Prod.snd hm).trans ?_)
  simp [conifoldFlow, h1]

/-- If the closed curves shrink to the zero section without meeting the threefold, so do the closed
components of all curves for small perturbations. -/
private theorem exists_forall_closed_notMem {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {e : X → Coord}
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold) {i : M → X}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (h0 : ∀ m, (e (i m)).2 ≠ 0)
    (h : ∀ u : BareMap (∅ : Set X), u.IsHolomorphic (fun _ => J) →
      ∀ p, ∀ s ≤ 0, conifoldFlow s (e (u.toFun p)) ∉ range (e ∘ i)) {K : Set X} (hK : IsCompact K)
    (a : ℝ) (n : ℤ) : ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      (∀ p, u.toFun p ∈ K) → area u σ ≤ a → n ≤ eulerCharacteristic u.carrier →
      ∀ p ∉ openPart u.carrier, ∀ r ∈ Icc (0 : ℝ) 1, ∀ m,
        e (i m) ≠ ((e (u.toFun p)).1, r • (e (u.toFun p)).2) := by
  obtain ⟨ε, hε, H⟩ := exists_forall_shrink_notMem hJ ht he hr hi hc h0 h hK a n
  have h1 : 0 < min (ε / 4) (1 / 2) := by positivity
  refine ⟨_, h1, fun u J' hJ' hu => ?_⟩
  obtain ⟨J'', h2, h3, h4⟩ := exists_isHolomorphic_of_le hJ ht h1.le (min_le_right _ _) hu.1
    fun p => by
      have h5 := hJ' p (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)))
      rwa [sub_apply, ← hu.2 p] at h5
  exact H u J'' h2 (fun p => isWithin_mono ht (by positivity)
    (by linarith [min_le_left (ε / 4) (1 / 2)]) (h3 p)) h4

variable {i : thickening Annulus.region → X} {e : ℝ → X → Coord}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} (h : IsLagrangianPath i e σ J)
  (he : ∀ t, IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ (e t) ∧ range (e t) = resolvedConifold)

include h he

/-- Along a Lagrangian path the curves of finitely many classes are confined. -/
theorem IsLagrangianPath.exists_isConfined_of_finite
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} (h𝒜 : 𝒜.Finite) :
    ∃ K, IsCompact K ∧ ∃ a, ∃ ε > 0, ∀ n, ∀ t ∈ Icc (0 : ℝ) 1,
      IsConfined (σ t) (J t) 𝒜 n K a ε := by
  induction 𝒜, h𝒜 using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅, isCompact_empty, 0, 1, one_pos, fun n t ht u J' _ _ _ ⟨A, hA, _⟩ => hA.elim⟩
  | @insert A 𝒜 _ _ ih =>
    obtain ⟨K, hK, a, ε, hε, h1⟩ := ih
    obtain ⟨K', hK', a', ε', hε', h2⟩ := h.exists_isConfined he A
    refine ⟨K ∪ K', hK.union hK', max a a', min ε ε', lt_min hε hε', ?_⟩
    intro n t ht u J' hJ' hu hn
    have h3 (δ) (hδ : min ε ε' ≤ δ) (p) := isWithin_mono (h.isTamed t) (lt_min hε hε').le hδ (hJ' p)
    rintro ⟨A', rfl | hA', huA⟩
    · obtain ⟨h4, h5⟩ := h2 n t ht u J' (h3 _ (min_le_right _ _)) hu hn ⟨_, rfl, huA⟩
      exact ⟨fun p => .inr (h4 p), h5.trans (le_max_right _ _)⟩
    · obtain ⟨h4, h5⟩ := h1 n t ht u J' (h3 _ (min_le_left _ _)) hu hn ⟨_, hA', huA⟩
      exact ⟨fun p => .inl (h4 p), h5.trans (le_max_left _ _)⟩

variable {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)} {𝔰 : SpinStructureB _ p₀}
  (hc : IsClosed (range i)) {t₀ : ℝ} {Ω₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
  (hΩ : IsRealVolumeForm (J t₀) i Ω₀)

include hc hΩ

/-- **Small perturbations with good solutions** for the curves of finitely many classes.  They
change the structure in a compact set only. -/
theorem IsLagrangianPath.exists_isGood
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} (h𝒜 : 𝒜.Finite)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (B : Brane (J t) i 𝔰) :
    ∃ K, IsCompact K ∧ ∀ n, ∀ ε > 0, ∃ Λ : StaticFamily (σ t) (J t) (range i), Λ.IsSmall ε ∧
      (∃ C ⊆ K, IsClosed C ∧ Disjoint C (range i) ∧
        ∀ u k p, ∀ x ∉ C, Λ.branch () u k p x = J t x) ∧
      ∀ u ∈ Λ.solutions 𝒜 n (), IsGood (spinTest 𝔰) B.chain Λ () u := by
  have := (he 0).1.isEmbedding.t2Space
  have := (he 0).1.isEmbedding.secondCountableTopology
  obtain ⟨Ω, -, hΩ⟩ :=
    exists_isRealVolumeForm h.isSmoothFamily h.isTamed h.isLagrangianEmbedding hc hΩ
  obtain ⟨K, hK, a, ε₀, hε₀, hA⟩ := h.exists_isConfined_of_finite he h𝒜
  have := ChartedSpace.locallyCompactSpace E X
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  exact ⟨K', hK', fun n ε hε => exists_forall_isGood (isSpinTest_spinStructure 𝔰) (h.isTamed t)
    (h.isLagrangianEmbedding t) hc (hΩ t) (he t).1 hK hε₀ (hA n t ht) hK'.isClosed hKK B.chain hε⟩

/-- **Values in the completed skein along a Lagrangian path**: a function of curves with values in
the skein that satisfies the relations at the nodes has a value in the completed skein.  It is the
same at all times. -/
theorem IsLagrangianPath.exists_isValue {T : ℝ × BareMap (range i) → CountSkein Annulus.region}
    (hT : ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → IsCurveValue (fun t => J (τ t)) i
      (thickeningOrientation Annulus.region) fun q => T (τ q.1, q.2))
    (hT1 : ∀ q : ℝ × BareMap (range i),
      T q ∈ orderSubgroup Annulus.region (-eulerCharacteristic q.2.carrier))
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) :
    ∃ (x : CompletedSkein Annulus.region) (y : ℤ → CountSkein Annulus.region),
      (∀ n, x.1 (1 - n) = (y n : CountSkein Annulus.region)) ∧
      ∀ (n : ℤ) (V : Type) [AddCommGroup V] [Module ℚ V] (π : CountSkein Annulus.region →+ V),
        (∀ x ∈ orderSubgroup Annulus.region (1 - n), π x = 0) → ∀ t ∈ Icc (0 : ℝ) 1,
          IsValue (spinTest 𝔰) {A} n (σ t) (J t) (fun u => π (T (t, u))) (π (y n)) := by
  have := (he 0).1.isEmbedding.t2Space
  have := (he 0).1.isEmbedding.secondCountableTopology
  obtain ⟨K, hK, a, ε₀, hε₀, hA⟩ := h.exists_isConfined he A
  obtain ⟨Ω, -, hΩ'⟩ :=
    exists_isRealVolumeForm h.isSmoothFamily h.isTamed h.isLagrangianEmbedding hc hΩ
  have hs : IsSpinTest (spinTest 𝔰) := isSpinTest_spinStructure 𝔰
  have hval (n : ℤ) : ∃ y : CountSkein Annulus.region, ∀ (V : Type) [AddCommGroup V] [Module ℚ V]
      (π : CountSkein Annulus.region →+ V), (∀ x ∈ orderSubgroup Annulus.region (1 - n), π x = 0) →
        ∀ t ∈ Icc (0 : ℝ) 1, IsValue (spinTest 𝔰) {A} n (σ t) (J t) (fun u => π (T (t, u)))
          (π y) := by
    obtain ⟨W, _, _, π, hπ, hπ0⟩ := exists_addMonoidHom_orderSubgroup Annulus.region (1 - n)
    obtain ⟨x, hx⟩ := BareCurves.exists_isValue hs h.isSmoothFamily h.isTamed
      h.isContinuousFamily h.isLagrangianEmbedding hc (isLocalDiffeomorph_subtype_val _) hΩ'
        (he 0).1 hK hε₀ (hA n) (T := fun q => π (T q))
        (fun τ hτ => (hT τ hτ).map π) fun q hq =>
          (hπ0 _).2 (orderSubgroup_antitone _ (by omega) (hT1 q))
    obtain ⟨y, rfl⟩ := hπ x
    refine ⟨y, fun V _ _ π' hπ' t ht => ?_⟩
    let ψ : W →+ V := π.liftOfSurjective hπ ⟨π', fun x hx => hπ' x ((hπ0 x).1 hx)⟩
    have hψ (x) : ψ (π x) = π' x := π.liftOfRightInverse_comp_apply _ _ _ x
    simpa only [AddMonoidHom.coe_toRatLinearMap, hψ] using (hx t ht).map ψ.toRatLinearMap
  choose y hy using hval
  have hy0 (M N : ℤ) (hMN : M ≤ N) : y (1 - N) - y (1 - M) ∈ orderSubgroup Annulus.region M := by
    obtain ⟨W, _, _, π, -, hπ⟩ := exists_addMonoidHom_orderSubgroup Annulus.region M
    rw [← hπ, map_sub, sub_eq_zero]
    have h1 (N : ℤ) (hN : M ≤ N) := hy (1 - N) W π (fun x hx => (hπ x).2
      (orderSubgroup_antitone _ (by omega) hx)) 0 ⟨le_rfl, zero_le_one⟩
    exact (h1 N hMN).eq_of_le (h1 M le_rfl) (by omega) fun u hu =>
      (hπ _).2 (orderSubgroup_antitone _ (by simp only; omega) (hT1 (0, u)))
  refine ⟨⟨fun N => (y (1 - N) : CountSkein Annulus.region), fun M N hMN y' hy' => ?_⟩, y,
    fun n => by simp, fun n V _ _ π hπ t ht => hy n V π hπ t ht⟩
  beta_reduce at hy' ⊢
  rw [QuotientAddGroup.eq_iff_sub_mem] at hy' ⊢
  have h1 := sub_mem (orderSubgroup_antitone _ hMN hy') (hy0 M N hMN)
  rwa [sub_sub_sub_cancel_left] at h1

/-- **Skein-valued counts along a Lagrangian path**: the value of the terms of the count for the
curves of one class exists.  It is the same at all times at which the closed curves shrink to the
zero section without meeting the threefold. -/
theorem IsLagrangianPath.exists_isBraneSeries {B : ∀ t, Brane (J t) i 𝔰} (hB : IsDeformation B)
    (h0 : ∀ t m, (e t (i m)).2 ≠ 0)
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) :
    ∃ x : CompletedSkein Annulus.region, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ u : BareMap (∅ : Set X), u.IsHolomorphic (fun _ => J t) →
        ∀ p, ∀ s ≤ 0, conifoldFlow s (e t (u.toFun p)) ∉ range (e t ∘ i)) →
      ∀ hJ, IsBraneSeries (B t) (σ t) hJ A x := by
  have := (he 0).1.isEmbedding.t2Space
  have := (he 0).1.isEmbedding.secondCountableTopology
  have hJ := h.isAlmostComplexStructure
  have hJs := h.isSmoothFamily
  have hL := h.isLagrangianEmbedding
  have hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i :=
    FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 (hL 0).1
  -- the terms of the count as a function of curves
  obtain ⟨room, hr, hrs, hro⟩ := exists_room (he 0).1 (he 0).2 hJs hJ
  obtain ⟨b, hb, hb', hbe⟩ := exists_isHomotopyInvariant B hB h.contMDiff.continuous
    (fun t => ⟨(he t).1.isEmbedding, (he t).2⟩) h.isProperMap h0 hr
  obtain ⟨T, hT, hT1, hT2, -⟩ := exists_isCurveValue hi hc hJs hJ h.isTamed hL hr hrs hro B hB hb
    fun v => by
      obtain ⟨k, hk⟩ := hb' v
      rw [hk]
      exact zpow_mem_integralRing (fun n hn => HahnSeries.coeff_single_of_ne hn.ne)
        (fun n hn => HahnSeries.coeff_single_of_ne hn.ne) k
  -- their values
  obtain ⟨K, hK, a, ε₀, hε₀, hA⟩ := h.exists_isConfined he A
  obtain ⟨x, y, hx, hy⟩ := h.exists_isValue he hc hΩ hT hT1 A
  refine ⟨x, fun t ht hcl hJt => isBraneSeries_of_forall (y := y) (h.isTamed t) hi
    (fun n ε hε => ?_) (fun n => ?_) hx⟩
  · obtain ⟨K', -, h1⟩ := h.exists_isGood he hc hΩ (finite_singleton A) ht (B t)
    obtain ⟨Λ, h2, -, h3⟩ := h1 n ε hε
    exact ⟨Λ, h2, h3⟩
  · obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_closed_notMem (hJ t) (h.isTamed t) (he t).1 (he t).2
      (hL t) hc (h0 t) hcl hK a n
    have h2 := lt_min hε₀ hε₁
    refine ⟨fun u => T (t, u), ⟨_, h2, fun u J' hJ' hu hn huA hu1 hu2 hu3 => ?_⟩,
      fun V _ _ π hπ => hy n V π hπ t ht⟩
    obtain ⟨hT3, h3⟩ := hT2 t u hu1 hu2 hu3
    refine ⟨fun hu0 D hD => ?_, fun hu0 => ?_⟩
    · exact (hT3 (fun p hp => absurd (hu0 p) hp) D hD).trans <| by
        rw [show ∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K) = 1 from
          finprod_eq_one_of_forall_eq_one fun _ => if_pos (hu0 _), one_smul]
    obtain ⟨p, hp⟩ : ∃ p, p ∉ openPart u.carrier := not_forall.1 hu0
    have h4 (ε) (hε : min ε₀ ε₁ ≤ ε) (p) := isWithin_mono (h.isTamed t) h2.le hε (hJ' p)
    obtain ⟨h5, h6⟩ := hA n t ht u J' (h4 _ (min_le_left _ _)) hu hn ⟨A, rfl, huA⟩
    refine h3 p hp (hbe t u p hp fun q hq => h1 u J' (h4 _ (min_le_right _ _)) hu h5 h6 hn q ?_)
    rwa [openPart, mem_ofPred_eq, connectedComponent_eq hq] at hp

end BareCurves
