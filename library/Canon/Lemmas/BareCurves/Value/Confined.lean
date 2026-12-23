/-
Curves in an open part of a manifold are confined.
-/
import Canon.Lemmas.BareCurves.Compactness
import Canon.Lemmas.BareCurves.LimitClass
import Canon.Lemmas.BareCurves.LimitEquation
import Canon.Lemmas.BareCurves.NearbyTimes
import Canon.Lemmas.BareCurves.Value.OpenFamily

/-!
# Confined curves in an open part

Curves for structures near a given one lie near the holomorphic curves: otherwise a limit of curves
that leave a neighbourhood would be a holomorphic curve which leaves it.  So when the holomorphic
curves in the closure of an open part lie in a compact subset of this part, the curves in the part
are confined, uniformly along a path of structures.

## Main results

* `BareCurves.exists_forall_mem_of_curves`: curves lie near the holomorphic curves.
* `BareCurves.IsConfined.exists_forall_mem`: the same for confined curves.
* `BareCurves.IsOpenPart.exists_isConfined`: **the curves are confined**.
* `BareCurves.exists_isConfined_path`: the same along a path.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

section Near

variable {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **Curves lie near the holomorphic curves**: in a compact set a curve of bounded area for
structures near `J` lies in an open set when this contains the holomorphic curves of its class. -/
theorem exists_forall_mem_of_curves (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {w : X → V}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {K O : Set X} (hK : IsCompact K) (hO : IsOpen O)
    (n : ℤ) (a : ℝ) : ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      (∀ p, u.toFun p ∈ K) → n ≤ eulerCharacteristic u.carrier → area u σ ≤ a →
      ∀ A, HasClass (range i) u.toFun A → (∀ v : BareMap (range i), v.IsHolomorphic (fun _ => J) →
        (∀ p, v.toFun p ∈ K) → n ≤ eulerCharacteristic v.carrier → HasClass (range i) v.toFun A →
          ∀ p, v.toFun p ∈ O) → ∀ p, u.toFun p ∈ O := by
  obtain ⟨ε₁, hε₁, C, htame⟩ := exists_forall_isTameMap σ hJ hσ hw.contMDiff hK
  obtain ⟨ε₂, hε₂, hlim⟩ := isHolomorphic_of_tendsto hJ hσ hi hK
  by_contra! hno
  -- curves for nearer and nearer structures that leave the open set
  let δ (k : ℕ) : ℝ := min (min ε₁ ε₂) 2 / (k + 1)
  have hδ (k : ℕ) : 0 < δ k := by positivity
  have hδ' (k : ℕ) : δ k ≤ min (min ε₁ ε₂) 2 := div_le_self (by positivity) (by simp)
  have key (k : ℕ) : ∃ (u : BareMap (range i)) (J₂ : u.carrier → EndoField E X),
      (∀ p x, (J₂ p x).comp (J₂ p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) ∧
      (∀ p, IsWithin σ J (δ k) (u.toFun p) (J₂ p (u.toFun p)) (J (u.toFun p))) ∧
      u.IsHolomorphic J₂ ∧ (∀ p, u.toFun p ∈ K) ∧ n ≤ eulerCharacteristic u.carrier ∧
      area u σ ≤ a ∧ ∃ A, HasClass (range i) u.toFun A ∧ (∀ v : BareMap (range i),
        v.IsHolomorphic (fun _ => J) → (∀ p, v.toFun p ∈ K) → n ≤ eulerCharacteristic v.carrier →
          HasClass (range i) v.toFun A → ∀ p, v.toFun p ∈ O) ∧ ∃ p, u.toFun p ∉ O := by
    obtain ⟨u, J₁, h1, h2, h3, h4, h5, A, h6, h7, h8⟩ := hno (δ k / 4) (by positivity)
    obtain ⟨J₂, h9, h10, h11⟩ := exists_isHolomorphic_of_le hJ hσ (ε := δ k / 4) (by positivity) (by
      have := (hδ' k).trans (min_le_right _ _)
      linarith) h2.1 fun p => by
        rw [h2.2 p]
        exact h1 p _
    rw [mul_div_cancel₀ _ (four_ne_zero)] at h10
    exact ⟨u, J₂, h9, h10, h11, h3, h4, h5, A, h6, h7, h8⟩
  choose u J₂ h1 h2 h3 hu h4 h5 A h6 h7 p hp using key
  have h8 (k : ℕ) : IsTameMap σ (u k) w C := htame _ (J₂ k) (fun q =>
    isWithin_mono hσ (hδ k).le ((hδ' k).trans ((min_le_left _ _).trans (min_le_left _ _))) (h2 k q))
      (h3 k) (hu k)
  have _ (k : ℕ) : Nonempty (u k).carrier := ⟨p k⟩
  -- their limit
  obtain ⟨v, P, η, hη, hv⟩ :=
    exists_tendsto_approach hw hi hc hK C a n (hyperfilter ℕ) u h8 hu h5 h4
  have h9 : v.IsHolomorphic fun _ => J := by
    refine hlim _ u J₂ h1 (fun k q => isWithin_mono hσ (hδ k).le
      ((hδ' k).trans ((min_le_left _ _).trans (min_le_right _ _))) (h2 k q)) h3 v P η hη hv
        (fun _ => J) (fun _ => hJ.comp_self) (hJ.contMDiff.comp contMDiff_snd) fun O _ _ ε hε => ?_
    have h10 : Tendsto δ atTop (𝓝 0) := by
      simpa [δ, div_eq_mul_inv] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (min (min ε₁ ε₂) 2)
    filter_upwards [Nat.hyperfilter_le_atTop (h10.eventually_le_const hε)] with k hk q _
    exact isWithin_mono hσ (hδ k).le hk (h2 k _)
  obtain ⟨k, h10, h11⟩ := (hasClass_of_tendsto hw hi hc hK C _ _ h8 hu hη).exists
  have h12 := h7 k v h9 hv ((h4 k).trans h10) (h11 _ (h6 k))
  -- near it there are no curves that leave the open set
  obtain ⟨k, hk⟩ := (eventually_isCloseOff hη isOpen_univ (subset_univ _)
    (isOpen_univ.prod hO) fun q => ⟨trivial, h12 q⟩).exists
  obtain ⟨q, -, hq⟩ := hk.2.2 (p k) fun ⟨_, hq, _⟩ => hq trivial
  exact hp k hq.2

/-- **Confined curves lie near the holomorphic curves.** -/
theorem IsConfined.exists_forall_mem (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {w : X → V}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K O : Set X}
    (hK : IsCompact K) {a ε : ℝ} (hε : 0 < ε) (h : IsConfined σ J 𝒜 n K a ε) (hO : IsOpen O)
    (hcurves : ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J) →
      n ≤ eulerCharacteristic u.carrier → (∃ A ∈ 𝒜, HasClass (range i) u.toFun A) →
        ∀ p, u.toFun p ∈ O) :
    ∃ ε' > 0, IsConfined σ J 𝒜 n (K ∩ O) a ε' := by
  obtain ⟨ε', hε', h'⟩ := exists_forall_mem_of_curves hJ hσ hi hc hw hK hO n a
  refine ⟨min ε ε', lt_min hε hε', fun u J' h1 h2 h3 h4 => ?_⟩
  obtain ⟨h5, h6⟩ := h u J' (fun p => isWithin_mono hσ (lt_min hε hε').le (min_le_left _ _) (h1 p))
    h2 h3 h4
  obtain ⟨A, hA, h4⟩ := h4
  exact ⟨fun p => ⟨h5 p, h' u J' (fun p => isWithin_mono hσ (lt_min hε hε').le (min_le_right _ _)
    (h1 p)) h2 h5 h3 h6 A h4 (fun v h7 _ h8 h9 => hcurves v h7 h8 ⟨A, hA, h9⟩) p⟩, h6⟩

end Near

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Orientation (𝓡 3) M'} {o : Orientation (𝓡 3) M}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {i' : M' → X'}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {φ : X' → X} {ψ : M' → M}

section Open

variable {σ' : SymplecticForm 𝓘(ℝ, E') X'} {J' : EndoField E' X'}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **Confined curves.** If the holomorphic curves of given classes in the closure of an open part
lie in a compact subset of this part, then the curves there are confined. -/
theorem IsOpenPart.exists_isConfined (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {w : X → V} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hφ : IsCompact (closure (range φ))) {K : Set X} (hK : IsCompact K) (hKφ : K ⊆ range φ)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X') (range i') (subset_univ _) 2)} {n : ℤ} {a : ℝ}
    (ha : ∀ u : BareMap (range i'), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun →
      (∃ A ∈ 𝒜, HasClass (range i') u.toFun A) → area u σ' ≤ a)
    (hcurves : ∀ (u : BareMap (range i)) (v : BareMap (range i')), u.IsHolomorphic (fun _ => J) →
      (∀ p, u.toFun p ∈ closure (range φ)) → n ≤ eulerCharacteristic u.carrier →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ v.toFun → (∃ A ∈ 𝒜, HasClass (range i') v.toFun A) →
      (∃ A, HasClass (range i) u.toFun A ∧ HasClass (range i) (h.push v).toFun A) →
        ∀ p, u.toFun p ∈ K) :
    ∃ K', IsCompact K' ∧ ∃ ε > 0, IsConfined σ' J' 𝒜 n K' a ε := by
  have := locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  have hφ' : IsOpenEmbedding φ :=
    h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective
  obtain ⟨N, hN, hKN, hNφ⟩ := exists_compact_between hK hφ'.isOpen_range hKφ
  obtain ⟨ε, hε, h'⟩ :=
    exists_forall_mem_of_curves hJ hσ hi hc hw hφ (isOpen_interior (s := N)) n a
  refine ⟨φ ⁻¹' N, hφ'.isInducing.isCompact_preimage' hN hNφ, min (ε / 4) (1 / 2), by positivity,
    fun u J₁ h1 h2 h3 h4 => ?_⟩
  have h5 := ha u h2.1 h4
  let ⟨A, _, hA⟩ := h4
  obtain ⟨J₂, -, h6, h7⟩ :=
    h.exists_isHolomorphic_push hJ hσ (by positivity) (min_le_right _ _) h1 h2
  obtain ⟨A₂, h8⟩ := h.exists_hasClass_push hA
  have h9 : area (h.push u) σ ≤ a := (h.area_push h2.1).trans_le h5
  have h10 := h' (h.push u) J₂ (fun p => isWithin_mono hσ (by positivity)
    (by linarith [min_le_left (ε / 4) (1 / 2)]) (h6 p)) h7 (fun p => subset_closure ⟨_, rfl⟩) h3 h9
      A₂ h8 fun v h10 h11 h12 h13 p => hKN (hcurves v u h10 h11 h12 h2.1 h4 ⟨A₂, h13, h8⟩ p)
  exact ⟨fun p => interior_subset (s := N) (h10 p), h5⟩

end Open

/-- **Confined curves along a path.** -/
theorem exists_isConfined_path [CompleteSpace E']
    {σ' : ℝ → SymplecticForm 𝓘(ℝ, E') X'} {J' : ℝ → EndoField E' X'}
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
    (h : ∀ t, IsOpenPart closes' (σ' t) (J' t) i' closes (σ t) (J t) i φ ψ)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {w : X → V}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hφ : IsCompact (closure (range φ)))
    {K : Set X} (hK : IsCompact K) (hKφ : K ⊆ range φ)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X') (range i') (subset_univ _) 2)} {n : ℤ} {a : ℝ}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : BareMap (range i'), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun →
      (∃ A ∈ 𝒜, HasClass (range i') u.toFun A) → area u (σ' t) ≤ a)
    (hcurves : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : BareMap (range i)) (v : BareMap (range i')),
      u.IsHolomorphic (fun _ => J t) → (∀ p, u.toFun p ∈ closure (range φ)) →
      n ≤ eulerCharacteristic u.carrier → ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ v.toFun →
      (∃ A ∈ 𝒜, HasClass (range i') v.toFun A) →
      (∃ A, HasClass (range i) u.toFun A ∧ HasClass (range i) ((h t).push v).toFun A) →
        ∀ p, u.toFun p ∈ K) :
    ∃ K', IsCompact K' ∧ ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ' t) (J' t) 𝒜 n K' a ε := by
  refine isCompact_Icc.induction_on (p := fun S => ∃ K', IsCompact K' ∧ ∃ ε > 0, ∀ t ∈ S,
    IsConfined (σ' t) (J' t) 𝒜 n K' a ε) ⟨∅, isCompact_empty, 1, one_pos, by simp⟩
      (fun S S' hS ⟨K', hK', ε, hε, h'⟩ => ⟨K', hK', ε, hε, fun t ht => h' t (hS ht)⟩) ?_ ?_
  · rintro S S' ⟨K₁, hK₁, ε₁, hε₁, h₁⟩ ⟨K₂, hK₂, ε₂, hε₂, h₂⟩
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
    have hε := (lt_min hε₁ hε₂).le
    rintro t (ht | ht) u J₁ h1 h2 h3 h4
    · obtain ⟨h5, h6⟩ := h₁ t ht u J₁ (fun p => isWithin_mono ((h t).isTamed (hσ t)) hε
        (min_le_left _ _) (h1 p)) h2 h3 h4
      exact ⟨fun p => Or.inl (h5 p), h6⟩
    · obtain ⟨h5, h6⟩ := h₂ t ht u J₁ (fun p => isWithin_mono ((h t).isTamed (hσ t)) hε
        (min_le_right _ _) (h1 p)) h2 h3 h4
      exact ⟨fun p => Or.inr (h5 p), h6⟩
  · intro t₀ ht₀
    obtain ⟨K', hK', ε, hε, h'⟩ := (h t₀).exists_isConfined (hJ t₀).isAlmostComplexStructure (hσ t₀)
      (hi t₀) hc hw hφ hK hKφ (ha t₀ ht₀) (hcurves t₀ ht₀)
    obtain ⟨δ, hδ, N, hN, hN₀, hN'⟩ := hσ'.exists_nearby (hJ t₀) hσ hφ hε
    refine ⟨Icc 0 1 ∩ N, inter_mem_nhdsWithin _ (hN.mem_nhds hN₀), K', hK', δ, hδ,
      fun t ht u J₁ h1 h2 h3 h4 => ⟨(h' u J₁ (fun p => ?_) h2 h3 h4).1, ha t ht.1 u h2.1 h4⟩⟩
    let D := ((h t₀).isLocalDiffeomorph (u.toFun p)).mfderivToContinuousLinearEquiv (by simp)
    let B := D.toContinuousLinearMap.comp
      ((J₁ p (u.toFun p)).comp D.symm.toContinuousLinearMap)
    have hB (v) : B (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u.toFun p) v) =
        mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u.toFun p) (J₁ p (u.toFun p) v) :=
      congrArg (fun v => D (J₁ p (u.toFun p) v)) (D.symm_apply_apply v)
    exact ((h t₀).isWithin_iff hB).1 ((hN' t ht.2 _ (subset_closure ⟨_, rfl⟩)).1 B
      (((h t).isWithin_iff hB).2 (h1 p))).1

end BareCurves
