/-
The closed curves contribute a factor to the skein-valued count.
-/
import Canon.Lemmas.BareCurves.Components
import Canon.Lemmas.BareCurves.Path.BraneTerms
import Canon.Lemmas.BareCurves.TameCurves
import Canon.Lemmas.BareCurves.Value.Retracts
import Canon.Lemmas.BareCurves.Value.Separated
import Canon.Lemmas.BareCurves.Value.SurfaceTerms

/-!
# Closed curves as a factor

If the closed components of the curves lie apart from the others, then the value of all curves of a
class is a sum of products over the classes of the closed curves.

## Main result

* `BareCurves.IsSeparated.eq_sum`: the value as a sum of products.
-/

open AlgebraicTopology ConifoldTransition Function Manifold Set SkeinCount TopologicalSpace
open Homfly (Annulus.region)
open QuasiRFactorisation (hahnMapRingHom hahnMapRingHom_single)
open scoped ContDiff LaurentSeries

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

section Separated

variable {M : Type} {i : M → X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {U₁ U₂ : Set X}

/-- The closed curves lie in the first set. -/
theorem IsSeparated.exists_closed (hs : IsSeparated σ J i 𝒜 U₁ U₂) :
    ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
        (∀ p, u.toFun p ∈ U₁ ∪ U₂) → (𝓡∂ 2).boundary u.carrier = ∅ → ∀ p, u.toFun p ∈ U₁ := by
  obtain ⟨ε, hε, h⟩ := hs.exists_reduced
  refine ⟨ε, hε, fun u J' h1 h2 h3 h4 p => (h3 p).resolve_right fun hp => ?_⟩
  let O : Opens u.carrier := ⟨u.toFun ⁻¹' U₂, hs.isOpen_right.preimage u.continuous_toFun⟩
  have hO : IsClosed (O : Set u.carrier) := by
    have h5 : (O : Set u.carrier) = (u.toFun ⁻¹' U₁)ᶜ := ext fun q =>
      ⟨fun h6 h7 => disjoint_left.1 hs.disjoint h7 h6, fun h6 => (h3 q).resolve_left h6⟩
    exact h5 ▸ (hs.isOpen_left.preimage u.continuous_toFun).isClosed_compl
  obtain ⟨q, -, hq⟩ := h (part u O hO fun q _ hq => u.mapsTo_boundary hq) (fun q : O => J' q)
    (fun q : O => h1 q) (isHolomorphic_part h2) (fun q : O => q.2) ⟨p, hp⟩
  have hq' : q ∈ (𝓡∂ 2).boundary O := hq
  rw [ModelWithCorners.boundary_open] at hq'
  exact h4.subset hq'

end Separated

variable [FiniteDimensional ℝ E] {e : X → Coord} {i : thickening Annulus.region → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)} {𝔰 : SpinStructureB _ p₀}

/-- **Closed curves as a factor**: let the closed components of the curves lie in `U₁`, and the
others in `U₂`.  If the classes of the closed curves are multiples of `ℓ`, then the value of all
curves of the class `A₀` is the sum of the values of the closed curves of the class `j • ℓ` times
those of the curves without closed components of the class `A₀ - j • ℓ`. -/
theorem IsSeparated.eq_sum
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {U₁ U₂ : Set X}
    (hs : IsSeparated σ J i 𝒜 U₁ U₂) (h𝒜 : 𝒜.Finite)
    (h : IsLagrangianPath i (fun _ => e) (fun _ => σ) fun _ => J)
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)
    (hc : IsClosed (range i)) {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : IsRealVolumeForm J i Ω) {B : Brane J i 𝔰} (hU₁ : Disjoint U₁ (range B.chain.toFun))
    (hJ : IsAlmostComplexStructure J)
    {α : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℝ} (hα : Injective α)
    (harea : ∀ (u : BareMap (range i)) (A), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      HasClass (range i) u.toFun A → area u σ = α A)
    {ℓ : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} (hℓ : 0 < α ℓ)
    (hclosed : ∀ (u : BareMap (range i)) (A), (𝓡∂ 2).boundary u.carrier = ∅ →
      HasClass (range i) u.toFun A → ∃ j : ℤ, A = j • ℓ)
    {A₀ : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} (hA₀ : A₀ ∈ 𝒜)
    {s : Finset ℕ} (hs0 : s.Nonempty) (hsj : ∀ j ∈ s, j • ℓ ∈ 𝒜 ∧ A₀ - j • ℓ ∈ 𝒜)
    (hv : ∃ ε > 0, ∀ (v : BareMap (range i)) (J' : v.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (v.toFun p) (J' p (v.toFun p)) (J (v.toFun p))) → v.IsHolomorphic J' →
        (∀ p, v.toFun p ∈ U₂) → ∀ j : ℕ, HasClass (range i) v.toFun (A₀ - j • ℓ) → j ∈ s)
    {x : CompletedSkein Annulus.region} (hx : IsTotalSeries B σ hJ A₀ x) {y : ℕ → Scalars}
    (hy : ∀ j ∈ s, IsClosedSeries 𝔰 σ J (j • ℓ) (y j)) {z : ℕ → CompletedSkein Annulus.region}
    (hz : ∀ j ∈ s, IsBraneSeries B σ hJ (A₀ - j • ℓ) (z j)) : x = ∑ j ∈ s, y j • z j := by
  have := he.isEmbedding.t2Space
  have := he.isEmbedding.secondCountableTopology
  have : Nonempty X := hs.nonempty_left.nonempty
  have hL := h.isLagrangianEmbedding 0
  have hadm : IsAdmissiblePath (spinTest 𝔰) σ (fun _ => J) i :=
    { isSpinTest := isSpinTest_spinStructure 𝔰
      isSmoothFamily := h.isSmoothFamily
      isTamed := h.isTamed
      isLagrangianEmbedding := hL
      isClosed_range := hc
      exists_isLocalDiffeomorph := ⟨Subtype.val, isLocalDiffeomorph_subtype_val _⟩
      exists_isRealVolumeForm := fun _ => ⟨Ω, hΩ⟩
      exists_isSmoothEmbedding := ⟨Coord, _, _, inferInstance, e, he⟩ }
  have hX : IsSmoothRetract 𝓘(ℝ, E) X := isSmoothRetract_of_isSmoothEmbedding he
  have hM := isSmoothRetract_of_isLagrangianEmbedding he hL
  obtain ⟨T, hT, hT'⟩ := h.exists_isTermFunction he hr hc B
  -- areas bound the Euler characteristics
  obtain ⟨ε₁, hε₁, C, h1⟩ :=
    exists_forall_isTameMap σ hJ (h.isTamed 0) he.contMDiff hs.isCompact_closure
  obtain ⟨ħ, hħ, h2⟩ := exists_forall_mul_card_le he hL hc hs.isCompact_closure C
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ A ∈ 𝒜, α A ≤ ħ * N := by
    obtain ⟨C, hC⟩ := (h𝒜.image α).bddAbove
    exact ⟨⌈C / ħ⌉, fun A hA => (hC ⟨A, hA, rfl⟩).trans ((div_le_iff₀' hħ).1 (Int.le_ceil _))⟩
  -- areas and classes
  have hA (A) (u : BareMap (range i)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) (A')
      (huA : HasClass (range i) u.toFun A') : area u σ = α A ↔ A' = A := by
    rw [harea u A' hu huA, hα.eq_iff]
  have hcl (u : BareMap (range i)) : ∃ A, HasClass (range i) u.toFun A :=
    (existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary).exists
  have hcl' {A} (hA' : A ∈ 𝒜) {u : BareMap (range i)} (hu : u.IsHolomorphic fun _ => J)
      (hua : area u σ = α A) : ∃ A ∈ 𝒜, HasClass (range i) u.toFun A := by
    obtain ⟨A', hA''⟩ := hcl u
    exact ⟨A, hA', (hA A u hu.1 A' hA'').1 hua ▸ hA''⟩
  have hgood (A) (n : ℤ) (δ) (hδ : 0 < δ) : ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall δ ∧
      ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u := by
    obtain ⟨_, -, h3⟩ := h.exists_isGood (fun _ => ⟨he, hr⟩) hc (t₀ := 0) hΩ (finite_singleton A)
      (t := 0) ⟨le_rfl, zero_le_one⟩ B
    obtain ⟨Λ, h4, -, h5⟩ := h3 n δ hδ
    exact ⟨Λ, h4, h5⟩
  -- nearly holomorphic curves
  obtain ⟨ε₂, hε₂, hv⟩ := hv
  obtain ⟨ε₃, hε₃, hred⟩ := hs.exists_reduced
  obtain ⟨ε₄, hε₄, hcc⟩ := hs.exists_closed
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ :=
    ⟨min ε₁ (min ε₂ (min ε₃ ε₄)), by positivity, by simp, by simp, by simp, by simp⟩
  let P (u : BareMap (range i)) : Prop := ∃ J' : u.carrier → EndoField E X,
    (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) ∧ u.IsHolomorphic J'
  have hP (u) (hu : P u) (hU : ∀ p, u.toFun p ∈ U₁ ∪ U₂) :
      0 ≤ area u σ ∧ ħ * eulerCharacteristic u.carrier ≤ area u σ := by
    obtain ⟨J', h3, h4⟩ := hu
    obtain ⟨h5, h6⟩ := h2 u (h1 u J' (fun p => isWithin_mono (h.isTamed 0) hε.le hε'.1 (h3 p)) h4
      fun p => subset_closure (hU p)) fun p => subset_closure (hU p)
    exact ⟨(by positivity : 0 ≤ ħ * _).trans h6, h5⟩
  have hb (u : BareMap (range i)) (hu : ∀ p, u.toFun p ∈ U₁) : (𝓡∂ 2).boundary u.carrier = ∅ :=
    eq_empty_of_forall_notMem fun p hp =>
      disjoint_left.1 hs.disjoint_range (hu p) (u.mapsTo_boundary hp)
  -- the values of the closed curves
  have hy' (j : s) : ∃ y' : ℚ⸨X⸩, y j = hahnMapRingHom LaurentPolynomial.C y' ∧
      IsSeriesValueIn (spinTest 𝔰) σ J i U₁ (α (j.1 • ℓ)) (surfaceTerm N) y' := by
    obtain ⟨K, hKU, hK, hK'⟩ := hs.exists_left
    have hA' := (hsj j j.2).1
    have hU₁' := hs.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono subset_union_left)
    have hc' (u : BareMap (range i)) (hu : u.IsHolomorphic fun _ => J)
        (huU : ∀ p, u.toFun p ∈ closure U₁) (hua : area u σ = α (j.1 • ℓ)) : ∀ p, u.toFun p ∈ K :=
      hK' u hu (hcl' hA' hu hua) huU
    obtain ⟨y', h3⟩ := exists_isSeriesValueIn hadm hX hM hs.isOpen_left hs.nonempty_left hU₁'
      (a := α (j.1 • ℓ)) (fun _ => ⟨K, hKU, hK, fun _ _ u hu huU _ hua => hc' u hu huU hua⟩)
      (F := fun q => surfaceTerm N q.2) (fun _ _ => isCurveValueIn_surfaceTerm hs.disjoint_range N)
      (N := 0) fun q m hm => coeff_surfaceTerm N q.2 (by simpa using hm)
    replace h3 := h3 0 ⟨le_rfl, zero_le_one⟩
    refine ⟨y', (hy j j.2).eq_hahnMapRingHom hadm hX hM hs.isOpen_left hs.nonempty_left hU₁'
      hs.disjoint_range ⟨K, hKU, hK, hc'⟩ (hA _) B.chain (hgood _) (N := N) (fun n => ?_) h3, h3⟩
    obtain ⟨δ, hδ, h4⟩ := hs.exists_near n
    have h5 := lt_min hδ hε
    refine ⟨_, h5, fun u J' h6 h7 h8 h9 => ?_⟩
    have hw {η : ℝ} (h10 : min δ ε ≤ η) (p) := isWithin_mono (h.isTamed 0) h5.le h10 (h6 p)
    refine ⟨fun hu => ?_, fun hu => hcc u J' (hw ((min_le_right _ _).trans hε'.2.2.2)) h7
      (h4 u J' (hw (min_le_left _ _)) h7 h8 ⟨_, hA', h9⟩).1 hu⟩
    have h10 := (hP u ⟨J', hw (min_le_right _ _), h7⟩ fun p => .inl (hu p)).2
    rw [harea u _ h7.1 h9] at h10
    exact_mod_cast le_of_mul_le_mul_left (h10.trans (hN _ hA')) hħ
  choose y' hy' hy'' using hy'
  -- the values of all curves and of those without closed components
  have hx' : IsSkeinValueIn (spinTest 𝔰) σ J i (U₁ ∪ U₂) (α A₀) T x := by
    obtain ⟨K, hKU, hK, hK'⟩ := hs.exists_union
    exact hx.isSkeinValueIn hT hadm hX hM (hs.isOpen_left.union hs.isOpen_right)
      hs.nonempty_left.inl hs.isCompact_closure
      ⟨K, hKU, hK, fun u hu _ hua => hK' u hu (hcl' hA₀ hu hua)⟩ (hA A₀) (hgood A₀) fun n => by
        obtain ⟨δ, hδ, h3⟩ := hs.exists_near n
        exact ⟨δ, hδ, fun u J' h4 h5 h6 h7 => (h3 u J' h4 h5 h6 ⟨_, hA₀, h7⟩).1⟩
  have hz' (j : s) : IsSkeinValueIn (spinTest 𝔰) σ J i U₂ (α A₀ - α (j.1 • ℓ)) T (z j) := by
    have hA' := (hsj j j.2).2
    obtain ⟨K, hKU, hK, hK'⟩ := hs.exists_right
    rw [← map_sub]
    refine (hz j j.2).isSkeinValueIn hT hadm hX hM hs.isOpen_right hs.nonempty_right
      (hs.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono subset_union_right))
      ⟨K, hKU, hK, fun u hu huU hua => hK' u hu (hcl' hA' hu hua) huU⟩ (hA _) (hgood _) fun n => ?_
    obtain ⟨δ, hδ, h3⟩ := hs.exists_near n
    have h4 := lt_min hδ hε₃
    exact ⟨_, h4, fun u J' h5 h6 h7 h8 => ⟨(h3 u J' (fun p => isWithin_mono (h.isTamed 0) h4.le
      (min_le_left _ _) (h5 p)) h6 h7 ⟨_, hA', h8⟩).2, hred u J' (fun p => isWithin_mono
        (h.isTamed 0) h4.le (min_le_right _ _) (h5 p)) h6⟩⟩
  have hparts (u v) (hu : P u) (hv' : P v) (huU : ∀ p, u.toFun p ∈ U₁) (hvU : ∀ p, v.toFun p ∈ U₂)
      (huv : area u σ + area v σ = α A₀) : (∃ j : s, area u σ = α (j.1 • ℓ)) ∧
        eulerCharacteristic u.carrier ≤ N ∧ eulerCharacteristic v.carrier ≤ N := by
    obtain ⟨h3, h4⟩ := hP u hu fun p => .inl (huU p)
    obtain ⟨h5, h6⟩ := hP v hv' fun p => .inr (hvU p)
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨A, hA'⟩ := hcl u
      obtain ⟨A', hA''⟩ := hcl v
      obtain ⟨Ju, -, hu⟩ := hu
      obtain ⟨Jv, hv1, hv2⟩ := hv'
      obtain ⟨j, rfl⟩ := hclosed u A (hb u huU) hA'
      rw [harea u _ hu.1 hA'] at huv h3 ⊢
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (a := j) (by
        rw [map_zsmul, zsmul_eq_mul] at h3
        exact_mod_cast nonneg_of_mul_nonneg_left h3 hℓ)
      rw [natCast_zsmul] at huv ⊢
      rw [harea v A' hv2.1 hA'', ← map_add, hα.eq_iff] at huv
      exact ⟨⟨j, hv v Jv (fun p => isWithin_mono (h.isTamed 0) hε.le hε'.2.1 (hv1 p)) hv2 hvU j
        (by rwa [← huv, add_sub_cancel_left])⟩, rfl⟩
    · exact_mod_cast le_of_mul_le_mul_left (h4.trans ((by linarith : _ ≤ α A₀).trans
        (hN A₀ hA₀))) hħ
    · exact_mod_cast le_of_mul_le_mul_left (h6.trans ((by linarith : _ ≤ α A₀).trans
        (hN A₀ hA₀))) hħ
  have : Nonempty s := hs0.to_subtype
  have key := IsSkeinValueIn.eq_sum hadm hX hM hs.isOpen_left hs.isOpen_right hs.isCompact_closure
    hs.disjoint (κ := s) (b := fun j => α (j.1 • ℓ)) (fun j j' hjj => Subtype.ext ?_)
    (ι := hahnMapRingHom LaurentPolynomial.C) (fun r m hr n hn => ?_) hε (P := P)
    (fun u J' h3 h4 _ => ⟨J', h3, h4⟩) hparts hT.mem_orderSubgroup (g := surfaceTerm N)
    (fun u hu => if_pos hu) (fun u m => coeff_surfaceTerm N u) (fun u v hw h3 h4 huU hvU huv => ?_)
    hx' hz' hy''
  · rw [key, ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun j _ => by rw [hy']
  · simpa [hℓ.ne'] using hjj
  · simp [hr n hn]
  · obtain ⟨J', h5, h6⟩ := hw
    obtain ⟨h7, h8⟩ := isHolomorphic_of_sum h6
    have h9 := hparts u v ⟨_, fun p => h5 (.inl p), h7⟩ ⟨_, fun p => h5 (.inr p), h8⟩ huU hvU huv
    rw [hT' u v h3 h4 (hb u huU) (fun p => disjoint_left.1 hU₁ (huU p)) (hred v _ (fun p =>
      isWithin_mono (h.isTamed 0) hε.le hε'.2.2.1 (h5 (.inr p))) h8 hvU), surfaceTerm,
      if_neg h9.2.1.not_gt]
    rcases Int.units_eq_one_or (∏ᶠ K : ConnectedComponents u.carrier,
      closedSign (Quotient.out K)) with h10 | h10 <;> simp [h10, hahnMapRingHom_single]

end BareCurves
