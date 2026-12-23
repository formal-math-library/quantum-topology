/-
The value of the closed curves does not change along a Lagrangian path.
-/
import Canon.Lemmas.BareCurves.Path.BraneSeries
import Canon.Lemmas.BareCurves.Value.ClosedSeries
import Canon.Lemmas.FurtherProofs.OoguriVafa.ClosedSign

/-!
# The closed curves along a Lagrangian path

The closed curves of one class have the same value at all times of a Lagrangian path in the resolved
conifold.  If a closed curve passes the threefold, the curves that branch off have boundary, so they
do not count here.

## Main results

* `BareCurves.isCurveValue_of_closed`: functions of the closed curves up to diffeomorphisms.
* `BareCurves.IsClosedSeries.iff_eq`: the value is unique.
* `BareCurves.IsLagrangianPath.exists_isClosedSeries`: **the value is the same at all times.**
-/

open AlgebraicTopology ConifoldTransition Manifold Set SkeinCount
open Homfly (Annulus.region)
open FurtherProofs.OoguriVafa (closedSign_congr closedSign_eq_finprod)
open scoped ContDiff LaurentPolynomial

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A function of curves that is the same for diffeomorphic domains, and `0` for curves with
boundary, satisfies the relations at the nodes. -/
theorem isCurveValue_of_closed {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type*}
    [AddCommGroup V] {g : BareMap (range i) → V}
    (hg : ∀ (u v : BareMap (range i)) (_ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier), g u = g v)
    (h0 : ∀ u : BareMap (range i), ((𝓡∂ 2).boundary u.carrier).Nonempty → g u = 0)
    (J : ℝ → EndoField E X) (o : Orientation (𝓡 3) M) : IsCurveValue J i o fun q => g q.2 where
  clean t u _ _ l _ hl _ := hl.mono fun q hq => by
    obtain ⟨⟨e, -⟩, -⟩ := hq.2
    exact (hg _ _ e).symm
  band t₀ u w c _ _ hc := by
    obtain ⟨p, hp, -⟩ := hc
    refine ⟨0, fun J₁ _ B => ⟨0, ?_, .of_forall fun t v e _ he _ => ?_⟩⟩
    · filter_upwards [Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)] with r hr
      have hρ := B.radius_pos
      obtain ⟨a, ha, ha'⟩ := exists_between ((div_lt_iff₀' hρ).2 (hr.2.trans_eq (sq _)))
      have h1 : ‖(a : ℂ)‖ = a := (Complex.norm_real a).trans
        (Real.norm_of_nonneg ((div_pos hr.1 hρ).trans ha).le)
      have h2 : (a : ℂ) ∈ halfDisc B.radius := ⟨by simp, h1.trans_lt ha'⟩
      exact h0 _ ⟨_, (B.map_mem_boundary_iff r hr _ ((left_mem_offDiscs_iff B.isEdgeDisc_left
        B.disjoint h2).2 (by rwa [h1, ← div_lt_iff₀' hρ]))).2
          ((B.isEdgeDisc_left.mem_boundary_iff _ h2).2 (Complex.ofReal_im a))⟩
    · obtain ⟨⟨e, -⟩, -⟩ := he
      rw [smul_zero, add_zero, ite_self, ← hg _ _ e, h0 u ⟨p, hp⟩]
  hole t₀ u w c _ _ _ := by
    refine ⟨g u, fun J₁ _ B => ⟨0, ?_, .of_forall fun t v e _ he _ => ?_⟩⟩
    · filter_upwards [Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)] with r hr
      have h1 : ‖(√r : ℂ)‖ ^ 2 = r := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr.1.le]
      exact h0 _ ⟨_, (B.map_mem_boundary_iff r hr _ (B.disc_notMem hr (B.chart_circle hr h1).1
        h1.ge)).2 (.inr ⟨_, h1, rfl⟩)⟩
    · obtain ⟨⟨e, -⟩, -⟩ := he
      rw [smul_zero, add_zero, ite_self, hg _ _ e]

section Unique

variable {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {y y' : Scalars}

/-- The value of the closed curves is unique. -/
theorem IsClosedSeries.iff_eq (h : IsClosedSeries 𝔰 σ J A y) :
    IsClosedSeries 𝔰 σ J A y' ↔ y' = y :=
  ⟨fun h' => HahnSeries.ext (funext fun N =>
    congrFun ((h' (-N)).unique (h (-N))) ⟨N, by simp⟩), fun h' => h' ▸ h⟩

end Unique

variable [FiniteDimensional ℝ E] {i : thickening Annulus.region → X} {e : ℝ → X → Coord}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} (h : IsLagrangianPath i e σ J)
  (he : ∀ t, IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ (e t) ∧ range (e t) = resolvedConifold)
  {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)} {𝔰 : SpinStructureB _ p₀}
  (hc : IsClosed (range i)) {t₀ : ℝ} {Ω₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
  (hΩ : IsRealVolumeForm (J t₀) i Ω₀)

include h he hc hΩ

/-- **The closed curves along a Lagrangian path**: the value of the closed curves of one class
exists and is the same at all times. -/
theorem IsLagrangianPath.exists_isClosedSeries
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) :
    ∃ y : Scalars, ∀ t ∈ Icc (0 : ℝ) 1, IsClosedSeries 𝔰 (σ t) (J t) A y := by
  classical
  have := (he 0).1.isEmbedding.t2Space
  have := (he 0).1.isEmbedding.secondCountableTopology
  obtain ⟨K, hK, a, ε₀, hε₀, hA⟩ := h.exists_isConfined he A
  obtain ⟨Ω, -, hΩ'⟩ :=
    exists_isRealVolumeForm h.isSmoothFamily h.isTamed h.isLagrangianEmbedding hc hΩ
  have hs : IsSpinTest (spinTest 𝔰) := isSpinTest_spinStructure 𝔰
  have hval (n : ℤ) : ∃ y : Scalars, ∀ t ∈ Icc (0 : ℝ) 1, IsValue (spinTest 𝔰) {A} n (σ t) (J t)
      (fun u (N : Iio (1 - n)) => closedTerm N u) fun N => y.coeff N := by
    let g (u : BareMap (range i)) : Scalars :=
      if (𝓡∂ 2).boundary u.carrier = ∅ ∧ n ≤ eulerCharacteristic u.carrier then
        (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K)) •
          HahnSeries.single (-eulerCharacteristic u.carrier) 1 else 0
    have hg (u v : BareMap (range i)) (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier) : g u = g v := by
      have h1 : (𝓡∂ 2).boundary u.carrier = e.toHomeomorph ⁻¹' (𝓡∂ 2).boundary v.carrier :=
        (e.preimage_boundary (by simp)).symm
      simp only [g, ← closedSign_eq_finprod, closedSign_congr e, h1, preimage_eq_empty_iff,
        eulerCharacteristic_congr e.toHomeomorph, e.toHomeomorph.surjective.range_eq,
        disjoint_univ]
    obtain ⟨y, hy⟩ := BareCurves.exists_isValue hs h.isSmoothFamily h.isTamed
      h.isContinuousFamily h.isLagrangianEmbedding hc (isLocalDiffeomorph_subtype_val _) hΩ'
        (he 0).1 hK hε₀ (hA n) (T := fun q => g q.2) (fun τ _ => isCurveValue_of_closed hg
          (fun u hu => if_neg fun h => hu.ne_empty h.1) _ _)
        fun q hq => if_neg fun h => hq.not_ge h.2
    refine ⟨y, fun t ht => ?_⟩
    have h1 : (fun u (N : Iio (1 - n)) => closedTerm N u) = fun u (N : Iio (1 - n)) =>
        (g u).coeff N := by
      ext1 u
      ext1 N
      by_cases hu : (𝓡∂ 2).boundary u.carrier = ∅
      · by_cases hn : n ≤ eulerCharacteristic u.carrier
        · rw [closedTerm, if_pos hu, show g u = _ from if_pos ⟨hu, hn⟩]
          rfl
        · have hN : N.1 < 1 - n := N.2
          rw [closedTerm, if_pos hu, show g u = 0 from if_neg fun h => hn h.2,
            HahnSeries.coeff_single_of_ne (by omega), smul_zero, HahnSeries.coeff_zero]
      · rw [closedTerm, if_neg hu, show g u = 0 from if_neg fun h => hu h.1, HahnSeries.coeff_zero]
    let L : Scalars →ₗ[ℚ] Iio (1 - n) → ℚ[T;T⁻¹] :=
      LinearMap.pi fun N => HahnSeries.coeff.linearMap N.1
    have h2 (x : Scalars) : L x = fun N : Iio (1 - n) => x.coeff N := rfl
    simpa only [h1, h2] using (hy t ht).map L
  choose y hy using hval
  have hy0 (n N : ℤ) (hN : N < 1 - n) : (y n).coeff N = (y (-N)).coeff N := by
    have h1 (m : ℤ) (hm : N < 1 - m) : IsValue (spinTest 𝔰) {A} m (σ 0) (J 0) (closedTerm N)
        ((y m).coeff N) :=
      (hy m 0 ⟨le_rfl, zero_le_one⟩).map (LinearMap.proj (R := ℚ) (⟨N, hm⟩ : Iio (1 - m)))
    refine (h1 n hN).eq_of_le (h1 (-N) (by omega)) (by omega) fun u hu => ?_
    rw [closedTerm]
    split_ifs
    · rw [HahnSeries.coeff_single_of_ne (by omega), smul_zero]
    · rfl
  refine ⟨HahnSeries.ofSuppBddBelow (fun N => (y (-N)).coeff N) ⟨min (y 0).order 0, fun N hN => ?_⟩,
    fun t ht n => ?_⟩
  · exact not_lt.1 fun h => hN <| (hy0 0 N (by omega)).symm.trans
      (HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  · convert hy n t ht using 2 with N
    exact (hy0 n N N.2).symm

end BareCurves
