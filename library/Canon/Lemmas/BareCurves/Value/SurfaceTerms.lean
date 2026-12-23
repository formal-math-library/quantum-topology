/-
Lemmas only: the terms of closed surfaces off a threefold.
-/
import Canon.Lemmas.BareCurves.Value.ClosedSeries
import Canon.Lemmas.BareCurves.Value.SkeinClass
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HahnMap

/-!
# The terms of closed surfaces

In an open set off the threefold all curves are closed surfaces.  There each function of surfaces
satisfies the relations at the nodes.

## Main definition

* `BareCurves.surfaceTerm N u`: the term `± z ^ (-χ)` of the closed surface `u`.

## Main results

* `BareCurves.isCurveValueIn_surfaceTerm`: the relations at the nodes.
* `BareCurves.IsClosedSeries.eq_hahnMapRingHom`: the value of the terms of the closed curves.

This file contains definitions for lemmas only.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount
open QuasiRFactorisation (coeff_hahnMapRingHom hahnMapRingHom)
open scoped ContDiff LaurentPolynomial LaurentSeries

noncomputable section

namespace BareCurves

/-- Diffeomorphic surfaces have the same sign. -/
theorem IsOrientedDiffeo.finprod_closedSign_eq {S S' : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [BorderedRiemannSurface S'] {e : S → S'}
    (he : IsOrientedDiffeo e) : ∏ᶠ K : ConnectedComponents S, closedSign (Quotient.out K) =
      ∏ᶠ K : ConnectedComponents S', closedSign (Quotient.out K) := by
  have hb := he.isChange.mem_boundary_iff
  obtain ⟨⟨Φ, rfl⟩, -⟩ := he
  have h1 : range Φ.toHomeomorph.continuous.connectedComponentsMap = univ :=
    eq_univ_of_forall fun K => by
      obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe K
      exact ⟨.mk (Φ.symm q), congrArg ConnectedComponents.mk (Φ.apply_symm_apply q)⟩
  rw [← finprod_mem_range_closedSign Φ.toHomeomorph.isClosedEmbedding Φ.toHomeomorph.isOpenMap
    fun p => hb p (notMem_empty p), h1, finprod_mem_univ]

variable {X : Type} [TopologicalSpace X] {L : Set X}

/-- The term `± z ^ (-χ)` of a closed surface with the Euler characteristic `χ`, if `χ ≤ N`.  The
sign is the product of the signs `(-1) ^ (g - 1)` of the components. -/
def surfaceTerm (N : ℤ) (u : BareMap L) : ℚ⸨X⸩ :=
  if N < eulerCharacteristic u.carrier then 0 else
    (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K)) •
      HahnSeries.single (-eulerCharacteristic u.carrier) 1

theorem coeff_surfaceTerm (N : ℤ) (u : BareMap L) {m : ℤ}
    (hm : m < -eulerCharacteristic u.carrier) : (surfaceTerm N u).coeff m = 0 := by
  rw [surfaceTerm]
  split_ifs
  · rfl
  · rcases Int.units_eq_one_or (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K))
      with h | h <;> simp [h, HahnSeries.coeff_single_of_ne hm.ne]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **The terms of closed surfaces** satisfy the relations at the nodes off the threefold. -/
theorem isCurveValueIn_surfaceTerm {J : ℝ → EndoField E X} {i : M → X} {U : Set X}
    (hU : Disjoint U (range i)) (N : ℤ) :
    IsCurveValueIn closes σ J i U fun q => surfaceTerm N q.2 := by
  intro E' _ _ _ X' _ _ _ M' _ _ _ o' closes' σ' J' i' φ ψ h hφ
  have hM (m : M') : False := disjoint_left.1 hU (hφ ▸ mem_range_self (i' m))
    ((h 0).comm m ▸ mem_range_self (ψ m))
  refine ⟨fun t u _ _ l _ hl _ => hl.mono fun q hq => ?_, fun _ _ _ _ _ _ ⟨_, _, _, _, _, m, _⟩ =>
    (hM m).elim, fun _ _ _ _ _ _ ⟨_, _, m, _⟩ => (hM m).elim⟩
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := id hq.2
  have h1 : eulerCharacteristic u.carrier = eulerCharacteristic q.2.1.carrier :=
    eulerCharacteristic_eq_of_homeomorph Φ.toHomeomorph
  have h2 := hq.2.finprod_closedSign_eq
  change surfaceTerm N ((h q.1).push q.2.1) = surfaceTerm N ((h t).push u)
  change (if N < eulerCharacteristic q.2.1.carrier then 0 else
    (∏ᶠ K : ConnectedComponents q.2.1.carrier, closedSign (Quotient.out K)) •
      HahnSeries.single (-eulerCharacteristic q.2.1.carrier) 1 : ℚ⸨X⸩) =
    if N < eulerCharacteristic u.carrier then 0 else
      (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K)) •
        HahnSeries.single (-eulerCharacteristic u.carrier) 1
  rw [h1, h2]

/-- The coefficients of the terms of closed surfaces. -/
theorem C_coeff_surfaceTerm {N : ℤ} {u : BareMap L} (hu : (𝓡∂ 2).boundary u.carrier = ∅)
    (hN : eulerCharacteristic u.carrier ≤ N) (m : ℤ) :
    LaurentPolynomial.C ((surfaceTerm N u).coeff m) = closedTerm m u := by
  rw [surfaceTerm, if_neg hN.not_gt, closedTerm, if_pos hu]
  rcases Int.units_eq_one_or (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K))
    with h | h <;> rw [h] <;> rcases eq_or_ne m (-eulerCharacteristic u.carrier) with rfl | hm <;>
      simp [HahnSeries.coeff_single_of_ne, *]

variable [FiniteDimensional ℝ E] {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀} {J : EndoField E X}

/-- **The value of the terms of the closed curves** of a class, if these are the curves of the class
in the open subset `U`. -/
theorem IsClosedSeries.eq_hahnMapRingHom
    (h : IsAdmissiblePath (spinTest 𝔰) σ (fun _ => J) i) (hX : IsSmoothRetract 𝓘(ℝ, E) X)
    (hM : IsSmoothRetract (𝓡 3) (thickening F)) {U : Set X} (hU : IsOpen U) (hU0 : U.Nonempty)
    (hU' : IsCompact (closure U)) (hi : Disjoint U (range i)) {a : ℝ}
    (hcurves : ∃ K ⊆ U, IsCompact K ∧ ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J) →
      (∀ p, u.toFun p ∈ closure U) → area u σ = a → ∀ p, u.toFun p ∈ K)
    {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}
    (hA : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      ∀ A', HasClass (range i) u.toFun A' → (area u σ = a ↔ A' = A))
    {v : ∀ m : thickening F, TangentSpace (𝓡 3) m} (C : FourChain J i (thickeningOrientation F) v)
    (hgood : ∀ n, ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) C Λ () u) {N : ℤ}
    (hmem : ∀ n : ℤ, ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
        n ≤ eulerCharacteristic u.carrier → HasClass (range i) u.toFun A →
          ((∀ p, u.toFun p ∈ U) → eulerCharacteristic u.carrier ≤ N) ∧
            ((𝓡∂ 2).boundary u.carrier = ∅ → ∀ p, u.toFun p ∈ U)) {x : Scalars}
    (hx : IsClosedSeries 𝔰 σ J A x) {y : ℚ⸨X⸩}
    (hy : IsSeriesValueIn (spinTest 𝔰) σ J i U a (surfaceTerm N) y) :
    x = hahnMapRingHom LaurentPolynomial.C y := by
  refine HahnSeries.ext (funext fun m => ?_)
  rw [coeff_hahnMapRingHom]
  obtain ⟨n, hn, hm⟩ := ((hy (m + 1)).and (eventually_le_atBot (-m))).exists
  obtain ⟨X', _, _, _, M', _, _, _, o', closes', σ', J', i', φ, ψ, hφ, hp⟩ :=
    exists_isOpenPart_of_isOpen h hU
  let π : ℚ⸨X⸩ →+ ℚ[T;T⁻¹] :=
    ((LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]) : ℚ →+ ℚ[T;T⁻¹]).comp (HahnSeries.coeff.addMonoidHom m)
  have hπ {s : ℚ⸨X⸩} (hs : s.coeff m = 0) : π s = 0 :=
    (congrArg LaurentPolynomial.C hs).trans (map_zero _)
  have h1 : seriesTail (m + 1) ≤ LinearMap.ker π.toRatLinearMap := fun s hs =>
    hπ (hs m (lt_add_one m))
  have h2 : m ∈ Iio (1 - n) := by
    rw [mem_Iio]
    omega
  have h3 : IsValue (spinTest 𝔰) {A} n σ J (closedTerm m) (x.coeff m) := by
    simpa only [LinearMap.proj_apply] using
      (hx n).map (LinearMap.proj (R := ℚ) (φ := fun _ => ℚ[T;T⁻¹]) ⟨m, h2⟩)
  obtain ⟨ε, hε, h4⟩ := hmem n
  have h5 : IsValueIn (spinTest 𝔰) σ J i U a n (fun u => π (surfaceTerm N u)) (x.coeff m) :=
    IsValue.isValueIn (g := fun u => π (surfaceTerm N u)) h hX hM hU hU0 hU' hcurves hA C (hgood n)
      (IsCurveValueIn.map (T := fun q => surfaceTerm N q.2) (isCurveValueIn_surfaceTerm hi N) π)
      (fun u hu => hπ (coeff_surfaceTerm N u (by omega)))
      ⟨ε, hε, fun u J' h5 h6 h7 h8 _ _ _ => ⟨fun hu => (C_coeff_surfaceTerm
        (eq_empty_of_forall_notMem fun p hp => disjoint_left.1 hi (hu p) (u.mapsTo_boundary hp))
          ((h4 u J' h5 h6 h7 h8).1 hu) m).symm,
        fun hu => (h4 u J' h5 h6 h7 h8).2 (by_contra fun h9 => hu (if_neg h9))⟩⟩ h3
  exact (h5 (hp 0) hφ).unique
    ((hn (hp 0) hφ).map ((seriesTail (m + 1)).liftQ π.toRatLinearMap h1))

end BareCurves
