/-
Tests of the count of the closed curves.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count.Sanity
import Canon.Lemmas.FurtherProofs.OoguriVafa.ClosedCount
import Canon.Lemmas.FurtherProofs.OoguriVafa.ToricClass
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.Count

/-!
# Tests of the count of the closed curves

* `term_eq`: a curve of genus `g` and weight `w` contributes `(-1) ^ (g - 1) w z ^ (2 * g - 2)`.
* `existsUnique_isClosedCount_of_exact`: in an exact symplectic manifold only the empty curve is
  closed.
* `isClosedCount_flat_iff`: so the count for `ℝ³` in `ℂ³` is `1`.
* `exists_isClosedCount_toricDisc`: a disc on a toric brane in `ℂ³` does not count.
* `coeff_isClosedCount_sphere`: the sphere in the resolved conifold counts as `-z⁻²`.
-/

namespace FurtherProofs.OoguriVafa

noncomputable section

open AlgebraicTopology Filter Manifold Set SkeinCount
open scoped ContDiff LaurentPolynomial LaurentSeries

/-- **A closed curve** of genus `g` and the weight `w` contributes
`(-1) ^ (g - 1) w z ^ (2 * g - 2)`. -/
theorem term_eq {X : Type} [TopologicalSpace X] {L : Set X} {u : BareMap L}
    (hu : (𝓡∂ 2).boundary u.carrier = ∅) {g : ℕ} (hg : eulerCharacteristic u.carrier = 2 - 2 * g)
    (w : ℚ) : IsClosedCount.term u w =
      HahnSeries.single (2 * g - 2 : ℤ) (LaurentPolynomial.C ((-1) ^ (g + 1) * w)) := by
  rw [IsClosedCount.term, closedSign_of_boundary_eq_empty hu, hg, neg_sub,
    show (2 - 2 * (g : ℤ)) / 2 = (g + 1 : ℕ) - 2 * g by omega, zpow_sub, zpow_natCast, zpow_mul]
  obtain h | h := (g + 1).even_or_odd <;> simp [h.neg_one_pow]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {σ : SymplecticForm 𝓘(ℝ, E) X} {hJ : IsAlmostComplexStructure J}
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}

open Classical in
/-- **In an exact symplectic manifold only the empty curve is closed.** So the count is `1` for the
class zero, and `0` for the others. -/
theorem existsUnique_isClosedCount_of_exact
    {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm 𝓘(ℝ, E) θ)
    (hσ : σ.toFun = Manifold.extDeriv 𝓘(ℝ, E) θ) (hM : IsMaslovZero σ J i)
    (hc : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w])
    (hr : ∀ n, ∃ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass A) n)
    (y : ℚ[T;T⁻¹]⸨X⸩) : IsClosedCount B σ hJ A y ↔ y = if A = 0 then 1 else 0 := by
  suffices h : IsClosedCount B σ hJ A (if A = 0 then 1 else 0) from
    ⟨fun hy => hy.unique h, fun hy => hy ▸ h⟩
  refine ⟨hM, fun n => ⟨hr n, hasBasis_smallPerturbations.eventually_iff.2
    ⟨1 / 2, one_half_pos, fun Λ hΛ _ => ?_⟩⟩⟩
  -- closed solutions are empty
  have h0 {u : BareMap (range i)} (hu : u ∈ solutions Λ
      {u ∈ ofClass A | (𝓡∂ 2).boundary u.carrier = ∅} n) : IsEmpty u.carrier := by
    obtain ⟨⟨-, hb⟩, ⟨_, ⟨k, hk⟩, -⟩, -⟩ := hu
    let v : BareMap (∅ : Set X) :=
      { u with mapsTo_boundary := fun p hp => absurd (hb ▸ hp : p ∈ (∅ : Set u.carrier)) id }
    exact SkeinCount.isEmpty_of_isHolomorphic (u := v) hθ hσ (fun _ h => h.self_of_nhds.elim) hJ
      hM.1 hc (by norm_num) (hΛ u k) hk
  have hA {u : BareMap (range i)} (hu : IsEmpty u.carrier) : u ∈ ofClass A ↔ A = 0 := by
    have h1 : HasClass (range i) u.toFun 0 := hasClass_zero u.continuous_toFun fun p => hu.elim p
    exact ⟨fun h => (existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary).unique h h1,
      fun h => h ▸ h1⟩
  obtain ⟨η, hη, hi⟩ := B.chain.isFourChain.exists_isLagrangianEmbedding
  by_cases hn : A = 0 ∧ n ≤ 0
  · have he : IsEmpty (BareMap.empty (range i)).carrier := inferInstance
    refine ⟨1, fun _ => .empty _, fun _ => 1, ⟨fun _ => ⟨⟨(hA he).2 hn.1, ?_⟩,
      ⟨A, ⟨⟨0, Λ.number_pos⟩, isHolomorphic_of_isEmpty _⟩, (hA he).2 hn.1⟩,
        hn.2.trans_eq eulerCharacteristic_of_isEmpty.symm⟩, fun v hv => ?_⟩,
      fun _ => (hasWeight_iff_of_isEmpty hJ hη hi).2 rfl, fun N _ => ?_⟩
    · exact eq_empty_of_forall_notMem fun p => he.elim p
    · have := h0 hv
      exact ⟨0, BareMap.isIsomorphic_of_isEmpty, fun k _ => Subsingleton.elim k 0⟩
    · rw [if_pos hn.1, Fin.sum_univ_one, IsClosedCount.term,
        closedSign_of_mem_reduced fun p => he.elim p, one_smul, eulerCharacteristic_of_isEmpty]
      simp
  · refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun k => k.elim0, fun v hv => ?_⟩, fun k => k.elim0,
      fun N hN => ?_⟩
    · have := h0 hv
      exact (hn ⟨(hA this).1 hv.1.1, hv.2.2.trans_eq eulerCharacteristic_of_isEmpty⟩).elim
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      split_ifs with h
      · have : N < 0 := by
          have : 0 < n := not_le.1 fun h' => hn ⟨h, h'⟩
          omega
        rw [HahnSeries.coeff_one, if_neg this.ne, HahnSeries.coeff_zero]
      · rfl

open SkeinsOnBranes.Flat Classical in
/-- **The count for `ℝ³` in `ℂ³`** is that of the empty curve. -/
theorem isClosedCount_flat_iff {p₀ : OrientedFrameBundle (thickeningOrientation univ)}
    {𝔰 : SpinStructureB _ p₀} {B : Brane complexStructure space 𝔰}
    {A : relativeHomology ℤ univ (range (space : thickening univ → _)) (subset_univ _) 2}
    {y : ℚ[T;T⁻¹]⸨X⸩} :
    IsClosedCount B symplectic isAlmostComplexStructure A y ↔ y = if A = 0 then 1 else 0 :=
  existsUnique_isClosedCount_of_exact FlatPair.isSmoothForm_liouville FlatPair.extDeriv_liouville
    FlatPair.isMaslovZero_space (fun _ => FlatPair.form_mulI)
    (frequently_isRegular_of_exact FlatPair.isSmoothForm_liouville FlatPair.extDeriv_liouville
      FlatPair.vanishesOn_range_space FlatPair.isMaslovZero_space fun _ => FlatPair.form_mulI) y

section ToricDisc

open SkeinCount.ToricDisc SkeinsOnBranes

/-- **A disc on a toric brane** in `ℂ³` has a boundary.  So in its class there is nothing to count
here. -/
theorem exists_isClosedCount_toricDisc
    (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) :
    ∃ (𝔰 : SpinStructureB _ p₀) (B : Brane (acs 0) torus 𝔰), ∀ A, bareDisc ∈ ofClass A → ∀ y,
      IsClosedCount B symplectic (isAlmostComplexStructure_acs 0) A y ↔ y = 0 := by
  obtain ⟨𝔰, h⟩ := exists_hasTerm_copies p₀
  obtain ⟨B, -, hB⟩ := h 0
  refine ⟨𝔰, B, fun A hA y => ?_⟩
  have h0 : A ≠ 0 := fun h => by
    have h1 := planeClass_of_bareDisc (h ▸ hA : HasClass _ _ _)
    rw [map_zero] at h1
    exact one_ne_zero (bijective_zsmul_discClass.1
      ((one_smul ℤ _).trans (h1.symm.trans (zero_smul ℤ _).symm)))
  -- the primitive `½ ∑ (x dy - y dx)` of the standard form
  let θ : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ := (1 / 2 : ℝ) • form.curryLeft
  have hθ : symplectic.toFun = Manifold.extDeriv 𝓘(ℝ, ℂ × ℂ × ℂ) (M := ℂ × ℂ × ℂ) θ := by
    rw [extDeriv_self]
    funext z
    show form = _root_.extDeriv θ z
    rw [_root_.extDeriv, θ.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_smul,
      ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    norm_num
  rw [existsUnique_isClosedCount_of_exact ((isSmoothForm_self_iff _).2 θ.contDiff) hθ
    isMaslovZero_torus symplectic_acs_zero (fun n => frequently_of_apply_copies
      (isRegular_toricDisc (hB one_pos) hA n)), if_neg h0]

end ToricDisc

section Sphere

open ConifoldTransition
open ConifoldTransition.ResolvedConifoldTest (coneForm)

/-- **A sphere** counts as `-z⁻²`: this is the first term of the count in the class of the zero
section of the resolved conifold, for the Lagrangian of any knot. -/
theorem coeff_isClosedCount_sphere {e : X → Coord} {κ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hX : IsResolvedConifold (fun x => coneForm + c₀ • κ x) e σ)
    (h : IsComplexConifold e J) {γ w : ℝ → EuclideanSpace ℝ (Fin 4)}
    {i : thickening Homfly.Annulus.region → X}
    (hi : ∀ c ∈ Ioc 0 c₀, IsKnotLagrangian (fun x => coneForm + c • κ x) γ w (e ∘ i))
    {p₀ : OrientedFrameBundle (thickeningOrientation Homfly.Annulus.region)}
    {𝔰 : SpinStructureB _ p₀} (B : Brane J i 𝔰)
    {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
    (hd : IsDegree e i d) {A} (hA : d A = (0, 2)) {y : ℚ[T;T⁻¹]⸨X⸩}
    (hy : IsClosedCount B σ h.toIsAlmostComplexStructure A y) {N : ℤ} (hN : N < -1) :
    y.coeff N = if N = -2 then -1 else 0 := by
  obtain ⟨ε, hε, h1⟩ := hy.exists_forall_coeff_eq 2
  obtain ⟨Λ, v, n, hΛ, hreg, hv, -, hb, hχ, hn⟩ := exists_isListOf_sphere hc₀ hX h hi B hd hε
  have hS : {u : BareMap (range i) | ∃ A, HasClass (range i) u.toFun A ∧ d A = (0, 2)} =
      ofClass A := by
    ext u
    exact ⟨fun ⟨A', hu, hA'⟩ => hd.injective (hA'.trans hA.symm) ▸ hu, fun hu => ⟨A, hu, hA⟩⟩
  rw [hS] at hreg hv
  -- the sphere has the weight `1`
  obtain ⟨hm, hinj, ht, w, D, hw, -⟩ := id hn
  have h2 := congrArg (Homfly.planeValue 1 framingVar⁻¹ isUnit_rootVar_sub_inv)
    (hn.unique ⟨hm, hinj, ht, w, _, hw, isBoundaryLink_of_boundary_eq_empty hb, rfl⟩)
  rw [map_smul, map_smul, Homfly.planeValue_empty, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hχ,
    ← LaurentPolynomial.single_eq_C_mul_T] at h2
  obtain rfl : 1 = w := ((AddMonoidAlgebra.single_inj.1 (HahnSeries.single_injective _ h2)
    ).resolve_right fun h => one_ne_zero h.1).2
  rw [h1 Λ hΛ hreg v ⟨fun k => ⟨⟨(hv.1 k).1, hb⟩, (hv.1 k).2⟩,
    fun u hu => hv.2 u ⟨hu.1.1, hu.2⟩⟩ 1 hw N hN, term_eq hb (g := 0) (by simp [hχ])]
  split_ifs with hN2 <;> simp [hN2]

end Sphere

end

end FurtherProofs.OoguriVafa
