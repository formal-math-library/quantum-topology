/-
Tests of the skein-valued count of all curves.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count.Sanity
import Canon.Lemmas.FurtherProofs.OoguriVafa.ToricCount
import Canon.Lemmas.FurtherProofs.OoguriVafa.TotalCount
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.Count

/-!
# Tests of the skein-valued count of all curves

* `closedSign_eq`: the sign of a connected closed curve of genus `g` is `(-1) ^ (g - 1)`.
* `closedSign_eq_one`: the sign of a curve without closed components is `1`.
* `IsTotalCount.unique`: there is at most one count.
* `isTotalCount_of_exact`: for an exact Lagrangian the count is the empty link.
* `isTotalCount_flat_iff`: so it is for `ℝ³` in `ℂ³`.
* `eq_of_isTotalCount_torus`: for a toric brane in `ℂ³` the disc counts.
* `exists_of_isTotalCount_sphere`: in the resolved conifold the zero section counts with `-z⁻²`.
-/

namespace FurtherProofs.OoguriVafa

noncomputable section

open AlgebraicTopology ConifoldTransition JHolomorphic Manifold Set SkeinCount
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open scoped ContDiff LaurentPolynomial LaurentSeries

/-- **The sign of a closed curve** of genus `g` is `(-1) ^ (g - 1)`. -/
theorem closedSign_eq {X : Type} [TopologicalSpace X] {L : Set X} {u : BareMap L}
    [ConnectedSpace u.carrier] (hu : (𝓡∂ 2).boundary u.carrier = ∅) {g : ℕ}
    (hg : eulerCharacteristic u.carrier = 2 - 2 * g) :
    IsTotalCount.closedSign u = (-1) ^ ((g : ℤ) - 1) := by
  rw [closedSign_of_boundary_eq_empty hu, hg, show (2 - 2 * (g : ℤ)) / 2 = -(g - 1) by omega,
    zpow_neg, ← inv_zpow, inv_neg_one]

/-- **The sign of a curve without closed components** is `1`. -/
theorem closedSign_eq_one {X : Type} [TopologicalSpace X] {L : Set X} {u : BareMap L}
    (hu : u ∈ BareMap.reduced L) : IsTotalCount.closedSign u = 1 :=
  closedSign_of_mem_reduced hu

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

section General

variable {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {σ : SymplecticForm 𝓘(ℝ, E) X} {hJ : IsAlmostComplexStructure J}
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {y y' : CountSkein F}

/-- **There is at most one count** in the completed skein. -/
theorem IsTotalCount.unique (h : IsTotalCount B σ hJ A y) (h' : IsTotalCount B σ hJ A y') :
    CompletedSkein.of y = CompletedSkein.of y' := by
  refine Subtype.ext (funext fun N => ?_)
  obtain ⟨n, rfl⟩ : ∃ n, N = 1 - n := ⟨1 - N, by omega⟩
  obtain ⟨Λ, hΛ, h1, h2⟩ := ((h.2 n).1.and_eventually ((h.2 n).2.and (h'.2 n).2)).exists
  obtain ⟨m, u, t, hu, ht, h1⟩ := h1 hΛ
  obtain ⟨m', u', t', hu', ht', h2⟩ := h2 hΛ
  refine QuotientAddGroup.eq_iff_sub_mem.2 ?_
  rw [sum_closedSign_smul_eq hu ht hu' ht'] at h1
  have h3 := sub_mem h1 h2
  rwa [sub_sub_sub_cancel_right] at h3

open Classical in
/-- **The count of an exact Lagrangian is the empty link**, for the class zero. -/
theorem isTotalCount_of_exact {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : IsSmoothForm 𝓘(ℝ, E) θ) (hσ : σ.toFun = Manifold.extDeriv 𝓘(ℝ, E) θ)
    (hL : VanishesOn θ (range i)) (hM : IsMaslovZero σ J i)
    (hc : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) :
    IsTotalCount B σ hJ A (if A = 0 then linkClass (Homfly.ClosedLink.empty F) else 0) := by
  have hempty (n : ℤ) : ∀ᶠ Λ in smallPerturbations σ J (range i),
      ∀ u ∈ solutions Λ (ofClass A) n, IsEmpty u.carrier :=
    hasBasis_smallPerturbations.eventually_iff.2 ⟨1 / 2, one_half_pos, fun Λ hΛ u hu =>
      isEmpty_of_mem_solutions hθ hσ hL hM hc hJ hΛ hu⟩
  have h0 : HasClass (range i) (BareMap.empty (range i)).toFun 0 :=
    hasClass_zero (BareMap.empty _).continuous_toFun fun p => isEmptyElim p
  split_ifs with hA
  · subst hA
    exact (isTotalCount_iff_isCount h0 fun n => (hempty n).mono fun Λ h u hu =>
      closedSign_of_mem_reduced fun p => (h u hu).elim p).2
        (isCount_of_exact hθ hσ hL hM hc Subset.rfl h0)
  · refine ⟨hM, fun n => ⟨frequently_isRegular_of_exact hθ hσ hL hM hc n,
      (hempty n).mono fun Λ h _ => ⟨0, Fin.elim0, Fin.elim0, ⟨fun k => k.elim0, fun v hv => ?_⟩,
        fun k => k.elim0, by simp [zero_mem]⟩⟩⟩
    have := h v hv
    exact (hA ((existsUnique_hasClass v.continuous_toFun v.mapsTo_boundary).unique hv.1
      (hasClass_zero v.continuous_toFun fun p => isEmptyElim p))).elim

end General

open SkeinsOnBranes.Flat Classical in
/-- **The count of `ℝ³` in `ℂ³` is the empty link.** -/
theorem isTotalCount_flat_iff {p₀ : OrientedFrameBundle (thickeningOrientation univ)}
    {𝔰 : SpinStructureB _ p₀} {B : Brane complexStructure space 𝔰}
    {A : relativeHomology ℤ univ (range (space : thickening univ → _)) (subset_univ _) 2}
    {y : CountSkein univ} :
    IsTotalCount B symplectic isAlmostComplexStructure A y ↔ CompletedSkein.of y =
      CompletedSkein.of (if A = 0 then linkClass (Homfly.ClosedLink.empty univ) else 0) := by
  have h := isTotalCount_of_exact (B := B) (hJ := isAlmostComplexStructure) (A := A)
    FlatPair.isSmoothForm_liouville FlatPair.extDeriv_liouville FlatPair.vanishesOn_range_space
    FlatPair.isMaslovZero_space fun _ => FlatPair.form_mulI
  refine ⟨fun hy => hy.unique h, fun hy => ⟨h.1, fun n => ⟨(h.2 n).1, ?_⟩⟩⟩
  filter_upwards [(h.2 n).2] with Λ hΛ hreg
  obtain ⟨m, u, t, hu, ht, h1⟩ := hΛ hreg
  refine ⟨m, u, t, hu, ht, ?_⟩
  have h2 := add_mem (QuotientAddGroup.eq_iff_sub_mem.1 (congrFun (congrArg Subtype.val hy) _)) h1
  rwa [sub_add_sub_cancel] at h2

open ToricDisc Canon.Models.CayleyDisc in
/-- **The count of a toric brane in `ℂ³`.**  With the spin structure `𝔰` and the four-chain of `B`,
the disc counts with `z⁻¹` times its boundary for its class `A`. -/
theorem eq_of_isTotalCount_torus (p₀ : OrientedFrameBundle (thickeningOrientation punctured))
    {A : relativeHomology ℤ (univ : Set (ℂ × ℂ × ℂ)) (range torus) (subset_univ _) 2}
    (hA : planeClass A = discClass {0}ᶜ fun z => z) :
    ∃ (𝔰 : SpinStructureB _ p₀) (B : Brane (acs 0) torus 𝔰),
      ∀ y, IsTotalCount B symplectic (isAlmostComplexStructure_acs 0) A y →
        CompletedSkein.of y =
          CompletedSkein.of ((HahnSeries.single (-1) 1 : Scalars) • linkClass core) := by
  obtain ⟨𝔰, h⟩ := exists_hasTerm_toricDisc p₀
  obtain ⟨D, -, hD⟩ := h 0
  have h0 : bentBranches one_pos (fun _ => 0) = .copies (range torus)
      (isAlmostComplexStructure_acs 0) isTamed_acs_zero one_pos := by
    simp only [bentBranches, Perturbation.copies, Perturbation.ofBranches, bent_zero]
  obtain ⟨A', hA', -⟩ := existsUnique_hasClass bareDisc.continuous_toFun bareDisc.mapsTo_boundary
  obtain rfl : A' = A := bijective_planeClass.1 ((planeClass_of_bareDisc hA').trans hA.symm)
  have ht := h0 ▸ hD one_pos (fun _ => 0) ⟨0, rfl⟩
  refine ⟨𝔰, .ofChain 𝔰 D, fun y hy => completedSkein_ext 0 fun N => ?_⟩
  obtain ⟨ε, -, h1⟩ := hy.exists_forall_sub_mem (1 - (0 + N))
  have h2 := h1 _ (Perturbation.isSmall_copies _ _ _ _ ε) bareDisc ⟨hA', ⟨A', ⟨⟨0, one_pos⟩,
    isHolomorphic_bareDisc 0⟩, hA'⟩, (by omega : 1 - (0 + (N : ℤ)) ≤ 1).trans_eq
      eulerCharacteristic_surface.symm⟩ (fun u ⟨hu, ⟨_, ⟨_, hk⟩, _⟩, _⟩ =>
        isIsomorphic_bareDisc hk hu hA) _ ht
  rw [closedSign_of_mem_reduced (u := bareDisc) planeDisc_mem_reduced, one_smul, sub_sub_cancel] at h2
  exact QuotientAddGroup.eq_iff_sub_mem.2 (by simpa using h2)

/-- **The zero section of the resolved conifold** is a closed curve, a sphere.  It counts with
`-z⁻² aⁿ` times the empty link, where `n` is its linking number with the brane. -/
theorem exists_of_isTotalCount_sphere {e : X → Coord}
    {i : thickening Homfly.Annulus.region → X}
    {p₀ : OrientedFrameBundle (thickeningOrientation Homfly.Annulus.region)}
    {𝔰 : SpinStructureB _ p₀} {κ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    {σ : SymplecticForm 𝓘(ℝ, E) X} (hX : IsResolvedConifold (fun x => coneForm + c₀ • κ x) e σ)
    (h : IsComplexConifold e J) {γ w : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hi : ∀ c ∈ Ioc 0 c₀, IsKnotLagrangian (fun x => coneForm + c • κ x) γ w (e ∘ i))
    (B : Brane J i 𝔰) {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
    (hd : IsDegree e i d) {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}
    (hA : d A = (0, 2)) {y : CountSkein Homfly.Annulus.region}
    (hy : IsTotalCount B σ h.toIsAlmostComplexStructure A y) :
    ∃ n : ℤ, y + (HahnSeries.single (-2) (LaurentPolynomial.T n) : ℚ[T;T⁻¹]⸨X⸩) •
      linkClass (Homfly.ClosedLink.empty Homfly.Annulus.region) ∈ orderSubgroup _ (-1) := by
  obtain ⟨ε, hε, h1⟩ := hy.exists_forall_sub_mem 2
  obtain ⟨Λ, v, n, hΛ, -, hv, _, hb, hχ, ht⟩ := exists_isListOf_sphere hc₀ hX h hi B hd hε
  have hS : {u | ∃ A, HasClass (range i) u.toFun A ∧ d A = (0, 2)} = ofClass A :=
    Set.ext fun u => ⟨fun ⟨A', hu, hA'⟩ => hd.injective (hA'.trans hA.symm) ▸ hu,
      fun hu => ⟨A, hu, hA⟩⟩
  rw [hS] at hv
  have h2 := h1 Λ hΛ v (hv.1 0) (fun u hu => (hv.2 u hu).exists.choose_spec) _ ht
  rw [closedSign_eq hb (g := 0) (by simp [hχ])] at h2
  exact ⟨n, by simpa using h2⟩

end

end FurtherProofs.OoguriVafa
