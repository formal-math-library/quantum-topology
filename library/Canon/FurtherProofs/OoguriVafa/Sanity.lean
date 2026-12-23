/-
Tests of the skein-valued count of the curves with boundary on a Lagrangian.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count.Sanity
import Canon.Lemmas.FurtherProofs.OoguriVafa.ToricCount
import Canon.Lemmas.FurtherProofs.SkeinCount.BareSum
import Canon.FurtherProofs.OoguriVafa
import Canon.Lemmas.FurtherProofs.OoguriVafa.FixedPerturbation
import Canon.Lemmas.FurtherProofs.SkeinCount.CompletedSeries

/-!
# Tests of the skein-valued count of the curves with boundary on a Lagrangian

* `planeDisc_mem_curves_iff`: the unit disc counts for its own class only.
* `sum_planeDisc_mem_curves_iff`: two unit discs are one curve, which counts for twice this class.
* `sum_notMem_curves`: curves with a closed component do not count.
* `IsOpenCurveCount.unique`: there is at most one count.
* `isOpenCurveCount_of_exact`: for an exact Lagrangian the count is the empty link.
* `isOpenCurveCount_flat_iff`: so it is for `ℝ³` in `ℂ³`.
* `eq_of_isOpenCurveCount_torus`: for a toric brane in `ℂ³` the disc counts.
* `Supplements.IsOpenCurveCount.setting`: a count lives in six dimensions, on a Lagrangian.
* `Supplements.IsOpenCurveCount.exists_sum`: it is the sum over the solutions of a perturbation.
-/

namespace FurtherProofs.OoguriVafa

noncomputable section

open AlgebraicTopology JHolomorphic Manifold Set SkeinCount
open scoped ContDiff

/-- **The unit disc** counts for its own class only. -/
theorem planeDisc_mem_curves_iff {A : relativeHomology ℤ (univ : Set ℂ) {0}ᶜ (subset_univ _) 2} :
    planeDisc ∈ IsOpenCurveCount.curves A ↔ A = discClass {0}ᶜ fun z => z :=
  ⟨fun h => hasClass_planeDisc_iff.1 h.2, fun h =>
    ⟨planeDisc_mem_reduced, hasClass_planeDisc_iff.2 h⟩⟩

/-- **Two unit discs** are one curve, which counts for twice the class of the disc. -/
theorem sum_planeDisc_mem_curves_iff
    {A : relativeHomology ℤ (univ : Set ℂ) {0}ᶜ (subset_univ _) 2} :
    planeDisc.sum planeDisc ∈ IsOpenCurveCount.curves A ↔
      A = (2 : ℤ) • discClass {0}ᶜ fun z => z := by
  have h := (hasClass_planeDisc_iff.2 rfl).sumElim (hasClass_planeDisc_iff.2 rfl)
  rw [← two_zsmul] at h
  refine ⟨fun hA => (existsUnique_hasClass (planeDisc.sum planeDisc).continuous_toFun
    (planeDisc.sum planeDisc).mapsTo_boundary).unique hA.2 h, fun hA => ⟨?_, hA ▸ h⟩⟩
  have hb := ModelWithCorners.boundary_disjointUnion (I := 𝓡∂ 2) (M := planeDisc.carrier)
    (M' := planeDisc.carrier)
  rintro (p | p) <;> obtain ⟨q, hq, h⟩ := planeDisc_mem_reduced p
  · exact ⟨.inl q, continuous_inl.image_connectedComponent_subset p ⟨q, hq, rfl⟩,
      hb.ge (.inl ⟨q, h, rfl⟩)⟩
  · exact ⟨.inr q, continuous_inr.image_connectedComponent_subset p ⟨q, hq, rfl⟩,
      hb.ge (.inr ⟨q, h, rfl⟩)⟩

/-- **Curves with a closed component** `v` do not count. -/
theorem sum_notMem_curves {X : Type} [TopologicalSpace X] {L : Set X}
    {A : relativeHomology ℤ (univ : Set X) L (subset_univ _) 2} {u v : BareMap L}
    [Nonempty v.carrier] (hv : (𝓡∂ 2).boundary v.carrier = ∅) :
    u.sum v ∉ IsOpenCurveCount.curves A := fun h => by
  obtain ⟨q, hq, hb⟩ := h.1 (.inr (Classical.arbitrary v.carrier))
  obtain ⟨p, rfl⟩ := isClopen_range_inr.connectedComponent_subset ⟨_, rfl⟩ hq
  obtain ⟨_, -, h⟩ | ⟨r, hr, -⟩ := ModelWithCorners.boundary_disjointUnion.le hb
  exacts [Sum.inl_ne_inr h, hv.le hr]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {σ : SymplecticForm 𝓘(ℝ, E) X} {hJ : IsAlmostComplexStructure J}
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {y y' : CountSkein F}

/-- **There is at most one count** in the completed skein. -/
theorem IsOpenCurveCount.unique (h : IsOpenCurveCount B σ hJ A y)
    (h' : IsOpenCurveCount B σ hJ A y') : CompletedSkein.of y = CompletedSkein.of y' :=
  IsCount.unique h h'

open Classical in
/-- **The count of an exact Lagrangian is the empty link**, for the class zero. -/
theorem isOpenCurveCount_of_exact {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : IsSmoothForm 𝓘(ℝ, E) θ) (hσ : σ.toFun = Manifold.extDeriv 𝓘(ℝ, E) θ)
    (hL : VanishesOn θ (range i)) (hM : IsMaslovZero σ J i)
    (hc : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) :
    IsOpenCurveCount B σ hJ A (if A = 0 then linkClass (Homfly.ClosedLink.empty F) else 0) := by
  have h0 : ∀ u : BareMap (range i), IsEmpty u.carrier → HasClass (range i) u.toFun 0 :=
    fun u _ => hasClass_zero u.continuous_toFun fun p => isEmptyElim p
  split_ifs with hA
  · exact isCount_of_exact hθ hσ hL hM hc (fun u h => hA ▸ h.2) (u₀ := BareMap.empty _)
      ⟨fun p => isEmptyElim p, hA ▸ h0 _ inferInstance⟩
  · refine isCount_zero_of_exact hθ hσ hL hM hc (fun u h => h.2) fun u h => ?_
    by_contra hu
    exact hA ((existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary).unique h.2
      (h0 u (not_nonempty_iff.1 hu)))

open SkeinsOnBranes.Flat Classical in
/-- **The count of `ℝ³` in `ℂ³` is the empty link.** -/
theorem isOpenCurveCount_flat_iff {p₀ : OrientedFrameBundle (thickeningOrientation univ)}
    {𝔰 : SpinStructureB _ p₀} {B : Brane complexStructure space 𝔰}
    {A : relativeHomology ℤ univ (range (space : thickening univ → _)) (subset_univ _) 2}
    {y : CountSkein univ} :
    IsOpenCurveCount B symplectic isAlmostComplexStructure A y ↔ CompletedSkein.of y =
      CompletedSkein.of (if A = 0 then linkClass (Homfly.ClosedLink.empty univ) else 0) := by
  have h := isOpenCurveCount_of_exact (B := B) (hJ := isAlmostComplexStructure) (A := A)
    FlatPair.isSmoothForm_liouville FlatPair.extDeriv_liouville FlatPair.vanishesOn_range_space
    FlatPair.isMaslovZero_space fun _ => FlatPair.form_mulI
  exact ⟨fun hy => hy.unique h, fun hy => by rwa [IsOpenCurveCount, hy]⟩

open ToricDisc in
/-- **The count of a toric brane in `ℂ³`.**  With the spin structure `𝔰` and the four-chain of `B`,
the disc counts with `z⁻¹` times its boundary for its class `A`, and nothing counts for `-A`.  That
there is a count for `A` is the theorem of invariance. -/
theorem eq_of_isOpenCurveCount_torus (p₀ : OrientedFrameBundle (thickeningOrientation punctured))
    {A : relativeHomology ℤ (univ : Set (ℂ × ℂ × ℂ)) (range torus) (subset_univ _) 2}
    (hA : planeClass A = discClass {0}ᶜ fun z => z) :
    ∃ (𝔰 : SpinStructureB _ p₀) (B : Brane (acs 0) torus 𝔰),
      IsOpenCurveCount B symplectic (isAlmostComplexStructure_acs 0) (-A) 0 ∧
        ∀ y, IsOpenCurveCount B symplectic (isAlmostComplexStructure_acs 0) A y →
          CompletedSkein.of y =
            CompletedSkein.of ((HahnSeries.single (-1) 1 : Scalars) • linkClass core) := by
  obtain ⟨𝔰, h⟩ := exists_hasTerm_toricDisc p₀
  obtain ⟨D, -, hD⟩ := h 0
  refine ⟨𝔰, .ofChain 𝔰 D, isCount_zero_of_planeClass_neg _ (fun u h => h.2) neg_one_lt_zero
    (by rw [map_neg, hA, neg_one_zsmul]), fun y hy => ?_⟩
  have h0 : bentBranches one_pos (fun _ => 0) = .copies (range torus)
      (isAlmostComplexStructure_acs 0) isTamed_acs_zero one_pos := by
    simp only [bentBranches, Perturbation.copies, Perturbation.ofBranches, bent_zero]
  obtain ⟨A', hA', -⟩ := existsUnique_hasClass bareDisc.continuous_toFun bareDisc.mapsTo_boundary
  obtain rfl : A' = A := bijective_planeClass.1 ((planeClass_of_bareDisc hA').trans hA.symm)
  refine (eq_of_isCount_toricDisc (S := IsOpenCurveCount.curves A')
    (h0 ▸ hD one_pos (fun _ => 0) ⟨0, rfl⟩) ⟨planeDisc_mem_reduced, hA'⟩ hy).trans ?_
  simp

end

end FurtherProofs.OoguriVafa

namespace Supplements.IsOpenCurveCount

open AlgebraicTopology FurtherProofs.OoguriVafa Set _root_.SkeinCount
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {σ : SymplecticForm 𝓘(ℝ, E) X} {hJ : IsAlmostComplexStructure J}
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {y : CountSkein F}

/-- **The setting of a count.** The symplectic manifold has six dimensions, its form tames the
almost complex structure, and the curves end on a Lagrangian submanifold. -/
theorem setting (h : IsOpenCurveCount B σ hJ A y) :
    Module.finrank ℝ E = 6 ∧ σ.IsTamed J ∧
      ∃ τ : SymplecticForm 𝓘(ℝ, E) X, τ.IsTamed J ∧ τ.IsLagrangianEmbedding (𝓡 3) i :=
  ⟨finrank_eq_six_of_brane B, isTamed_of_isCount h, exists_isLagrangianEmbedding_of_brane B⟩

/-- **The count is a sum over the solutions of one perturbation**, as in the source: those of the
class `A` without closed components, up to isomorphism. There are finitely many of a given Euler
characteristic, so the sum is taken up to a high power of `z`. -/
theorem exists_sum (h : IsOpenCurveCount B σ hJ A y) (n : ℤ) :
    ∃ (Λ : Perturbation σ J (range i)) (m : ℕ) (u : Fin m → BareMap (range i))
      (t : Fin m → CountSkein F),
      IsListOf {v ∈ IsOpenCurveCount.curves A | (∃ k, v.IsHolomorphic (Λ.branch v k)) ∧
        n ≤ eulerCharacteristic v.carrier} u ∧
      (∀ k, HasTerm B Λ (u k) hJ (t k)) ∧ y - ∑ k, t k ∈ orderSubgroup F (1 - n) := by
  obtain ⟨_, -, h₁, h₂⟩ := exists_sum_sub_mem_orderSubgroup h n
  obtain ⟨Λ, hr, hΛ⟩ := (h₁.and_eventually h₂).exists
  exact ⟨Λ, hΛ hr⟩

end Supplements.IsOpenCurveCount
