/-
Parts of bare maps.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Lemmas.BareCurves.Tame
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.Integral.PullbackInterior
import Canon.Lemmas.Manifold.Integral.SumBoundary
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.UnionDiffeomorph
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass
import Canon.Lemmas.StatementNotions.CurveArea.AreaClass
import Canon.Lemmas.StatementNotions.CurveArea.EulerComponents
import Canon.Lemmas.StatementNotions.OpenModuli.BorderedSurface

/-!
# Parts of bare maps

An open and closed subset of the domain of a bare map is the domain of a bare map.

## Main definitions

* `BareCurves.part u U hU h`: the part of the bare map `u` on `U`.

## Main results

* `BareCurves.isHolomorphic_part`, `BareCurves.isTameMap_part`: parts of curves and of tame maps.
* `BareCurves.area_eq_add`, `BareCurves.area_part_le`: the areas of parts.
* `BareCurves.eulerCharacteristic_sub_le`: the Euler characteristic of a component.
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount Topology TopologicalSpace
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

attribute [local instance] StatementNotions.OpenModuli.borderedRiemannSurface_opens

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- The inclusion of an open part preserves the orientation. -/
theorem preserves_val (U : Opens S) : (BorderedRiemannSurface.orientation U).Preserves
    (BorderedRiemannSurface.orientation S) (Subtype.val : U → S) := fun p => by
  refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
  · rw [mfderiv_opens_subtype_val]
    rfl
  · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := EuclideanSpace ℝ (Fin 2))
      (ι := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) planeBasis.orientation

/-- The integral of a form is the sum of the integrals over two complementary open parts. -/
theorem integral_eq_add [CompactSpace S] {U V : Opens S} (hUV : IsCompl (U : Set S) V)
    [CompactSpace U] [CompactSpace V]
    {α : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡∂ 2) α) :
    integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) α =
      integral (𝓡∂ 2) (BorderedRiemannSurface.orientation U)
          (pullback (𝓡∂ 2) (𝓡∂ 2) Subtype.val α) +
        integral (𝓡∂ 2) (BorderedRiemannSurface.orientation V)
          (pullback (𝓡∂ 2) (𝓡∂ 2) Subtype.val α) := by
  obtain ⟨Φ, hΦ, hΦo⟩ := Orientation.exists_diffeomorph_sum_halfSpace
    (contMDiff_subtype_val (U := U) (n := ∞)) (contMDiff_subtype_val (U := V))
    Subtype.val_injective Subtype.val_injective (preserves_val U) (preserves_val V)
    (fun p hp => by rwa [ModelWithCorners.boundary_open] at hp)
    (fun p hp => by rwa [ModelWithCorners.boundary_open] at hp) (by simpa using hUV)
  rw [← integral_pullback_of_injOn_interior Φ.contMDiff Φ.surjective Φ.injective.injOn
    (o' := (BorderedRiemannSurface.orientation U).sum (BorderedRiemannSurface.orientation V))
    (fun p hp h => ?_) (fun q hq => ?_) (fun p _ => hΦo p) hα]
  · have hd := Φ.contMDiff.mdifferentiable (by simp)
    rw [integral_sum_pullback _ _ (IsSmoothForm.continuousInCharts _ (hα.pullback Φ.contMDiff)),
      ← pullback_comp hd (ContMDiff.inl.mdifferentiable one_ne_zero),
      ← pullback_comp hd (ContMDiff.inr.mdifferentiable one_ne_zero), hΦ]
    rfl
  · obtain ⟨p', hp', h'⟩ := h
    rw [Φ.injective h'] at hp'
    exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hp hp'
  · rw [ModelWithCorners.boundary_disjointUnion, ModelWithCorners.boundary_open,
      ModelWithCorners.boundary_open, hΦ]
    rcases hUV.codisjoint.top_le (mem_univ q) with h | h
    · exact ⟨.inl ⟨q, h⟩, .inl ⟨(⟨q, h⟩ : U), hq, rfl⟩, rfl⟩
    · exact ⟨.inr ⟨q, h⟩, .inr ⟨(⟨q, h⟩ : V), hq, rfl⟩, rfl⟩

end Surface

variable {X : Type} [TopologicalSpace X] {L L' : Set X}

/-- The part of the bare map `u` on an open and closed subset `U` of its domain. -/
def part (u : BareMap L) (U : Opens u.carrier) (hU : IsClosed (U : Set u.carrier))
    (h : ∀ p ∈ U, p ∈ (𝓡∂ 2).boundary u.carrier → u.toFun p ∈ L') : BareMap L' where
  carrier := U
  compactSpace := isCompact_iff_compactSpace.1 hU.isCompact
  toFun p := u.toFun p
  continuous_toFun := u.continuous_toFun.comp continuous_subtype_val
  mapsTo_boundary p hp := h p p.2 (by rwa [ModelWithCorners.boundary_open] at hp)
  isBare p := by
    obtain ⟨q, hq, hne⟩ := u.isBare p
    have h1 : connectedComponent (p : u.carrier) ⊆ U :=
      IsClopen.connectedComponent_subset ⟨hU, U.isOpen⟩ p.2
    refine ⟨⟨q, h1 hq⟩, ?_, hne⟩
    have h2 : IsPreconnected (Subtype.val ⁻¹' connectedComponent (p : u.carrier) : Set U) :=
      isPreconnected_connectedComponent.preimage_of_isOpenMap Subtype.val_injective
        U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap (by simpa using h1)
    exact h2.subset_connectedComponent mem_connectedComponent hq

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {u : BareMap L} {U : Opens u.carrier} {hU : IsClosed (U : Set u.carrier)}
  {h : ∀ p ∈ U, p ∈ (𝓡∂ 2).boundary u.carrier → u.toFun p ∈ L'}

/-- The derivative of a part is that of the map. -/
theorem mfderiv_part {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace F Y] {f : u.carrier → Y} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ f)
    (p : U) : mfderiv (𝓡∂ 2) 𝓘(ℝ, F) (fun q : U => f q) p =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, F) f p := by
  have h1 := mfderiv_comp p ((hf p).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at h1
  exact h1.trans (ContinuousLinearMap.comp_id _)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The parts of a holomorphic map are holomorphic. -/
theorem isHolomorphic_part
    {J : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hu : u.IsHolomorphic J) : (part u U hU h).IsHolomorphic fun p : U => J p := by
  refine ⟨hu.1.comp contMDiff_subtype_val, fun (p : U) => ?_⟩
  have h1 := mfderiv_part hu.1 p
  exact (DFunLike.congr_fun h1 _).trans ((hu.2 p).trans (congrArg (J p (u.toFun p))
    (DFunLike.congr_fun h1 _).symm))

/-- The parts of a tame map are tame. -/
theorem isTameMap_part {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {w : X → V} {C : ℝ} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hu : IsTameMap σ u w C) : IsTameMap σ (part u U hU h) w C := by
  have h1 (p : U) : areaDensity σ (part u U hU h) p = areaDensity σ u p :=
    congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E =>
      (show E [⋀^Fin 2]→L[ℝ] ℝ from σ.toFun (u.toFun p)).compContinuousLinearMap T
        ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)])
      (mfderiv_part hu.contMDiff p)
  have h2 (p : U) (j : Fin 2) : partialDeriv (w ∘ (part u U hU h).toFun) j p =
      partialDeriv (w ∘ u.toFun) j p :=
    DFunLike.congr_fun (mfderiv_part (hw.comp hu.contMDiff) p) _
  refine ⟨hu.contMDiff.comp contMDiff_subtype_val, fun (p : U) =>
    (hu.density_nonneg p).trans_eq (h1 p).symm, fun (p : U) => ?_⟩
  have h3 := hu.sq_norm_le p
  rwa [← h1, ← h2, ← h2] at h3

/-- The area is the sum of the areas of two complementary parts. -/
theorem area_eq_add {V : Opens u.carrier} {hV : IsClosed (V : Set u.carrier)}
    {h' : ∀ p ∈ V, p ∈ (𝓡∂ 2).boundary u.carrier → u.toFun p ∈ L'}
    (hUV : IsCompl (U : Set u.carrier) V) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (σ : SymplecticForm 𝓘(ℝ, E) X) :
    area u σ = area (part u U hU h) σ + area (part u V hV h') σ := by
  have := isCompact_iff_compactSpace.1 hU.isCompact
  have := isCompact_iff_compactSpace.1 hV.isCompact
  have h1 := integral_eq_add hUV
    ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1.pullback hu)
  have h2 : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) u.toFun := hu.mdifferentiable (by simp)
  rwa [← pullback_comp h2 (contMDiff_subtype_val (n := ∞) |>.mdifferentiable (by simp)),
    ← pullback_comp h2 (contMDiff_subtype_val (n := ∞) |>.mdifferentiable (by simp))] at h1

/-- The area of a part of a tame map is at most that of the map. -/
theorem area_part_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {w : X → V} {C : ℝ} (hu : IsTameMap σ u w C) :
    area (part u U hU h) σ ≤ area u σ := by
  let V : Opens u.carrier := ⟨(U : Set u.carrier)ᶜ, hU.isOpen_compl⟩
  have := isCompact_iff_compactSpace.1 hU.isCompact
  have : CompactSpace V := isCompact_iff_compactSpace.1 U.isOpen.isClosed_compl.isCompact
  have hσ := (StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1.pullback hu.contMDiff
  have h1 := integral_eq_add (U := U) (V := V) isCompl_compl hσ
  have h2 : 0 ≤ integral (𝓡∂ 2) (BorderedRiemannSurface.orientation V)
      (pullback (𝓡∂ 2) (𝓡∂ 2) Subtype.val (pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun)) := by
    refine integral_nonneg_of_nonneg _ (by simp) finrank_euclideanSpace_fin.symm fun p b hb =>
      FurtherProofs.OoguriVafa.apply_nonneg_of_orientation_eq ?_ b hb
    refine (hu.density_nonneg p).trans_eq (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) => (pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun p)
        ![T (EuclideanSpace.single 1 (1 : ℝ)), T (EuclideanSpace.single 0 (1 : ℝ))])
      (mfderiv_opens_subtype_val (I := 𝓡∂ 2) V p).symm |>.trans ?_)
    exact congrArg (pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun p)
      (funext fun i => by fin_cases i <;> rfl)
  have h3 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val : U → u.carrier) := contMDiff_subtype_val
  have h4 : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) u.toFun := hu.contMDiff.mdifferentiable (by simp)
  rw [← pullback_comp h4 (h3.mdifferentiable (by simp))] at h1
  exact (le_add_of_nonneg_right h2).trans_eq h1.symm

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The Euler characteristic of a component. -/
theorem eulerCharacteristic_sub_le {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] (p : S) :
    eulerCharacteristic S - 2 * Nat.card (ConnectedComponents S) ≤
      eulerCharacteristic (connectedComponent p) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have hfin : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents S)
  have key (c : ConnectedComponents S) :
      (∃ N, IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {c}) N) ∧
        eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c}) ≤ 2 := by
    have hc : IsClopen (ConnectedComponents.mk ⁻¹' {c}) :=
      (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
    have hcc : IsConnected (ConnectedComponents.mk ⁻¹' {c}) := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    let O : TopologicalSpace.Opens S := ⟨_, hc.2⟩
    have : CompactSpace O := isCompact_iff_compactSpace.1 hc.1.isCompact
    have : ConnectedSpace O := isConnected_iff_connectedSpace.1 hcc
    exact ⟨exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) O,
      StatementNotions.CurveArea.eulerCharacteristic_le_two O⟩
  choose N hN using fun c => (key c).1
  rw [eulerCharacteristic_eq_sum_components fun c =>
    (hN c).mono (Finset.le_sup (Finset.mem_univ c)), ← connectedComponents_preimage_singleton,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (p : ConnectedComponents S))]
  have h1 := (Finset.sum_le_card_nsmul (Finset.univ.erase (p : ConnectedComponents S)) _ 2
    fun c _ => (key c).2).trans (nsmul_le_nsmul_left zero_le_two (Finset.card_le_univ _))
  rw [← Nat.card_eq_fintype_card, nsmul_eq_mul] at h1
  linarith

end BareCurves
