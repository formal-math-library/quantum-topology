/-
Lemmas only: the area of a curve is determined by its class.
-/
import Canon.Lemmas.BareCurves.Tube.Basic
import Canon.Lemmas.BareCurves.Value.OpenPush
import Canon.Lemmas.FurtherProofs.SkeinCount.ClassArea

/-!
# Areas of classes

The area of a curve with boundary on a Lagrangian threefold depends on its class only.  So the
classes of curves of a given area in an open part are those of curves of this area in the whole
manifold.

## Main results

* `BareCurves.area_eq_of_hasClass`: curves of one class have one area.
* `BareCurves.IsOpenPart.exists_mem_areaClass_iff`: the classes in an open part.
-/

open AlgebraicTopology Manifold Set SingularSubdivision SkeinCount
open StatementNotions.CurveArea
open scoped ContDiff

noncomputable section

namespace BareCurves

section Class

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The integral of a closed two-form that vanishes on a submanifold over a smooth chain that is
null-homologous relative to the submanifold is zero. -/
theorem chainIntegral_eq_zero_of_relChainClass_eq_zero (hX : IsSmoothRetract 𝓘(ℝ, E) X)
    (hM : Nonempty M → IsSmoothRetract (𝓡 3) M) {i : M → X}
    (hi : IsEmbeddedSubmanifold (𝓡 3) 𝓘(ℝ, E) i)
    {τ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ} (hτ : IsSmoothForm 𝓘(ℝ, E) τ)
    (hd : Manifold.extDeriv 𝓘(ℝ, E) τ = 0) (h0 : pullback (𝓡 3) 𝓘(ℝ, E) i τ = 0)
    {c : SmoothSimplex 𝓘(ℝ, E) X 2 →₀ ℤ}
    (hc : singularChainBoundary X 2 (toSingularChain 2 c) ∈ singularChainsIn X (range i) 1)
    (hz : relChainClass (range i) 2 (toSingularChain 2 c) = 0) : chainIntegral 𝓘(ℝ, E) τ c = 0 := by
  obtain ⟨V, _, _, ι, U, r, hι, hU, hr, hmem, hrι⟩ := hX
  set j : C(M, X) := ⟨i, hi.contMDiff.continuous⟩
  have hc' : ∀ υ ∈ (sbdry X 1 (toSChain 2 c)).support, range υ ⊆ range i := by
    rw [← schainEquiv_toSingularChain, ← schainEquiv_boundary]
    exact mem_singularChainsIn_iff_range.1 hc
  have hz' : relativeClass (range i) (toSChain 2 c) = 0 := by
    simpa [schainEquiv_toSingularChain] using relativeClass_eq_zero_of_relChainClass hc hz
  rcases isEmpty_or_nonempty M with h | h
  · obtain ⟨b, e, hbe, he⟩ := (relativeClass_eq_zero_iff _ hc').1 hz'
    obtain ⟨e, rfl⟩ := exists_push_eq (i := j) hi.isEmbedding he
    have : IsEmpty C(Splx 2, M) := ⟨fun τ => h.false (τ (Classical.arbitrary _))⟩
    obtain ⟨y, hy⟩ := exists_chainBoundary_eq_of_retraction hι hU hr hmem hrι
      (w := b) (by rw [hbe, Subsingleton.elim e 0, map_zero, add_zero])
    rw [← hy, chainIntegral_chainBoundary_eq_zero_of_closed hτ hd]
  obtain ⟨W, _, _, κ, O, ρ, hκ, hO, hρ, hmem', hρκ⟩ := hM h
  exact chainIntegral_eq_zero_of_relativeClass_eq_zero hi hι hU hr hmem hrι hκ hO hρ hmem' hρκ hτ hd
    h0 hc' hz'

/-- Curves of one class have one area, also if the threefold is empty. -/
theorem area_eq_of_hasClass_of_nonempty (hX : IsSmoothRetract 𝓘(ℝ, E) X)
    (hM : Nonempty M → IsSmoothRetract (𝓡 3) M) {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    {u v : BareMap (range i)} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) {A} (h : HasClass (range i) u.toFun A)
    (h' : HasClass (range i) v.toFun A) : area u σ = area v σ := by
  obtain ⟨hσ, hdσ⟩ := isSmoothForm_and_extDeriv_eq_zero σ
  obtain ⟨c, hc, hcA, h1⟩ := exists_smoothChain_of_hasClass hu h hσ
  obtain ⟨d, hd, hdA, h2⟩ := exists_smoothChain_of_hasClass hv h' hσ
  have h0 : pullback (𝓡 3) 𝓘(ℝ, E) i σ.toFun = 0 := funext fun m =>
    ContinuousAlternatingMap.ext fun w => by
      refine (congrArg (σ.toFun (i m)) (funext fun k => ?_)).trans (hi.2.2 m (w 0) (w 1))
      fin_cases k <;> rfl
  have hcd : singularChainBoundary X 2 (toSingularChain 2 (c - d)) ∈
      singularChainsIn X (range i) 1 := by
    rw [map_sub, map_sub]
    exact sub_mem hc hd
  have h3 := chainIntegral_eq_zero_of_relChainClass_eq_zero hX hM hi.1 hσ hdσ h0 hcd <| by
    have h4 := relChainClass_add (n := 2) hcd hd
    rw [← map_add, sub_add_cancel, hcA, hdA] at h4
    exact right_eq_add.1 h4
  rw [map_sub, sub_eq_zero] at h3
  exact h1.trans (h3.trans h2.symm)

/-- **Curves of one class have one area.** -/
theorem area_eq_of_hasClass (hX : IsSmoothRetract 𝓘(ℝ, E) X) (hM : IsSmoothRetract (𝓡 3) M)
    {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X} (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    {u v : BareMap (range i)} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) {A} (h : HasClass (range i) u.toFun A)
    (h' : HasClass (range i) v.toFun A) : area u σ = area v σ :=
  area_eq_of_hasClass_of_nonempty hX (fun _ => hM) hi hu hv h h'

end Class

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The smooth curves with a class of area `a` are those of area `a`. -/
theorem exists_mem_areaClass_iff {L : Set X} {σ : SymplecticForm 𝓘(ℝ, E) X}
    (hσ : ∀ u v : BareMap L, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun → ∀ A, HasClass L u.toFun A → HasClass L v.toFun A →
        area u σ = area v σ) (a : ℝ) {u : BareMap L} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) :
    (∃ A ∈ areaClass σ a, HasClass L u.toFun A) ↔ area u σ = a := by
  refine ⟨fun ⟨A, h1, h2⟩ => h1 u hu h2, fun h => ?_⟩
  obtain ⟨A, h1, -⟩ := existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary
  exact ⟨A, fun v hv h2 => (hσ v u hv hu A h2 h1).trans h, h1⟩

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Orientation (𝓡 3) M'} {o : Orientation (𝓡 3) M}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : EndoField E' X'} {i' : M' → X'} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X} {φ : X' → X} {ψ : M' → M}

namespace IsOpenPart

variable (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)
  (hσ : ∀ u v : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun → ∀ A, HasClass (range i) u.toFun A →
      HasClass (range i) v.toFun A → area u σ = area v σ)

include h hσ

/-- If the curves of one class have one area, then so do the curves in an open part. -/
theorem area_eq {u v : BareMap (range i')} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ v.toFun) {A} (h1 : HasClass (range i') u.toFun A)
    (h2 : HasClass (range i') v.toFun A) : area u σ' = area v σ' := by
  have hφ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ := h.isLocalDiffeomorph.contMDiff
  have h3 : MapsTo φ (range i') (range i) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨ψ m, (h.comm m).symm⟩
  rw [← h.area_push hu, ← h.area_push hv]
  exact hσ _ _ (hφ.comp hu) (hφ.comp hv) _ (h1.map ⟨φ, hφ.continuous⟩ h3)
    (h2.map ⟨φ, hφ.continuous⟩ h3)

/-- **The areas of the classes** in an open part are those in the whole manifold. -/
theorem exists_mem_areaClass_iff (a : ℝ) {u : BareMap (range i')}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun) :
    (∃ A ∈ areaClass σ' a, HasClass (range i') u.toFun A) ↔
      ∃ A ∈ areaClass σ a, HasClass (range i) (h.push u).toFun A := by
  rw [BareCurves.exists_mem_areaClass_iff (fun _ _ hu hv _ => h.area_eq hσ hu hv) a hu,
    BareCurves.exists_mem_areaClass_iff hσ a (h.isLocalDiffeomorph.contMDiff.comp hu),
    h.area_push hu]

end IsOpenPart

end BareCurves
