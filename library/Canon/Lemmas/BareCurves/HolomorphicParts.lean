/-
Lemmas only: maps of surfaces that are holomorphic because their composites with a curve are.
-/
import Canon.Lemmas.BareCurves.CleanCurves
import Canon.Lemmas.BareCurves.Node.FlatTangents
import Canon.Lemmas.BareCurves.Patch
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.DifferentiableFactor

/-!
# Parts of holomorphic curves

A map into the domain of a holomorphic curve is holomorphic if its composite with the curve is, or,
in a flat chart, if its composite with one coordinate of the curve is.

## Main results

* `BareCurves.isHolomorphic_coe`: maps that are holomorphic on an open set.
* `BareCurves.surfaceDeriv_turn_of_comp`, `BareCurves.IsFlatChart.surfaceDeriv_turn`: holomorphic
  composites.
* `BareCurves.IsClean.isLocalDiffeomorph`: embedded surfaces that run in a clean curve.
-/

open Filter Function Manifold Set SkeinCount Topology TopologicalSpace
open BorderedRiemannSurface (IsHolomorphic)
open scoped ContDiff

noncomputable section

namespace BareCurves

section Surfaces

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

/-- A map whose derivatives are complex linear at the points of an open set is holomorphic there. -/
theorem isHolomorphic_coe [BorderedRiemannSurface S] [BorderedRiemannSurface T] {ψ : S → T}
    {O : Opens S} (hψ : Continuous fun p : O => ψ p)
    (h : ∀ p ∈ O, p ∈ (𝓡∂ 2).interior S → ψ p ∈ (𝓡∂ 2).interior T ∧
      MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ p ∧
        ∀ a, surfaceDeriv ψ p (turn a) = turn (surfaceDeriv ψ p a)) :
    IsHolomorphic fun p : O => ψ p := by
  have := borderedRiemannSurface_opens O
  have h1 (p : O) (hp : p ∈ (𝓡∂ 2).interior O) := h p p.2 (by
    rwa [ModelWithCorners.interior_open] at hp)
  have h2 (p : O) : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : O → S) p :=
    (contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp)
  refine isHolomorphic_of_surfaceDeriv hψ (fun p hp => (h1 p hp).1)
    (fun p hp => (h1 p hp).2.1.comp p (h2 p)) fun p hp => ?_
  have h3 := mfderiv_comp p (h1 p hp).2.1 (h2 p)
  rw [mfderiv_opens_subtype_val] at h3
  have h4 : surfaceDeriv (fun p : O => ψ p) p = surfaceDeriv ψ p := h3
  rw [h4, ← (h1 p hp).2.2]
  simp [turn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X]

/-- A continuous map into a holomorphic curve is holomorphic when its composite with the curve
is. -/
theorem surfaceDeriv_turn_of_comp {ψ : S → T} {g : T → X} {k : S → X} {p : S} {J : E →L[ℝ] E}
    (hψ : ContinuousAt ψ p) (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) g (ψ p))
    (hgi : Injective (curveDeriv (E := E) g (ψ p))) (hk : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) k p)
    (h : g ∘ ψ =ᶠ[𝓝 p] k)
    (hgJ : ∀ a, curveDeriv (E := E) g (ψ p) (turn a) = J (curveDeriv g (ψ p) a))
    (hkJ : ∀ a, curveDeriv (E := E) k p (turn a) = J (curveDeriv k p a)) :
    MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ p ∧ ∀ a,
      surfaceDeriv ψ p (turn a) = turn (surfaceDeriv ψ p a) := by
  have h1 := mdifferentiableAt_of_comp hψ hg hgi hk h
  have h2 (a : EuclideanSpace ℝ (Fin 2)) :
      curveDeriv (E := E) g (ψ p) (surfaceDeriv ψ p a) = curveDeriv k p a :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L a)
      ((mfderiv_comp p hg h1).symm.trans h.mfderiv_eq)
  exact ⟨h1, fun a => hgi <| by rw [h2, hgJ, h2, hkJ]⟩

/-- A function on a surface is a coordinate if it is one in a parametrisation. -/
theorem injective_curveDeriv_of_comp {g : T → ℂ} {c : ℂ → T} {a : ℂ}
    (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g (c a)) (hc : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) c a)
    {f : ℂ → ℂ} (hf : Injective (fderiv ℝ f a)) (h : g ∘ c =ᶠ[𝓝 a] f) :
    Injective (curveDeriv (E := ℂ) g (c a)) := by
  let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) c a
  have h1 : (curveDeriv (E := ℂ) g (c a)).comp B = fderiv ℝ f a :=
    (mfderiv_comp a hg hc).symm.trans (h.mfderiv_eq.trans mfderiv_eq_fderiv)
  have h2 : Injective (curveDeriv (E := ℂ) g (c a) ∘ B) := by
    rwa [← ContinuousLinearMap.coe_comp, h1]
  exact h2.of_comp_right ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := B.toLinearMap) (by simp)).1 h2.of_comp)

end Surfaces

section Clean

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- An embedded surface that runs in a clean curve is an open part of it. -/
theorem IsClean.isLocalDiffeomorph {J : EndoField E X} {L : Set X} {v : BareMap L}
    (hv : IsClean E v) {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {w : S → X} {O : Opens S} (hw : IsCurveOn J L w O)
    (hwi : InjOn w O) {f : S → v.carrier} (hf : ∀ x ∈ O, v.toFun (f x) = w x) :
    IsOpenEmbedding (fun x : O => f x) ∧ IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : O => f x := by
  have hw' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ fun x : O => w x :=
    hw.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun x => x.2
  have hfs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : O => f x := by
    refine contMDiff_of_comp hw' hv.1 hv.2.2.1 ?_ fun x => hf x x.2
    refine (hv.1.continuous.isClosedEmbedding hv.2.1).isEmbedding.continuous_iff.2 ?_
    exact hw'.continuous.congr fun x => (hf x x.2).symm
  have hl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : O => f x := fun x => by
    have h1 := mfderiv_comp x (hv.1.mdifferentiable (by simp) _) (hfs.mdifferentiable (by simp) x)
    have h2 := mfderiv_comp x
      ((hw.contMDiffOn.contMDiffAt (O.isOpen.mem_nhds x.2)).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp))
    rw [mfderiv_opens_subtype_val, show w ∘ Subtype.val = v.toFun ∘ fun x : O => f x from
      funext fun y => (hf y y.2).symm] at h2
    have h3 : Injective (surfaceDeriv (fun x : O => f x) x) :=
      Injective.of_comp (f := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (f x)) <| by
        change Injective (_ ∘ mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : O => f x) x)
        rw [← ContinuousLinearMap.coe_comp, ← h1, h2]
        exact (hw.hasComplexPlaneAt x x.2).1
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hfs
      ⟨h3, (LinearMap.injective_iff_surjective
        (f := (surfaceDeriv (fun x : O => f x) x).toLinearMap)).1 h3⟩ (.of_forall fun y hy => ?_)
    rw [ModelWithCorners.boundary_open] at hy
    rw [← ModelWithCorners.compl_interior]
    exact fun h => hv.2.2.2 _ h (hf y y.2 ▸ hw.mem y y.2 hy)
  exact ⟨hl.isLocalHomeomorph.isOpenEmbedding_of_injective fun x y hxy => Subtype.ext <|
    hwi x.2 y.2 <| by rw [← hf x x.2, ← hf y y.2]; exact congrArg _ hxy, hl⟩

end Clean

section FlatChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  {J' : ℝ → EndoField E X} {M : Type} {i : M → X} {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)}

/-- In flat coordinates a holomorphic curve is given by holomorphic functions. -/
theorem IsFlatChart.curveDeriv_turn (h : IsFlatChart J' i φ U) {t : ℝ} {v : S → X} {y : S}
    (hU : (t, v y) ∈ U) (hv : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) v y)
    (hJ : ∀ b, curveDeriv (E := E) v y (turn b) = structureAt (J' t) (v y) (curveDeriv v y b))
    (j : Fin 3) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun q => φ t (v q) j) y ∧ ∀ b,
      curveDeriv (E := ℂ) (fun q => φ t (v q) j) y (turn b) =
        ContinuousLinearMap.mul ℝ ℂ Complex.I (curveDeriv (fun q => φ t (v q) j) y b) := by
  have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun q => φ t (v q) j) y
      ((ContinuousLinearMap.proj j).comp ((show E →L[ℝ] Fin 3 → ℂ from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (v y)).comp (curveDeriv (E := E) v y))) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j).hasMFDerivAt.comp y
      ((h.mdifferentiableAt hU).hasMFDerivAt.comp y hv.hasMFDerivAt)
  refine ⟨h1.mdifferentiableAt, fun b => ?_⟩
  have h2 (b : EuclideanSpace ℝ (Fin 2)) : curveDeriv (E := ℂ) (fun q => φ t (v q) j) y b =
      (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (v y)
        (curveDeriv (E := E) v y b)) j := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L b)
          h1.mfderiv
  rw [h2, h2, hJ]
  exact congrFun (h.mfderiv_structure (t, v y) hU _) j

/-- A map of holomorphic curves is holomorphic if it is so in a flat coordinate. -/
theorem IsFlatChart.surfaceDeriv_turn (h : IsFlatChart J' i φ U) {u : S → X} {v : T → X} {ψ : S → T}
    {p : S} (hψ : ContinuousAt ψ p) {t₀ t : ℝ} (hUu : (t₀, u p) ∈ U) (hUv : (t, v (ψ p)) ∈ U)
    (hu : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) u p) (hv : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) v (ψ p))
    (huJ : ∀ b, curveDeriv (E := E) u p (turn b) = structureAt (J' t₀) (u p) (curveDeriv u p b))
    (hvJ : ∀ b, curveDeriv (E := E) v (ψ p) (turn b) =
      structureAt (J' t) (v (ψ p)) (curveDeriv v (ψ p) b))
    (hi : Injective (curveDeriv (E := ℂ) (fun q => φ t (v q) 0) (ψ p))) {f : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f (φ t₀ (u p) 0))
    (he : ∀ᶠ q in 𝓝 p, φ t (v (ψ q)) 0 = f (φ t₀ (u q) 0)) :
    MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ p ∧ ∀ b,
      surfaceDeriv ψ p (turn b) = turn (surfaceDeriv ψ p b) := by
  obtain ⟨h1, h2⟩ := h.curveDeriv_turn hUu hu huJ 0
  obtain ⟨h3, h4⟩ := h.curveDeriv_turn hUv hv hvJ 0
  have h5 := (hf.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp p h1.hasMFDerivAt
  refine surfaceDeriv_turn_of_comp hψ h3 hi h5.mdifferentiableAt he h4 fun b => ?_
  have h6 (b : EuclideanSpace ℝ (Fin 2)) : curveDeriv (E := ℂ) (f ∘ fun q => φ t₀ (u q) 0) p b =
      fderiv ℂ f (φ t₀ (u p) 0) (curveDeriv (E := ℂ) (fun q => φ t₀ (u q) 0) p b) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L b) h5.mfderiv
  rw [h6, h6, h2]
  exact (fderiv ℂ f (φ t₀ (u p) 0)).map_smul Complex.I _

end FlatChart

end BareCurves
