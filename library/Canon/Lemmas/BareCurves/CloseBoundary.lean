/-
The boundaries of curves that are close to each other are isotopic.
-/
import Canon.Lemmas.BareCurves.BoundaryClass
import Canon.Lemmas.BareCurves.LiftLimits
import Canon.Lemmas.BareCurves.LinkMoves
import Canon.Lemmas.BareCurves.LinkStability
import Canon.Lemmas.SkeinCount.Bands.Reparam

/-!
# The boundaries of close curves

A curve is close to a given one, up to an oriented diffeomorphism of their domains, with the first
derivatives.  Then the boundaries of both are isotopic on the threefold, with the framing by a
vector field that is nowhere tangent to the boundary of the given curve.

## Main results

* `BareCurves.IsOrientedDiffeo.isBoundaryLoops`: the boundary under oriented diffeomorphisms.
* `BareCurves.ChainSystem.eventually_boundaryClass_eq`: the boundaries of close curves have one
  class.
-/

open Filter Function Homfly Manifold Set SkeinCount Topology
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {S' : Type} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [BorderedRiemannSurface S'] [CompactSpace S']

variable (S) in
/-- A surface, with a constant map. -/
private def constantCurve : SkeinsOnBranes.NodalMap ℝ ℝ where
  carrier := S
  orientation := BorderedRiemannSurface.orientation S
  orientation_eq _ := rfl
  toFun _ := 0
  contMDiff_toFun := contMDiff_const
  nodes := ∅
  isNodeSet := SkeinsOnBranes.isNodeSet_empty _

omit [CompactSpace S] [CompactSpace S'] in
/-- Diffeomorphisms keep the boundary. -/
theorem IsOrientedDiffeo.mem_boundary_iff {e : S → S'} (he : IsOrientedDiffeo e) {p : S} :
    e p ∈ (𝓡∂ 2).boundary S' ↔ p ∈ (𝓡∂ 2).boundary S := by
  obtain ⟨⟨Φ, rfl⟩, -⟩ := he
  exact ((Φ.isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).symm

/-- **Oriented diffeomorphisms** carry boundary loops to boundary loops. -/
theorem IsOrientedDiffeo.isBoundaryLoops {e : S → S'} (he : IsOrientedDiffeo e) {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsBoundaryLoops γ) : IsBoundaryLoops fun k => e ∘ γ k := by
  have hb (p : S) := he.mem_boundary_iff (p := p)
  obtain ⟨⟨Φ, rfl⟩, ho⟩ := he
  exact hγ.comp (u := constantCurve S) (v := constantCurve S') isOpen_univ (subset_univ _)
    Φ.contMDiff.contMDiffOn Φ.injective.injOn (fun p _ => ⟨ho p, (hb p).symm⟩)
    fun y _ => ⟨Φ.symm y, trivial, Φ.apply_symm_apply y⟩

end Surface

section Class

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X}
  {i : SkeinCount.thickening F → X} (C : ChainSystem part J i)

/-- The vector fields vary continuously. -/
theorem ChainSystem.continuousAt_direction (η : R3) {q : ℝ × R3}
    (hq : q.2 ∈ SkeinCount.thickening F) :
    ContinuousAt (fun q : ℝ × R3 => C.direction (q.1, η) q.2) q := by
  have hO : univ ×ˢ (SkeinCount.thickening F : Set R3) ∈ 𝓝 q :=
    (isOpen_univ.prod (SkeinCount.thickening F).isOpen).mem_nhds ⟨trivial, hq⟩
  exact ((C.contDiffOn_direction.continuousOn.continuousAt hO).add
    ((C.contDiffOn_scale.continuousOn.continuousAt hO).smul continuousAt_const)).congr
      (.of_forall fun q => (C.direction_eq q.1 η q.2).symm)

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]
  (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {R V : Type*} [CommRing R] [AddCommGroup V]
  [Module R V] {a : ι → Rˣ} {z : R} {Φ : ClosedLink F → V}

include hi in
/-- **The boundaries of close curves** are isotopic. -/
theorem ChainSystem.eventually_boundaryClass_eq (hΦ : IsSkeinValue part a z Φ) {t : ℝ}
    {u : BareMap (range i)} (hu : IsClean E u) {η : R3} (h : C.IsSkew (t, η) u) {κ : Type*}
    {l : Filter κ} {τ : κ → ℝ} (hτ : Tendsto τ l (𝓝 t)) {v : κ → BareMap (range i)}
    {e : ∀ k, u.carrier → (v k).carrier}
    (he : ∀ᶠ k in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (v k).toFun ∧ IsOrientedDiffeo (e k))
    (hv : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l (fun k => (v k).toFun ∘ e k) u.toFun univ) :
    ∀ᶠ k in l, C.IsSkew (τ k, η) (v k) ∧
      C.boundaryClass Φ (τ k, η) (v k) = C.boundaryClass Φ (t, η) u := by
  obtain ⟨n, γ, c, hγ, hc, hper, hcs, hcd⟩ := exists_boundaryCurves hi hu.1 u.mapsTo_boundary
  have h0 := C.isCurvesIn hi hu h hγ hc hcs hcd
  obtain ⟨ε, hε, key⟩ := exists_pos_curveClass_eq h0
  -- the boundary curves of the maps near by
  have h1 (k : κ) (j : Fin n) (s : ℝ) : ∃ m : SkeinCount.thickening F,
      (v k).toFun (e k (γ j s)) ∈ range i → i m = (v k).toFun (e k (γ j s)) := by
    by_cases hk : (v k).toFun (e k (γ j s)) ∈ range i
    · exact hk.imp fun m hm _ => hm
    · exact ⟨c j s, fun h => absurd h hk⟩
  choose c' hc' using h1
  have hic (k : κ) (hk : IsOrientedDiffeo (e k)) (j : Fin n) (s : ℝ) :
      i (c' k j s) = (v k).toFun (e k (γ j s)) :=
    hc' k j s ((v k).mapsTo_boundary (hk.mem_boundary_iff.2 ((hγ.1 j).2 s).2.1))
  have hf' : ∀ᶠ k in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ ((v k).toFun ∘ e k) := by
    filter_upwards [he] with k hk
    obtain ⟨hk, ⟨Φ, hΦ⟩, -⟩ := hk
    exact hΦ ▸ hk.comp Φ.contMDiff
  have hlim (j : Fin n) := tendsC1_of_comp_eq hi hf' hu.1 hv (hγ.1 j).1
    (he.mono fun k hk => hic k hk.2 j) (hc j)
  have hper' (k : κ) (hk : IsOrientedDiffeo (e k)) (j : Fin n) : Periodic (c' k j) 1 := fun s =>
    hi.isEmbedding.injective ((hic k hk j _).trans ((congrArg (fun p => (v k).toFun (e k p))
      ((hγ.1 j).2 s).1).trans (hic k hk j s).symm))
  have hcs' : ∀ᶠ k in l, ∀ j, ContDiff ℝ ∞ fun s => (c' k j s : R3) := by
    filter_upwards [he] with k hk j
    exact contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp
      (contMDiff_of_comp_eq hi hk.1 ((hk.2.isBoundaryLoops hγ).1 j).1 (hic k hk.2 j)))
  have hclose : ∀ᶠ k in l, ∀ j s, dist (c' k j s : R3) (c j s) < ε ∧
      dist (deriv (fun s => (c' k j s : R3)) s) (deriv (fun s => (c j s : R3)) s) < ε ∧
      dist (C.direction (τ k, η) (c' k j s)) (C.direction (t, η) (c j s)) < ε := by
    refine eventually_all.2 fun j => ?_
    have hp : ∀ᶠ k in l, Periodic (fun s => (c' k j s : R3)) 1 :=
      he.mono fun k hk s => congrArg Subtype.val (hper' k hk.2 j s)
    have hp0 : Periodic (fun s => (c j s : R3)) 1 := fun s => congrArg Subtype.val (hper j s)
    have hlim' (s : ℝ) := (hlim j).tendsto_apply (p := s) trivial
    filter_upwards [eventually_dist_lt_of_periodic hp hp0 (hcs j).continuous hlim' hε,
      eventually_dist_lt_of_periodic (hp.mono fun k hk => Knot.Perturbation.periodic_deriv hk)
        (Knot.Perturbation.periodic_deriv hp0) ((hcs j).continuous_deriv (by simp))
          (hlim j).tendsto_deriv hε,
      eventually_dist_lt_of_periodic (g' := fun k s => C.direction (τ k, η) (c' k j s))
        (g := fun s => C.direction (t, η) (c j s))
        (hp.mono fun k hk s => congrArg (C.direction (τ k, η)) (hk s))
        (fun s => congrArg (C.direction (t, η)) (hp0 s)) (h0.1.contDiff_field j).continuous
        (fun s => (C.continuousAt_direction η (q := (t, c j s)) (c j s).2).tendsto.comp
          ((hτ.comp tendsto_fst).prodMk_nhds (hlim' s))) hε] with k h1 h2 h3 s
      using ⟨h1 s, h2 s, h3 s⟩
  filter_upwards [he, hcs', hclose] with k hk hks hkc
  have hγ' := hk.2.isBoundaryLoops hγ
  have hp (j : Fin n) : Periodic (fun s => (c' k j s : R3)) 1 := fun s =>
    congrArg Subtype.val (hper' k hk.2 j s)
  obtain ⟨h2, h3⟩ := key (fun j s => (c' k j s : R3)) (fun j s => C.direction (τ k, η) (c' k j s))
    hks (fun j => (C.contDiffOn_direction_apply _).comp_contDiff (hks j) fun s => (c' k j s).2) hp
      (fun j s => congrArg (C.direction (τ k, η)) (hp j s)) hkc
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨⟨j, s⟩, ⟨-, rfl⟩, -⟩ := hγ'.2 p hp
    refine ⟨c' k j s, hic k hk.2 j s, ?_⟩
    let I : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i (c' k j s)
    have h4 := (h2.1.indep j s).map' I.toLinearMap
      (LinearMap.ker_eq_bot.2 (hi.isImmersion.injective_mfderiv (by simp) _))
    have h5 := mfderiv_of_boundaryLoop (hi.contMDiff.mdifferentiable (by simp))
      (hk.1.mdifferentiable (by simp)) ((hγ'.1 j).1.mdifferentiable (by simp))
      (fun s => ((hγ'.1 j).2 s).2.1) ((hks j).differentiable (by simp)) (hic k hk.2 j) s
    refine (LinearIndependent.pair_smul_smul_iff ((hγ'.1 j).2 s).2.2.ne'.isUnit isUnit_one).1 ?_
    rw [one_smul, ← h5]
    convert h4 using 1
    ext l
    fin_cases l <;> rfl
  · rw [C.boundaryClass_eq hi hΦ hk.1 hγ' (hic k hk.2) h2, C.boundaryClass_eq hi hΦ hu.1 hγ hc h0]
    exact hΦ.eq_of_mk h3

end Class

end BareCurves
