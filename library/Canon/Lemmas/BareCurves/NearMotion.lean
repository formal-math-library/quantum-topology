/-
Motions of a regular curve.
-/
import Canon.Lemmas.BareCurves.NearCurves

/-!
# Motions of a regular curve

A regular curve moves with the almost complex structure in one way only: every near surface with
complex tangent planes is a reparametrisation of the moving curve.

## Main results

* `BareCurves.IsMotion.eventually_exists_comp_eq`: near surfaces.
* `BareCurves.IsMotion.eventually_mem`: the moving curve is near the curve.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} {i : M → X} {u : BareMap (range i)}
  {J' : ℝ → EndoField E X} {t₀ : ℝ} {w : ℝ → u.carrier → X}

/-- A moving curve is at near times near the curve. -/
theorem IsMotion.tendsto_nearTangent (hw : IsMotion J' t₀ u w) :
    Tendsto w (𝓝 t₀) (nearTangent E u.toFun) :=
  hw.2.1 ▸ BareCurves.tendsto_nearTangent univ_mem hw.1.contMDiffOn

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop} {s : ℤˣ}

/-- A regular curve that moves is holomorphic. -/
theorem IsMotion.isHolomorphic (hw : IsMotion J' t₀ u w)
    (hs : HasSignFor (J' t₀) i closes u.toFun s) : u.IsHolomorphic (fun _ => J' t₀) := by
  refine ⟨hw.2.1 ▸ hw.1.comp (contMDiff_const.prodMk contMDiff_id), fun p => ?_⟩
  have h1 : turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 (1 : ℝ) := by
    ext k
    fin_cases k <;> simp [turn]
  exact (congrArg (curveDeriv (E := E) u.toFun p) h1).symm.trans (hs.1 p _)

variable [FiniteDimensional ℝ E] [T2Space X] {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- Motions of a regular curve are close to it. -/
theorem IsMotion.eventually_mem (hw : IsMotion J' t₀ u w)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) (hJ : IsSmoothFamily J' t₀)
    (hσ : σ.IsTamed (J' t₀)) (hs : HasSignFor (J' t₀) i closes u.toFun s)
    {F : Set (ℝ × BareMap (range i))} (hF : F ∈ around t₀ u) : ∀ᶠ t in 𝓝 t₀,
      ∀ (v : BareMap (range i)) (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier),
        v.IsHolomorphic (fun _ => J' t) → v.toFun ∘ e = w t → (t, v) ∈ F :=
  (tendsto_id.prodMk hw.tendsto_nearTangent).eventually
    (eventually_mem_around hi hu hJ hσ hs hF)

/-- **A moving regular curve** contains all near surfaces with complex tangent planes. -/
theorem IsMotion.eventually_exists_comp_eq (hw : IsMotion J' t₀ u w)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) (hJ : IsSmoothFamily J' t₀)
    (hσ : σ.IsTamed (J' t₀)) (hs : HasSignFor (J' t₀) i closes u.toFun s) :
    ∀ᶠ q in 𝓝 t₀ ×ˢ nearTangent E u.toFun, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ q.2 →
      (∀ p, HasComplexPlaneAt (J' q.1) q.2 p) → MapsTo q.2 ((𝓡∂ 2).boundary u.carrier) (range i) →
        ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier, q.2 ∘ θ = w q.1 := by
  obtain ⟨O, -, v, -, -, -, hv⟩ := exists_persistence hi hu hJ hσ hs isOpen_univ
    fun p => ⟨p, mem_connectedComponent, mem_univ p⟩
  have h1 := (tendsto_id.prodMk hw.tendsto_nearTangent).eventually (hv.and
    (eventually_hasComplexPlaneAt_comp hJ (hw.isHolomorphic hs).1 hu hs.1 (L := range i)))
  filter_upwards [hv, tendsto_fst.eventually (h1.and hw.2.2)] with q hq hq' h2 h3 h4
  obtain ⟨θ, hθ⟩ := hq h2 h3 h4
  obtain ⟨⟨h5, h6⟩, v', hv', e, he⟩ := hq'
  obtain ⟨θ', hθ'⟩ := h5 (hw.1.comp (contMDiff_const.prodMk contMDiff_id)) (h6 v' e hv' he)
    fun p hp => congrFun he p ▸
      v'.mapsTo_boundary ((Set.ext_iff.1 (e.preimage_boundary (by simp)) p).2 hp)
  refine ⟨θ'.trans θ.symm, funext fun p => ?_⟩
  exact (congrFun hθ (θ.symm (θ' p))).symm.trans
    ((congrArg (v q.1) (θ.apply_symm_apply (θ' p))).trans (congrFun hθ' p))

end BareCurves
