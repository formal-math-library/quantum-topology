/-
Holomorphic curves persist when the almost complex structures change.
-/
import Canon.Lemmas.BareCurves.Persistence.Existence
import Canon.Lemmas.BareCurves.Unique
import Canon.Lemmas.BareCurves.Value.CurveEquiv

/-!
# Holomorphic curves persist

Near an immersed holomorphic curve with a sign there is exactly one surface with complex tangent
planes for each near structure, up to a change of parameters.

## Main result

* `BareCurves.exists_persistence`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {u : BareMap (range i)} {s : ℤˣ} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] {J' : P → EndoField E X} {e₀ : P}

/-- **Persistence.** Near an immersed curve with a sign there is a smooth family of surfaces whose
tangent planes are complex for the near structures, and each such surface is in the family, up to a
diffeomorphism.  The surfaces are holomorphic off a given open set. -/
theorem exists_persistence (hσ : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) (hJ : IsSmoothFamily J' e₀)
    (hσJ : σ.IsTamed (J' e₀)) (hs : HasSignFor (J' e₀) i closes u.toFun s) {W : Set u.carrier}
    (hW : IsOpen W) (hW' : ∀ p, ∃ q ∈ connectedComponent p, q ∈ W) :
    ∃ O ∈ 𝓝 e₀, ∃ w : P → u.carrier → X, w e₀ = u.toFun ∧
      ContMDiffOn (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × u.carrier => w q.1 q.2)
        (O ×ˢ univ) ∧
      (∀ e ∈ O, (∀ p, HasComplexPlaneAt (J' e) (w e) p) ∧
        MapsTo (w e) ((𝓡∂ 2).boundary u.carrier) (range i) ∧
        ∀ p ∉ W, ∀ v, curveDeriv (E := E) (w e) p (turn v) =
          structureAt (J' e) (w e p) (curveDeriv (w e) p v)) ∧
      ∀ᶠ q in 𝓝 e₀ ×ˢ nearTangent E u.toFun, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ q.2 →
        (∀ p, HasComplexPlaneAt (J' q.1) q.2 p) →
        MapsTo q.2 ((𝓡∂ 2).boundary u.carrier) (range i) →
          ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier, w q.1 ∘ θ = q.2 := by
  have hu' : IsBorderedCurve (J' e₀) i u.toFun :=
    { isAlmostComplexStructure := let ⟨_, hO, h, _⟩ := hJ; h e₀ (mem_of_mem_nhds hO)
      finrank_eq := by rw [hσ.2.1, finrank_euclideanSpace_fin]
      isSmoothEmbedding := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hσ.1
      isTotallyReal := fun _ _ _ h => eq_zero_of_threefoldDeriv_eq hσ hσJ h
      contMDiff := hs.contMDiff
      isHolomorphic := hs.1
      injective := hu
      mapsTo := u.mapsTo_boundary }
  obtain ⟨I, hI, hn⟩ := hs.exists_isNormalRotation
  obtain ⟨V, hV, w, hw, hws, hwV⟩ := exists_curveFamily hJ hu' hI hn hW hW'
  refine ⟨V, hV, w, hw, hws, hwV, ?_⟩
  have h1 : Tendsto w (𝓝 e₀) (nearTangent E u.toFun) := hw ▸ tendsto_nearTangent hV hws
  have h2 := (tendsto_fst.prodMk ((h1.comp tendsto_fst).prodMk tendsto_snd)).eventually
    (eventually_exists_diffeomorph hσ hu hJ hσJ hs)
  filter_upwards [h2, tendsto_fst.eventually hV] with q hq hqV h3 h4 h5
  refine hq ?_
  rintro v (rfl | rfl)
  · exact ⟨contMDiffOn_univ.1 (hws.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun p _ => ⟨hqV, mem_univ p⟩), (hwV _ hqV).1, (hwV _ hqV).2.1⟩
  · exact ⟨h3, h4, h5⟩

end BareCurves
