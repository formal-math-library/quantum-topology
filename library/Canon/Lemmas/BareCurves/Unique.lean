/-
Surfaces near a regular curve with complex tangent planes are unique.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Surfaces
import Canon.Lemmas.BareCurves.Unique.NearMaps

/-!
# Uniqueness of near surfaces with complex tangent planes

Surfaces with boundary on a Lagrangian threefold, near a holomorphic curve with a sign, whose
tangent planes are complex for the same near structure, are equal up to a change of parameters.

## Main results

* `BareCurves.eventually_exists_diffeomorph`
-/

open Filter Manifold Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {u : BareMap (range i)} {s : ℤˣ} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X} {e₀ : P}

/-- **Uniqueness of near surfaces.** Surfaces near a regular curve with complex tangent planes for
the same structure are equal up to a diffeomorphism. -/
theorem eventually_exists_diffeomorph (hσ : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) (hJ : IsSmoothFamily J' e₀)
    (hσJ : σ.IsTamed (J' e₀)) (hs : HasSignFor (J' e₀) i closes u.toFun s) :
    ∀ᶠ q in 𝓝 e₀ ×ˢ nearTangent E u.toFun ×ˢ nearTangent E u.toFun,
      (∀ w ∈ ({q.2.1, q.2.2} : Set (u.carrier → X)), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w ∧
        (∀ p, HasComplexPlaneAt (J' q.1) w p) ∧
          MapsTo w ((𝓡∂ 2).boundary u.carrier) (range i)) →
      ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier, q.2.1 ∘ θ = q.2.2 := by
  have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun := by
    obtain ⟨-, -, -, -, -, -, -, ⟨-, -, e, he, -⟩, -⟩ := hs
    exact fun p => (contMDiff_field_iff.1 he p).1
  have hu' : IsBorderedCurve (J' e₀) i u.toFun :=
    { isAlmostComplexStructure := let ⟨_, hO, h, _⟩ := hJ; h e₀ (mem_of_mem_nhds hO)
      finrank_eq := by rw [hσ.2.1, finrank_euclideanSpace_fin]
      isSmoothEmbedding := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hσ.1
      isTotallyReal := fun _ _ _ h => eq_zero_of_threefoldDeriv_eq hσ hσJ h
      contMDiff := hus
      isHolomorphic := hs.1
      injective := hu
      mapsTo := u.mapsTo_boundary }
  let L := 𝓝 e₀ ×ˢ nearTangent E u.toFun ×ˢ nearTangent E u.toFun
  let Q := {q : P × (u.carrier → X) × (u.carrier → X) //
    ∀ w ∈ ({q.2.1, q.2.2} : Set (u.carrier → X)), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w ∧
      (∀ p, HasComplexPlaneAt (J' q.1) w p) ∧ MapsTo w ((𝓡∂ 2).boundary u.carrier) (range i)}
  have hQ : Tendsto (Subtype.val : Q → _) (comap Subtype.val L) L := tendsto_comap
  have hT {w : Q → u.carrier → X} (hw : Tendsto w (comap Subtype.val L) (nearTangent E u.toFun))
      (hw' : ∀ q : Q, w q ∈ ({q.1.2.1, q.1.2.2} : Set (u.carrier → X))) :
      TendsToCurve J' i u.toFun (comap Subtype.val L) (fun q : Q => q.1.1) w :=
    { tendsto := hw
      contMDiff := .of_forall fun q => (q.2 _ (hw' q)).1
      mem_range := .of_forall fun q p x => by
        rcases eq_or_ne x 0 with rfl | hx
        · exact ⟨0, by simp⟩
        · obtain ⟨x', hx', -⟩ := ((q.2 _ (hw' q)).2.1 p).2 x hx
          exact ⟨x', hx'.symm⟩
      mapsTo := .of_forall fun q => (q.2 _ (hw' q)).2.2 }
  have h := eventually_exists_comp_eq hu' hs hJ (tendsto_fst.comp hQ)
    (hT (w := fun q => q.1.2.2) (tendsto_snd.comp (tendsto_snd.comp hQ)) fun q => by simp)
    (hT (w := fun q => q.1.2.1) (tendsto_fst.comp (tendsto_snd.comp hQ)) fun q => by simp)
    (fun q => (q.2 _ (by simp)).1) (fun q => (q.2 _ (by simp)).1)
  exact (eventually_comap.1 h).mono fun q hq hq' => hq ⟨q, hq'⟩ rfl

end BareCurves
