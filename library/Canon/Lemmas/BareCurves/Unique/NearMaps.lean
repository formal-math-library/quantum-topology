/-
Near maps with complex tangent planes are equal up to a change of parameters.
-/
import Canon.Lemmas.BareCurves.Unique.Estimate
import Canon.Lemmas.BareCurves.Unique.Reparametrisation
import Canon.Lemmas.BareCurves.Unique.SignKernel
import Canon.Lemmas.BareCurves.Unique.SmallForms

/-!
# Near maps with complex tangent planes

Two maps near a holomorphic curve with a sign, whose tangent planes are complex for the same near
structure, are equal after a change of parameters of one of them that removes the tangent parts of
their difference.

## Main results

* `BareCurves.exists_comp_eq`: the change of parameters.
* `BareCurves.eventually_exists_comp_eq`: it is a diffeomorphism.
-/

open Asymptotics Filter Manifold Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {i : M → X} {u : S → X}
  {g : X → F} {a : S → F →L[ℝ] E} {τ : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2)} {P : Type}
  {J' : P → EndoField E X} {e₀ : P} {T : Type} {l : Filter T} {e : T → P} {v w : T → S → X}

/-- Differences without tangent parts are normal fields. -/
theorem IsCoordinates.eventually_mem_bundleSections (hu : IsBorderedCurve (J' e₀) i u)
    (hg : IsCoordinates i u g a univ) (hv : TendsToCurve J' i u l e v)
    (hw : TendsToCurve J' i u l e w) (h0 : ∀ᶠ t in l, ∀ p, τ p (difference g a (v t) (w t) p) = 0) :
    ∀ᶠ t in l, difference g a (v t) (w t) ∈
      bundleSections i u fun p => .id ℝ E - (curveDeriv u p).comp (τ p) := by
  have h1 : ∀ᶠ t in l, ∀ p, p ∈ (𝓡∂ 2).boundary S → ∀ m, i m = u p →
      ∃ x, difference g a (v t) (w t) p = threefoldDeriv i m x :=
    eventually_forall_of_compactSpace (P := fun t p => p ∈ (𝓡∂ 2).boundary S → ∀ m, i m = u p →
      ∃ x, difference g a (v t) (w t) p = threefoldDeriv i m x) fun p =>
        ((tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_snd)).eventually
          (hg.eventually_exists_eq hu.contMDiff hv hw p)).mono fun q hq hp => hq hp hp
  filter_upwards [hv.contMDiff, hw.contMDiff, h0, h1] with t h2 h3 h4 h5
  let N (p : S) : E →L[ℝ] E := .id ℝ E - (curveDeriv u p).comp (τ p)
  have h6 (p : S) : N p (difference g a (v t) (w t) p) = difference g a (v t) (w t) p := by
    simp [N, h4]
  refine ⟨hg.isSmoothAlong h2 h3, h6, fun p hp => ?_⟩
  obtain ⟨m, hm⟩ := hu.mapsTo hp
  obtain ⟨x, hx⟩ := h5 p hp m hm
  exact ⟨m, hm, x, (h6 p).symm.trans (congrArg (N p) hx)⟩

variable [FiniteDimensional ℝ E] [T2Space X]

/-- Maps near the identity that do not change maps near an immersion are the identity. -/
theorem eventually_comp_eq_id (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hui : ∀ p, Function.Injective (curveDeriv (E := E) u p))
    (hw : Tendsto w l (nearTangent E u)) (hws : ∀ t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w t))
    {θ : T → S → S} (hθ : ∀ p, Tendsto (fun q : T × S => θ q.1 q.2) (l ×ˢ 𝓝 p) (𝓝 p))
    (h : ∀ᶠ t in l, w t ∘ θ t = w t) : ∀ᶠ t in l, θ t = id := by
  have h1 : ∀ᶠ t in l, ∀ p, w t (θ t p) = w t p → θ t p = p :=
    eventually_forall_of_compactSpace (P := fun t p => w t (θ t p) = w t p → θ t p = p) fun p =>
      (tendsto_fst.prodMk ((hθ p).prodMk_nhds tendsto_snd)).eventually
        (((tendsto_nearTangent_iff hu).1 hw).eventually_eq_of_eq
          (fun t => (hws t).mdifferentiable (by simp)) (hu.mdifferentiable (by simp)) (mem_univ p)
            (hui p))
  filter_upwards [h, h1] with t h2 h3 using funext fun p => h3 p (congrFun h2 p)

variable [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ : ℤˣ} [NormedAddCommGroup P]
  [NormedSpace ℝ P] (hu : IsBorderedCurve (J' e₀) i u) (hs : HasSignFor (J' e₀) i closes u σ)
  (hJ : IsSmoothFamily J' e₀) (he : Tendsto e l (𝓝 e₀)) (hv : TendsToCurve J' i u l e v)
  (hw : TendsToCurve J' i u l e w)
include hu hs hJ he hv hw

/-- Maps whose difference has no tangent parts are equal. -/
theorem IsCoordinates.eventually_eq_of_tangentPart (hg : IsCoordinates i u g a univ)
    (hτ : ∀ w, IsSmoothAlong u w →
      ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun p => (⟨p, τ p (w p)⟩ : TangentBundle (𝓡∂ 2) S))
    (hτu : ∀ p v, τ p (curveDeriv u p v) = v)
    (hτJ : ∀ p e, τ p (structureAt (J' e₀) (u p) e) = turn (τ p e))
    (h0 : ∀ᶠ t in l, ∀ p, τ p (difference g a (v t) (w t) p) = 0) : ∀ᶠ t in l, w t = v t := by
  have hN := isNormalProjection_of_tangentPart hu hτ hτu hτJ
  have h1 := eventually_eq_zero_of_isSmallForm hu hN (fun w h2 h3 => hs.eq_zero hu hN h2 h3)
    (hg.eventually_mem_bundleSections hu hv hw h0)
    (isSmallForm_linearisedEquation hu hg hJ he hN hv hw)
  have h2 : ∀ᶠ t in l, ∀ p, difference g a (v t) (w t) p = 0 → w t p = v t p :=
    eventually_forall_of_compactSpace (P := fun t p => difference g a (v t) (w t) p = 0 →
      w t p = v t p) fun p => (tendsto_snd.prodMk_nhds
        ((((tendsto_nearTangent_iff hu.contMDiff).1 hw.tendsto).tendsto (mem_univ p)).prodMk_nhds
          (((tendsto_nearTangent_iff hu.contMDiff).1 hv.tendsto).tendsto (mem_univ p)))).eventually
            (hg.eventually_eq p)
  filter_upwards [h1, h2] with t h3 h4 using funext fun p => h4 p (congrFun h3 p)

/-- **Maps near a regular curve with complex tangent planes** are equal up to a change of
parameter. -/
theorem exists_comp_eq :
    ∃ θ : T → S → S, TendsC1 (𝓡∂ 2) (𝓡∂ 2) l θ id univ ∧
      ∀ᶠ t in l, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (θ t) ∧ w t ∘ θ t = v t := by
  obtain ⟨t₀, g, a, hg⟩ := exists_isCoordinates hu
  obtain ⟨τ, hτ, hτu, hτJ, hτb⟩ := exists_tangentPart hu
  obtain ⟨θ, hθ, hθs⟩ := exists_reparametrisation (b := fun p => (τ p).comp (a p))
    (h := fun p => g (u p)) (f := fun t p => g (v t p)) (f' := fun t p => g (w t p))
    (fun z => hτ _ fun p => hg.contMDiffAt p (mem_univ p) z)
    (fun p x => (congrArg (τ p) (hg.apply_mfderiv p (mem_univ p) _)).trans (hτu p x))
    (hg.tendstoDeriv hu.contMDiff hv) (hg.tendstoDeriv hu.contMDiff hw)
    (hw.contMDiff.mono fun t ht => hg.contMDiff.continuous.comp ht.continuous)
    fun p => (hg.eventually_exists_eq hu.contMDiff hv hw p).mono fun q hq h1 h2 => by
      obtain ⟨m, hm⟩ := hu.mapsTo h1
      obtain ⟨x, hx⟩ := hq h1 h2 m hm
      exact (congrArg (fun y => τ q.2.1 y 0) hx).trans (hτb _ h1 m hm x)
  have hw' := hw.comp hu.contMDiff hθ
    (hθs.mono fun t ht => ⟨ht.1, fun p => ⟨(ht.2 p).1, (ht.2 p).2.1⟩⟩)
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [hθs, hg.eventually_eq_of_tangentPart hu hs hJ he hv hw' hτ hτu hτJ
    (hθs.mono fun t ht p => (ht.2 p).2.2)] with t h1 h2 using ⟨h1.1, h2⟩

/-- **Maps near a regular curve with complex tangent planes** are equal up to a diffeomorphism. -/
theorem eventually_exists_comp_eq (hvs : ∀ t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (v t))
    (hws : ∀ t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (w t)) :
    ∀ᶠ t in l, ∃ θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, w t ∘ θ = v t := by
  obtain ⟨θ, hθ, h1⟩ := exists_comp_eq hu hs hJ he hv hw
  obtain ⟨θ', hθ', h2⟩ := exists_comp_eq hu hs hJ he hw hv
  have h3 {θ θ' : T → S → S} (hθ : TendsC1 (𝓡∂ 2) (𝓡∂ 2) l θ id univ)
      (hθ' : TendsC1 (𝓡∂ 2) (𝓡∂ 2) l θ' id univ) (p : S) :
      Tendsto (fun q : T × S => θ q.1 (θ' q.1 q.2)) (l ×ˢ 𝓝 p) (𝓝 p) :=
    (hθ.tendsto (mem_univ p)).comp (tendsto_fst.prodMk (hθ'.tendsto (mem_univ p)))
  have h4 := eventually_comp_eq_id hu.contMDiff hu.injective hw.tendsto hws (h3 hθ hθ') (by
    filter_upwards [h1, h2] with t h1 h2
    exact (congrArg (· ∘ θ' t) h1.2).trans h2.2)
  have h5 := eventually_comp_eq_id hu.contMDiff hu.injective hv.tendsto hvs (h3 hθ' hθ) (by
    filter_upwards [h1, h2] with t h1 h2
    exact (congrArg (· ∘ θ t) h2.2).trans h1.2)
  filter_upwards [h1, h2, h4, h5] with t h1 h2 h4 h5
  exact ⟨⟨⟨θ t, θ' t, congrFun h5, congrFun h4⟩, h1.1, h2.1⟩, h1.2⟩

end BareCurves
