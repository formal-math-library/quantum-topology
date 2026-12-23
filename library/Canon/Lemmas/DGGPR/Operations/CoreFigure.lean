/-
The figure of a drawn graph at a point of a core over a marked point.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.CGP.GluingExists.CoreFigure

/-!
# Figures at the points of a core

Where a ribbon of a graph coloured by a category runs along a core over a marked point of a
surface, its image consists of the vectors along the line over the point with the framing of the
point.

## Main definitions

* `DGGPR.coreFigure`: the figure over a marked point at one parameter.

## Main results

* `DGGPR.image_at_core`: the image of the figure at a point of a core.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open CGP.GluingExists (mfderiv_velocity)

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} {F : BordismB.ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- The figure over a marked point at the parameter `s` of a bicollar. -/
def coreFigure (Ψ : ℝ × F.carrier → X) (p : MarkedPoint C F) (s : ℝ) :
    Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ c : ℝ,
    z = ⟨Ψ (s, p.pt),
      (α * outward p.positive) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) s 1,
      β • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (s, y)) p.pt p.vec +
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) s 1,
      p.colour⟩}

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A' B' : Boundary C}

/-- **The image of a drawing at a point of a core.** -/
theorem image_at_core (D : Diagram A' B') {Ψ : ℝ × F.carrier → X}
        {φ : ℝ × ℝ × ℝ → X} {g : ℝ × ℝ → F.carrier} {A : ℝ × ℝ × ℝ → ℝ × ℝ} {l : ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ} {γ' ν a v : ℝ × ℝ} {p : MarkedPoint C F} {t : ℝ}
    (hΨ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (l t, p.pt))
    (hφd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ ((γ t).1, (γ t).2, t))
    (hφ : φ =ᶠ[𝓝 (((γ t).1, (γ t).2, t) : ℝ × ℝ × ℝ)] fun x => Ψ (l x.2.2, g (A x)))
    (hA : DifferentiableAt ℝ A ((γ t).1, (γ t).2, t))
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a) (hl : DifferentiableAt ℝ l t)
    (hl' : 0 < deriv l t) (hγ : HasDerivAt γ γ' t)
    (hAa : ∀ᶠ s in 𝓝 t, A ((γ s).1, (γ s).2, s) = a)
    (hAv : fderiv ℝ A ((γ t).1, (γ t).2, t) (ν.1, ν.2, 0) = v)
    (hga : g a = p.pt) (hgv : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a v = p.vec)
    (hD : ((((γ t).1, (γ t).2, t), outward p.positive • (γ'.1, γ'.2, 1), (ν.1, ν.2, 0),
      p.colour) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ D.figure.1) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
      (⟨φ z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z.1 z.2.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      {z ∈ D.figure.1 | z.1 = ((γ t).1, (γ t).2, t)} = coreFigure Ψ p (l t) := by
  set x : ℝ × ℝ × ℝ := ((γ t).1, (γ t).2, t) with hx
  have hAx : A x = a := hAa.self_of_nhds
  have hpt : φ x = Ψ (l t, p.pt) := by
    refine hφ.self_of_nhds.trans ?_
    simp only [hAx, hga]
    rfl
  set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x with hL
  set d : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => Ψ (s, p.pt)) (l t) 1
  set S : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (l t, y)) p.pt p.vec
  -- along the core
  have htan : L (γ'.1, γ'.2, 1) = deriv l t • d := by
    have hc : HasDerivAt (fun s => ((γ s).1, (γ s).2, s)) (γ'.1, γ'.2, (1 : ℝ)) t :=
      hγ.fst.prodMk (hγ.snd.prodMk (hasDerivAt_id t))
    refine (mfderiv_velocity hφd hc).trans ?_
    have he : (φ ∘ fun s => ((γ s).1, (γ s).2, s)) =ᶠ[𝓝 t] (fun s => Ψ (s, p.pt)) ∘ l := by
      filter_upwards [hc.continuousAt.eventually hφ, hAa] with s hs hs'
      simp only [Function.comp_apply, hs, hs', hga]
    have hline : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => Ψ (s, p.pt)) (l t) :=
      hΨ.comp (l t) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    rw [he.mfderiv_eq, mfderiv_comp t hline hl.mdifferentiableAt, mfderiv_eq_fderiv,
      hl.hasDerivAt.hasFDerivAt.fderiv]
    show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => Ψ (s, p.pt)) (l t)
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv l t) 1) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply_one]
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => Ψ (s, p.pt)) (l t))
      (mul_one (deriv l t)).symm).trans ?_
    exact map_smul _ (deriv l t) (1 : ℝ)
  -- across the core
  have hnor : L (ν.1, ν.2, 0) = S := by
    set c : ℝ → ℝ × ℝ × ℝ := fun s => x + s • (ν.1, ν.2, 0)
    have hc : HasDerivAt c (ν.1, ν.2, 0) 0 := by
      simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const
        ((ν.1, ν.2, 0) : ℝ × ℝ × ℝ)).const_add x
    have hc0 : c 0 = x := by simp [c]
    have hφ0 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (c 0) := by rw [hc0]; exact hφd
    refine (congrArg (fun y => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ y (ν.1, ν.2, 0) :
      EuclideanSpace ℝ (Fin (2 + 1)))) hc0.symm).trans ((mfderiv_velocity hφ0 hc).trans ?_)
    have he : (φ ∘ c) =ᶠ[𝓝 0] (fun y => Ψ (l t, y)) ∘ g ∘ A ∘ c := by
      have hh : ∀ᶠ s in 𝓝 (0 : ℝ), φ (c s) = Ψ (l (c s).2.2, g (A (c s))) :=
        hc.continuousAt.eventually (hc0 ▸ hφ)
      filter_upwards [hh] with s hs
      simp only [Function.comp_apply, hs]
      simp [c, hx]
    have hAc : HasDerivAt (A ∘ c) v 0 := by
      rw [← hAv]
      exact (show HasFDerivAt A (fderiv ℝ A x) (c 0) from hc0 ▸ hA.hasFDerivAt).comp_hasDerivAt 0 hc
    have hAc0 : (A ∘ c) 0 = a := by simp only [Function.comp_apply, hc0, hAx]
    have hsurf : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (l t, y)) p.pt :=
      hΨ.comp p.pt (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have hg' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g ((A ∘ c) 0) := by rw [hAc0]; exact hg
    have hsurf' : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (l t, y))
        ((g ∘ A ∘ c) 0) := by
      simp only [Function.comp_apply] at hAc0 ⊢
      rw [hAc0, hga]
      exact hsurf
    rw [he.mfderiv_eq, mfderiv_comp 0 hsurf' (hg'.comp 0 hAc.differentiableAt.mdifferentiableAt),
      mfderiv_comp 0 hg' hAc.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hAc.hasFDerivAt.fderiv]
    show mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (l t, y)) ((g ∘ A ∘ c) 0)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g ((A ∘ c) 0)
        (ContinuousLinearMap.toSpanSingleton ℝ v 1)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply_one]
    simp only [Function.comp_apply] at hAc0 ⊢
    rw [hAc0]
    refine (congrArg (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (l t, y)) (g a)) hgv).trans ?_
    exact congrArg (fun y => (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (l t, y)) y
      (p.vec : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin (2 + 1)))) hga
  have h1 : ∀ α : ℝ, L (α • outward p.positive • (γ'.1, γ'.2, (1 : ℝ))) =
      (α * deriv l t * outward p.positive) • d := fun α => by
    simp only [map_smul, htan, smul_smul]
    exact congrArg (· • d) (by ring)
  rw [D.figure_fst_at hD]
  ext z
  constructor
  · rintro ⟨_, ⟨α, hα, β, hβ, c, rfl⟩, rfl⟩
    refine ⟨α * deriv l t, mul_pos hα hl', β, hβ, c * deriv l t * outward p.positive,
      figurePoint_ext hpt (h1 α) ?_ _⟩
    show L _ = β • S + (c * deriv l t * outward p.positive) • d
    rw [map_add, map_smul, hnor, h1]
  · rintro ⟨α, hα, β, hβ, c, rfl⟩
    refine ⟨_, ⟨α / deriv l t, div_pos hα hl', β, hβ,
      c / deriv l t * outward p.positive, rfl⟩, figurePoint_ext hpt ?_ ?_ _⟩
    · show L _ = (α * outward p.positive) • d
      rw [h1, div_mul_cancel₀ _ hl'.ne']
    · show L _ = β • S + c • d
      rw [map_add, map_smul, hnor, h1]
      refine congrArg (β • S + · • d) ?_
      cases p.positive <;> simp [outward] <;> field_simp

end DGGPR

end
