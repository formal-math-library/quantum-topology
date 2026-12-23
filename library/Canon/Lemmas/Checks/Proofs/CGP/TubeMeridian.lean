/-
The meridians of a tube of a link of the 3-sphere drawn by a ribbon diagram.
-/
import Canon.CGP.SurgeryPresentation
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.RibbonGraph.EmbeddedDisc
import Canon.Lemmas.RibbonGraph.SphereGraph

/-!
# The meridians of a tube

Let a closed ribbon diagram draw the link `L` of the 3-sphere.  The boundary of a disc of a tube of
`L` that preserves orientation is a meridian of the annulus over the component.

## Main results

* `Checks.TubeMeridian.isMeridian_of_tube`
-/

open RibbonGraphB CategoryTheory MonoidalCategory Set Metric CGP
open scoped Manifold ContDiff

noncomputable section

namespace Checks.TubeMeridian

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}

/-- The velocity of the image of a curve of space under a map into the 3-sphere. -/
theorem mfderiv_comp_curve {f : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} {p v : ℝ × ℝ × ℝ} (hp : γ t = p)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f p) (hγ : HasDerivAt γ v t) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ γ) t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) f p v := by
  subst hp
  rw [mfderiv_comp t hf hγ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, ← hγ.deriv]
  rfl

/-- **The meridians of a tube.**  Let the points of the closed diagram `Λ`, read in the 3-sphere,
lie on the link `L`, and let the component `i` be the ribbon `ρ`, run through once in its direction.
Then the boundary of the disc of an orientation-preserving tube over the point of parameter `0` of
this component, run through counterclockwise, is a meridian of `ρ`. -/
theorem isMeridian_of_tube (hTb : Tb.PreservesOrientation (Manifold.sphereOrientation 3))
    (hΛ : ∀ q ∈ Λ.support, ∃ i t, sphereChart q = L i t) {ρ : Fin Λ.graph.ribbons} {i : Fin n}
    (hcore : ∀ s : ℝ,
      sphereChart (Λ.strand ρ s) = L i (2 * Real.pi * (outward (Λ.graph.dir ρ) * s)))
    {m : C(Circle, ↥((sphereGraph Λ).support)ᶜ)}
    (hm : ∀ z : Circle, (m z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Tb i (0, (z : ℂ))) :
    (sphereGraph Λ).IsMeridian ((sphereDrawing Λ).edge ρ) m := by
  let β : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p => Tb i (discCoords.symm p)
  have hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ β :=
    (Tb.contMDiff_self i).comp discCoords.symm.contDiff.contMDiff
  refine ⟨{p | |p.2.2| < Real.pi}, β, ?_, ?_, hβ.contMDiffOn, ?_, ?_, ?_, ?_, fun z => hm z⟩
  · exact isOpen_lt (by fun_prop) continuous_const
  · intro w _
    simpa using Real.pi_pos
  · rintro ⟨x, y, t⟩ ht ⟨x', y', t'⟩ ht' h
    obtain ⟨-, hw, k, hk⟩ := Tb.injective h
    have h1 : x = x' := congrArg Complex.re hw
    have h2 : y = y' := congrArg Complex.im hw
    simp only [mem_ofPred_eq, abs_lt] at ht ht'
    change t - t' = k * (2 * Real.pi) at hk
    have hk0 : k = 0 := by
      have hlt : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> by_contra hc <;> push Not at hc <;> nlinarith [Real.pi_pos]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    rw [h1, h2, hk]
  · intro p _
    have hp : discCoords (discCoords.symm p) = p := discCoords.apply_symm_apply p
    have h1 := Manifold.Orientation.PreservesAt.of_comp_right
      (preservesAt_discCoords (discCoords.symm p)) (ψ := β) (hTb i (discCoords.symm p))
      (hβ.mdifferentiable (by simp) _) discCoords.differentiableAt.mdifferentiableAt
    rwa [hp] at h1
  · intro w _ hw
    rw [sphereGraph_support] at hw
    obtain ⟨q, hq, hqw⟩ := hw
    obtain ⟨j, t, hjt⟩ := hΛ q hq
    have h1 : Tb j (t, 0) = Tb i (0, ⟨w.re, w.im⟩) := (Tb.core' j t).trans (hjt.symm.trans hqw)
    exact (Tb.injective h1).2.1.symm
  · set ε : ℝ := outward (Λ.graph.dir ρ) with hε
    have hε2 : ε * ε = 1 := by
      rw [hε, outward]
      split <;> norm_num
    let γ : ℝ → ℝ × ℝ × ℝ := fun s => (0, 0, 2 * Real.pi * (ε * s))
    have hc : β ∘ γ = sphereChart ∘ Λ.strand ρ := funext fun s =>
      (Tb.core' i _).trans (hcore s).symm
    have hγ0 : γ 0 = 0 := by simp [γ]
    have hγ : HasDerivAt γ (ε • ((0, 0, 2 * Real.pi) : ℝ × ℝ × ℝ)) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        (((hasDerivAt_id (0 : ℝ)).const_mul ε).const_mul (2 * Real.pi)))).congr_deriv ?_
      simp [mul_comm]
    have hβ0 : β 0 = sphereChart (Λ.strand ρ 0) := by
      rw [← hγ0]
      exact congrFun hc 0
    have hd : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0 (0, 0, 2 * Real.pi) :
        EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) sphereChart
          (Λ.strand ρ 0) (((1 : ℝ) * ε) • deriv (Λ.strand ρ) 0) := by
      let A : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0
      let B : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) sphereChart (Λ.strand ρ 0)
      have h1 : A (ε • (0, 0, 2 * Real.pi)) = B (deriv (Λ.strand ρ) 0) := by
        refine (mfderiv_comp_curve hγ0 (hβ.mdifferentiable (by simp) 0) hγ).symm.trans ?_
        rw [hc]
        exact mfderiv_comp_curve rfl ((contMDiff_stereoInv_coords _).mdifferentiableAt (by simp))
          ((Λ.strand_contDiff ρ).differentiable (by simp) 0).hasDerivAt
      change A _ = B _
      rw [one_mul, B.map_smul, ← h1, A.map_smul, smul_smul, hε2, one_smul]
    refine ⟨Λ.colouring.ribbon ρ, (0, 0, 2 * Real.pi),
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) sphereChart (Λ.strand ρ 0)
        ((1 : ℝ) • Λ.framing ρ 0 + (0 : ℝ) • deriv (Λ.strand ρ) 0) :
          EuclideanSpace ℝ (Fin 3)), (sphereDrawing Λ).isEdge ρ,
      ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hβ0.symm⟩, by positivity, ?_⟩
    exact ⟨_, ⟨ρ, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩,
      sigma_tangent_ext hβ0.symm (Prod.ext hd.symm rfl)⟩

end Checks.TubeMeridian
