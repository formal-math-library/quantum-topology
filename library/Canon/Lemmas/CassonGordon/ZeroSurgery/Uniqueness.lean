import Canon.Lemmas.CassonGordon.ZeroSurgery.Regluing
import Canon.Lemmas.CassonGordon.ZeroSurgery.TubeChange
import Canon.Lemmas.CassonGordon.ZeroSurgery.TubePushOut

/-!
# Uniqueness of the zero surgery along the lift of a knot

Two zero surgeries of a cyclic branched cover along the lift of the knot are diffeomorphic by an
orientation-preserving diffeomorphism that is compatible, on first homology, with the inclusions
of the complement of the lift and carries meridian class to meridian class.

## Main results

* `Knot.IsSmoothCyclicBranchedCover.exists_diffeomorph_zeroSurgery`: uniqueness.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology Metric Set
open SingularHomology CassonGordon
open Knot.IsZeroSurgeryOfLift

noncomputable section

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}

/-- The class of the meridian of a zero surgery is the image of that of the meridian of the
tube. -/
theorem IsZeroSurgeryOfLift.IsZeroFramedTube.chainClass_chainImage_eq
    (hν : IsZeroFramedTube K o p ν) {X : Type} [TopologicalSpace X]
    (f : C(↥((p ⁻¹' K.carrier)ᶜ), X)) {γ : C(Circle, ↥((p ⁻¹' K.carrier)ᶜ))}
    (hγ : ∀ v, (γ v : M) = ν (1, (2 : ℂ)⁻¹ * v)) :
    chainClass (chainImage f (Finsupp.single (circleSimplex γ) 1)) =
      integralH1.map f
        (integralH1.map (meridianCurve hν.openTube_mem_iff) integralH1.circleGenerator) := by
  have hγ' : γ = hν.roundCurve ⟨2⁻¹, by norm_num, by norm_num⟩ := ContinuousMap.ext fun v =>
    Subtype.ext ((hγ v).trans (congrArg (fun w => ν ((1 : Circle), w))
      (by simp [Complex.real_smul])))
  have e : chainClass (chainImage f (Finsupp.single (circleSimplex γ) 1)) =
      integralH1.map f (integralH1.map γ integralH1.circleGenerator) := by
    rw [chainImage, Finsupp.mapDomain_single, ← integralH1.map_comp_apply,
      ← integralH1.chainClass_circleSimplex]
    rfl
  rw [e, hγ', integralH1.map_eq_of_homotopic
    (hν.homotopic_roundCurve _ ⟨_, squeezedRadius_mem_Ioo⟩), ← hν.meridianCurve_eq]

namespace IsSmoothCyclicBranchedCover

variable {n : ℕ} {N N' : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) ∞ N'] {oN : Manifold.Orientation (𝓡 3) N}
  {oN' : Manifold.Orientation (𝓡 3) N'} {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)}
  {f' : C(↥((p ⁻¹' K.carrier)ᶜ), N')} {μ : integralH1 N} {μ' : integralH1 N'}

/-- **Uniqueness of the zero surgery along the lift.** -/
theorem exists_diffeomorph_zeroSurgery (h : IsSmoothCyclicBranchedCover n K o p)
    (hN : IsLiftMeridian K o p oN f μ)
    (hN' : IsLiftMeridian K o p oN' f' μ') :
    ∃ H : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N', oN.Preserves oN' H ∧
      (∀ y, integralH1.map ⟨H, H.continuous⟩ (integralH1.map f y) = integralH1.map f' y) ∧
      integralH1.map ⟨H, H.continuous⟩ μ = μ' := by
  have : T2Space M := h.1.t2Space
  obtain ⟨-, ν, ψ, γ, hν, hψ, hf, hγ, rfl⟩ := hN
  obtain ⟨-, ν', ψ', γ', hν', hψ', hf', hγ', rfl⟩ := hN'
  obtain ⟨-, -, hsrc, νN, hνN, htgt, hor, hform⟩ := hψ
  obtain ⟨-, -, hsrc', νN', hνN', htgt', hor', hform'⟩ := hψ'
  obtain ⟨Ξ, ρ, hρ, hΞo, hnear, hmem, hsupp, hmer⟩ := h.exists_diffeomorph_tubeChange hν hν'
  have hin : ∀ {ν₀ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞},
      IsZeroFramedTube K o p ν₀ → ∀ (u v : Circle) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
        ν₀ (u, s • (v : ℂ)) ∈ (p ⁻¹' K.carrier)ᶜ := fun hν₀ u v s hs =>
    hν₀.2.2.2.1 (u, s • (v : ℂ)) (hν₀.1.symm.subset ⟨mem_univ _,
      by simp [abs_of_pos hs.1, Circle.norm_coe, hs.2]⟩)
      (smul_ne_zero hs.1.ne' (Circle.coe_ne_zero v))
  have hR : IsRegluing ((p ⁻¹' K.carrier)ᶜ) ψ ψ' νN νN' ν ν' Ξ ρ :=
    { source_eq := ⟨hsrc, hsrc'⟩
      tube_source := ⟨hνN, hνN'⟩
      target_eq := ⟨htgt, htgt'⟩
      coord := fun u v s hs => ⟨hin hν u v s hs, hform u v s hs, hin hν' u v s hs, hform' u v s hs⟩
      mem_iff := fun x => not_congr (hmem x)
      radius := hρ
      near := hnear }
  obtain ⟨H, hHo, hH⟩ := hR.exists_diffeomorph_surgery hor hor' hΞo
  -- on the complement it is the change of tubes, which is the identity on first homology
  let g : C(↥((p ⁻¹' K.carrier)ᶜ), ↥((p ⁻¹' K.carrier)ᶜ)) :=
    ⟨fun x => ⟨Ξ x, mt (hmem x).1 x.2⟩, (Ξ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hg : integralH1.map g = LinearMap.id :=
    hν.map_eq_id_of_fixed g fun x hx => Subtype.ext (hsupp x hx)
  have hcomp : (⟨H, H.continuous⟩ : C(N, N')).comp f = f'.comp g := ContinuousMap.ext fun x =>
    (congrArg H (hf x)).trans ((hH x x.2).trans (hf' (g x)).symm)
  have hmap : ∀ y,
      integralH1.map ⟨H, H.continuous⟩ (integralH1.map f y) = integralH1.map f' y := fun y => by
    rw [← integralH1.map_comp_apply, hcomp, integralH1.map_comp_apply, hg, LinearMap.id_apply]
  refine ⟨H, hHo, hmap, ?_⟩
  rw [hν.chainClass_chainImage_eq f hγ, hν'.chainClass_chainImage_eq f' hγ', hmap, hmer]

end IsSmoothCyclicBranchedCover

end Knot
