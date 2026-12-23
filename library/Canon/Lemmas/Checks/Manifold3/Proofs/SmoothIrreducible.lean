/-
Irreducible three-manifolds in terms of smooth spheres.
-/
import Canon.Bridge.Proofs.KneserMilnor.SphereBound
import Canon.Bridge.Proofs.KneserMilnor.Straighten
import Canon.Lemmas.Checks.SurfaceCurves.EmbeddedCircle
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.SphereRadialMap
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Recharting

/-!
# Irreducible three-manifolds in terms of smooth spheres

`Manifold3.IsIrreducible` asks bicollared topological spheres to bound balls.  In a smooth
three-manifold it is enough that the smoothly embedded spheres do.

## Main results

* `Checks.SmoothIrreducible.isIrreducible_iff`: a smooth three-manifold is irreducible exactly when
  every smoothly embedded sphere in its interior bounds a ball.
-/

open Set Metric Function Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Checks.SmoothIrreducible

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M]

/-- Bounding a ball is a topological property. -/
theorem boundsBall_image_homeomorph (e : M ≃ₜ M) {S : Set M} (h : Manifold3.BoundsBall S) :
    Manifold3.BoundsBall (e '' S) := by
  obtain ⟨f, hf, ho, hS⟩ := h
  refine ⟨e ∘ f, e.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact e.isOpenMap _ ho
  · rw [image_comp, hS]

variable [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A bicollared sphere in a smooth three-manifold becomes smooth after a homeomorphism of the
manifold. -/
theorem exists_homeomorph_isSmoothEmbedding {c : sphere (0 : E3) 1 × ℝ → M}
    (hc : IsOpenEmbedding c) :
    ∃ Θ : M ≃ₜ M, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (fun x => Θ (c (x, 0))) ∧
      ∀ x, (𝓡∂ 3).IsInteriorPoint (Θ (c (x, 0))) := by
  classical
  let P : Opens E3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let W : Opens M := ⟨range c, hc.isOpen_range⟩
  let e₀ : W ≃ₜ P := hc.isEmbedding.toHomeomorph.symm.trans
    (Manifold.SphereRadial.polarHomeomorph (E := E3))
  have hne : Nonempty P := ⟨⟨EuclideanSpace.single 0 1, fun h => by
    simpa using congrFun (congrArg WithLp.ofLp h) 0⟩⟩
  let eP : OpenPartialHomeomorph W E3 :=
    e₀.toOpenPartialHomeomorph.trans (P.openPartialHomeomorphSubtypeCoe hne)
  have hWi : ∀ w : W, (𝓡∂ 3).IsInteriorPoint w := fun w =>
    Canon.isInteriorPoint_of_mem_manifoldInterior (n := 3) ⟨eP, mem_univ _, mem_univ _⟩
  have hneW : Nonempty W := ⟨e₀.symm hne.some⟩
  have hMi : ∀ w : W, (𝓡∂ 3).IsInteriorPoint (w : M) := fun w =>
    Canon.isInteriorPoint_of_mem_manifoldInterior (n := 3)
      ⟨(W.openPartialHomeomorphSubtypeCoe hneW).symm.trans eP, by
        show (w : M) ∈ (W.openPartialHomeomorphSubtypeCoe hneW).target
        rw [Opens.openPartialHomeomorphSubtypeCoe_target]
        exact w.2, mem_univ _, mem_univ _⟩
  -- the collar as a manifold without boundary
  let := Canon.rechartedSpace (Homeomorph.refl W) hWi (ContinuousLinearEquiv.refl ℝ E3)
  have := Canon.isManifold_rechartedSpace (Homeomorph.refl W) hWi
    (ContinuousLinearEquiv.refl ℝ E3)
  obtain ⟨hto, hfrom⟩ := Canon.contMDiff_rechartedSpace (Homeomorph.refl W) hWi
    (ContinuousLinearEquiv.refl ℝ E3)
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  let j : sphere (0 : E3) 1 → P := fun x => ⟨x, ne_zero_of_mem_unit_sphere x⟩
  have hj : ContMDiff (𝓡 2) (𝓡 3) ∞ j := Manifold.contMDiff_opens_iff.2 contMDiff_coe_sphere
  obtain ⟨Ψ, D, hD, hΨ, hreg⟩ := KneserMilnor.exists_homeomorph_regular
    (M := P) (N := W) e₀.symm.isOpenEmbedding (isCompact_range hj.continuous)
  obtain ⟨Θ, hΘ, -⟩ := Canon.exists_homeomorph_extend
    W.isOpen.isOpenEmbedding_subtypeVal Ψ (hD.image e₀.symm.continuous) hΨ
  let F : P → M := fun p => Ψ (e₀.symm p)
  have hF : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ 3) ∞ F (j x) := fun x => by
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Ψ ∘ e₀.symm) (j x) := hreg (mem_range_self x)
    have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ 3) ∞ (id ∘ Ψ ∘ e₀.symm) (j x) := h1.comp
      (K := 𝓡∂ 3) (P := W) ((⟨Equiv.refl W, hto, hfrom⟩ : W ≃ₘ⟮𝓡 3, 𝓡∂ 3⟯ W).isLocalDiffeomorph _)
    exact h2.comp (K := 𝓡∂ 3) (P := M) (W.isLocalDiffeomorph_val _)
  have hg : ∀ x, Θ (c (x, 0)) = F (j x) := fun x => by
    have h1 : e₀ ⟨c (x, 0), mem_range_self _⟩ = j x := by
      refine (congrArg Manifold.SphereRadial.polarHomeomorph
        (hc.isEmbedding.toHomeomorph.symm_apply_apply (x, 0))).trans (Subtype.ext ?_)
      show Real.exp 0 • (x : E3) = x
      rw [Real.exp_zero, one_smul]
    rw [show F (j x) = Ψ (e₀.symm (j x)) from rfl, ← h1, e₀.symm_apply_apply, ← hΘ]
  have hgd : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ fun x => Θ (c (x, 0)) := fun x => by
    simp only [hg]
    exact (hF x).contMDiffAt.comp x (hj x)
  have hgi : ∀ x, (𝓡∂ 3).IsInteriorPoint (Θ (c (x, 0))) := fun x => by
    rw [hg]
    exact hMi _
  refine ⟨Θ, ⟨Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x =>
    isImmersionAtOfComplement_of_isInteriorPoint (by simp) (by simp) hgd (hgi x) ?_,
    (hgd.continuous.isClosedEmbedding fun x y hxy => ?_).isEmbedding⟩, hgi⟩
  · have hjd : MDifferentiableAt (𝓡 2) (𝓡 3) j x := (hj x).mdifferentiableAt (by simp)
    have hji : Injective (mfderiv (𝓡 2) (𝓡 3) j x) := by
      have h : Injective (mfderiv (𝓡 2) (𝓡 3) ((↑) : sphere (0 : E3) 1 → E3) x) := by
        convert! injective_mvfderiv_subtypeVal_sphere x
      rw [show ((↑) : sphere (0 : E3) 1 → E3) = Subtype.val ∘ j from rfl,
        mfderiv_comp x (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) hjd] at h
      exact Injective.of_comp h
    rw [show (fun x => Θ (c (x, 0))) = F ∘ j from funext hg,
      mfderiv_comp x ((hF x).contMDiffAt.mdifferentiableAt (by simp)) hjd]
    exact ((hF x).mfderivToContinuousLinearEquiv (by simp)).injective.comp hji
  · exact (Prod.ext_iff.1 (hc.injective (Θ.injective hxy))).1

/-- **A smooth three-manifold is irreducible if and only if every smoothly embedded sphere in its
interior bounds a ball.** -/
theorem isIrreducible_iff : Manifold3.IsIrreducible M ↔
    ∀ f : sphere (0 : E3) 1 → M, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f →
      (∀ x, (𝓡∂ 3).IsInteriorPoint (f x)) → Manifold3.BoundsBall (range f) := by
  refine ⟨fun h f hf hi => ?_, fun h c hc => ?_⟩
  · obtain ⟨B, hB, -, hB0⟩ := KneserMilnor.exists_disjoint_collars (m := 1) (fun _ => hf)
      (fun _ => hi) fun i j hij => (hij (Subsingleton.elim i j)).elim
    simpa only [hB0] using h (B 0) (hB 0)
  · obtain ⟨Θ, hΘ, hi⟩ := exists_homeomorph_isSmoothEmbedding hc
    have := boundsBall_image_homeomorph Θ.symm (h _ hΘ hi)
    rwa [← range_comp, show Θ.symm ∘ (fun x => Θ (c (x, 0))) = fun x => c (x, 0) from
      funext fun x => Θ.symm_apply_apply _] at this

end Checks.SmoothIrreducible
