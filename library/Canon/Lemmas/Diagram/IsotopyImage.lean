/-
The image of a renumbered and reparametrised diagram under a compactly supported isotopy.
-/
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Diagram.StraightenCrossing

/-!
# Images of diagrams under isotopies of the plane

## Main results

* `Diagram.PlaneDiagram.exists_planeIsotopic_image`: the end of an isotopy of the plane, applied
  to the curves after a numbering and changes of parameter, gives a plane isotopic diagram.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram.PlaneDiagram

variable {n : ℕ}

/-- The end of an isotopy of the plane carries the curves of `D`, renumbered and with new
parameters, to a diagram plane isotopic to `D`. -/
theorem exists_planeIsotopic_image (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n))
    {φ : Fin n → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i)) {C : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hψ : CompactFamily.IsIsotopy C ψ) :
    ∃ D₁ : PlaneDiagram n, D.PlaneIsotopic D₁ ∧ (∀ i t, D₁ i t = ψ 1 (D (σ i) (φ i t))) ∧
      ∀ i t, D₁.IsOver i t ↔ D.IsOver (σ i) (φ i t) := by
  have hderiv : ∀ i t, deriv (fun t => D (σ i) (φ i t)) t =
      deriv (φ i) t • deriv (D (σ i)) (φ i t) := fun i t =>
    ((((D.contDiff (σ i)).differentiable (by simp) _).hasDerivAt).scomp t
      ((hφ i).1.differentiable (by simp) t).hasDerivAt).deriv
  have hsame : ∀ {i j : Fin n} {s t : ℝ},
      SameParam (σ i) (σ j) (φ i s) (φ j t) → SameParam i j s t := by
    intro i j s t hst
    obtain rfl := σ.injective hst.1
    exact (sameParam_reparam_iff hφ).1 ⟨rfl, hst.2⟩
  let D₀ : PlaneDiagram n :=
    { toFun := fun i t => D (σ i) (φ i t)
      contDiff' := fun i => (D.contDiff _).comp (hφ i).1
      periodic' := fun i t => by
        show D (σ i) (φ i (t + 2 * Real.pi)) = _
        rw [(hφ i).2.1]
        exact D.periodic _ _
      deriv_ne_zero' := fun i t => by
        rw [hderiv]
        exact smul_ne_zero ((hφ i).2.2 t).ne' (D.deriv_ne_zero _ _)
      transversal' := fun i j s t h hne => by
        rw [hderiv, hderiv]
        have hli := (D.transversal h fun h' => hne (hsame h')).units_smul
          ![Units.mk0 _ ((hφ i).2.2 s).ne', Units.mk0 _ ((hφ j).2.2 t).ne']
        convert hli using 1
        funext l
        fin_cases l <;> rfl
      no_triple' := fun i j l s t u h h' =>
        (D.no_triple h h').imp (fun e => hsame e) (Or.imp (fun e => hsame e) fun e => hsame e)
      IsOver := fun i t => D.IsOver (σ i) (φ i t)
      isOver_periodic' := fun i t => by
        rw [(hφ i).2.1]
        exact D.isOver_periodic _ _
      isOver_crossing' := fun i s h => by
        obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing h
        obtain ⟨u, hu⟩ := (hφ (σ.symm j)).surjective t
        refine ⟨σ.symm j, u, by rw [hu, σ.apply_symm_apply]; exact h1, fun hs => h2 ?_⟩
        have h3 := (sameParam_reparam_iff hφ).2 hs
        rw [hu] at h3
        exact ⟨by rw [h3.1, σ.apply_symm_apply], h3.2⟩
      isOver_xor' := fun i j s t h hne => D.isOver_xor h fun h' => hne (hsame h') }
  let g : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) := fun s =>
    { toFun := ψ s
      invFun := Function.invFun (ψ s)
      left_inv := Function.leftInverse_invFun (hψ.bijective s).1
      right_inv := Function.rightInverse_invFun (hψ.bijective s).2
      contMDiff_toFun := (hψ.contDiff_apply s).contMDiff
      contMDiff_invFun := (hψ.inverse.contDiff_apply s).contMDiff }
  refine ⟨D₀.mapDiffeo (g 1), ⟨σ, φ, hφ, ⟨inferInstance, inferInstance, g,
    contMDiff_line_prod_of_contDiff hψ.contDiff, ?_, rfl⟩, fun _ _ => Iff.rfl⟩,
    fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  ext x : 1
  exact hψ.zero x

end Diagram.PlaneDiagram
