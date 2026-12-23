/-
Recognition of product cylinders with p₁-structure, and their disjoint unions.
-/
import Canon.Bordism.P1.Cylinder
import Canon.Lemmas.Bordism.P1.Monoidal

/-!
# Product cylinders with `p₁`-structure

A bordism with `p₁`-structure from `M` to `M` is equivalent to the product cylinder when its manifold
is `[0, 1] × M`, with the standard collars and the product structure.  So the disjoint union of two
product cylinders is the product cylinder over the disjoint union.

## Main results

* `BordismB.P1Cobordism.equiv_cylinder_of_diffeomorph`: recognition of the product cylinder.
* `BordismB.P1Cobordism.cylinder_sum_equiv`: disjoint unions of product cylinders.
-/

open Set Function Manifold BordismB.P1Cylinder
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB.P1Cobordism

variable {M N : P1Surface}

/-- **Recognition of the product cylinder**: a diffeomorphism onto `[0, 1] × M` that carries the
collars to the standard ones and the structure to the product structure. -/
theorem equiv_cylinder_of_diffeomorph (C : P1Cobordism M M)
    (e : C.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, (𝓡∂ 1).prod (𝓡 2)⟯ (Icc (0 : ℝ) 1 × M.manifold.carrier))
    (hin : ∀ p, e (C.bordism.inCollar p) = cylinderInCollar M.manifold.carrier p)
    (hout : ∀ p, e (C.bordism.outCollar p) = cylinderOutCollar M.manifold.carrier p)
    (hp : ∀ (x : C.bordism.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) x),
      C.p1Structure.toFun x u = M.p1Structure.toFun (e x).2
        (fun _ => mvfderiv (𝓡∂ 3) (fun x => ((e x).1 : ℝ)) x u.2,
          mfderiv (𝓡∂ 3) (𝓡 2) (fun x => (e x).2) x u.2)) : C.Equiv (cylinder M) := by
  let ψ := e.trans (cylinderDiffeomorph M.manifold).symm
  have hψ : ∀ x, cylinderDiffeomorph M.manifold (ψ x) = e x := fun x =>
    (cylinderDiffeomorph M.manifold).apply_symm_apply (e x)
  refine Equiv.of_forall ψ ((preserves_of_cylinderInCollar C.bordism e hin).diffeomorph_trans
    (preserves_cylinderDiffeomorph_symm M.manifold)) (fun p => ?_) (fun p => ?_) fun x u => ?_
  · change (cylinderDiffeomorph M.manifold).symm (e (C.bordism.inCollar p)) = _
    rw [hin]
    rfl
  · change (cylinderDiffeomorph M.manifold).symm (e (C.bordism.outCollar p)) = _
    rw [hout]
    rfl
  · have hh : (fun x => ((e x).1 : ℝ)) = height M.manifold ∘ ψ :=
      funext fun x => congrArg (fun z => (z.1 : ℝ)) (hψ x).symm
    have hπ : (fun x => (e x).2) = proj M.manifold ∘ ψ := funext fun x => congrArg Prod.snd (hψ x).symm
    have hψd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) ψ x := ψ.mdifferentiable (by simp) x
    have h₁ : mvfderiv (𝓡∂ 3) (fun x => ((e x).1 : ℝ)) x u.2 =
        mvfderiv (𝓡∂ 3) (height M.manifold) (ψ x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) ψ x u.2) := by
      rw [hh]
      exact DFunLike.congr_fun (mfderiv_comp (I' := 𝓡∂ 3) x
        ((contMDiff_height M.manifold).mdifferentiableAt (by simp)) hψd) u.2
    have h₂ : tangentMap (𝓡∂ 3) (𝓡 2) (fun x => (e x).2) ⟨x, u.2⟩ =
        tangentMap (𝓡∂ 3) (𝓡 2) (proj M.manifold) (tangentMap (𝓡∂ 3) (𝓡∂ 3) ψ ⟨x, u.2⟩) := by
      rw [hπ]
      exact tangentMap_comp_at (I' := 𝓡∂ 3) _ ((contMDiff_proj M.manifold).mdifferentiableAt (by simp))
        hψd
    rw [hp, h₁]
    exact congrArg (fun v : TangentBundle (𝓡 2) M.manifold.carrier => M.p1Structure.toFun v.proj
      (fun _ => mvfderiv (𝓡∂ 3) (height M.manifold) (ψ x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) ψ x u.2), v.2)) h₂

/-- The disjoint union of two product cylinders is the product cylinder over the disjoint union. -/
theorem cylinder_sum_equiv (M M' : P1Surface) :
    ((cylinder M).sum (cylinder M')).Equiv (cylinder (M.sum M')) := by
  let e : ((cylinder M).sum (cylinder M')).bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × (M.sum M').manifold.carrier) :=
    (Diffeomorph.sumCongrModel (cylinderDiffeomorph M.manifold)
      (cylinderDiffeomorph M'.manifold)).trans
      (Diffeomorph.prodSumDistrib (𝓡 2) (𝓡∂ 1) M.manifold.carrier M'.manifold.carrier
        (Icc (0 : ℝ) 1) ∞).symm
  refine equiv_cylinder_of_diffeomorph _ e ?_ ?_ ?_
  · rintro ⟨t, x | x⟩ <;> rfl
  · rintro ⟨t, x | x⟩ <;> rfl
  · rintro (x | x) u
    · have h₁ := mfderiv_comp_inl (I := 𝓡∂ 3) (I₂ := 𝓘(ℝ, ℝ)) (fun x => ((e x).1 : ℝ)) x
      have h₂ := (mfderiv_inl_comp (I := 𝓡 2) (M' := M'.manifold.carrier) (I₂ := 𝓡∂ 3)
        (proj M.manifold) x).symm.trans
          (mfderiv_comp_inl (I := 𝓡∂ 3) (I₂ := 𝓡 2) (fun x => (e x).2) x)
      exact congrArg₂ (fun (a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (b : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =>
          M.p1Structure.toFun (proj M.manifold x) (fun _ => a u.2, b u.2)) h₁ h₂
    · have h₁ := mfderiv_comp_inr (I := 𝓡∂ 3) (I₂ := 𝓘(ℝ, ℝ)) (fun x => ((e x).1 : ℝ)) x
      have h₂ := (mfderiv_inr_comp (I := 𝓡 2) (M := M.manifold.carrier) (I₂ := 𝓡∂ 3)
        (proj M'.manifold) x).symm.trans
          (mfderiv_comp_inr (I := 𝓡∂ 3) (I₂ := 𝓡 2) (fun x => (e x).2) x)
      exact congrArg₂ (fun (a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (b : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =>
          M'.p1Structure.toFun (proj M'.manifold x) (fun _ => a u.2, b u.2)) h₁ h₂

end BordismB.P1Cobordism
