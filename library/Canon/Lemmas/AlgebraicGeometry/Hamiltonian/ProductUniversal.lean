/-
The product of two Hamiltonian varieties, recognised by its two projections.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Algebra

/-!
# Products of Hamiltonian varieties and their projections

A Hamiltonian variety with two maps that make it the product of two varieties is their product as
a Hamiltonian variety when functions from different factors commute and each group moves only its
own factor.

## Main results

* `HamiltonianAlgebra.isomorphic_prod_iff`: the product of two Hamiltonian algebras in terms of the
  functions on its two factors.
-/

open TensorProduct
open FurtherTheorems.MooreTachikawa (Scaling)

namespace HamiltonianAlgebra

variable {ι κ : Type} {G : ι → ComplexAlgebraicGroup} {K : κ → ComplexAlgebraicGroup}
  {symplectic : Prop} {X : HamiltonianAlgebra G symplectic} {Y : HamiltonianAlgebra K symplectic}

/-- A Hamiltonian variety is the product of two others when it has projections to them that make
it the product of the underlying varieties and respect the brackets, when functions pulled back
from different factors commute, and when each group acts on its own factor alone, where it has its
comoment map. In the symplectic case the scalings act on both factors. -/
theorem isomorphic_prod_iff {Z : HamiltonianAlgebra (Sum.elim G K) symplectic} :
    Z.Isomorphic (X.prod Y) ↔
      ∃ (p : X.carrier →ₐ[ℂ] Z.carrier) (q : Y.carrier →ₐ[ℂ] Z.carrier),
        Function.Bijective (Algebra.TensorProduct.productMap p q) ∧
        (∀ a b, Z.poisson.bracket (p a) (p b) = p (X.poisson.bracket a b)) ∧
        (∀ a b, Z.poisson.bracket (q a) (q b) = q (Y.poisson.bracket a b)) ∧
        (∀ a b, Z.poisson.bracket (p a) (q b) = 0) ∧
        (∀ i g a b, (Z.action (.inl i)).act g (p a * q b) = p ((X.action i).act g a) * q b) ∧
        (∀ j g a b, (Z.action (.inr j)).act g (p a * q b) = p a * q ((Y.action j).act g b)) ∧
        (∀ i ξ, (Z.action (.inl i)).comoment ξ = p ((X.action i).comoment ξ)) ∧
        (∀ j ξ, (Z.action (.inr j)).comoment ξ = q ((Y.action j).comoment ξ)) ∧
        ∀ h t a b, (Z.scaling h).act t (p a * q b) =
          p ((X.scaling h).act t a) * q ((Y.scaling h).act t b) := by
  let P := X.poisson.tensorProduct Y.poisson
  let l := fun i ↦ (X.action i).extendLeft Y.poisson
  let r := fun j ↦ (Y.action j).extendRight X.poisson
  let s := fun h ↦ (X.scaling h).prod (Y.scaling h)
  have hP (a c b d) : P.bracket (a ⊗ₜ b) (c ⊗ₜ d) =
      X.poisson.bracket a c ⊗ₜ (b * d) + (a * c) ⊗ₜ Y.poisson.bracket b d :=
    PoissonAlgebra.tensorProductBracket_tmul _ _ a c b d
  have hl (i g a b) : (l i).act g (a ⊗ₜ b) = (X.action i).act g a ⊗ₜ b :=
    HamiltonianAction.act_extendLeft (X.action i) g a b
  have hr (j g a b) : (r j).act g (a ⊗ₜ b) = a ⊗ₜ (Y.action j).act g b :=
    HamiltonianAction.act_extendRight (Y.action j) g a b
  have hs (h t a b) : (s h).act t (a ⊗ₜ b) = (X.scaling h).act t a ⊗ₜ (Y.scaling h).act t b :=
    DFunLike.congr_fun (Scaling.prod_act (X.scaling h) (Y.scaling h) t) (a ⊗ₜ b)
  constructor
  · rintro ⟨e, eb, ea, em, es⟩
    let f : X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] Z.carrier := e.symm
    have fe {u v} (h : e u = v) : u = f v := (e.symm_apply_eq.2 h.symm).symm
    have ef (u) : e (f u) = u := e.apply_symm_apply u
    have hf (a b) : f (a ⊗ₜ 1) * f (1 ⊗ₜ b) = f (a ⊗ₜ b) := by simp [← map_mul]
    have fb (u v) : Z.poisson.bracket (f u) (f v) = f (P.bracket u v) :=
      fe ((eb _ _).trans (congrArg₂ (fun u v ↦ P.bracket u v) (ef u) (ef v)))
    refine ⟨f.toAlgHom.comp Algebra.TensorProduct.includeLeft,
      f.toAlgHom.comp Algebra.TensorProduct.includeRight, ?_, ?_, ?_, ?_,
      fun i g a b ↦ (congrArg _ (hf a b)).trans ((fe ((ea _ g _).trans
        ((congrArg ((l i).act g) (ef _)).trans (hl i g a b)))).trans (hf _ b).symm),
      fun j g a b ↦ (congrArg _ (hf a b)).trans ((fe ((ea _ g _).trans
        ((congrArg ((r j).act g) (ef _)).trans (hr j g a b)))).trans (hf a _).symm),
      fun i ξ ↦ fe (em _ ξ), fun j ξ ↦ fe (em _ ξ),
      fun h t a b ↦ (congrArg _ (hf a b)).trans ((fe ((es h t _).trans
        ((congrArg ((s h).act t) (ef _)).trans (hs h t a b)))).trans (hf _ _).symm)⟩
    · convert f.bijective
      ext u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add, hu, hv]
      | tmul a b => exact (Algebra.TensorProduct.productMap_apply_tmul _ _ a b).trans (hf a b)
    all_goals simp [fb, hP, HamiltonianAction.bracket_one]
  · rintro ⟨p, q, hpq, hp, hq, hc, hpl, hqr, hml, hmr, hsc⟩
    let f : X.carrier ⊗[ℂ] Y.carrier ≃ₐ[ℂ] Z.carrier := AlgEquiv.ofBijective _ hpq
    have hf (a b) : f (a ⊗ₜ b) = p a * q b := Algebra.TensorProduct.productMap_apply_tmul p q a b
    have hc' (a b) : Z.poisson.bracket (q b) (p a) = 0 := by
      rw [Z.poisson.bracket_skew_and_leibniz.1, hc, neg_zero]
    have fb (u v) : f (P.bracket u v) = Z.poisson.bracket (f u) (f v) := by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
      | tmul a b =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add v v' hv hv' => simp only [map_add, hv, hv']
        | tmul c d =>
          rw [hP, map_add, hf, hf, hf, hf, Z.poisson.leibniz, Z.poisson.bracket_skew_and_leibniz.2,
            Z.poisson.bracket_skew_and_leibniz.2, hc, hc', hp, hq, map_mul, map_mul]
          ring
    have ext {φ : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier}
        {ψ : Z.carrier →ₐ[ℂ] Z.carrier} (h : ∀ a b, ψ (p a * q b) = f (φ (a ⊗ₜ b))) (u) :
        ψ u = f (φ (f.symm u)) := by
      obtain ⟨u, rfl⟩ := f.surjective u
      rw [f.symm_apply_apply]
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a b => rw [hf, h]
    refine ⟨f.symm, fun u v ↦ f.symm_apply_eq.2 ?_, fun k g u ↦ f.symm_apply_eq.2 ?_,
      fun k ξ ↦ f.symm_apply_eq.2 ?_, fun h t ↦ fun u ↦ f.symm_apply_eq.2 (ext (φ := (s h).act t)
        (fun a b ↦ (hsc h t a b).trans (by rw [hs, hf])) u)⟩
    · exact (congrArg₂ (fun u v ↦ Z.poisson.bracket u v) (f.apply_symm_apply u)
        (f.apply_symm_apply v)).symm.trans (fb _ _).symm
    · obtain i | j := k
      · exact ext (φ := (l i).act g) (fun a b ↦ (hpl i g a b).trans
          ((hf _ b).symm.trans (congrArg f (hl i g a b)).symm)) u
      · exact ext (φ := (r j).act g) (fun a b ↦ (hqr j g a b).trans
          ((hf a _).symm.trans (congrArg f (hr j g a b)).symm)) u
    · obtain i | j := k
      · exact (hml i ξ).trans ((hf _ 1).trans (by simp)).symm
      · exact (hmr j ξ).trans ((hf 1 _).trans (by simp)).symm

end HamiltonianAlgebra
