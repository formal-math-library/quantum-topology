/-
The S-move from a map that exchanges two crossing curves.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.TwistLoopRelation
import Mathlib.Algebra.DirectSum.Module

/-!
# The S-move from an exchange of two crossing curves

A space is the sum of the images of the spaces `Hom(𝟙, V ⊗ (j ⊗ j*))` under maps `G j`.  Let `A`
multiply the image of `G j` by the twist of `j`, let `X` be invertible with `X²` commuting with
`A`, and let functionals `Ψ q`, which see only the image of `G q` and see it faithfully, take `X` to
the loop operator.  Then a scalar multiple of `A X A X⁻¹ A` is given by the loop maps.

## Main results

* `BordismPresentation.apply_eq_sum_loopWord`.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped DirectSum

universe v u w

noncomputable section

namespace BordismPresentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [IsFusion ℂ C] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} {M : Type w} [AddCommGroup M] [Module ℂ M]

/-- **The S-move.**  With `A` the twists on the summands, `X²` commuting with `A`, and `X` read by
`Ψ` as the loop operator, the map `F = s A X A X⁻¹ A` is given by the loop maps when
`s r / τ⁻ = 1`. -/
theorem apply_eq_sum_loopWord (h : IsModular ℂ θ) {r : ℂ} (hr : r ^ 2 = premodularDim ℂ θ)
    (V : C) (G : ∀ j : SimpleClass C, (𝟙_ C ⟶ tensorWord [V, j.out, (j.out)ᘁ]) →ₗ[ℂ] M)
    (hG : Function.Bijective (DirectSum.toModule ℂ (SimpleClass C) M G)) (A X : M ≃ₗ[ℂ] M)
    (hA : ∀ j u, A (G j u) = twistScalar ℂ θ j.out • G j u)
    (hXA : ∀ x, X (X (A x)) = A (X (X x)))
    (Ψ : ∀ q : SimpleClass C, M →ₗ[ℂ] (𝟙_ C ⟶ tensorWord [V, q.out, (q.out)ᘁ]))
    (hΨ : ∀ q j, q ≠ j → ∀ u, Ψ q (G j u) = 0)
    (hΨb : ∀ q, Function.Bijective fun u => Ψ q (G q u))
    (hX : ∀ p q u, Ψ q (X (G p u)) =
      (ribbonScalarDim ℂ θ q.out / r) • (u ≫ loopWord θ V p.out q.out))
    (F : M → M) (s : ℂ) (hs : s * (r / gaussSum ℂ θ (-1)) = 1)
    (hF : ∀ x, F x = s • A (X (A (X.symm (A x))))) (p : SimpleClass C)
    (u : 𝟙_ C ⟶ tensorWord [V, p.out, (p.out)ᘁ]) :
    F (G p u) = ∑ q : SimpleClass C,
      G q ((ribbonScalarDim ℂ θ q.out / r) • (u ≫ loopWord θ V p.out q.out)) := by
  classical
  set e := LinearEquiv.ofBijective _ hG with he
  let c : ∀ j : SimpleClass C, M →ₗ[ℂ] (𝟙_ C ⟶ tensorWord [V, j.out, (j.out)ᘁ]) := fun j =>
    DirectSum.component ℂ (SimpleClass C) _ j ∘ₗ e.symm.toLinearMap
  have hc : ∀ x y, (∀ j, c j x = c j y) → x = y := fun x y hxy =>
    e.symm.injective (DirectSum.ext_component ℂ hxy)
  have hGe : ∀ j u, e.symm (G j u) = DirectSum.lof ℂ _ _ j u := fun j u =>
    e.symm_apply_eq.2 (by simp [he])
  have hcG : ∀ j u, c j (G j u) = u := fun j u => by simp [c, hGe]
  have hcG' : ∀ j k, j ≠ k → ∀ u, c j (G k u) = 0 := fun j k hjk u => by
    simp [c, hGe, DirectSum.component.of, hjk.symm]
  have hx : ∀ x, x = ∑ j, G j (c j x) := fun x => hc _ _ fun j => by
    rw [map_sum, Finset.sum_eq_single j (fun k _ hk => hcG' j k hk.symm _) (by simp), hcG]
  let K : ∀ q : SimpleClass C, (𝟙_ C ⟶ tensorWord [V, q.out, (q.out)ᘁ]) ≃ₗ[ℂ]
      (𝟙_ C ⟶ tensorWord [V, q.out, (q.out)ᘁ]) := fun q =>
    LinearEquiv.ofBijective (Ψ q ∘ₗ G q) (hΨb q)
  have hΨK : ∀ q x, Ψ q x = K q (c q x) := fun q x => by
    conv_lhs => rw [hx x, map_sum]
    exact Finset.sum_eq_single q (fun k _ hk => hΨ q k hk.symm _) (by simp)
  let L : ((q : SimpleClass C) → (𝟙_ C ⟶ tensorWord [V, q.out, (q.out)ᘁ])) →ₗ[ℂ] M :=
    ∑ q, G q ∘ₗ LinearMap.proj q
  have hcL : ∀ f j, c j (L f) = f j := fun f j => by
    simp only [L, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      map_sum]
    rw [Finset.sum_eq_single j (fun k _ hk => hcG' j k hk.symm _) (by simp), hcG]
  let P : M ≃ₗ[ℂ] M :=
    LinearEquiv.ofLinearMap (L ∘ₗ LinearMap.pi fun q => (K q).toLinearMap ∘ₗ c q)
      (L ∘ₗ LinearMap.pi fun q => (K q).symm.toLinearMap ∘ₗ c q)
      (LinearMap.ext fun x => hc _ _ fun j => by simp [hcL])
      (LinearMap.ext fun x => hc _ _ fun j => by simp [hcL])
  have hcA : IsTwistOperator θ c A.toLinearMap := fun j x => by
    conv_lhs => rw [hx x, map_sum, map_sum]
    rw [Finset.sum_eq_single j (fun k _ hk => by
      simp [hA, hcG' j k hk.symm]) (by simp)]
    simp [hA, hcG]
  let D : M →ₗ[ℂ] M := (X.trans P).toLinearMap
  have hD : IsLoopOperator θ V r c D := fun j x => by
    have h1 : c j (D x) = Ψ j (X x) := by simp [D, P, hcL, hΨK]
    conv_lhs => rw [h1, hx x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hX i j (c i x)
  have hPA : ∀ x, P (A x) = A (P x) := fun x => hc _ _ fun j => by
    have h1 := hcA j x
    have h2 := hcA j (P x)
    simp only [LinearEquiv.coe_coe] at h1 h2
    rw [h2]
    simp [P, hcL, h1]
  have hBD := comp_loop_eq_loop_comp h hc (A := A.toLinearMap)
    (B := (X.symm.trans (A.trans X)).toLinearMap) X P hD hcA (fun _ => rfl) hPA hXA
    (fun x => by simp)
  have key := twist_conj_twist_eq_loop h hr V c hc A (X.symm.trans (A.trans X)).toLinearMap
    hD hcA (X.trans P).surjective hBD (G p u)
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply] at key
  rw [hF, key, smul_smul, hs, one_smul]
  refine hc _ _ fun j => ?_
  rw [hD, map_sum, Finset.sum_eq_single j (fun k _ hk => hcG' j k hk.symm _) (by simp),
    Finset.sum_eq_single p (fun k _ hk => by simp [hcG' k p hk]) (by simp), hcG, hcG]

end BordismPresentation

end
