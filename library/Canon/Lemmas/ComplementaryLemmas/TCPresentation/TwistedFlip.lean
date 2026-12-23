import Canon.Lemmas.TensorCat.CommModules.Product
import Canon.TensorCat.TC.Presentation

/-!
# A presentation that is no exchange of the factors

The modules over `k × k` are the product of these modules and the vector spaces. The standard
presentation in the other order, twisted by the exchange of the two factors of `k × k`, is not
an exchange of the factors in the sense of `TensorCat.FinTensorCat.Product.IsFlip`: on the module
`k` on which the first factor acts the two values are annihilated by different idempotents.
-/

universe w

open CategoryTheory MonoidalCategory TensorProduct TensorCat TensorCat.CommModules

namespace ComplementaryLemmas.TCPresentation

/-- The presentation of the modules over `k × k` as the product of the vector spaces and these
modules that is twisted by the exchange of the two factors of `k × k` is no exchange of the
standard presentation as the product of these modules and the vector spaces. -/
theorem not_isFlip_pairVectProduct_twisted (k : Type w) [Field k] :
    ¬ (commProduct (Algebra.TensorProduct.rid k k (k × k))).IsFlip
      (commProduct ((Algebra.TensorProduct.lid k (k × k)).trans
        (AlgEquiv.ofRingEquiv (f := (RingEquiv.prodComm : k × k ≃+* k × k)) fun _ => rfl))) := by
  rintro ⟨φ, -⟩
  let : Module (k × k) k := Module.compHom k (RingHom.fst k k)
  have : Module.Finite (k × k) k := ⟨⟨{1}, by
    rw [Finset.coe_singleton, eq_top_iff]
    intro x _
    exact Submodule.mem_span_singleton.2 ⟨(x, 0), mul_one x⟩⟩⟩
  let X : FGModuleCat.{w} (k × k) := FGModuleCat.of (k × k) k
  let Y : FGModuleCat.{w} k := FGModuleCat.of k k
  let e₁ := Algebra.TensorProduct.rid k k (k × k)
  let e₂ := (Algebra.TensorProduct.lid k (k × k)).trans
    (AlgEquiv.ofRingEquiv (f := (RingEquiv.prodComm : k × k ≃+* k × k)) fun _ => rfl)
  let ψ : prodObj e₁ X Y ≅ prodObj e₂ Y X := φ X Y
  have h₁ : ∀ z : prodObj e₁ X Y, ((0, 1) : k × k) • z = 0 := fun z => by
    induction z using prodObj_induction e₁ with
    | zero => exact smul_zero _
    | add z z' hz hz' => rw [smul_add, hz, hz', add_zero]
    | tmul x y =>
      have he : e₁ (((0, 1) : k × k) ⊗ₜ[k] (1 : k)) = (0, 1) := by
        rw [Algebra.TensorProduct.rid_tmul, one_smul]
      have hx : ((0, 1) : k × k) • x = 0 := zero_mul (M₀ := k) x
      rw [← he, map_tmul_smul_prodObj_tmul, hx]
      exact TensorProduct.zero_tmul _ _
  have h₂ : ∀ z : prodObj e₂ Y X, ((0, 1) : k × k) • z = z := fun z => by
    induction z using prodObj_induction e₂ with
    | zero => exact smul_zero _
    | add z z' hz hz' => rw [smul_add, hz, hz']
    | tmul y x =>
      have he : e₂ ((1 : k) ⊗ₜ[k] ((1, 0) : k × k)) = (0, 1) := by
        change (RingEquiv.prodComm : k × k ≃+* k × k) (Algebra.TensorProduct.lid k (k × k) _) = _
        rw [Algebra.TensorProduct.lid_tmul, one_smul]
        rfl
      have hx : ((1, 0) : k × k) • x = x := one_mul (M := k) x
      rw [← he, map_tmul_smul_prodObj_tmul, hx, one_smul]
  have h₃ : prodObj.tmul e₁ (X := X) (Y := Y) (1 : k) (1 : k) ≠ 0 := fun h => by
    let f : X ⊗[k] Y →+ k := liftAddHom₂ (fun (x : k) (y : k) => x * y) add_mul mul_add
      fun r x y => by
        change r * x * y = x * (r * y)
        ring
    have hf : f ((1 : k) ⊗ₜ[k] (1 : k)) = 1 := mul_one (1 : k)
    have : f ((1 : k) ⊗ₜ[k] (1 : k)) = f 0 := congrArg f h
    rw [hf, map_zero] at this
    exact one_ne_zero this
  refine h₃ ?_
  have h := h₂ (ψ.hom.hom.hom (prodObj.tmul e₁ (X := X) (Y := Y) (1 : k) (1 : k)))
  rw [← map_smul, h₁, map_zero] at h
  have h' := congrArg ψ.inv.hom.hom h
  rw [map_zero] at h'
  exact (h'.trans (LinearMap.congr_fun (congrArg (fun g => g.hom.hom) ψ.hom_inv_id) _)).symm

end ComplementaryLemmas.TCPresentation
