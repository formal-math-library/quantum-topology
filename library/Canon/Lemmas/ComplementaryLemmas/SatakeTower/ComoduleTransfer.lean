import Canon.RingTheory.Coalgebra.Comodule

/-!
# Comodule structures on direct summands and quotients

Let `P` be a right comodule structure on a module `M` and `N` a module with a linear map
`N → N ⊗ C`. If `N` is a direct summand of `M`, or a quotient of `M`, and the two coactions are
compatible, then `N` is a comodule.
-/

open TensorProduct Coalgebra

noncomputable section

namespace ComplementaryLemmas.SatakeTower

variable {R C M N : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section Compatible

variable {α : N →ₗ[R] N ⊗[R] C} {β : M →ₗ[R] M ⊗[R] C} {f : N →ₗ[R] M}
  (h : β ∘ₗ f = f.rTensor C ∘ₗ α)
include h

omit [Coalgebra R C] in
/-- A compatible map carries the iterated coaction to the iterated coaction. -/
theorem rTensor_iterate_coact (n : N) : TensorProduct.assoc R M C C (β.rTensor C (β (f n))) =
    f.rTensor (C ⊗[R] C) (TensorProduct.assoc R N C C (α.rTensor C (α n))) := by
  have h₁ (x : N ⊗[R] C) : TensorProduct.assoc R M C C (β.rTensor C (f.rTensor C x)) =
      f.rTensor (C ⊗[R] C) (TensorProduct.assoc R N C C (α.rTensor C x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul n c =>
      have h₂ : β (f n) = f.rTensor C (α n) := LinearMap.congr_fun h n
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h₂]
      induction α n using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
      | tmul n c => simp
  rw [← h₁]
  exact congrArg (fun x => TensorProduct.assoc R M C C (β.rTensor C x)) (LinearMap.congr_fun h n)

/-- A compatible map is compatible with the comultiplication after the coactions. -/
theorem rTensor_comul_coact (n : N) : comul.lTensor M (β (f n)) =
    f.rTensor (C ⊗[R] C) ((comul (R := R) (A := C)).lTensor N (α n)) := by
  have h₁ : β (f n) = f.rTensor C (α n) := LinearMap.congr_fun h n
  rw [h₁]
  induction α n using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n c => simp

/-- A compatible map is compatible with the counit after the coactions. -/
theorem rid_counit_coact (n : N) : TensorProduct.rid R M (counit.lTensor M (β (f n))) =
    f (TensorProduct.rid R N ((counit (R := R) (A := C)).lTensor N (α n))) := by
  have h₁ : β (f n) = f.rTensor C (α n) := LinearMap.congr_fun h n
  rw [h₁]
  induction α n using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul n c => simp

end Compatible

/-- A direct summand `N` of a comodule with a compatible coaction is a comodule. -/
def comoduleOfRetract (P : RightComodule R C M) {α : N →ₗ[R] N ⊗[R] C} {f : N →ₗ[R] M}
    (h : P.coact ∘ₗ f = f.rTensor C ∘ₗ α) {r : M →ₗ[R] N} (hr : r ∘ₗ f = LinearMap.id) :
    RightComodule R C N where
  coact := α
  coassoc := LinearMap.ext fun n => by
    have hf : Function.LeftInverse (r.rTensor (C ⊗[R] C)) (f.rTensor (C ⊗[R] C)) := fun x => by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id,
        LinearMap.id_apply]
    exact hf.injective (((rTensor_iterate_coact h n).symm.trans
      (LinearMap.congr_fun P.coassoc (f n))).trans (rTensor_comul_coact h n))
  coact_counit := LinearMap.ext fun n => by
    have hf : Function.LeftInverse r f := LinearMap.congr_fun hr
    exact hf.injective
      ((rid_counit_coact h n).symm.trans (LinearMap.congr_fun P.coact_counit (f n)))

/-- A quotient `M` of a comodule with a compatible coaction is a comodule. -/
def comoduleOfSurjective (P : RightComodule R C N) {β : M →ₗ[R] M ⊗[R] C} {f : N →ₗ[R] M}
    (h : β ∘ₗ f = f.rTensor C ∘ₗ P.coact) (hf : Function.Surjective f) :
    RightComodule R C M where
  coact := β
  coassoc := LinearMap.ext fun m => by
    obtain ⟨n, rfl⟩ := hf m
    exact (rTensor_iterate_coact h n).trans ((congrArg (f.rTensor (C ⊗[R] C))
      (LinearMap.congr_fun P.coassoc n)).trans (rTensor_comul_coact h n).symm)
  coact_counit := LinearMap.ext fun m => by
    obtain ⟨n, rfl⟩ := hf m
    exact (rid_counit_coact h n).trans (congrArg f (LinearMap.congr_fun P.coact_counit n))

section Factor

variable {L : Type*} [AddCommGroup L] [Module R L] {γ : L →ₗ[R] L ⊗[R] C} {α : N →ₗ[R] N ⊗[R] C}
  {β : M →ₗ[R] M ⊗[R] C}

omit [Coalgebra R C]

/-- A map to a direct summand is compatible with the coactions if its composite with the inclusion
is. -/
theorem coact_comp_of_retract {t : L →ₗ[R] N} {f : N →ₗ[R] M} {r : M →ₗ[R] N}
    (hr : r ∘ₗ f = LinearMap.id) (hf : β ∘ₗ f = f.rTensor C ∘ₗ α) {s : L →ₗ[R] M} (hs : f ∘ₗ t = s)
    (h : β ∘ₗ s = s.rTensor C ∘ₗ γ) : α ∘ₗ t = t.rTensor C ∘ₗ γ := by
  have e : f.rTensor C ∘ₗ (α ∘ₗ t) = f.rTensor C ∘ₗ (t.rTensor C ∘ₗ γ) := by
    rw [← LinearMap.comp_assoc, ← hf, LinearMap.comp_assoc, hs, h, ← LinearMap.comp_assoc,
      ← LinearMap.rTensor_comp, hs]
  have e' := congrArg (fun x => r.rTensor C ∘ₗ x) e
  simpa only [← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id,
    LinearMap.id_comp] using e'

/-- A map from a quotient is compatible with the coactions if its composite with the projection
is. -/
theorem coact_comp_of_surjective {t : M →ₗ[R] L} {f : N →ₗ[R] M} (hf' : Function.Surjective f)
    (hf : β ∘ₗ f = f.rTensor C ∘ₗ α) {s : N →ₗ[R] L} (hs : t ∘ₗ f = s)
    (h : γ ∘ₗ s = s.rTensor C ∘ₗ α) : γ ∘ₗ t = t.rTensor C ∘ₗ β := by
  refine (LinearMap.cancel_right hf').1 ?_
  rw [LinearMap.comp_assoc, hs, h, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc,
    ← LinearMap.rTensor_comp, hs]

end Factor

end ComplementaryLemmas.SatakeTower
