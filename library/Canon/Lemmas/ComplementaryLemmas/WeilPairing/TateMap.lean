import Canon.AlgebraicGeometry.AbelianVariety.Polarization

/-!
# The rational Tate module is a functor up to isogeny

## Main results

* `ComplementaryLemmas.WeilPairing.tateMap_comp`: `V(g ∘ f) = V(g) ∘ V(f)` for morphisms up to isogeny.
* `ComplementaryLemmas.WeilPairing.bijective_tateMap`: an isogeny gives an isomorphism `V_f A → V_f B`.
-/

universe u

open CategoryTheory MonObj AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.WeilPairing

variable {K : Type u} [Field K] {A B C : IsogenyCategory K ℚ}

theorem tateMap_tmul (q : ℚ) (f : HomGroup A.toOver B.toOver) :
    IsogenyCategory.tateMap (A := A) (B := B) (q ⊗ₜ[ℤ] f) = q • HomGroup.tateMap f :=
  rfl

theorem homGroup_tateMap_comp (f : HomGroup A.toOver B.toOver) (g : HomGroup B.toOver C.toOver) :
    HomGroup.tateMap (.mk (f.hom ≫ g.hom)) = HomGroup.tateMap g ∘ₗ HomGroup.tateMap f :=
  TensorProduct.AlgebraTensorModule.ext fun q t => congrArg (q ⊗ₜ[ℤ] ·)
    (Subtype.ext (funext fun n => (Category.assoc (t.toMul.1 n) f.hom g.hom).symm))

/-- `V(id) = id`. -/
theorem tateMap_id : IsogenyCategory.tateMap (𝟙 A) = LinearMap.id :=
  (one_smul ℚ _).trans (TensorProduct.AlgebraTensorModule.ext fun q t => congrArg (q ⊗ₜ[ℤ] ·)
    (Subtype.ext (funext fun n => Category.comp_id (t.toMul.1 n))))

/-- `V(g ∘ f) = V(g) ∘ V(f)`. -/
theorem tateMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    IsogenyCategory.tateMap (f ≫ g) = IsogenyCategory.tateMap g ∘ₗ IsogenyCategory.tateMap f := by
  induction f using TensorProduct.induction_on with
  | zero => rw [Limits.zero_comp, map_zero, map_zero, LinearMap.comp_zero]
  | add f f' hf hf' => rw [Preadditive.add_comp, map_add, hf, hf', map_add, LinearMap.comp_add]
  | tmul r a =>
    induction g using TensorProduct.induction_on with
    | zero => rw [Limits.comp_zero, map_zero, map_zero, LinearMap.zero_comp]
    | add g g' hg hg' => rw [Preadditive.comp_add, map_add, hg, hg', map_add, LinearMap.add_comp]
    | tmul s b =>
      change IsogenyCategory.tateMap (A := A) (B := C) ((s * r) ⊗ₜ[ℤ] .mk (a.hom ≫ b.hom)) = _
      rw [tateMap_tmul, tateMap_tmul, tateMap_tmul, homGroup_tateMap_comp, LinearMap.smul_comp,
        LinearMap.comp_smul, smul_smul]

/-- An isogeny `f : A → B` gives an isomorphism `V(f) : V_f A → V_f B`. -/
theorem bijective_tateMap (f : A ⟶ B) [IsIso f] :
    Function.Bijective (IsogenyCategory.tateMap f) := by
  refine Function.bijective_iff_has_inverse.2 ⟨IsogenyCategory.tateMap (inv f), fun x => ?_,
    fun x => ?_⟩
  · rw [← LinearMap.comp_apply, ← tateMap_comp, IsIso.hom_inv_id, tateMap_id, LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← tateMap_comp, IsIso.inv_hom_id, tateMap_id, LinearMap.id_apply]

end ComplementaryLemmas.WeilPairing
