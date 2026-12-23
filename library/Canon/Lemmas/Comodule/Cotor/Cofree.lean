import Canon.Lemmas.Comodule.Cotor.Basic

/-!
# Cofree comodules and the cobar complex

The cofree comodule on a module `V` over a coalgebra `C` is `V ⊗ C`.  Its cobar complex with a left
comodule `N` is exact in positive degrees, and its cotensor product with `N` is `V ⊗ N`.

## Main definition

* `RightComodule.cofree`: the cofree comodule on a module.

## Main results

* `RightComodule.exactAt_cobarComplex_cofree`: a cofree comodule has no higher cohomology.
* `RightComodule.cotensor_cofree`: the cotensor product with a cofree comodule.
-/

open CategoryTheory Coalgebra TensorProduct

universe u

noncomputable section

variable {R C N V X : Type u} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V] [AddCommGroup X] [Module R X]

variable (R C V X) in
/-- The comultiplication of the second of three factors, with the first two taken together. -/
private theorem assoc_comp_rTensor_comul :
    (TensorProduct.assoc R (V ⊗[R] C) C X).toLinearMap ∘ₗ
      ((TensorProduct.assoc R V C C).symm.toLinearMap ∘ₗ comul.lTensor V).rTensor X ∘ₗ
        (TensorProduct.assoc R V C X).symm.toLinearMap =
    (TensorProduct.assoc R V C (C ⊗[R] X)).symm.toLinearMap ∘ₗ
      ((RightComodule.self R C).cobarCofaceZero X).lTensor V := by
  refine TensorProduct.ext' fun v y => ?_
  induction y with
  | zero => simp
  | add a b ha hb => simp_all [tmul_add]
  | tmul c x =>
    change TensorProduct.assoc R (V ⊗[R] C) C X ((TensorProduct.assoc R V C C).symm
      (v ⊗ₜ comul c) ⊗ₜ x) = (TensorProduct.assoc R V C (C ⊗[R] X)).symm
        (v ⊗ₜ TensorProduct.assoc R C C X (comul c ⊗ₜ x))
    induction comul (R := R) c with
    | zero => simp
    | add a b ha hb => simp_all [tmul_add, add_tmul]
    | tmul a b => simp

namespace RightComodule

variable (R C V) in
/-- The cofree comodule on a module. -/
def cofree : RightComodule R C (V ⊗[R] C) where
  coact := (TensorProduct.assoc R V C C).symm.toLinearMap ∘ₗ comul.lTensor V
  coassoc := by
    refine TensorProduct.ext' fun v c => ?_
    refine (LinearMap.congr_fun (assoc_comp_rTensor_comul R C V C) (v ⊗ₜ comul c)).trans ?_
    change (TensorProduct.assoc R V C (C ⊗[R] C)).symm
      (v ⊗ₜ TensorProduct.assoc R C C C (comul.rTensor C (comul c))) = _
    simp [LinearMap.lTensor_tensor]
  coact_counit := by
    refine TensorProduct.ext' fun v c => ?_
    simp [LinearMap.lTensor_tensor]

/-- The differential of the cobar complex of a cofree comodule. -/
private theorem cobarCofaceZero_cofree_sub (δ : X →ₗ[R] C ⊗[R] X) (u : V ⊗[R] (C ⊗[R] X)) :
    ((cofree R C V).cobarCofaceZero X - δ.lTensor (V ⊗[R] C))
      ((TensorProduct.assoc R V C X).symm u) =
    (TensorProduct.assoc R V C (C ⊗[R] X)).symm
      (((RightComodule.self R C).cobarCofaceZero X - δ.lTensor C).lTensor V u) := by
  rw [LinearMap.lTensor_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
  refine congrArg₂ _ (LinearMap.congr_fun (assoc_comp_rTensor_comul R C V X) u) ?_
  simp [LinearMap.lTensor_tensor]

/-- The counit on the first factor is a contraction. -/
private theorem counit_cobarCofaceZero_sub (δ : X →ₗ[R] C ⊗[R] X) :
    ((TensorProduct.lid R (C ⊗[R] X)).toLinearMap ∘ₗ counit.rTensor (C ⊗[R] X)) ∘ₗ
      ((RightComodule.self R C).cobarCofaceZero X - δ.lTensor C) =
    .id - δ ∘ₗ (TensorProduct.lid R X).toLinearMap ∘ₗ counit.rTensor X := by
  rw [LinearMap.comp_sub]
  refine congrArg₂ _ (TensorProduct.ext' fun c x => ?_) (TensorProduct.ext' fun c x => ?_)
  · change TensorProduct.lid R (C ⊗[R] X) (counit.rTensor (C ⊗[R] X)
      (TensorProduct.assoc R C C X (comul c ⊗ₜ x))) = c ⊗ₜ x
    simp [LinearMap.rTensor_tensor]
  · simp

private theorem exists_lTensor_eq (δ : X →ₗ[R] C ⊗[R] X) {u : V ⊗[R] (C ⊗[R] X)}
    (h : ((RightComodule.self R C).cobarCofaceZero X - δ.lTensor C).lTensor V u = 0) :
    ∃ w, δ.lTensor V w = u := by
  have := LinearMap.congr_fun (congrArg (LinearMap.lTensor V) (counit_cobarCofaceZero_sub δ)) u
  rw [LinearMap.lTensor_comp_apply, h, map_zero, LinearMap.lTensor_sub, LinearMap.sub_apply,
    LinearMap.lTensor_id, LinearMap.lTensor_comp_apply, eq_comm, sub_eq_zero] at this
  exact ⟨_, this.symm⟩

private theorem exists_cobarCofaceZero_sub_eq (δ : X →ₗ[R] C ⊗[R] X)
    {z : (V ⊗[R] C) ⊗[R] (C ⊗[R] X)} (h : ((cofree R C V).cobarCofaceZero (C ⊗[R] X) -
      ((RightComodule.self R C).cobarCofaceZero X - δ.lTensor C).lTensor (V ⊗[R] C)) z = 0) :
    ∃ w, ((cofree R C V).cobarCofaceZero X - δ.lTensor (V ⊗[R] C)) w = z := by
  obtain ⟨u, rfl⟩ := (TensorProduct.assoc R V C (C ⊗[R] X)).symm.surjective z
  rw [cobarCofaceZero_cofree_sub, LinearEquiv.map_eq_zero_iff] at h
  obtain ⟨w, rfl⟩ := exists_lTensor_eq _ h
  exact ⟨_, cobarCofaceZero_cofree_sub δ w⟩

/-- **A cofree comodule has no higher cohomology.** -/
theorem exactAt_cobarComplex_cofree (Q : LeftComodule R C N) (n : ℕ) :
    ((cofree R C V).cobarComplex Q).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro z (hz : ((cofree R C V).cobarComplex Q).d (n + 1) (n + 2) z = 0)
  rw [cobarComplex_d] at hz
  obtain ⟨w, hw⟩ := exists_cobarCofaceZero_sub_eq (Q.cobarDiff n) hz
  refine ⟨w, Eq.trans ?_ hw⟩
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cobarComplex_d _ Q n)) w

/-- **The cotensor product with a cofree comodule.** -/
theorem cotensor_cofree (Q : LeftComodule R C N) :
    Function.Injective ((TensorProduct.assoc R V C N).symm.toLinearMap ∘ₗ Q.coact.lTensor V) ∧
      LinearMap.range ((TensorProduct.assoc R V C N).symm.toLinearMap ∘ₗ Q.coact.lTensor V) =
        (cofree R C V).cotensor Q := by
  have h (z) : z ∈ (cofree R C V).cotensor Q ↔
      ((cofree R C V).cobarCofaceZero N - Q.coact.lTensor (V ⊗[R] C)) z = 0 := sub_eq_zero.symm
  constructor
  · refine (TensorProduct.assoc R V C N).symm.injective.comp (Function.LeftInverse.injective
      (g := ((TensorProduct.lid R N).toLinearMap ∘ₗ counit.rTensor N).lTensor V) fun x => ?_)
    rw [← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc, Q.counit_coact, LinearMap.lTensor_id,
      LinearMap.id_apply]
  · ext z
    obtain ⟨u, rfl⟩ := (TensorProduct.assoc R V C N).symm.surjective z
    rw [h, cobarCofaceZero_cofree_sub, LinearEquiv.map_eq_zero_iff]
    refine ⟨?_, fun h => (exists_lTensor_eq _ h).imp fun _ => congrArg _⟩
    rintro ⟨w, hw⟩
    obtain rfl := (TensorProduct.assoc R V C N).symm.injective hw
    have hQ : (RightComodule.self R C).cobarCofaceZero N ∘ₗ Q.coact = _ := Q.coassoc
    rw [← LinearMap.lTensor_comp_apply, LinearMap.sub_comp, hQ, sub_self, LinearMap.lTensor_zero,
      LinearMap.zero_apply]

end RightComodule
