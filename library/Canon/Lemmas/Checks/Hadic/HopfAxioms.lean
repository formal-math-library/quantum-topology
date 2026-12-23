/-
Topological Hopf algebras over a power series ring as modules with five linear maps.
-/
import Canon.Hadic.Antipode
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.Hadic.ModuleCompletion

/-!
# Topological Hopf algebras as modules with five linear maps

A topological Hopf algebra can be given as a module `H` over `k⟦X⟧`, separated and complete, with
a multiplication `μ : H ⊗̂ H → H`, a unit `η : k⟦X⟧ → H`, a comultiplication `Δ : H → H ⊗̂ H`, a
counit `ε : H → k⟦X⟧` and an invertible antipode `S : H → H`, all linear over `k⟦X⟧`, that satisfy
the axioms of a Hopf algebra. This file states these axioms for modules and proves that they are
the axioms `Hadic.IsBialgebra` and `Hadic.IsAntipode` of an algebra with two algebra maps.

## Main definitions

* `Checks.HadicHopf.IsTopologicalHopf`: the axioms for five linear maps.
* `Checks.HadicHopf.ringOf`, `Checks.HadicHopf.algebraOf`: the algebra that they give.

## Main results

* `Checks.HadicHopf.isAntipode_iff`: for an algebra with two algebra maps `Δ` and `ε`, the axioms
  `Hadic.IsAntipode` are those for the five linear maps.
* `Checks.HadicHopf.isAntipode_of_isTopologicalHopf`: every module with five linear maps that
  satisfy the axioms is such an algebra.
-/

open Hadic PowerSeries TensorProduct

namespace Checks.HadicHopf

variable (k : Type*) [CommRing k]

section Modules

variable {V W V' W' V'' W'' : Type*} [AddCommGroup V] [Module k⟦X⟧ V] [AddCommGroup W]
  [Module k⟦X⟧ W] [AddCommGroup V'] [Module k⟦X⟧ V'] [AddCommGroup W'] [Module k⟦X⟧ W']
  [AddCommGroup V''] [Module k⟦X⟧ V''] [AddCommGroup W''] [Module k⟦X⟧ W'']

/-- The element `v ⊗̂ w` of the completed tensor product of two modules. -/
noncomputable def pure (v : V) (w : W) : moduleCompletedTensor k V W :=
  toModuleCompletion k (V ⊗[k⟦X⟧] W) (v ⊗ₜ[k⟦X⟧] w)

/-- The linear map `f ⊗̂ g` between completed tensor products of modules. -/
noncomputable def both (f : V →ₗ[k⟦X⟧] V') (g : W →ₗ[k⟦X⟧] W') :
    moduleCompletedTensor k V W →ₗ[k⟦X⟧] moduleCompletedTensor k V' W' :=
  moduleCompletionMap k (TensorProduct.map f g)

/-- The map `f ⊗̂ g` sends `v ⊗̂ w` to `f(v) ⊗̂ g(w)`. -/
theorem both_pure (f : V →ₗ[k⟦X⟧] V') (g : W →ₗ[k⟦X⟧] W') (v : V) (w : W) :
    both k f g (pure k v w) = pure k (f v) (g w) :=
  moduleCompletionMap_map_tmul k f g v w

/-- The maps `f ⊗̂ g` compose factor by factor. -/
theorem both_both (f : V →ₗ[k⟦X⟧] V') (g : W →ₗ[k⟦X⟧] W') (f' : V' →ₗ[k⟦X⟧] V'')
    (g' : W' →ₗ[k⟦X⟧] W'') (z : moduleCompletedTensor k V W) :
    both k f' g' (both k f g z) = both k (f' ∘ₗ f) (g' ∘ₗ g) z :=
  LinearMap.congr_fun (moduleCompletedTensor_linearMap_ext k fun v w => by
    change both k f' g' (both k f g (pure k v w)) = both k (f' ∘ₗ f) (g' ∘ₗ g) (pure k v w)
    rw [both_pure, both_pure, both_pure]
    rfl : both k f' g' ∘ₗ both k f g = both k (f' ∘ₗ f) (g' ∘ₗ g)) z

/-- The map `id ⊗̂ id` is the identity. -/
theorem both_id (z : moduleCompletedTensor k V W) :
    both k LinearMap.id LinearMap.id z = z :=
  LinearMap.congr_fun (moduleCompletedTensor_linearMap_ext k fun v w => both_pure k _ _ v w :
    both k LinearMap.id LinearMap.id = (LinearMap.id : moduleCompletedTensor k V W →ₗ[k⟦X⟧] _)) z

/-- The isomorphism `e ⊗̂ f` of completed tensor products, for two isomorphisms `e` and `f`. -/
noncomputable def bothEquiv (e : V ≃ₗ[k⟦X⟧] V') (f : W ≃ₗ[k⟦X⟧] W') :
    moduleCompletedTensor k V W ≃ₗ[k⟦X⟧] moduleCompletedTensor k V' W' :=
  LinearEquiv.ofLinearMap (both k e.toLinearMap f.toLinearMap)
    (both k e.symm.toLinearMap f.symm.toLinearMap)
    (LinearMap.ext fun z => by
      rw [LinearMap.comp_apply, both_both, e.comp_symm, f.comp_symm, both_id]
      rfl)
    (LinearMap.ext fun z => by
      rw [LinearMap.comp_apply, both_both, e.symm_comp, f.symm_comp, both_id]
      rfl)

/-- The linear map `v ↦ v ⊗̂ w`. -/
noncomputable def pureLeft (w : W) : V →ₗ[k⟦X⟧] moduleCompletedTensor k V W :=
  toModuleCompletion k (V ⊗[k⟦X⟧] W) ∘ₗ (TensorProduct.mk k⟦X⟧ V W).flip w

/-- The linear map `w ↦ v ⊗̂ w`. -/
noncomputable def pureRight (v : V) : W →ₗ[k⟦X⟧] moduleCompletedTensor k V W :=
  toModuleCompletion k (V ⊗[k⟦X⟧] W) ∘ₗ TensorProduct.mk k⟦X⟧ V W v

variable {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N]

/-- Linear maps on a completed tensor product may be compared on the elements `v ⊗̂ w`. -/
theorem ext_pure {φ ψ : moduleCompletedTensor k V W →ₗ[k⟦X⟧] N}
    (h : ∀ v w, φ (pure k v w) = ψ (pure k v w)) : φ = ψ :=
  moduleCompletedTensor_linearMap_ext k h

/-- Linear maps on `(V ⊗̂ W) ⊗̂ V'` may be compared on the elements `(v ⊗̂ w) ⊗̂ v'`. -/
theorem ext_left {φ ψ : moduleCompletedTensor k (moduleCompletedTensor k V W) V' →ₗ[k⟦X⟧] N}
    (h : ∀ v w v', φ (pure k (pure k v w) v') = ψ (pure k (pure k v w) v')) : φ = ψ :=
  ext_pure k fun z v' => LinearMap.congr_fun
    (ext_pure k fun v w => h v w v' : φ ∘ₗ pureLeft k v' = ψ ∘ₗ pureLeft k v') z

/-- Linear maps on `(V ⊗̂ W) ⊗̂ (V' ⊗̂ W')` may be compared on the elements
`(v ⊗̂ w) ⊗̂ (v' ⊗̂ w')`. -/
theorem ext_left_right {φ ψ : moduleCompletedTensor k (moduleCompletedTensor k V W)
      (moduleCompletedTensor k V' W') →ₗ[k⟦X⟧] N}
    (h : ∀ v w v' w', φ (pure k (pure k v w) (pure k v' w')) =
      ψ (pure k (pure k v w) (pure k v' w'))) : φ = ψ :=
  ext_left k fun v w z => LinearMap.congr_fun
    (ext_pure k fun v' w' => h v w v' w' :
      φ ∘ₗ pureRight k (pure k v w) = ψ ∘ₗ pureRight k (pure k v w)) z

end Modules

/-- The axioms of a topological Hopf algebra with invertible antipode for five linear maps of a
module `H` over `k⟦X⟧`, the multiplication `μ : H ⊗̂ H → H`, the unit `η`, the comultiplication
`Δ : H → H ⊗̂ H`, the counit `ε` and the antipode `S`. -/
structure IsTopologicalHopf {H : Type*} [AddCommGroup H] [Module k⟦X⟧ H]
    (μ : moduleCompletedTensor k H H →ₗ[k⟦X⟧] H) (η : k⟦X⟧ →ₗ[k⟦X⟧] H)
    (Δ : H →ₗ[k⟦X⟧] moduleCompletedTensor k H H) (ε : H →ₗ[k⟦X⟧] k⟦X⟧) (S : H →ₗ[k⟦X⟧] H) :
    Prop where
  /-- The multiplication is associative. -/
  mul_assoc : ∀ a b c : H, μ (pure k (μ (pure k a b)) c) = μ (pure k a (μ (pure k b c)))
  /-- The unit is a left unit. -/
  one_mul : ∀ a : H, μ (pure k (η 1) a) = a
  /-- The unit is a right unit. -/
  mul_one : ∀ a : H, μ (pure k a (η 1)) = a
  /-- The comultiplication is coassociative, up to the map `(a ⊗̂ b) ⊗̂ c ↦ a ⊗̂ (b ⊗̂ c)`. -/
  coassoc : ∃ α : moduleCompletedTensor k (moduleCompletedTensor k H H) H →ₗ[k⟦X⟧]
      moduleCompletedTensor k H (moduleCompletedTensor k H H),
    (∀ a b c : H, α (pure k (pure k a b) c) = pure k a (pure k b c)) ∧
      ∀ x : H, α (both k Δ LinearMap.id (Δ x)) = both k LinearMap.id Δ (Δ x)
  /-- The counit is a left counit, `(ε ⊗̂ id) Δ(x) = 1 ⊗̂ x`. -/
  counit_comul : ∀ x : H, both k ε LinearMap.id (Δ x) = pure k 1 x
  /-- The counit is a right counit, `(id ⊗̂ ε) Δ(x) = x ⊗̂ 1`. -/
  comul_counit : ∀ x : H, both k LinearMap.id ε (Δ x) = pure k x 1
  /-- The comultiplication is multiplicative, for the product
  `(a ⊗̂ b) (c ⊗̂ d) = μ(a ⊗̂ c) ⊗̂ μ(b ⊗̂ d)` of `H ⊗̂ H`. -/
  comul_mul : ∃ m : moduleCompletedTensor k (moduleCompletedTensor k H H)
      (moduleCompletedTensor k H H) →ₗ[k⟦X⟧] moduleCompletedTensor k H H,
    (∀ a b c d : H, m (pure k (pure k a b) (pure k c d)) =
      pure k (μ (pure k a c)) (μ (pure k b d))) ∧
      ∀ x y : H, Δ (μ (pure k x y)) = m (pure k (Δ x) (Δ y))
  /-- The comultiplication preserves the unit. -/
  comul_one : Δ (η 1) = pure k (η 1) (η 1)
  /-- The counit is multiplicative. -/
  counit_mul : ∀ x y : H, ε (μ (pure k x y)) = ε x * ε y
  /-- The counit preserves the unit. -/
  counit_one : ε (η 1) = 1
  /-- The antipode law on the left, `μ (S ⊗̂ id) Δ = η ε`. -/
  antipode_left : ∀ x : H, μ (both k S LinearMap.id (Δ x)) = η (ε x)
  /-- The antipode law on the right, `μ (id ⊗̂ S) Δ = η ε`. -/
  antipode_right : ∀ x : H, μ (both k LinearMap.id S (Δ x)) = η (ε x)
  /-- The antipode is invertible. -/
  bijective : Function.Bijective S

section Algebras

variable (A B : Type*) [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- The completed tensor product of two algebras is that of their modules. -/
noncomputable def equiv : completedTensor k A B ≃ₗ[k⟦X⟧] moduleCompletedTensor k A B :=
  completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B)

variable {A B}

/-- The comparison of the completed tensor products of algebras and of modules keeps the elements
`a ⊗̂ b`. -/
theorem equiv_tmul (a : A) (b : B) : equiv k A B (tmul k a b) = pure k a b :=
  completionEquivAdicCompletion_tmul k a b

/-- The inverse of the comparison of completed tensor products keeps the elements `a ⊗̂ b`. -/
theorem equiv_symm_pure (a : A) (b : B) : (equiv k A B).symm (pure k a b) = tmul k a b := by
  rw [LinearEquiv.symm_apply_eq, equiv_tmul]

/-- The comparison of completed tensor products carries `f ⊗̂ g` for algebra maps to `f ⊗̂ g` for
linear maps. -/
theorem equiv_map {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B']
    (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B') (z : completedTensor k A B) :
    equiv k A' B' (completedTensorMap k f g z) =
      both k f.toLinearMap g.toLinearMap (equiv k A B z) :=
  LinearMap.congr_fun (completedTensor_linearMap_ext k fun a b => by
    change equiv k A' B' (completedTensorMap k f g (tmul k a b)) =
      both k f.toLinearMap g.toLinearMap (equiv k A B (tmul k a b))
    rw [completedTensorMap_tmul, equiv_tmul, equiv_tmul, both_pure]
    rfl : (equiv k A' B').toLinearMap ∘ₗ (completedTensorMap k f g).toLinearMap =
      both k f.toLinearMap g.toLinearMap ∘ₗ (equiv k A B).toLinearMap) z

variable (A) in
/-- The two ways to read the triple completed tensor product agree, factors bracketed on the
left. -/
noncomputable def equivLeft : completedTensor k (completedTensor k A A) A ≃ₗ[k⟦X⟧]
    moduleCompletedTensor k (moduleCompletedTensor k A A) A :=
  (equiv k (completedTensor k A A) A).trans (bothEquiv k (equiv k A A) (LinearEquiv.refl _ A))

variable (A) in
/-- The two ways to read the triple completed tensor product agree, factors bracketed on the
right. -/
noncomputable def equivRight : completedTensor k A (completedTensor k A A) ≃ₗ[k⟦X⟧]
    moduleCompletedTensor k A (moduleCompletedTensor k A A) :=
  (equiv k A (completedTensor k A A)).trans (bothEquiv k (LinearEquiv.refl _ A) (equiv k A A))

/-- The comparison of triple completed tensor products, bracketed on the left, acts on `z ⊗̂ c`
through the first factor. -/
theorem equivLeft_tmul (z : completedTensor k A A) (c : A) :
    equivLeft k A (tmul k z c) = pure k (equiv k A A z) c :=
  (congrArg _ (equiv_tmul k z c)).trans (both_pure k _ _ z c)

/-- The comparison of triple completed tensor products, bracketed on the right, acts on `a ⊗̂ z`
through the second factor. -/
theorem equivRight_tmul (a : A) (z : completedTensor k A A) :
    equivRight k A (tmul k a z) = pure k a (equiv k A A z) :=
  (congrArg _ (equiv_tmul k a z)).trans (both_pure k _ _ a z)

/-- The comultiplication of an algebra as a linear map into the completed tensor square of its
module. -/
noncomputable def linComul (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) :
    A →ₗ[k⟦X⟧] moduleCompletedTensor k A A :=
  (equiv k A A).toLinearMap ∘ₗ Δ.toLinearMap

/-- The comparison carries `Δ ⊗̂ id` for the algebra map `Δ` to `Δ ⊗̂ id` for the linear map of
`Δ`. -/
theorem equivLeft_map (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (z : completedTensor k A A) :
    equivLeft k A (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) z) =
      both k (linComul k Δ) LinearMap.id (equiv k A A z) :=
  (congrArg _ (equiv_map k Δ (AlgHom.id k⟦X⟧ A) z)).trans (both_both k _ _ _ _ _)

/-- The comparison carries `id ⊗̂ Δ` for the algebra map `Δ` to `id ⊗̂ Δ` for the linear map of
`Δ`. -/
theorem equivRight_map (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (z : completedTensor k A A) :
    equivRight k A (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ z) =
      both k LinearMap.id (linComul k Δ) (equiv k A A z) :=
  (congrArg _ (equiv_map k (AlgHom.id k⟦X⟧ A) Δ z)).trans (both_both k _ _ _ _ _)

variable (A) in
/-- The map `(a ⊗̂ b) ⊗̂ c ↦ a ⊗̂ (b ⊗̂ c)` of completed tensor products of modules. -/
noncomputable def assocMap : moduleCompletedTensor k (moduleCompletedTensor k A A) A →ₗ[k⟦X⟧]
    moduleCompletedTensor k A (moduleCompletedTensor k A A) :=
  (equivRight k A).toLinearMap ∘ₗ (completedTensorAssoc k A).toLinearMap ∘ₗ
    (equivLeft k A).symm.toLinearMap

/-- The comparison carries the change of brackets for algebras to that for modules. -/
theorem assocMap_equivLeft (w : completedTensor k (completedTensor k A A) A) :
    assocMap k A (equivLeft k A w) = equivRight k A (completedTensorAssoc k A w) :=
  congrArg (fun t => equivRight k A (completedTensorAssoc k A t))
    ((equivLeft k A).symm_apply_apply w)

/-- The comparison of triple completed tensor products, bracketed on the left, keeps the elements
`(a ⊗̂ b) ⊗̂ c`. -/
theorem equivLeft_tmul_tmul (a b c : A) :
    equivLeft k A (tmul k (tmul k a b) c) = pure k (pure k a b) c :=
  (equivLeft_tmul k (tmul k a b) c).trans (congrArg (fun z => pure k z c) (equiv_tmul k a b))

/-- The comparison of triple completed tensor products, bracketed on the right, keeps the elements
`a ⊗̂ (b ⊗̂ c)`. -/
theorem equivRight_tmul_tmul (a b c : A) :
    equivRight k A (tmul k a (tmul k b c)) = pure k a (pure k b c) :=
  (equivRight_tmul k a (tmul k b c)).trans (congrArg (pure k a) (equiv_tmul k b c))

/-- The change of brackets sends `(a ⊗̂ b) ⊗̂ c` to `a ⊗̂ (b ⊗̂ c)`. -/
theorem assocMap_pure (a b c : A) :
    assocMap k A (pure k (pure k a b) c) = pure k a (pure k b c) :=
  (congrArg (assocMap k A) (equivLeft_tmul_tmul k a b c).symm).trans
    ((assocMap_equivLeft k _).trans ((congrArg (equivRight k A)
      (completedTensorAssoc_tmul k A a b c)).trans (equivRight_tmul_tmul k a b c)))

/-- A comultiplication of an algebra is coassociative exactly when its linear map is coassociative
up to a map that changes the brackets of `(a ⊗̂ b) ⊗̂ c`. -/
theorem isCoassociative_iff (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) : IsCoassociative k A Δ ↔
    ∃ α : moduleCompletedTensor k (moduleCompletedTensor k A A) A →ₗ[k⟦X⟧]
        moduleCompletedTensor k A (moduleCompletedTensor k A A),
      (∀ a b c : A, α (pure k (pure k a b) c) = pure k a (pure k b c)) ∧
        ∀ x : A, α (both k (linComul k Δ) LinearMap.id (linComul k Δ x)) =
          both k LinearMap.id (linComul k Δ) (linComul k Δ x) := by
  have e : ∀ x : A, assocMap k A (both k (linComul k Δ) LinearMap.id (linComul k Δ x)) =
      equivRight k A (completedTensorAssoc k A
        (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (Δ x))) := fun x =>
    (congrArg (assocMap k A) (equivLeft_map k Δ (Δ x)).symm).trans (assocMap_equivLeft k _)
  constructor
  · intro h
    exact ⟨assocMap k A, assocMap_pure k, fun x => (e x).trans ((congrArg (equivRight k A)
      (IsCoassociative.apply k h x)).trans (equivRight_map k Δ (Δ x)))⟩
  · rintro ⟨α, hα, h⟩
    obtain rfl : α = assocMap k A :=
      ext_left k fun a b c => (hα a b c).trans (assocMap_pure k a b c).symm
    exact AlgHom.ext fun x => (equivRight k A).injective
      ((e x).symm.trans ((h x).trans (equivRight_map k Δ (Δ x)).symm))

/-- The product of the completed tensor square of an algebra as a linear map. -/
noncomputable def squareMul : moduleCompletedTensor k (moduleCompletedTensor k A A)
    (moduleCompletedTensor k A A) →ₗ[k⟦X⟧] moduleCompletedTensor k A A :=
  moduleCompletionLift k (TensorProduct.lift (((LinearMap.mul k⟦X⟧ (completedTensor k A A)).compl₁₂
    (equiv k A A).symm.toLinearMap (equiv k A A).symm.toLinearMap).compr₂
      (equiv k A A).toLinearMap))

/-- The linear map of the product of the completed tensor square sends `z ⊗̂ w` to `z w`. -/
theorem squareMul_pure (z w : completedTensor k A A) :
    squareMul k (pure k (equiv k A A z) (equiv k A A w)) = equiv k A A (z * w) :=
  (moduleCompletionLift_lift_tmul k _ _ _).trans (congrArg (equiv k A A)
    (congrArg₂ (· * ·) ((equiv k A A).symm_apply_apply z) ((equiv k A A).symm_apply_apply w)))

/-- In the completed tensor square `(a ⊗̂ b) (c ⊗̂ d) = a c ⊗̂ b d`. -/
theorem squareMul_pure_pure (a b c d : A) :
    squareMul k (pure k (pure k a b) (pure k c d)) = pure k (a * c) (b * d) := by
  have e := squareMul_pure k (tmul k a b) (tmul k c d)
  rwa [equiv_tmul, equiv_tmul, tmul_mul_tmul, equiv_tmul] at e

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

variable (A) in
/-- The multiplication of a complete algebra as a linear map on the completed tensor square. -/
noncomputable def linMul : moduleCompletedTensor k A A →ₗ[k⟦X⟧] A :=
  mulMap k LinearMap.id LinearMap.id ∘ₗ (equiv k A A).symm.toLinearMap

/-- The linear map of the multiplication sends `a ⊗̂ b` to `a b`. -/
theorem linMul_pure (a b : A) : linMul k A (pure k a b) = a * b :=
  (congrArg (mulMap k LinearMap.id LinearMap.id) (equiv_symm_pure k a b)).trans
    (mulMap_tmul _ _ a b)

/-- The multiplication after `f ⊗̂ g` is the map that sends `a ⊗̂ b` to `f(a) g(b)`. -/
theorem linMul_both (f g : A →ₗ[k⟦X⟧] A) (z : completedTensor k A A) :
    linMul k A (both k f g (equiv k A A z)) = mulMap k f g z :=
  LinearMap.congr_fun (completedTensor_linearMap_ext k fun a b =>
    (congrArg (fun t => linMul k A (both k f g t)) (equiv_tmul k a b)).trans
      ((congrArg (linMul k A) (both_pure k f g a b)).trans ((linMul_pure k _ _).trans
        (mulMap_tmul f g a b).symm)) :
    linMul k A ∘ₗ both k f g ∘ₗ (equiv k A A).toLinearMap = mulMap k f g) z

/-- For a complete algebra with two algebra maps `Δ` and `ε`, the axioms of a topological Hopf
algebra with antipode `S` are those of a module with five linear maps. -/
theorem isAntipode_iff (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧)
    (S : A →ₗ[k⟦X⟧] A) : IsAntipode k Δ ε S ↔
      IsTopologicalHopf k (linMul k A) (Algebra.linearMap k⟦X⟧ A) (linComul k Δ) ε.toLinearMap
        S := by
  have h1 : Algebra.linearMap k⟦X⟧ A 1 = 1 := map_one (algebraMap k⟦X⟧ A)
  have hl : ∀ x : A, linMul k A (both k S LinearMap.id (linComul k Δ x)) =
      mulMap k S LinearMap.id (Δ x) := fun x => linMul_both k _ _ (Δ x)
  have hr : ∀ x : A, linMul k A (both k LinearMap.id S (linComul k Δ x)) =
      mulMap k LinearMap.id S (Δ x) := fun x => linMul_both k _ _ (Δ x)
  constructor
  · intro h
    exact
      { mul_assoc := fun a b c => by
          rw [linMul_pure, linMul_pure, linMul_pure, linMul_pure, mul_assoc]
        one_mul := fun a => by rw [linMul_pure, h1, one_mul]
        mul_one := fun a => by rw [linMul_pure, h1, mul_one]
        coassoc := (isCoassociative_iff k Δ).1 h.isBialgebra.coassoc
        counit_comul := fun x => (equiv_map k ε (AlgHom.id k⟦X⟧ A) (Δ x)).symm.trans
          ((congrArg (equiv k k⟦X⟧ A) (h.isBialgebra.counit_comul x)).trans (equiv_tmul k 1 x))
        comul_counit := fun x => (equiv_map k (AlgHom.id k⟦X⟧ A) ε (Δ x)).symm.trans
          ((congrArg (equiv k A k⟦X⟧) (h.isBialgebra.comul_counit x)).trans (equiv_tmul k x 1))
        comul_mul := ⟨squareMul k, fun a b c d => by
          rw [squareMul_pure_pure, linMul_pure, linMul_pure], fun x y =>
          (congrArg (linComul k Δ) (linMul_pure k x y)).trans ((congrArg (equiv k A A)
            (map_mul Δ x y)).trans (squareMul_pure k (Δ x) (Δ y)).symm)⟩
        comul_one := by
          rw [h1]
          exact (congrArg (equiv k A A) ((map_one Δ).trans (tmul_one_one k).symm)).trans
            (equiv_tmul k 1 1)
        counit_mul := fun x y => (congrArg ε (linMul_pure k x y)).trans (map_mul ε x y)
        counit_one := (congrArg ε h1).trans (map_one ε)
        antipode_left := fun x => (hl x).trans (h.mul_comul x).1
        antipode_right := fun x => (hr x).trans (h.mul_comul x).2
        bijective := h.bijective }
  · intro h
    exact
      { isBialgebra :=
          { coassoc := (isCoassociative_iff k Δ).2 h.coassoc
            counit_comul := fun x => (equiv k k⟦X⟧ A).injective
              ((equiv_map k ε (AlgHom.id k⟦X⟧ A) (Δ x)).trans
                ((h.counit_comul x).trans (equiv_tmul k 1 x).symm))
            comul_counit := fun x => (equiv k A k⟦X⟧).injective
              ((equiv_map k (AlgHom.id k⟦X⟧ A) ε (Δ x)).trans
                ((h.comul_counit x).trans (equiv_tmul k x 1).symm)) }
        mul_comul := fun x =>
          ⟨(hl x).symm.trans (h.antipode_left x), (hr x).symm.trans (h.antipode_right x)⟩
        bijective := h.bijective }

end Algebras

section Ring

variable {k} {H : Type*} [AddCommGroup H] [Module k⟦X⟧ H]
  {μ : moduleCompletedTensor k H H →ₗ[k⟦X⟧] H} {η : k⟦X⟧ →ₗ[k⟦X⟧] H}
  {Δ : H →ₗ[k⟦X⟧] moduleCompletedTensor k H H} {ε : H →ₗ[k⟦X⟧] k⟦X⟧} {S : H →ₗ[k⟦X⟧] H}

/-- The ring given by the multiplication and the unit of a topological Hopf algebra. -/
@[reducible] noncomputable def ringOf (h : IsTopologicalHopf k μ η Δ ε S) : Ring H :=
  { (inferInstance : AddCommGroup H) with
    mul := fun a b => μ (pure k a b)
    one := η 1
    mul_assoc := h.mul_assoc
    one_mul := h.one_mul
    mul_one := h.mul_one
    zero_mul := fun b => (map_zero (μ ∘ₗ pureLeft k b) :)
    mul_zero := fun a => (map_zero (μ ∘ₗ pureRight k a) :)
    left_distrib := fun a b c => (map_add (μ ∘ₗ pureRight k a) b c :)
    right_distrib := fun a b c => (map_add (μ ∘ₗ pureLeft k c) a b :) }

/-- The algebra given by the multiplication and the unit of a topological Hopf algebra; its module
is the given one. -/
@[reducible] noncomputable def algebraOf (h : IsTopologicalHopf k μ η Δ ε S) :
    letI := ringOf h
    Algebra k⟦X⟧ H :=
  letI := ringOf h
  Algebra.ofModule (fun r a b => (map_smul (μ ∘ₗ pureLeft k b) r a :))
    fun r a b => (map_smul (μ ∘ₗ pureRight k a) r b :)

/-- The counit as an algebra map. -/
noncomputable def counitOf (h : IsTopologicalHopf k μ η Δ ε S) :
    letI := ringOf h
    letI := algebraOf h
    H →ₐ[k⟦X⟧] k⟦X⟧ :=
  letI := ringOf h
  letI := algebraOf h
  AlgHom.ofLinearMap ε h.counit_one h.counit_mul

/-- The comultiplication as an algebra map. -/
noncomputable def comulOf (h : IsTopologicalHopf k μ η Δ ε S) :
    letI := ringOf h
    letI := algebraOf h
    H →ₐ[k⟦X⟧] completedTensor k H H :=
  letI := ringOf h
  letI := algebraOf h
  AlgHom.ofLinearMap ((equiv k H H).symm.toLinearMap ∘ₗ Δ)
    ((congrArg (equiv k H H).symm h.comul_one).trans
      ((equiv_symm_pure k (η 1) (η 1)).trans (tmul_one_one k)))
    fun x y => by
      obtain ⟨m, hm, h'⟩ := h.comul_mul
      obtain rfl : m = squareMul k := ext_left_right k fun a b c d =>
        (hm a b c d).trans (squareMul_pure_pure k a b c d).symm
      refine (LinearEquiv.symm_apply_eq _).2 ((h' x y).trans (Eq.trans ?_
        (squareMul_pure k ((equiv k H H).symm (Δ x)) ((equiv k H H).symm (Δ y)))))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) H]

/-- Every module with five linear maps that satisfy the axioms of a topological Hopf algebra is an
algebra with algebra maps `Δ` and `ε` for which `S` is an antipode; the multiplication, the unit
and the comultiplication of this algebra are the given ones. -/
theorem isAntipode_of_isTopologicalHopf (h : IsTopologicalHopf k μ η Δ ε S) :
    letI := ringOf h
    letI := algebraOf h
    IsAntipode k (comulOf h) (counitOf h) S ∧ linMul k H = μ ∧ Algebra.linearMap k⟦X⟧ H = η ∧
      linComul k (comulOf h) = Δ := by
  let _ := ringOf h
  let _ := algebraOf h
  have hμ : linMul k H = μ := ext_pure k fun a b => linMul_pure k a b
  have hη : Algebra.linearMap k⟦X⟧ H = η := LinearMap.ext_ring (map_one (algebraMap k⟦X⟧ H))
  have hΔ : linComul k (comulOf h) = Δ :=
    LinearMap.ext fun x => (equiv k H H).apply_symm_apply (Δ x)
  refine ⟨(isAntipode_iff k (comulOf h) (counitOf h) S).2 ?_, hμ, hη, hΔ⟩
  rw [hμ, hη, hΔ]
  exact h

end Ring

end Checks.HadicHopf
