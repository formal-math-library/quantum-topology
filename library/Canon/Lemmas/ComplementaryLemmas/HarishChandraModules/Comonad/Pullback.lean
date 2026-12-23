/-
The pullbacks of the families given by an action on modules.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandraModules.Comonad.Basic

/-!
# Pullbacks of families of modules

A family of modules over an affine scheme is a module with an action of the functions on the scheme.
For an action of an affine group scheme `H` on an algebra, the family `act*(M)` over `H` has the
pullback `M` at the unit, and the pullback `act*(act*(M))` along the product of `H`.

## Main results

All names are in `ComplementaryLemmas.HarishChandraModules`.

* `existsUnique_pullback`: the universal property of a pullback, for free families.
* `existsUnique_atUnit`, `existsUnique_ofProduct`: the two pullbacks of `act*(M)`.
-/

noncomputable section

open CategoryTheory TensorProduct ModuleCat

universe u

namespace ComplementaryLemmas.HarishChandraModules

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A] {U : Type u} [Ring U]
  [Algebra k U] (γ : AlgebraAction k A U)

section

variable {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {φ : R →ₐ[k] S}
  {X Y Z : ModuleCat.{u} U} {a : R →ₐ[k] End X} {b : S →ₐ[k] End Y} {f : X ⟶ Y}
  {V : Type*} [AddCommGroup V] [Module k V] {i : V →ₗ[k] X}

/-- A semilinear map on the multiples of elements. -/
theorem hom_liftLinear {c : S →ₐ[k] End Z} {g : X ⟶ Z} (hg : ∀ r, a r ≫ g = g ≫ c (φ r))
    (z : R ⊗[k] V) : g.hom (liftLinear a i z) =
      liftLinear c (g.hom.restrictScalars k ∘ₗ i) (φ.toLinearMap.rTensor V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul r v =>
    change (a r ≫ g).hom (i v) = _
    rw [hg]
    rfl

/-- The multiples of elements are stable under the action. -/
theorem smul_liftLinear (s : S) (j : V →ₗ[k] Y) (z : S ⊗[k] V) :
    (b s).hom (liftLinear b j z) = liftLinear b j (s • z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, smul_add]
  | tmul t v =>
    rw [smul_tmul', liftLinear_tmul, liftLinear_tmul, smul_eq_mul, map_mul]
    rfl

/-- The universal property of the pullback of a family, for families that are free on the same
space. -/
theorem existsUnique_pullback (hf : ∀ r, a r ≫ f = f ≫ b (φ r))
    (hX : Function.Surjective (liftLinear a i))
    (hY : Function.Bijective (liftLinear b (f.hom.restrictScalars k ∘ₗ i))) (c : S →ₐ[k] End Z)
    (g : X ⟶ Z) (hg : ∀ r, a r ≫ g = g ≫ c (φ r)) :
    ∃! h : Y ⟶ Z, (∀ s, b s ≫ h = h ≫ c s) ∧ f ≫ h = g := by
  let e : S ⊗[k] V ≃ₗ[k] Y := LinearEquiv.ofBijective _ hY
  let h : Y →ₗ[k] Z := liftLinear c (g.hom.restrictScalars k ∘ₗ i) ∘ₗ e.symm.toLinearMap
  have he : ∀ z, h (e z) = liftLinear c (g.hom.restrictScalars k ∘ₗ i) z := fun z ↦
    congrArg _ (e.symm_apply_apply z)
  have h₁ : ∀ x, h (f.hom x) = g.hom x := fun x ↦ by
    obtain ⟨z, rfl⟩ := hX x
    rw [hom_liftLinear hf, hom_liftLinear hg]
    exact he _
  have h₂ : ∀ s y, h ((b s).hom y) = (c s).hom (h y) := fun s y ↦ by
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [he, smul_liftLinear]
    exact (congrArg h (smul_liftLinear s _ z)).trans (he _)
  have h₃ : ∀ (x : U) y, h (x • y) = x • h y := fun x y ↦ by
    obtain ⟨z, rfl⟩ := e.surjective y
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, smul_add, hy, hz]
    | tmul s v =>
      have hs : e (s ⊗ₜ v) = (b s).hom (f.hom (i v)) := rfl
      rw [hs, ← map_smul, ← map_smul, h₂, h₁, h₂, h₁, map_smul, map_smul]
  refine ⟨ModuleCat.ofHom { h with map_smul' := h₃ }, ⟨fun s ↦ ?_, ?_⟩, fun h' hh' ↦ ?_⟩
  · exact ModuleCat.hom_ext (LinearMap.ext (h₂ s))
  · exact ModuleCat.hom_ext (LinearMap.ext h₁)
  · refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
    obtain ⟨z, rfl⟩ := e.surjective y
    refine Eq.trans ?_ (he z).symm
    refine (hom_liftLinear (φ := AlgHom.id k S) hh'.1 z).trans ?_
    rw [← hh'.2]
    exact congrArg _ (LinearMap.congr_fun (LinearMap.rTensor_id V S) z)

end

variable (M : ModuleCat.{u} U)

/-- The module `act*(M)` is free over the functions on the constant functions. -/
theorem liftLinear_constants :
    liftLinear (functionsEnd γ M) (constants γ M) = (toFunctions γ M).toLinearMap :=
  TensorProduct.ext' functionsEnd_constants

/-- The module `M` is the restriction of the family `act*(M)` to the unit of the group. -/
theorem existsUnique_atUnit {Z : ModuleCat.{u} U} (c : k →ₐ[k] End Z) (g : functions γ M ⟶ Z)
    (hg : ∀ r, functionsEnd γ M r ≫ g = g ≫ c (Bialgebra.counitAlgHom k A r)) :
    ∃! h : M ⟶ Z, (∀ s, Algebra.ofId k (End M) s ≫ h = h ≫ c s) ∧ atUnit γ M ≫ h = g := by
  refine existsUnique_pullback (i := constants γ M) (b := Algebra.ofId k (End M)) (fun r ↦ ?_) ?_ ?_
    c g hg
  · exact functionsEnd_lift _ _ _ r
  · rw [liftLinear_constants]
    exact (toFunctions γ M).surjective
  · have h : liftLinear (Algebra.ofId k (End M)) ((atUnit γ M).hom.restrictScalars k ∘ₗ
        constants γ M) = (TensorProduct.lid k M).toLinearMap := TensorProduct.ext' fun r m ↦ by
      change r • Coalgebra.counit (R := k) (1 : A) • m = r • m
      rw [Bialgebra.counit_one, one_smul]
    rw [h]
    exact (TensorProduct.lid k M).bijective

variable {γ M} in
/-- A constant function as a function of two variables. -/
theorem ofProduct_constants (m : M) : (ofProduct γ M).hom (constants γ M m) =
    constants γ (functions γ M) (constants γ M m) := by
  refine (ofProduct_tmul 1 m).trans ?_
  rw [Bialgebra.comul_one]
  exact spread_tmul m 1 1

/-- The functions of two variables with values in `M` as a tensor product: `m ⊗ (a ⊗ b)` goes to
`b ⊗ (a ⊗ m)`. -/
def squareEquiv : M ⊗[k] (A ⊗[k] A) ≃ₗ[k] functions γ (functions γ M) :=
  TensorProduct.comm k M (A ⊗[k] A) ≪≫ₗ
    TensorProduct.congr (TensorProduct.comm k A A) (LinearEquiv.refl k M) ≪≫ₗ
      TensorProduct.assoc k A A M ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl k A) (toFunctions γ M) ≪≫ₗ
          toFunctions γ (functions γ M)

variable {γ M} in
/-- The values of `squareEquiv`. -/
theorem squareEquiv_tmul (m : M) (z : A ⊗[k] A) :
    squareEquiv γ M (m ⊗ₜ z) = spread γ M m z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => rw [tmul_add, map_add, hy, hz, map_add]
  | tmul a b => exact (spread_tmul m a b).symm

/-- The functions of two variables are the pullback of the family `act*(M)` along the product. -/
theorem existsUnique_ofProduct {Z : ModuleCat.{u} U} (c : A ⊗[k] A →ₐ[k] End Z)
    (g : functions γ M ⟶ Z)
    (hg : ∀ r, functionsEnd γ M r ≫ g = g ≫ c (Bialgebra.comulAlgHom k A r)) :
    ∃! h : functions γ (functions γ M) ⟶ Z,
      (∀ s, squareEnd γ M s ≫ h = h ≫ c s) ∧ ofProduct γ M ≫ h = g := by
  refine existsUnique_pullback (i := constants γ M) (fun r ↦ ?_) ?_ ?_ c g hg
  · exact functionsEnd_lift _ _ _ r
  · rw [liftLinear_constants]
    exact (toFunctions γ M).surjective
  · have h : liftLinear (squareEnd γ M) ((ofProduct γ M).hom.restrictScalars k ∘ₗ
        constants γ M) = (TensorProduct.comm k (A ⊗[k] A) M ≪≫ₗ squareEquiv γ M).toLinearMap :=
      TensorProduct.ext' fun z m ↦
        (congrArg (ModuleCat.Hom.hom (squareEnd γ M z)) (ofProduct_constants m)).trans
          (squareEquiv_tmul m z).symm
    rw [h]
    exact (TensorProduct.comm k (A ⊗[k] A) M ≪≫ₗ squareEquiv γ M).bijective

end ComplementaryLemmas.HarishChandraModules
