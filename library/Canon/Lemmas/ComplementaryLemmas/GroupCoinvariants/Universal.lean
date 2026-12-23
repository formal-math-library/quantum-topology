import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.Coefficients
import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.TwoVariables

/-!
# Vector spaces over the comodules of a Hopf algebra

For a Hopf algebra `H` over a field `k` the relative tensor product of the vector spaces with
themselves over the comodules of `H` is the category of `H`-modules.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorProduct Coalgebra

open ComplementaryLemmas.ModuleFunctors ComplementaryLemmas.ComoduleAction ComplementaryLemmas.FreeModules

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace ComplementaryLemmas.BalancedAction

attribute [local instance] leftAction rightAction

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

variable (k H) in
/-- The free module on `k ⊗ k` is `H`. -/
def balancedUnitIso : value (balanced k H) ≅ ModuleCat.of H H :=
  LinearEquiv.toModuleIso <| LinearEquiv.ofLinearMap
    (descLinear (M := H) (Algebra.linearMap k H ∘ₗ (TensorProduct.lid k k).toLinearMap))
    (LinearMap.toSpanSingleton H (H ⊗[k] (k ⊗[k] k)) ((1 : H) ⊗ₜ ((1 : k) ⊗ₜ (1 : k))))
    (LinearMap.ext_ring (by
      change ((1 : H) * 1) * algebraMap k H ((1 : k) * 1) = 1
      rw [mul_one, mul_one, map_one, mul_one]))
    (linearMap_ext fun v => by
      induction v using TensorProduct.induction_on with
      | zero => rw [tmul_zero, map_zero, map_zero]
      | add s t hs ht => rw [tmul_add, map_add, map_add, hs, ht]
      | tmul a b =>
        change ((1 : H) * algebraMap k H (a * b)) • ((1 : H) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k))) =
          (1 : H) ⊗ₜ[k] (a ⊗ₜ[k] b)
        rw [one_mul, algebraMap_smul, ← tmul_smul, mul_smul, ← tmul_smul, smul_tmul', smul_eq_mul,
          smul_eq_mul, mul_one, mul_one])

/-- The action of `H` on the free module on `k ⊗ k` is right multiplication. -/
theorem balancedUnitIso_act (r : H) :
    (balancedUnitIso k H).inv ≫ act (balanced k H) r ≫ (balancedUnitIso k H).hom =
      element (M := ModuleCat.of H H) r := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  let F : H ⊗[k] (k ⊗[k] (H ⊗[k] k)) →ₗ[H] H :=
    (descLinear (M := H) (Algebra.linearMap k H ∘ₗ (TensorProduct.lid k k).toLinearMap)) ∘ₗ
      (((counit ∘ₗ (TensorProduct.lid k H).toLinearMap).rTensor k).baseChange H) ∘ₗ
        ((TensorProduct.assoc k k H k).symm.toLinearMap.baseChange H)
  have h : ∀ t : H ⊗[k] H, F ((place (1 : k) (1 : k)).lTensor H t) =
      TensorProduct.rid k H ((counit (R := k) (A := H)).lTensor H t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
    | tmul a b =>
      change a * algebraMap k H (counit (R := k) ((1 : k) • b) * 1) = counit (R := k) b • a
      rw [one_smul, mul_one, Algebra.smul_def, Algebra.commutes]
  have e : (balancedUnitIso k H).inv.hom (1 : H) =
      ((1 : H) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k)) : H ⊗[k] (k ⊗[k] k)) :=
    one_smul H ((1 : H) ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k)) : H ⊗[k] (k ⊗[k] k))
  refine (congrArg (act (balanced k H) r ≫ (balancedUnitIso k H).hom).hom e).trans ?_
  change F ((1 : H) • slide k k (comul (R := k) (A := H)) ((1 : k) ⊗ₜ (((1 : k) • r) ⊗ₜ (1 : k)))) =
    (1 : H) * r
  rw [slide_apply, one_smul, one_smul, h, lTensor_counit_comul, TensorProduct.rid_tmul, one_smul,
    one_mul]

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {F F' : TensorCat.BalancedFunctor k (ComodCat.{u} k H) (ModuleCat.{u} k) (ModuleCat.{u} k) L}

/-- Balanced transformations commute with the maps given by a vector and a linear map. -/
theorem coefficient_naturality (η : TensorCat.BalancedFunctor.Hom F F') {c : ComodCat.{u} k H}
    (x : c.carrier) {Y : ModuleCat.{u} k} (f : c.carrier ⟶ Y) :
    coefficient F x f ≫ (η.natTrans.app Y).app (ModuleCat.of k k) =
      (η.natTrans.app (ModuleCat.of k k)).app (ModuleCat.of k k) ≫ coefficient F' x f := by
  have h₁ : (F.functor.obj (ModuleCat.of k k)).map (element x ≫ (ρ_ c.carrier).inv) ≫
      (η.natTrans.app (ModuleCat.of k k)).app (c ⊙ₗ ModuleCat.of k k) =
        (η.natTrans.app (ModuleCat.of k k)).app (ModuleCat.of k k) ≫
          (F'.functor.obj (ModuleCat.of k k)).map (element x ≫ (ρ_ c.carrier).inv) :=
    (η.natTrans.app (ModuleCat.of k k)).naturality (element x ≫ (ρ_ c.carrier).inv)
  have h₂ : (F.balancing (ModuleCat.of k k) c (ModuleCat.of k k)).inv ≫
      (η.natTrans.app (ModuleCat.of k k ⊙ᵣ c)).app (ModuleCat.of k k) =
        (η.natTrans.app (ModuleCat.of k k)).app (c ⊙ₗ ModuleCat.of k k) ≫
          (F'.balancing (ModuleCat.of k k) c (ModuleCat.of k k)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (η.comm _ _ _).symm
  have h₃ : (F.functor.map ((λ_ c.carrier).hom ≫ f)).app (ModuleCat.of k k) ≫
      (η.natTrans.app Y).app (ModuleCat.of k k) =
        (η.natTrans.app (ModuleCat.of k k ⊙ᵣ c)).app (ModuleCat.of k k) ≫
          (F'.functor.map ((λ_ c.carrier).hom ≫ f)).app (ModuleCat.of k k) :=
    congrArg (fun θ => θ.app (ModuleCat.of k k)) (η.natTrans.naturality ((λ_ c.carrier).hom ≫ f))
  simp only [coefficient, Category.assoc]
  rw [h₃, reassoc_of% h₂, reassoc_of% h₁]

/-- A cocontinuous functor takes the maps given by a vector and a linear map to such maps. -/
theorem map_coefficient {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
    (B : TensorCat.BalancedFunctor k (ComodCat.{u} k H) (ModuleCat.{u} k) (ModuleCat.{u} k) Q)
    (G : Q ⥤ L) (hG : TensorCat.IsRightExactLinear k G) {c : ComodCat.{u} k H} (x : c.carrier)
    {Y : ModuleCat.{u} k} (f : c.carrier ⟶ Y) :
    coefficient (B.postcomp G hG) x f = G.map (coefficient B x f) := by
  rw [coefficient, coefficient, G.map_comp, G.map_comp]
  rfl

end ComplementaryLemmas.BalancedAction
