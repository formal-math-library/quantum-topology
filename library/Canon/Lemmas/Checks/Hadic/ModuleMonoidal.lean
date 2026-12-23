/-
The tensor category of topologically free modules in terms of completed tensor products.
-/
import Canon.Lemmas.Checks.Hadic.Modules
import Canon.Lemmas.FormalHom.TensorInjective

/-!
# The monoidal structure of topologically free modules

Let `A` be a bialgebra over `k⟦X⟧`, `h = X`.  On the `A`-modules `V[[h]]` of the objects of
`Hadic.TopologicallyFreeModule k A` the monoidal structure is that of the completed tensor product
over `k⟦X⟧`: the algebra acts on a tensor product through the coproduct and on the unit `k⟦X⟧`
through the counit, and the constraints are the usual ones.

## Main results

* `Checks.HadicModules.exists_linearEquiv_monoidalStruct`
-/

universe u v

open PowerSeries Hadic CategoryTheory TensorProduct
open scoped MonoidalCategory

namespace Checks.HadicModules

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

/-- The algebra acts on the module `k⟦X⟧` of the unit object through the counit. -/
theorem exists_linearEquiv_unit (ε : A →ₐ[k⟦X⟧] k⟦X⟧) :
    ∃ u : k⟦X⟧ ≃ₗ[k⟦X⟧] SeriesModule (TopologicallyFreeModule.unit ε),
      (∀ c, u c = FormalHom.Series.mk fun n => coeff n c) ∧ ∀ a c, u (ε a * c) = a • u c := by
  let u : k⟦X⟧ ≃ₗ[k⟦X⟧] SeriesModule (TopologicallyFreeModule.unit ε) :=
    { toFun := fun c => (FormalHom.Series.mk fun n => coeff n c : FormalHom.Series k)
      invFun := fun x => PowerSeries.mk (FormalHom.Series.coeff x)
      left_inv := fun c => PowerSeries.ext fun n => coeff_mk n _
      right_inv := fun x => FormalHom.Series.ext (funext fun n => coeff_mk n _)
      map_add' := fun c d => FormalHom.Series.ext (funext fun n => map_add (coeff n) c d)
      map_smul' := fun r c => FormalHom.Series.ext (funext fun n => (coeff_mul n r c).trans
        (FormalHom.Series.coeff_smul_apply r (FormalHom.Series.mk fun n => coeff n c) n).symm) }
  refine ⟨u, fun _ => rfl, fun a c => ?_⟩
  have h : SeriesModule.action (TopologicallyFreeModule.unit ε) a =
      algebraMap k⟦X⟧ (Module.End k⟦X⟧ (SeriesModule (TopologicallyFreeModule.unit ε))) (ε a) :=
    (FormalHom.Series.endAlgEquiv (k := k) (V := k)).commutes (ε a)
  rw [SeriesModule.smul_def, h, ← smul_eq_mul, map_smul]
  rfl

/-- **The monoidal structure is that of completed tensor products.**  On the `A`-modules of the
objects it is the completed tensor product over `k⟦X⟧`, on which `A` acts through the coproduct,
with the usual tensor product of maps; the unit is `k⟦X⟧`, on which `A` acts through the counit; and
the constraints are `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`, `c ⊗ x ↦ c x` and `x ⊗ c ↦ c x`.  Here `t x y` is
the element `x ⊗ y`. -/
theorem exists_linearEquiv_monoidalStruct (h : IsBialgebra k Δ ε) :
    ∃ (e : ∀ M N : TopologicallyFreeModule k A,
        moduleCompletedTensor k (SeriesModule M) (SeriesModule N) ≃ₗ[k⟦X⟧]
          SeriesModule ((TopologicallyFreeModule.monoidalStruct h).tensorObj M N))
      (u : k⟦X⟧ ≃ₗ[k⟦X⟧] SeriesModule (TopologicallyFreeModule.monoidalStruct h).tensorUnit)
      (t : ∀ {M N : TopologicallyFreeModule k A}, SeriesModule M → SeriesModule N →
        SeriesModule ((TopologicallyFreeModule.monoidalStruct h).tensorObj M N)),
      (∀ {M N} (x : SeriesModule M) (y : SeriesModule N),
        t x y = e M N (toModuleCompletion k _ (x ⊗ₜ[k⟦X⟧] y))) ∧
      (∀ M N a z, e M N (completedTensorAction k (SeriesModule M) (SeriesModule N) (Δ a) z) =
        a • e M N z) ∧
      (∀ a c, u (ε a * c) = a • u c) ∧
      (∀ {M M' N N'} (f : M ⟶ M') (g : N ⟶ N') x y,
        homMap ((TopologicallyFreeModule.monoidalStruct h).tensorHom f g) (t x y) =
          t (homMap f x) (homMap g y)) ∧
      (∀ M N P x y z, homMap ((TopologicallyFreeModule.monoidalStruct h).associator M N P).hom
        (t (t x y) z) = t x (t y z)) ∧
      (∀ M c x, homMap ((TopologicallyFreeModule.monoidalStruct h).leftUnitor M).hom (t (u c) x) =
        c • x) ∧
      ∀ M c x, homMap ((TopologicallyFreeModule.monoidalStruct h).rightUnitor M).hom (t x (u c)) =
        c • x := by
  let := TopologicallyFreeModule.monoidalStruct h
  choose e he hΔ using fun M N : TopologicallyFreeModule k A => exists_linearEquiv_tensorObj Δ M N
  obtain ⟨u, hu, hε⟩ := exists_linearEquiv_unit ε
  refine ⟨e, u, fun {M N} x y => FormalHom.Series.tmul k x y, fun x y => (he _ _ x y).symm, hΔ, hε,
    fun {M M' N N'} f g x y => ?_, fun M N P x y z => associator_tmul h M N P x y z,
    fun M c x => ?_, fun M c x => ?_⟩
  · refine (LinearMap.congr_fun (FormalHom.Series.ofHom_comp (FormalHom.lTensor M'.V g.1)
      (FormalHom.rTensor N.V f.1)) _).trans ?_
    exact (congrArg (FormalHom.Series.ofHom (FormalHom.lTensor M'.V g.1))
      (FormalHom.Series.ofHom_rTensor_tmul f.1 x y)).trans
        (FormalHom.Series.ofHom_lTensor_tmul g.1 _ y)
  · exact (congrArg (fun w => homMap (λ_ M).hom (FormalHom.Series.tmul k w x)) (hu c)).trans
      (leftUnitor_tmul h M c x)
  · exact (congrArg (fun w => homMap (ρ_ M).hom (FormalHom.Series.tmul k x w)) (hu c)).trans
      (rightUnitor_tmul h M c x)

end Checks.HadicModules
