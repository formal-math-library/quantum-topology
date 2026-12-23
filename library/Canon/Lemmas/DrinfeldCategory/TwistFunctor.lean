import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Canon.DrinfeldCategory.Braiding
import Canon.DrinfeldCategory.Monoidal
import Canon.Hadic.ModuleCategory
import Canon.Hadic.TensorSquare
import Canon.Lemmas.DrinfeldCategory.Action
import Canon.Lemmas.DrinfeldCategory.Braided
import Canon.Lemmas.DrinfeldCategory.Constraint
import Canon.Lemmas.FormalHom.Intertwiner
import Canon.Lemmas.Lie.Cabling.Series
import Canon.Lemmas.DrinfeldCategory.EnvelopingAction

/-!
# The twist functor from the modules of a Lie algebra to the modules over `U(g)[[ℏ]]`

A topologically free module of a Lie algebra `g` over `k[[ℏ]]` is the same thing as a
topologically free module over the algebra `U(g)[[ℏ]]`: this file gives the equivalence of
categories and shows that it is braided monoidal when the tensor product of modules over
`U(g)[[ℏ]]` is taken for a coproduct twisted by a series `F`.

Let `F` be an invertible series in `(U(g) ⊗ U(g))[[ℏ]]` and `Δ(x) = F Δ₀(x) F⁻¹` a coproduct on
`U(g)[[ℏ]]`, where `Δ₀` is the coproduct of `U(g)` on coefficients.  The action of `F⁻¹` on
`(V ⊗ W)[[ℏ]]` is an isomorphism from the tensor product for `Δ` to the module `(V ⊗ W)[[ℏ]]`
of `g`.  These isomorphisms are compatible with the associativity constraint of a series `Φ`
on the modules of `g` and the reassociation of `k`-modules on the modules over `U(g)[[ℏ]]`
exactly because the twist of `Φ` by `F⁻¹` is `1`, with the unit constraints because
`(ε ⊗ id)F = (id ⊗ ε)F = 1`, and they carry the braiding of `exp(ℏ t / 2)` to the braiding of
`R = F₂₁ exp(ℏ t / 2) F⁻¹`.

## Main definitions

* `TopologicallyFreeLieModule.seriesAction`: the action of `U(g)[[ℏ]]` on `V[[ℏ]]`.
* `TopologicallyFreeLieModule.toModule`: the functor to the modules over `U(g)[[ℏ]]`, an
  equivalence of categories.
* `TopologicallyFreeLieModule.tensorIso`, `TopologicallyFreeLieModule.unitIso`: the action of
  `F⁻¹` on tensor products and the identity of the unit.

## Main results

* `TopologicallyFreeLieModule.tensorIso_associativity`,
  `TopologicallyFreeLieModule.tensorIso_left_unitality`,
  `TopologicallyFreeLieModule.tensorIso_right_unitality`,
  `TopologicallyFreeLieModule.tensorIso_braided`: the compatibilities of the tensorators.
* `TopologicallyFreeLieModule.exists_equivalence_braided_toModule`: the functor is a braided
  monoidal equivalence for any braided monoidal structures with the data above.
-/

universe u

open CategoryTheory PowerSeries
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]

/-- The counit in the first factor of the tensor square sends `1 ⊗ x` to `x`. -/
theorem counitAt_zero_legι_one (x : g) :
    counitAt k g (0 : Fin 2) (legι k g 2 1 x) = legι k g 1 0 x := by
  rw [counitAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 1 => some ((0 : Fin 2).succAbove i) = some 1) =
      {0} := by decide
  rw [h, Finset.sum_singleton]

/-- The counit in the second factor of the tensor square sends `x ⊗ 1` to `x`. -/
theorem counitAt_last_legι_zero (x : g) :
    counitAt k g (1 : Fin 2) (legι k g 2 0 x) = legι k g 1 0 x := by
  rw [counitAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 1 => some ((1 : Fin 2).succAbove i) = some 0) =
      {0} := by decide
  rw [h, Finset.sum_singleton]

/-- The counit in the second factor of the tensor square kills `1 ⊗ x`. -/
theorem counitAt_last_legι_one (x : g) :
    counitAt k g (1 : Fin 2) (legι k g 2 1 x) = 0 := by
  rw [counitAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 1 => some ((1 : Fin 2).succAbove i) = some 1) =
      ∅ := by decide
  rw [h, Finset.sum_empty]

end UniversalEnvelopingAlgebra

namespace Hadic.FormalSeries

variable {k : Type*} [CommRing k] {S T : Type*} [Ring S] [Algebra k S] [Ring T] [Algebra k T]

/-- The algebra map `S[[h]] → T[[h]]` over `k⟦X⟧` that extends an algebra map `θ` from `S` to
`T[[h]]`: the series `∑ aₙ hⁿ` goes to `∑ θ(aₙ) hⁿ`. -/
noncomputable def extend (θ : S →ₐ[k] PowerSeries T) : FormalSeries S →ₐ[k⟦X⟧] FormalSeries T where
  toRingHom := ((toPowerSeries (S := T)).symm.toRingHom.comp
    (PowerSeries.extend θ.toRingHom)).comp (toPowerSeries (S := S)).toRingHom
  commutes' := fun r => toPowerSeries.injective (PowerSeries.extend_map_algebraMap θ r)

/-- The extension of `θ` to series is `PowerSeries.extend` of its ring homomorphism. -/
theorem toPowerSeries_extend (θ : S →ₐ[k] PowerSeries T) (a : FormalSeries S) :
    toPowerSeries (extend θ a) = PowerSeries.extend θ.toRingHom (toPowerSeries a) :=
  rfl

end Hadic.FormalSeries

namespace FormalHom

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

/-- A series `v` with `v u = 1` intertwines `u c v` and `c`. -/
theorem comp_ofSeries_conj_left {u v : PowerSeries (Module.End k V)}
    (c : PowerSeries (Module.End k V)) (h : v * u = 1) :
    comp (ofSeries v) (ofSeries (u * c * v)) = comp (ofSeries c) (ofSeries v) := by
  rw [← ofSeries_mul, ← ofSeries_mul, ← mul_assoc, ← mul_assoc, h, one_mul]

/-- A series `u` with `v u = 1` intertwines `c` and `u c v`. -/
theorem comp_ofSeries_conj_right {u v : PowerSeries (Module.End k V)}
    (c : PowerSeries (Module.End k V)) (h : v * u = 1) :
    comp (ofSeries u) (ofSeries c) = comp (ofSeries (u * c * v)) (ofSeries u) := by
  rw [← ofSeries_mul, ← ofSeries_mul, mul_assoc, h, mul_one]

/-- The composite of the series of linear maps of two series with product `1` is the
identity. -/
theorem comp_ofSeries_of_mul_eq_one {u v : PowerSeries (Module.End k V)} (h : u * v = 1) :
    comp (ofSeries u) (ofSeries v) = const LinearMap.id := by
  rw [← ofSeries_mul, h, ofSeries_one]

/-- The constant series of the identity commutes with every series of endomorphisms. -/
theorem const_id_comp_eq (a : ℕ → (V →ₗ[k] V)) :
    comp (const LinearMap.id) a = comp a (const LinearMap.id) := by
  rw [const_id_comp, comp_const_id]

/-- Moving a linear map `e` across two series of endomorphisms that it intertwines with the
series `q` and `r`. -/
theorem comp_ofSeries_const_comp_comp {W : Type*} [AddCommGroup W] [Module k W] {e : V →ₗ[k] W}
    (p : PowerSeries (Module.End k W)) {a b : ℕ → (V →ₗ[k] V)}
    {q r : PowerSeries (Module.End k W)}
    (h₁ : comp (const e) a = comp (ofSeries q) (const e))
    (h₂ : comp (const e) b = comp (ofSeries r) (const e)) :
    comp (comp (comp (ofSeries p) (const e)) a) b = comp (ofSeries (p * q * r)) (const e) := by
  rw [comp_assoc (ofSeries p), h₁, comp_assoc, comp_assoc, h₂, ← comp_assoc (ofSeries q),
    ← ofSeries_mul, ← comp_assoc, ← ofSeries_mul, mul_assoc]

end FormalHom

namespace Hadic

variable {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- A series of linear maps intertwines two series of endomorphisms as soon as it intertwines
the power series that they are. -/
theorem intertwines_of_toPowerSeries {f : ℕ → (V →ₗ[k] W)}
    {a : FormalSeries (Module.End k V)} {b : FormalSeries (Module.End k W)}
    {a' : PowerSeries (Module.End k V)} {b' : PowerSeries (Module.End k W)}
    (ha : FormalSeries.toPowerSeries a = a') (hb : FormalSeries.toPowerSeries b = b')
    (h : FormalHom.comp f (FormalHom.ofSeries a') = FormalHom.comp (FormalHom.ofSeries b') f) :
    Intertwines f a b := by
  unfold Intertwines
  rw [ha, hb]
  exact h

end Hadic

namespace TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The action of `U(g)[[ℏ]]` on `V[[ℏ]]`, as an algebra map over `k⟦X⟧` into the series of
endomorphisms of `V`. -/
noncomputable def seriesAction (X : TopologicallyFreeLieModule k g) :
    Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      Hadic.FormalSeries (Module.End k X.V) where
  toRingHom := ((Hadic.FormalSeries.toPowerSeries (S := Module.End k X.V)).symm.toRingHom.comp
    ((FormalHom.Series.endEquiv (k := k) (V := X.V)).symm.toRingHom.comp X.actionHom)).comp
      (Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).toRingHom
  commutes' := fun c => by
    apply Hadic.FormalSeries.toPowerSeries.injective
    change FormalHom.Series.endEquiv.symm (X.actionHom
      (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) c)) =
        PowerSeries.map (algebraMap k (Module.End k X.V)) c
    rw [X.actionHom_map, RingEquiv.symm_apply_eq, FormalHom.Series.endEquiv_map_algebraMap]

/-- The action of a series over the enveloping algebra is the extension to series of the action
of the enveloping algebra. -/
theorem toPowerSeries_seriesAction (X : TopologicallyFreeLieModule k g)
    (a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    Hadic.FormalSeries.toPowerSeries (X.seriesAction a) =
      PowerSeries.extend X.act.toRingHom (Hadic.FormalSeries.toPowerSeries a) := by
  exact RingEquiv.symm_apply_apply FormalHom.Series.endEquiv _

/-- An equivariant series of linear maps intertwines the actions of all of `U(g)[[h]]`. -/
theorem intertwines_seriesAction {X Y : TopologicallyFreeLieModule k g}
    {φ : ℕ → (X.V →ₗ[k] Y.V)} (hφ : IsEquivariant X Y φ)
    (a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    Hadic.Intertwines φ (X.seriesAction a) (Y.seriesAction a) := by
  unfold Hadic.Intertwines
  rw [toPowerSeries_seriesAction, toPowerSeries_seriesAction]
  exact FormalHom.comp_ofSeries_extend (fun u => comp_act hφ u) _

/-- The constant series of an element of `g` acts by the series of endomorphisms that the
action of `g` gives it. -/
theorem toPowerSeries_seriesAction_C_ι (X : TopologicallyFreeLieModule k g) (x : g) :
    Hadic.FormalSeries.toPowerSeries (X.seriesAction (Hadic.FormalSeries.toPowerSeries.symm
      (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)))) = X.ρ x := by
  rw [toPowerSeries_seriesAction, RingEquiv.apply_symm_apply, PowerSeries.extend_C]
  exact act_ι X x

/-- A series of linear maps that intertwines the actions of `U(g)[[h]]` is equivariant. -/
theorem isEquivariant_of_intertwines {X Y : TopologicallyFreeLieModule k g}
    {φ : ℕ → (X.V →ₗ[k] Y.V)}
    (hφ : ∀ a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.Intertwines φ (X.seriesAction a) (Y.seriesAction a)) : IsEquivariant X Y φ :=
  fun x => by
    have h := hφ (Hadic.FormalSeries.toPowerSeries.symm
      (PowerSeries.C (UniversalEnvelopingAlgebra.ι k x)))
    unfold Hadic.Intertwines at h
    rwa [toPowerSeries_seriesAction_C_ι, toPowerSeries_seriesAction_C_ι] at h

variable (k g) in
/-- The functor from the topologically free modules of the Lie algebra `g` to the topologically
free modules over the algebra `U(g)[[h]]`: a module keeps its module of constant terms, with the
action of `U(g)[[h]]`, and a morphism keeps its series of linear maps. -/
noncomputable def toModule : TopologicallyFreeLieModule k g ⥤
    Hadic.TopologicallyFreeModule k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) where
  obj X := { V := X.V, ρ := X.seriesAction }
  map f := ⟨f.1, intertwines_seriesAction f.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor to the modules over `U(g)[[h]]` is fully faithful: a series of linear maps that
intertwines the actions of `U(g)[[h]]` is equivariant. -/
noncomputable def fullyFaithfulToModule : (toModule k g).FullyFaithful where
  preimage f := ⟨f.1, isEquivariant_of_intertwines f.2⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The topologically free module of `g` with the constant terms and the action of a
topologically free module over `U(g)[[h]]`. -/
noncomputable def ofModule (Y : Hadic.TopologicallyFreeModule k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) : TopologicallyFreeLieModule k g :=
  ofActionHom Y.V ((FormalHom.Series.endEquiv (k := k) (V := Y.V)).toRingHom.comp
    ((Hadic.FormalSeries.toPowerSeries (S := Module.End k Y.V)).toRingHom.comp
      (Y.ρ.toRingHom.comp (Hadic.FormalSeries.toPowerSeries
        (S := UniversalEnvelopingAlgebra k g)).symm.toRingHom))) fun c => by
    have h := Y.ρ.commutes c
    change FormalHom.Series.endEquiv (Hadic.FormalSeries.toPowerSeries
      (Y.ρ (algebraMap k⟦X⟧ (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) c))) = _
    rw [h, Hadic.FormalSeries.algebraMap_apply, FormalHom.Series.endEquiv_map_algebraMap]

/-- Every topologically free module over `U(g)[[h]]` comes from a topologically free module of
`g` with the same constant terms. -/
theorem toModule_obj_ofModule (Y : Hadic.TopologicallyFreeModule k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    (toModule k g).obj (ofModule Y) = Y := by
  obtain @⟨V, _, _, _, ρ⟩ := Y
  change Hadic.TopologicallyFreeModule.mk V _ = Hadic.TopologicallyFreeModule.mk V ρ
  congr 1
  apply AlgHom.ext
  intro a
  apply Hadic.FormalSeries.toPowerSeries.injective
  unfold ofModule
  exact (congrArg FormalHom.Series.endEquiv.symm (RingHom.congr_fun
    (actionHom_ofActionHom V _ _) (Hadic.FormalSeries.toPowerSeries a))).trans
      (RingEquiv.symm_apply_apply FormalHom.Series.endEquiv _)

/-- The functor to the modules over `U(g)[[h]]` is full. -/
instance : (toModule k g).Full := fullyFaithfulToModule.full

/-- The functor to the modules over `U(g)[[h]]` is faithful. -/
instance : (toModule k g).Faithful := fullyFaithfulToModule.faithful

/-- The functor to the modules over `U(g)[[h]]` is essentially surjective. -/
instance : (toModule k g).EssSurj :=
  ⟨fun Y => by
    exact ⟨ofModule Y, ⟨eqToIso (toModule_obj_ofModule Y)⟩⟩⟩

/-- The functor to the modules over `U(g)[[h]]` is an equivalence of categories. -/
instance : (toModule k g).IsEquivalence where

/-- The action of `U(g)[[h]] ⊗̂ U(g)[[h]]` on `(V ⊗ W)[[h]]` is the action of the series over
`U(g) ⊗ U(g)` that the tensor square identification gives. -/
theorem toPowerSeries_tensorAction (X Y : TopologicallyFreeLieModule k g)
    (ρX : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      Hadic.FormalSeries (Module.End k X.V))
    (ρY : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      Hadic.FormalSeries (Module.End k Y.V))
    (hX : ∀ a, Hadic.FormalSeries.toPowerSeries (ρX a) =
      PowerSeries.extend X.act.toRingHom (Hadic.FormalSeries.toPowerSeries a))
    (hY : ∀ a, Hadic.FormalSeries.toPowerSeries (ρY a) =
      PowerSeries.extend Y.act.toRingHom (Hadic.FormalSeries.toPowerSeries a))
    (z : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    Hadic.FormalSeries.toPowerSeries
        ((Hadic.FormalSeries.tensorLift (Module.End.rTensorAlgHom k X.V Y.V)
          (Module.End.lTensorAlgHom k Y.V X.V) Hadic.commute_rTensor_lTensor)
            (Hadic.completedTensorMap k ρX ρY z)) =
      actSeries₂ X Y (Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) z)) := by
  have key : (Hadic.FormalSeries.tensorLift (Module.End.rTensorAlgHom k X.V Y.V)
      (Module.End.lTensorAlgHom k Y.V X.V) Hadic.commute_rTensor_lTensor).comp
        (Hadic.completedTensorMap k ρX ρY) =
      (Hadic.FormalSeries.extend (act₂ X Y)).comp
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)) := by
    apply Hadic.completedTensor_algHom_ext
    · intro a
      apply Hadic.FormalSeries.toPowerSeries.injective
      rw [Hadic.inl_apply, AlgHom.comp_apply, AlgHom.comp_apply, Hadic.completedTensorMap_tmul,
        Hadic.FormalSeries.tensorLift_tmul, map_one, map_one, mul_one,
        Hadic.FormalSeries.tensorSquare, Hadic.FormalSeries.tensorLift_tmul, map_one, mul_one,
        Hadic.FormalSeries.toPowerSeries_extend, Hadic.FormalSeries.toPowerSeries_map,
        Hadic.FormalSeries.toPowerSeries_map, hX, PowerSeries.extend_map, PowerSeries.map_extend]
      refine congrArg (fun θ => PowerSeries.extend θ _) (RingHom.ext fun u => ?_)
      change _ = act₂ X Y (PiTensorProduct.singleAlgHom 0 u)
      rw [act₂, PiTensorProduct.liftCommute_single]
      rfl
    · intro b
      apply Hadic.FormalSeries.toPowerSeries.injective
      rw [Hadic.inr_apply, AlgHom.comp_apply, AlgHom.comp_apply, Hadic.completedTensorMap_tmul,
        Hadic.FormalSeries.tensorLift_tmul, map_one, map_one, one_mul,
        Hadic.FormalSeries.tensorSquare, Hadic.FormalSeries.tensorLift_tmul, map_one, one_mul,
        Hadic.FormalSeries.toPowerSeries_extend, Hadic.FormalSeries.toPowerSeries_map,
        Hadic.FormalSeries.toPowerSeries_map, hY, PowerSeries.extend_map, PowerSeries.map_extend]
      refine congrArg (fun θ => PowerSeries.extend θ _) (RingHom.ext fun u => ?_)
      change _ = act₂ X Y (PiTensorProduct.singleAlgHom 1 u)
      rw [act₂, PiTensorProduct.liftCommute_single]
      rfl
  exact congrArg Hadic.FormalSeries.toPowerSeries (AlgHom.congr_fun key z)

section Twist

open UniversalEnvelopingAlgebra

/-- The action of `U(g)[[h]] ⊗̂ U(g)[[h]]` on the tensor product of the images of two modules
of `g` is the action of the series over `U(g) ⊗ U(g)` that the tensor square identification
gives. -/
theorem toPowerSeries_tensorAction_toModule (X Y : TopologicallyFreeLieModule k g)
    (z : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    Hadic.FormalSeries.toPowerSeries (Hadic.TopologicallyFreeModule.tensorAction
        ((toModule k g).obj X) ((toModule k g).obj Y) z) =
      actSeries₂ X Y (Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) z)) :=
  toPowerSeries_tensorAction X Y X.seriesAction Y.seriesAction (toPowerSeries_seriesAction X)
    (toPowerSeries_seriesAction Y) z

/-- The enveloping algebra acts on a tensor product of two modules through its coproduct. -/
theorem act_tensorObj (X Y : TopologicallyFreeLieModule k g) :
    (tensorObj X Y).act = (act₂ X Y).comp (comul k g) := by
  refine UniversalEnvelopingAlgebra.hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
  change (tensorObj X Y).act (ι k x) = act₂ X Y (comul k g (ι k x))
  rw [act_ι, tensorObj_ρ, comul, lift_ι_apply]
  rfl

/-- A series over the enveloping algebra acts on a tensor product of two modules through the
coproduct of its coefficients. -/
theorem toPowerSeries_seriesAction_tensorObj (X Y : TopologicallyFreeLieModule k g)
    (a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    Hadic.FormalSeries.toPowerSeries ((tensorObj X Y).seriesAction a) =
      actSeries₂ X Y (PowerSeries.map (comul k g).toRingHom
        (Hadic.FormalSeries.toPowerSeries a)) := by
  rw [toPowerSeries_seriesAction, act_tensorObj, actSeries₂, PowerSeries.extend_map]
  rfl

variable {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
  {Δ : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
    Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))}

/-- For a coproduct of the form `x ↦ F Δ₀(x) F⁻¹`, a series `a` over the enveloping algebra
acts on the tensor product of the images of two modules of `g` by the action of
`F Δ₀(a) F⁻¹`. -/
theorem toPowerSeries_tensorObj_ρ_toModule
    (hΔF : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom x *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (X Y : TopologicallyFreeLieModule k g)
    (a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    Hadic.FormalSeries.toPowerSeries ((Hadic.TopologicallyFreeModule.tensorObj Δ
        ((toModule k g).obj X) ((toModule k g).obj Y)).ρ a) =
      actSeries₂ X Y (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        actSeries₂ X Y (PowerSeries.map (comul k g).toRingHom
          (Hadic.FormalSeries.toPowerSeries a)) *
        actSeries₂ X Y
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  change Hadic.FormalSeries.toPowerSeries (Hadic.TopologicallyFreeModule.tensorAction
    ((toModule k g).obj X) ((toModule k g).obj Y) (Δ a)) = _
  rw [toPowerSeries_tensorAction_toModule, hΔF a, ← map_mul, ← map_mul]
  rfl

/-- The action of the inverse of a unit series times the action of the series is `1`. -/
theorem actSeries₂_inv_mul (X Y : TopologicallyFreeLieModule k g)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    actSeries₂ X Y ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      actSeries₂ X Y (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

/-- The action of a unit series times the action of its inverse is `1`. -/
theorem actSeries₂_mul_inv (X Y : TopologicallyFreeLieModule k g)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    actSeries₂ X Y (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      actSeries₂ X Y ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

/-- The tensorator of the functor to the modules over `U(g)[[h]]`, for a coproduct of the form
`x ↦ F Δ₀(x) F⁻¹`: the action of `F⁻¹` on `(V ⊗ W)[[h]]`, an isomorphism from the tensor
product of the images to the image of the tensor product. -/
noncomputable def tensorIso
    (hΔF : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom x *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (X Y : TopologicallyFreeLieModule k g) :
    Hadic.TopologicallyFreeModule.tensorObj Δ ((toModule k g).obj X) ((toModule k g).obj Y) ≅
      (toModule k g).obj (tensorObj X Y) where
  hom := ⟨FormalHom.ofSeries (actSeries₂ X Y
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))), fun a =>
    Hadic.intertwines_of_toPowerSeries (toPowerSeries_tensorObj_ρ_toModule hΔF X Y a)
      (toPowerSeries_seriesAction_tensorObj X Y a)
      (FormalHom.comp_ofSeries_conj_left _ (actSeries₂_inv_mul X Y F))⟩
  inv := ⟨FormalHom.ofSeries (actSeries₂ X Y
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))), fun a =>
    Hadic.intertwines_of_toPowerSeries (toPowerSeries_seriesAction_tensorObj X Y a)
      (toPowerSeries_tensorObj_ρ_toModule hΔF X Y a)
      (FormalHom.comp_ofSeries_conj_right _ (actSeries₂_inv_mul X Y F))⟩
  hom_inv_id := Subtype.ext (FormalHom.comp_ofSeries_of_mul_eq_one (actSeries₂_mul_inv X Y F))
  inv_hom_id := Subtype.ext (FormalHom.comp_ofSeries_of_mul_eq_one (actSeries₂_inv_mul X Y F))

/-- The enveloping algebra acts on the unit module through its counit. -/
theorem act_unit :
    (unit k g).act = (Algebra.ofId k (PowerSeries (Module.End k k))).comp (counit k g) := by
  refine UniversalEnvelopingAlgebra.hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
  change (unit k g).act (ι k x) = Algebra.ofId k (PowerSeries (Module.End k k))
    (counit k g (ι k x))
  rw [act_ι, unit_ρ_apply, counit, lift_ι_apply]
  exact (map_zero _).symm

/-- A series over the enveloping algebra acts on the unit module by the series of scalars that
the counit gives. -/
theorem toPowerSeries_seriesAction_unit
    (a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    Hadic.FormalSeries.toPowerSeries ((unit k g).seriesAction a) =
      PowerSeries.map (algebraMap k (Module.End k k))
        (PowerSeries.map (counit k g).toRingHom (Hadic.FormalSeries.toPowerSeries a)) := by
  have h := PowerSeries.extend_map_algebraMap (Algebra.ofId k (PowerSeries (Module.End k k)))
    (PowerSeries.map (counit k g).toRingHom (Hadic.FormalSeries.toPowerSeries a))
  rw [Algebra.algebraMap_self, PowerSeries.map_id, id_eq, PowerSeries.extend_map] at h
  rw [toPowerSeries_seriesAction, act_unit]
  exact h

variable {ε : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧}

/-- For the counit of `U(g)` applied to the coefficients, a series over the enveloping algebra
acts on the unit module over `U(g)[[h]]` by the series of scalars that the counit gives. -/
theorem toPowerSeries_unit_ρ
    (hε : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      ε x = PowerSeries.map (counit k g).toRingHom x)
    (a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    Hadic.FormalSeries.toPowerSeries ((Hadic.TopologicallyFreeModule.unit ε).ρ a) =
      PowerSeries.map (algebraMap k (Module.End k k))
        (PowerSeries.map (counit k g).toRingHom (Hadic.FormalSeries.toPowerSeries a)) := by
  change Hadic.FormalSeries.toPowerSeries
    (algebraMap k⟦X⟧ (Hadic.FormalSeries (Module.End k k)) (ε a)) = _
  rw [Hadic.FormalSeries.algebraMap_apply, hε]
  rfl

/-- The unit isomorphism of the functor to the modules over `U(g)[[h]]`, for the counit of
`U(g)` applied to the coefficients: the identity of `k[[h]]`. -/
noncomputable def unitIso
    (hε : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      ε x = PowerSeries.map (counit k g).toRingHom x) :
    Hadic.TopologicallyFreeModule.unit ε ≅ (toModule k g).obj (unit k g) where
  hom := ⟨FormalHom.const LinearMap.id, fun a =>
    Hadic.intertwines_of_toPowerSeries (toPowerSeries_unit_ρ hε a)
      (toPowerSeries_seriesAction_unit a) (FormalHom.const_id_comp_eq _)⟩
  inv := ⟨FormalHom.const LinearMap.id, fun a =>
    Hadic.intertwines_of_toPowerSeries (toPowerSeries_seriesAction_unit a)
      (toPowerSeries_unit_ρ hε a) (FormalHom.const_id_comp_eq _)⟩
  hom_inv_id := Subtype.ext (FormalHom.const_id_comp _)
  inv_hom_id := Subtype.ext (FormalHom.const_id_comp _)


/-- The tensorator is natural in the first module. -/
theorem rTensorHom_comp_tensorIso
    (hΔF : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom x *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    {X X' : TopologicallyFreeLieModule k g} (f : X ⟶ X') (Y : TopologicallyFreeLieModule k g) :
    Hadic.TopologicallyFreeModule.rTensorHom Δ ((toModule k g).map f) ((toModule k g).obj Y) ≫
        (tensorIso hΔF X' Y).hom =
      (tensorIso hΔF X Y).hom ≫ (toModule k g).map (rTensorHom f Y) :=
  Subtype.ext (comp_rTensor_actSeries₂ f.2 Y _).symm

/-- The tensorator is natural in the second module. -/
theorem lTensorHom_comp_tensorIso
    (hΔF : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom x *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (X : TopologicallyFreeLieModule k g) {Y Y' : TopologicallyFreeLieModule k g} (f : Y ⟶ Y') :
    Hadic.TopologicallyFreeModule.lTensorHom Δ ((toModule k g).obj X) ((toModule k g).map f) ≫
        (tensorIso hΔF X Y').hom =
      (tensorIso hΔF X Y).hom ≫ (toModule k g).map (lTensorHom X f) :=
  Subtype.ext (comp_lTensor_actSeries₂ X f.2 _).symm

variable {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}

/-- If the twist of `Φ` by `F⁻¹` is `1`, then
`Φ · (Δ ⊗ id)(F⁻¹) · F₁₂⁻¹ = (id ⊗ Δ)(F⁻¹) · F₂₃⁻¹`. -/
theorem mul_map_comulAt_inv_of_twistedAssociator_inv_eq_one
    (htw : twistedAssociator k g F⁻¹ Φ = 1) :
    Φ * PowerSeries.map (comulAt k g 0).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (comulAt k g 1).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  have h := twistedAssociator_inv k g F Φ
  rw [htw] at h
  have hA : PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hB : PowerSeries.map (comulAt k g 1).toRingHom
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      PowerSeries.map (comulAt k g 1).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  generalize PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
    (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = A at h hA
  generalize PowerSeries.map (comulAt k g 1).toRingHom
    (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = B at h hB
  generalize PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
    ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = A' at hA ⊢
  generalize PowerSeries.map (comulAt k g 1).toRingHom
    ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = B' at hB ⊢
  generalize PowerSeries.map (comulAt k g 0).toRingHom
    ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = C at h ⊢
  generalize PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
    ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = D at h ⊢
  calc Φ * C * D = B' * (A' * A) * B * Φ * C * D := by rw [hA, mul_one, hB, one_mul]
    _ = B' * A' * (A * B * Φ * C * D) := by simp only [mul_assoc]
    _ = B' * A' := by rw [← h, mul_one]

/-- A series whose twist by the inverse of a unit is `1` is a unit. -/
theorem isUnit_of_twistedAssociator_inv_eq_one
    (htw : twistedAssociator k g F⁻¹ Φ = 1) : IsUnit Φ := by
  have h := twistedAssociator_inv k g F Φ
  rw [htw] at h
  obtain ⟨a, ha⟩ := F.isUnit.map (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom)
  obtain ⟨b, hb⟩ := F.isUnit.map (PowerSeries.map (comulAt k g 1).toRingHom)
  obtain ⟨c, hc⟩ := F⁻¹.isUnit.map (PowerSeries.map (comulAt k g 0).toRingHom)
  obtain ⟨d, hd⟩ := F⁻¹.isUnit.map (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom)
  have h₁ : IsUnit ((a : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) * b *
      Φ * c * d) := by
    rw [ha, hb, hc, hd, ← h]
    exact isUnit_one
  rwa [Units.isUnit_mul_units, Units.isUnit_mul_units, mul_assoc, Units.isUnit_units_mul,
    Units.isUnit_units_mul] at h₁

/-- The compatibility of the tensorators with the associativity constraint of `Φ`, as an
identity of series of linear maps: both sides are the reassociation followed by the action of
`Φ · (Δ ⊗ id)(F⁻¹) · F₁₂⁻¹ = (id ⊗ Δ)(F⁻¹) · F₂₃⁻¹`. -/
theorem assocSeries_comp_actSeries₂_inv
    (hΦ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (htw : twistedAssociator k g F⁻¹ Φ = 1) (X Y Z : TopologicallyFreeLieModule k g) :
    FormalHom.comp
        (FormalHom.comp (assocSeries Φ X Y Z)
          (FormalHom.ofSeries (actSeries₂ (tensorObj X Y) Z
            ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
              PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))))
        (FormalHom.rTensor Z.V (FormalHom.ofSeries (actSeries₂ X Y
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))))) =
      FormalHom.comp
        (FormalHom.comp
          (FormalHom.ofSeries (actSeries₂ X (tensorObj Y Z)
            ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
              PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))))
          (FormalHom.lTensor X.V (FormalHom.ofSeries (actSeries₂ Y Z
            ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
              PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))))))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := by
  have h₃ := FormalHom.comp_ofSeries_const_comp_comp (actSeries₃ X Y Z Φ)
    (assoc_comp_actSeries₂_tensorObj_left X Y Z
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (assoc_comp_rTensor_actSeries₂ X Y Z
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
  rw [← map_mul, ← map_mul, mul_map_comulAt_inv_of_twistedAssociator_inv_eq_one htw, map_mul,
    ← actSeries₂_tensorObj_right, ← mapAlgHom_lTensor_actSeries₂] at h₃
  rw [assocSeries, assocUnit_of_isUnit (isUnit_of_twistedAssociator_inv_eq_one htw) hΦ]
  exact h₃.trans (congrArg
    (fun s => FormalHom.comp s (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap))
    ((FormalHom.ofSeries_mul _ _).trans
      (congrArg (FormalHom.comp _) (FormalHom.lTensor_ofSeries _).symm)))

/-- The tensorators are compatible with the associativity constraint of `Φ` on the modules of
`g` and any morphism of modules over `U(g)[[h]]` that is the reassociation of `k`-modules. -/
theorem tensorIso_associativity
    (hΔF : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom x *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (hΦ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (htw : twistedAssociator k g F⁻¹ Φ = 1) (X Y Z : TopologicallyFreeLieModule k g)
    (α : Hadic.TopologicallyFreeModule.tensorObj Δ
        (Hadic.TopologicallyFreeModule.tensorObj Δ ((toModule k g).obj X)
          ((toModule k g).obj Y)) ((toModule k g).obj Z) ⟶
      Hadic.TopologicallyFreeModule.tensorObj Δ ((toModule k g).obj X)
        (Hadic.TopologicallyFreeModule.tensorObj Δ ((toModule k g).obj Y)
          ((toModule k g).obj Z)))
    (hα : α.1 = FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) :
    Hadic.TopologicallyFreeModule.rTensorHom Δ (tensorIso hΔF X Y).hom ((toModule k g).obj Z) ≫
        (tensorIso hΔF (tensorObj X Y) Z).hom ≫ (toModule k g).map (associator Φ X Y Z).hom =
      α ≫ Hadic.TopologicallyFreeModule.lTensorHom Δ ((toModule k g).obj X)
          (tensorIso hΔF Y Z).hom ≫ (tensorIso hΔF X (tensorObj Y Z)).hom :=
  Subtype.ext ((assocSeries_comp_actSeries₂_inv hΦ htw X Y Z).trans
    (congrArg (FormalHom.comp (FormalHom.comp
      (FormalHom.ofSeries (actSeries₂ X (tensorObj Y Z)
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))))
      (FormalHom.lTensor X.V (FormalHom.ofSeries (actSeries₂ Y Z
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))))))) hα.symm))


/-- A family of actions indexed by a type with one element has pairwise commuting values. -/
theorem pairwise_commute_act (X : TopologicallyFreeLieModule k g) :
    Pairwise fun _ _ : Fin 1 => ∀ a b : UniversalEnvelopingAlgebra k g,
      Commute (X.act a) (X.act b) :=
  fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The action of the first tensor power of `U(g)` on `V[[h]]`. -/
noncomputable def act₁ (X : TopologicallyFreeLieModule k g) :
    (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g) →ₐ[k] PowerSeries (Module.End k X.V) :=
  PiTensorProduct.liftCommute (fun _ => X.act) (pairwise_commute_act X)

/-- An element of `g` in the only factor of the first tensor power acts as it does. -/
theorem act₁_legι (X : TopologicallyFreeLieModule k g) (x : g) :
    act₁ X (legι k g 1 0 x) = X.ρ x := by
  rw [legι_apply, act₁, PiTensorProduct.liftCommute_single]
  exact act_ι X x

/-- The identification of `k ⊗ V` with `V` intertwines the action of an element of
`U(g) ⊗ U(g)` on the tensor product of the unit and `V`, and the action of the element obtained
by the counit in the first factor. -/
theorem lid_comp_act₂_unit (X : TopologicallyFreeLieModule k g)
    (a : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp (FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
        (FormalHom.ofSeries (act₂ (unit k g) X a)) =
      FormalHom.comp (FormalHom.ofSeries (act₁ X (counitAt k g 0 a)))
        (FormalHom.const (TensorProduct.lid k X.V).toLinearMap) := by
  refine tensorPower_algHom_mem
    ((act₂ (unit k g) X).prod ((act₁ X).comp (counitAt k g 0)))
    (FormalHom.intertwiner (FormalHom.const (TensorProduct.lid k X.V).toLinearMap))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp (FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
        (FormalHom.ofSeries (act₂ (unit k g) X (legι k g 2 0 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₁ X (counitAt k g 0 (legι k g 2 0 x))))
        (FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
    rw [counitAt_zero_legι_zero, map_zero, act₂_legι_zero, unit_ρ_apply, map_zero]
    exact (FormalHom.intertwiner _).zero_mem
  · change FormalHom.comp (FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
        (FormalHom.ofSeries (act₂ (unit k g) X (legι k g 2 1 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₁ X (counitAt k g 0 (legι k g 2 1 x))))
        (FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
    have h := FormalHom.lid_intertwines (X.ρ x)
    rw [map_zero, zero_add] at h
    rw [counitAt_zero_legι_one, act₁_legι, act₂_legι_one]
    exact h

/-- The identification of `V ⊗ k` with `V` intertwines the action of an element of
`U(g) ⊗ U(g)` on the tensor product of `V` and the unit, and the action of the element obtained
by the counit in the second factor. -/
theorem rid_comp_act₂_unit (X : TopologicallyFreeLieModule k g)
    (a : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
        (FormalHom.ofSeries (act₂ X (unit k g) a)) =
      FormalHom.comp (FormalHom.ofSeries (act₁ X (counitAt k g 1 a)))
        (FormalHom.const (TensorProduct.rid k X.V).toLinearMap) := by
  refine tensorPower_algHom_mem
    ((act₂ X (unit k g)).prod ((act₁ X).comp (counitAt k g 1)))
    (FormalHom.intertwiner (FormalHom.const (TensorProduct.rid k X.V).toLinearMap))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
        (FormalHom.ofSeries (act₂ X (unit k g) (legι k g 2 0 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₁ X (counitAt k g 1 (legι k g 2 0 x))))
        (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
    have h := FormalHom.rid_intertwines (X.ρ x)
    rw [map_zero, add_zero] at h
    rw [counitAt_last_legι_zero, act₁_legι, act₂_legι_zero]
    exact h
  · change FormalHom.comp (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
        (FormalHom.ofSeries (act₂ X (unit k g) (legι k g 2 1 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₁ X (counitAt k g 1 (legι k g 2 1 x))))
        (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
    rw [counitAt_last_legι_one, map_zero, act₂_legι_one, unit_ρ_apply, map_zero]
    exact (FormalHom.intertwiner _).zero_mem

/-- A series in `U(g) ⊗ U(g)` that the counit in the first factor sends to `1` acts on the
tensor product of the unit and `V` as the identity, up to the identification of `k ⊗ V` with
`V`. -/
theorem lid_comp_actSeries₂_unit (X : TopologicallyFreeLieModule k g)
    {Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hΨ : PowerSeries.map (counitAt k g 0).toRingHom Ψ = 1) :
    FormalHom.comp (FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
        (FormalHom.ofSeries (actSeries₂ (unit k g) X Ψ)) =
      FormalHom.const (TensorProduct.lid k X.V).toLinearMap := by
  have h : FormalHom.comp (FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
      (FormalHom.ofSeries (actSeries₂ (unit k g) X Ψ)) =
      FormalHom.comp (FormalHom.ofSeries (PowerSeries.extend (act₁ X).toRingHom
        (PowerSeries.map (counitAt k g 0).toRingHom Ψ)))
        (FormalHom.const (TensorProduct.lid k X.V).toLinearMap) := by
    rw [actSeries₂, PowerSeries.extend_map]
    exact FormalHom.comp_ofSeries_extend (fun a => lid_comp_act₂_unit X a) Ψ
  rw [h, hΨ, map_one, FormalHom.ofSeries_one, FormalHom.const_id_comp]

/-- A series in `U(g) ⊗ U(g)` that the counit in the second factor sends to `1` acts on the
tensor product of `V` and the unit as the identity, up to the identification of `V ⊗ k` with
`V`. -/
theorem rid_comp_actSeries₂_unit (X : TopologicallyFreeLieModule k g)
    {Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hΨ : PowerSeries.map (counitAt k g 1).toRingHom Ψ = 1) :
    FormalHom.comp (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
        (FormalHom.ofSeries (actSeries₂ X (unit k g) Ψ)) =
      FormalHom.const (TensorProduct.rid k X.V).toLinearMap := by
  have h : FormalHom.comp (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
      (FormalHom.ofSeries (actSeries₂ X (unit k g) Ψ)) =
      FormalHom.comp (FormalHom.ofSeries (PowerSeries.extend (act₁ X).toRingHom
        (PowerSeries.map (counitAt k g 1).toRingHom Ψ)))
        (FormalHom.const (TensorProduct.rid k X.V).toLinearMap) := by
    rw [actSeries₂, PowerSeries.extend_map]
    exact FormalHom.comp_ofSeries_extend (fun a => rid_comp_act₂_unit X a) Ψ
  rw [h, hΨ, map_one, FormalHom.ofSeries_one, FormalHom.const_id_comp]

/-- The compatibility of the tensorator and the unit isomorphism with the left unit
constraints, as an identity of series of linear maps. -/
theorem lid_comp_actSeries₂_unit_comp_rTensor (X : TopologicallyFreeLieModule k g)
    {Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hΨ : PowerSeries.map (counitAt k g 0).toRingHom Ψ = 1) :
    FormalHom.comp
        (FormalHom.comp (FormalHom.const (TensorProduct.lid k X.V).toLinearMap)
          (FormalHom.ofSeries (actSeries₂ (unit k g) X Ψ)))
        (FormalHom.rTensor X.V (FormalHom.const (LinearMap.id : k →ₗ[k] k))) =
      FormalHom.const (TensorProduct.lid k X.V).toLinearMap := by
  rw [lid_comp_actSeries₂_unit X hΨ, FormalHom.rTensor_const_id, FormalHom.comp_const_id]

/-- The compatibility of the tensorator and the unit isomorphism with the right unit
constraints, as an identity of series of linear maps. -/
theorem rid_comp_actSeries₂_unit_comp_lTensor (X : TopologicallyFreeLieModule k g)
    {Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hΨ : PowerSeries.map (counitAt k g 1).toRingHom Ψ = 1) :
    FormalHom.comp
        (FormalHom.comp (FormalHom.const (TensorProduct.rid k X.V).toLinearMap)
          (FormalHom.ofSeries (actSeries₂ X (unit k g) Ψ)))
        (FormalHom.lTensor X.V (FormalHom.const (LinearMap.id : k →ₗ[k] k))) =
      FormalHom.const (TensorProduct.rid k X.V).toLinearMap := by
  rw [rid_comp_actSeries₂_unit X hΨ, FormalHom.lTensor_const_id, FormalHom.comp_const_id]

/-- The tensorator and the unit isomorphism are compatible with the left unit constraint of the
modules of `g` and any morphism of modules over `U(g)[[h]]` that is the identification of
`k ⊗ V` with `V`. -/
theorem tensorIso_left_unitality
    (hΔF : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom x *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (hε : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      ε x = PowerSeries.map (counit k g).toRingHom x)
    (hF : PowerSeries.map (counitAt k g 0).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (X : TopologicallyFreeLieModule k g)
    (l : Hadic.TopologicallyFreeModule.tensorObj Δ (Hadic.TopologicallyFreeModule.unit ε)
      ((toModule k g).obj X) ⟶ (toModule k g).obj X)
    (hl : l.1 = FormalHom.const (TensorProduct.lid k X.V).toLinearMap) :
    l = Hadic.TopologicallyFreeModule.rTensorHom Δ (unitIso hε).hom ((toModule k g).obj X) ≫
      (tensorIso hΔF (unit k g) X).hom ≫ (toModule k g).map (lid X).hom :=
  Subtype.ext (hl.trans (lid_comp_actSeries₂_unit_comp_rTensor X (by
    have h := congrArg (PowerSeries.map (counitAt k g 0).toRingHom) F.inv_mul
    rwa [map_mul, hF, mul_one, map_one] at h)).symm)

/-- The tensorator and the unit isomorphism are compatible with the right unit constraint of
the modules of `g` and any morphism of modules over `U(g)[[h]]` that is the identification of
`V ⊗ k` with `V`. -/
theorem tensorIso_right_unitality
    (hΔF : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom x *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (hε : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      ε x = PowerSeries.map (counit k g).toRingHom x)
    (hF : PowerSeries.map (counitAt k g 1).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (X : TopologicallyFreeLieModule k g)
    (r : Hadic.TopologicallyFreeModule.tensorObj Δ ((toModule k g).obj X)
      (Hadic.TopologicallyFreeModule.unit ε) ⟶ (toModule k g).obj X)
    (hr : r.1 = FormalHom.const (TensorProduct.rid k X.V).toLinearMap) :
    r = Hadic.TopologicallyFreeModule.lTensorHom Δ ((toModule k g).obj X) (unitIso hε).hom ≫
      (tensorIso hΔF X (unit k g)).hom ≫ (toModule k g).map (rid X).hom :=
  Subtype.ext (hr.trans (rid_comp_actSeries₂_unit_comp_lTensor X (by
    have h := congrArg (PowerSeries.map (counitAt k g 1).toRingHom) F.inv_mul
    rwa [map_mul, hF, mul_one, map_one] at h)).symm)


/-- The exchange of the two factors intertwines the action of an element of `U(g) ⊗ U(g)` with
its two factors exchanged on `V ⊗ W` and the action of the element on `W ⊗ V`. -/
theorem comm_comp_act₂_swap (X Y : TopologicallyFreeLieModule k g)
    (a : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
        (FormalHom.ofSeries
          (act₂ X Y (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding a))) =
      FormalHom.comp (FormalHom.ofSeries (act₂ Y X a))
        (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap) := by
  have e₀ : (Equiv.swap (0 : Fin 2) 1).toEmbedding 0 = 1 := by decide
  have e₁ : (Equiv.swap (0 : Fin 2) 1).toEmbedding 1 = 0 := by decide
  refine tensorPower_algHom_mem
    (((act₂ X Y).comp (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding)).prod (act₂ Y X))
    (FormalHom.intertwiner (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
        (FormalHom.ofSeries (act₂ X Y
          (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding (legι k g 2 0 x)))) =
      FormalHom.comp (FormalHom.ofSeries (act₂ Y X (legι k g 2 0 x)))
        (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
    have h := FormalHom.comm_intertwines (0 : PowerSeries (Module.End k X.V)) (Y.ρ x)
    rw [map_zero, map_zero, zero_add, add_zero] at h
    rw [legs_apply_legι, e₀, act₂_legι_one, act₂_legι_zero]
    exact h
  · change FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
        (FormalHom.ofSeries (act₂ X Y
          (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding (legι k g 2 1 x)))) =
      FormalHom.comp (FormalHom.ofSeries (act₂ Y X (legι k g 2 1 x)))
        (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
    have h := FormalHom.comm_intertwines (X.ρ x) (0 : PowerSeries (Module.End k Y.V))
    rw [map_zero, map_zero, zero_add, add_zero] at h
    rw [legs_apply_legι, e₁, act₂_legι_one, act₂_legι_zero]
    exact h

/-- The exchange of the two factors intertwines the action of a series in `U(g) ⊗ U(g)` with
its two factors exchanged on `V ⊗ W` and the action of the series on `W ⊗ V`. -/
theorem comm_comp_actSeries₂_swap (X Y : TopologicallyFreeLieModule k g)
    (Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
        (FormalHom.ofSeries (actSeries₂ X Y (PowerSeries.map
          (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom Ψ))) =
      FormalHom.comp (FormalHom.ofSeries (actSeries₂ Y X Ψ))
        (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap) := by
  rw [actSeries₂, actSeries₂, PowerSeries.extend_map]
  refine FormalHom.comp_ofSeries_extend (fun a => ?_) Ψ
  exact comm_comp_act₂_swap X Y a

section Braiding

variable [Algebra ℚ k] {t : g ⊗[k] g}

/-- The compatibility of the tensorators with the braidings, as an identity of series of linear
maps: the braiding of `exp(ℏ t / 2)` after the action of `F⁻¹` is the action of
`F₂₁ · exp(ℏ t / 2) · F⁻¹`, followed by the exchange of the two factors and the action of
`F⁻¹`. -/
theorem braidSeries_comp_actSeries₂_inv (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (X Y : TopologicallyFreeLieModule k g)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    FormalHom.comp (braidSeries t X Y) (FormalHom.ofSeries (actSeries₂ X Y
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))) =
      FormalHom.comp (FormalHom.ofSeries (actSeries₂ Y X
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))))
        (FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
          (FormalHom.ofSeries (actSeries₂ X Y
            (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
                (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
              expHalf k g t *
              ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
                PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))))) := by
  rw [braidSeries, braidTensor_of_invariant ht, map_mul, map_mul, FormalHom.ofSeries_mul,
    FormalHom.ofSeries_mul, ← FormalHom.comp_assoc (FormalHom.const _),
    ← FormalHom.comp_assoc (FormalHom.const _), comm_comp_actSeries₂_swap,
    ← FormalHom.comp_assoc (FormalHom.ofSeries _),
    ← FormalHom.comp_assoc (FormalHom.ofSeries _),
    ← FormalHom.comp_assoc (FormalHom.ofSeries _), ← FormalHom.ofSeries_mul,
    actSeries₂_inv_mul, FormalHom.ofSeries_one, FormalHom.const_id_comp]

variable {R : Hadic.completedTensor k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
  (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))}

/-- The tensorators carry the braiding of `exp(ℏ t / 2)` on the modules of `g` to the braiding
of `R = F₂₁ · exp(ℏ t / 2) · F⁻¹` on the modules over `U(g)[[h]]`. -/
theorem tensorIso_braided
    (hΔF : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom x *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (hR : Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) R =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g t *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (hRΔ : ∀ a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      R * Δ a = Hadic.completedTensorComm k _ _ (Δ a) * R)
    (X Y : TopologicallyFreeLieModule k g) :
    (tensorIso hΔF X Y).hom ≫ (toModule k g).map (braidHom k g t X Y) =
      Hadic.TopologicallyFreeModule.braidHom Δ R ((toModule k g).obj X)
        ((toModule k g).obj Y) ≫ (tensorIso hΔF Y X).hom := by
  have e : Hadic.FormalSeries.toPowerSeries (Hadic.TopologicallyFreeModule.tensorAction
      ((toModule k g).obj X) ((toModule k g).obj Y)
        (Hadic.TopologicallyFreeModule.braidElement Δ R)) =
      actSeries₂ X Y
        (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
            (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          expHalf k g t *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := by
    rw [Hadic.TopologicallyFreeModule.braidElement_of_forall Δ hRΔ,
      toPowerSeries_tensorAction_toModule, hR]
    rfl
  exact Subtype.ext ((braidSeries_comp_actSeries₂_inv ht X Y F).trans
    (congrArg (fun s => FormalHom.comp (FormalHom.ofSeries (actSeries₂ Y X
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))))
      (FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
        (FormalHom.ofSeries s))) e.symm))


/-- **The twist functor is a braided monoidal equivalence.**  Let `F` be an invertible series in
`(U(g) ⊗ U(g))[[ℏ]]` with `(ε ⊗ id)F = (id ⊗ ε)F = 1`, let `Φ` be an invariant series whose
twist by `F⁻¹` is `1` and `t` an invariant tensor.  Let `Δ` be a coproduct on `U(g)[[ℏ]]` with
`Δ(x) = F Δ₀(x) F⁻¹`, with the counit of `U(g)` on coefficients, and `R = F₂₁ exp(ℏ t / 2) F⁻¹`
with `R Δ(a) = Δᵒᵖ(a) R`.  Then, for any braided monoidal structures whose data are those of
`Φ` and `exp(ℏ t / 2)` on the modules of `g`, and those of `Δ` and `R` on the modules over
`U(g)[[ℏ]]`, the functor that keeps the underlying module and lets `F⁻¹` act on tensor products
is a braided monoidal equivalence. -/
theorem exists_equivalence_braided_toModule
    (hF₀ : PowerSeries.map (counitAt k g 0).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hF₁ : PowerSeries.map (counitAt k g 1).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hΦ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (htw : twistedAssociator k g F⁻¹ Φ = 1) (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (hΔF : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (Δ x) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom x *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (hε : ∀ x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      ε x = PowerSeries.map (counit k g).toRingHom x)
    (hR : Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) R =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g t *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (hRΔ : ∀ a : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      R * Δ a = Hadic.completedTensorComm k _ _ (Δ a) * R)
    (hΔ : Hadic.IsBialgebra k Δ ε)
    (M₁ : MonoidalCategory (TopologicallyFreeLieModule k g))
    (B₁ : @BraidedCategory (TopologicallyFreeLieModule k g) _ M₁)
    (hM₁ : M₁.toMonoidalCategoryStruct = drinfeldStruct k g Φ)
    (hB₁ : ∀ X Y : TopologicallyFreeLieModule k g,
      HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M₁ B₁ X Y).hom
        (braidHom k g t X Y))
    (M₂ : MonoidalCategory (Hadic.TopologicallyFreeModule k
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))))
    (B₂ : @BraidedCategory (Hadic.TopologicallyFreeModule k
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) _ M₂)
    (hM₂ : M₂.toMonoidalCategoryStruct = Hadic.TopologicallyFreeModule.monoidalStruct hΔ)
    (hB₂ : ∀ X Y : Hadic.TopologicallyFreeModule k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      HEq (@BraidedCategory.braiding (Hadic.TopologicallyFreeModule k
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) _ M₂ B₂ X Y).hom
        (Hadic.TopologicallyFreeModule.braidHom Δ R X Y)) :
    ∃ e : TopologicallyFreeLieModule k g ≌ Hadic.TopologicallyFreeModule k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      Nonempty (@Functor.Braided (TopologicallyFreeLieModule k g) _ M₁ B₁
        (Hadic.TopologicallyFreeModule k
          (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) _ M₂ B₂ e.functor) := by
  obtain @⟨S₁, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀⟩ := M₁
  obtain @⟨S₂, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀⟩ := M₂
  change S₁ = _ at hM₁
  change S₂ = _ at hM₂
  subst hM₁
  subst hM₂
  let inst₁ : MonoidalCategory (TopologicallyFreeLieModule k g) :=
    @MonoidalCategory.mk _ _ (drinfeldStruct k g Φ) a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀
  let inst₂ : MonoidalCategory (Hadic.TopologicallyFreeModule k
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :=
    @MonoidalCategory.mk _ _ (Hadic.TopologicallyFreeModule.monoidalStruct hΔ)
      b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀
  refine ⟨(toModule k g).asEquivalence, ⟨?_⟩⟩
  exact
    { toMonoidal := Functor.CoreMonoidal.toMonoidal
        { εIso := unitIso hε
          μIso := tensorIso hΔF
          μIso_hom_natural_left := fun f X' => rTensorHom_comp_tensorIso hΔF f X'
          μIso_hom_natural_right := fun X' f => lTensorHom_comp_tensorIso hΔF X' f
          associativity := fun X Y Z => tensorIso_associativity hΔF hΦ htw X Y Z _ rfl
          left_unitality := fun X => tensorIso_left_unitality hΔF hε hF₀ X _ rfl
          right_unitality := fun X => tensorIso_right_unitality hΔF hε hF₁ X _ rfl }
      braided := fun X Y =>
        (congrArg (fun b => (tensorIso hΔF X Y).hom ≫ (toModule k g).map b)
          (eq_of_heq (hB₁ X Y))).trans ((tensorIso_braided hΔF ht hR hRΔ X Y).trans
            (congrArg (fun b => b ≫ (tensorIso hΔF Y X).hom) (eq_of_heq (hB₂ _ _)).symm)) }

end Braiding

end Twist

end TopologicallyFreeLieModule
