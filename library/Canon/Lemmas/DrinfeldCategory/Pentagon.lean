import Canon.Lemmas.DrinfeldCategory.Action

/-!
# The pentagon identity of the associativity constraint of a series

The fourth tensor power of `U(g)`, and series in `ℏ` with coefficients in it, act on fourfold
tensor products of topologically free modules of a Lie algebra `g`.  For a series `Φ` in
`U(g)^{⊗ 3}[[ℏ]]` that satisfies the pentagon relation in `U(g)^{⊗ 4}[[ℏ]]`, the associativity
constraints of `Φ` satisfy the pentagon identity.

## Main definitions

* `TopologicallyFreeLieModule.act₄`, `TopologicallyFreeLieModule.actSeries₄`: the actions of
  `U(g)^{⊗ 4}` and of `U(g)^{⊗ 4}[[ℏ]]` on `(W ⊗ (X ⊗ (Y ⊗ Z)))[[ℏ]]`.

## Main results

* `TopologicallyFreeLieModule.actSeries₃_tensorObj_right` and its four companions: the actions
  of a series in `U(g)^{⊗ 3}` on the threefold tensor products that occur in the pentagon are
  the actions of its five images in `U(g)^{⊗ 4}[[ℏ]]`.
* `TopologicallyFreeLieModule.pentagon_assocSeries_iff`: the pentagon identity on four modules
  holds exactly when the pentagon relation holds in their action.
* `TopologicallyFreeLieModule.pentagon_assocSeries`: the pentagon identity.
-/

universe u v

open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The coproduct in the first factor of the third tensor power sends `x ⊗ 1 ⊗ 1` to
`x ⊗ 1 ⊗ 1 ⊗ 1 + 1 ⊗ x ⊗ 1 ⊗ 1`. -/
private theorem comulAt_zero_legι₃_zero (x : g) :
    comulAt k g (0 : Fin 3) (legι k g 3 0 x) = legι k g 4 0 x + legι k g 4 1 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 4 => some ((0 : Fin 3).predAbove i) = some 0) =
      {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

/-- The coproduct in the first factor of the third tensor power sends `1 ⊗ x ⊗ 1` to
`1 ⊗ 1 ⊗ x ⊗ 1`. -/
private theorem comulAt_zero_legι₃_one (x : g) :
    comulAt k g (0 : Fin 3) (legι k g 3 1 x) = legι k g 4 2 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 4 => some ((0 : Fin 3).predAbove i) = some 1) =
      {2} := by decide
  rw [h, Finset.sum_singleton]

/-- The coproduct in the first factor of the third tensor power sends `1 ⊗ 1 ⊗ x` to
`1 ⊗ 1 ⊗ 1 ⊗ x`. -/
private theorem comulAt_zero_legι₃_two (x : g) :
    comulAt k g (0 : Fin 3) (legι k g 3 2 x) = legι k g 4 3 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 4 => some ((0 : Fin 3).predAbove i) = some 2) =
      {3} := by decide
  rw [h, Finset.sum_singleton]

/-- The coproduct in the second factor of the third tensor power sends `x ⊗ 1 ⊗ 1` to
`x ⊗ 1 ⊗ 1 ⊗ 1`. -/
private theorem comulAt_one_legι₃_zero (x : g) :
    comulAt k g (1 : Fin 3) (legι k g 3 0 x) = legι k g 4 0 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 4 => some ((1 : Fin 3).predAbove i) = some 0) =
      {0} := by decide
  rw [h, Finset.sum_singleton]

/-- The coproduct in the second factor of the third tensor power sends `1 ⊗ x ⊗ 1` to
`1 ⊗ x ⊗ 1 ⊗ 1 + 1 ⊗ 1 ⊗ x ⊗ 1`. -/
private theorem comulAt_one_legι₃_one (x : g) :
    comulAt k g (1 : Fin 3) (legι k g 3 1 x) = legι k g 4 1 x + legι k g 4 2 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 4 => some ((1 : Fin 3).predAbove i) = some 1) =
      {1, 2} := by decide
  rw [h, Finset.sum_pair (by decide)]

/-- The coproduct in the second factor of the third tensor power sends `1 ⊗ 1 ⊗ x` to
`1 ⊗ 1 ⊗ 1 ⊗ x`. -/
private theorem comulAt_one_legι₃_two (x : g) :
    comulAt k g (1 : Fin 3) (legι k g 3 2 x) = legι k g 4 3 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 4 => some ((1 : Fin 3).predAbove i) = some 2) =
      {3} := by decide
  rw [h, Finset.sum_singleton]

/-- The coproduct in the third factor of the third tensor power sends `x ⊗ 1 ⊗ 1` to
`x ⊗ 1 ⊗ 1 ⊗ 1`. -/
private theorem comulAt_two_legι₃_zero (x : g) :
    comulAt k g (2 : Fin 3) (legι k g 3 0 x) = legι k g 4 0 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 4 => some ((2 : Fin 3).predAbove i) = some 0) =
      {0} := by decide
  rw [h, Finset.sum_singleton]

/-- The coproduct in the third factor of the third tensor power sends `1 ⊗ x ⊗ 1` to
`1 ⊗ x ⊗ 1 ⊗ 1`. -/
private theorem comulAt_two_legι₃_one (x : g) :
    comulAt k g (2 : Fin 3) (legι k g 3 1 x) = legι k g 4 1 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 4 => some ((2 : Fin 3).predAbove i) = some 1) =
      {1} := by decide
  rw [h, Finset.sum_singleton]

/-- The coproduct in the third factor of the third tensor power sends `1 ⊗ 1 ⊗ x` to
`1 ⊗ 1 ⊗ x ⊗ 1 + 1 ⊗ 1 ⊗ 1 ⊗ x`. -/
private theorem comulAt_two_legι₃_two (x : g) :
    comulAt k g (2 : Fin 3) (legι k g 3 2 x) = legι k g 4 2 x + legι k g 4 3 x := by
  rw [comulAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 4 => some ((2 : Fin 3).predAbove i) = some 2) =
      {2, 3} := by decide
  rw [h, Finset.sum_pair (by decide)]

end UniversalEnvelopingAlgebra

namespace FormalHom

variable {k : Type*} [CommRing k] {V W Z Y : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z] [AddCommGroup Y] [Module k Y]

/-- A composite of two linear maps passes through series of endomorphisms when each of the two
maps does. -/
private theorem const_comp_comp_eq {A : V →ₗ[k] W} {B : W →ₗ[k] Z} {s : ℕ → (V →ₗ[k] V)}
    {s' : ℕ → (W →ₗ[k] W)} {s'' : ℕ → (Z →ₗ[k] Z)} (hA : comp (const A) s = comp s' (const A))
    (hB : comp (const B) s' = comp s'' (const B)) :
    comp (const (B ∘ₗ A)) s = comp s'' (const (B ∘ₗ A)) := by
  rw [← const_comp_const, comp_assoc, hA, ← comp_assoc, hB, comp_assoc]

/-- If a linear map intertwines two series of endomorphisms, its tensor product with an identity
on the left intertwines their tensor products with the identity. -/
private theorem lTensor_const_comp_ofSeries {A : V →ₗ[k] W} {a : PowerSeries (Module.End k V)}
    {b : PowerSeries (Module.End k W)}
    (h : comp (const A) (ofSeries a) = comp (ofSeries b) (const A)) :
    comp (const (A.lTensor Y))
        (ofSeries (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k V Y) a)) =
      comp (ofSeries (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k W Y) b))
        (const (A.lTensor Y)) := by
  rw [← lTensor_const, ← lTensor_ofSeries, ← lTensor_ofSeries, ← lTensor_comp, ← lTensor_comp, h]

/-- The tensor product of a linear map with an identity on the left passes through a series of
endomorphisms of the left factor. -/
private theorem lTensor_const_comp_ofSeries_rTensor (A : V →ₗ[k] W)
    (a : PowerSeries (Module.End k Y)) :
    comp (const (A.lTensor Y))
        (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k Y V) a)) =
      comp (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k Y W) a))
        (const (A.lTensor Y)) := by
  rw [← lTensor_const, ← rTensor_ofSeries, ← rTensor_ofSeries]
  exact (rTensor_comp_lTensor _ _).symm

/-- If a linear map passes through two series of endomorphisms, then so does it after a
composition on the right with another linear map. -/
private theorem const_comp_comp_const {c₁ : W →ₗ[k] Z} (c₂ : V →ₗ[k] W) {a' : ℕ → (W →ₗ[k] W)}
    {a : ℕ → (Z →ₗ[k] Z)} (h : comp (const c₁) a' = comp a (const c₁)) :
    comp (const c₁) (comp a' (const c₂)) = comp a (const (c₁ ∘ₗ c₂)) := by
  rw [← comp_assoc, h, comp_assoc, const_comp_const]

/-- If a linear map passes through two series of endomorphisms, the first tensored with an
identity on the right, then so does it after a composition on the right with another linear map
tensored with the identity. -/
private theorem const_comp_rTensor_comp_const {c₁ : W ⊗[k] Y →ₗ[k] Z} (c₂ : V →ₗ[k] W)
    {a' : ℕ → (W →ₗ[k] W)} {a : ℕ → (Z →ₗ[k] Z)}
    (h : comp (const c₁) (rTensor Y a') = comp a (const c₁)) :
    comp (const c₁) (rTensor Y (comp a' (const c₂))) = comp a (const (c₁ ∘ₗ c₂.rTensor Y)) := by
  rw [rTensor_comp, rTensor_const]
  exact const_comp_comp_const _ h

set_option maxSynthPendingDepth 3 in
/-- The pentagon identity for series of linear maps that are the reassociations followed by
series of endomorphisms: as the reassociation of the fourfold tensor product is invertible, it
holds if and only if the series of endomorphisms satisfy the pentagon relation. -/
private theorem pentagon_comp_eq_iff
    {α₁ : ℕ → (V ⊗[k] ((W ⊗[k] Z) ⊗[k] Y) →ₗ[k] V ⊗[k] (W ⊗[k] (Z ⊗[k] Y)))}
    {α₂ : ℕ → ((V ⊗[k] (W ⊗[k] Z)) ⊗[k] Y →ₗ[k] V ⊗[k] ((W ⊗[k] Z) ⊗[k] Y))}
    {α₃ : ℕ → (((V ⊗[k] W) ⊗[k] Z) ⊗[k] Y →ₗ[k] (V ⊗[k] (W ⊗[k] Z)) ⊗[k] Y)}
    {β₁ : ℕ → ((V ⊗[k] W) ⊗[k] (Z ⊗[k] Y) →ₗ[k] V ⊗[k] (W ⊗[k] (Z ⊗[k] Y)))}
    {β₂ : ℕ → (((V ⊗[k] W) ⊗[k] Z) ⊗[k] Y →ₗ[k] (V ⊗[k] W) ⊗[k] (Z ⊗[k] Y))}
    {P₁ P₂ P₃ Q₁ Q₂ : PowerSeries (Module.End k (V ⊗[k] (W ⊗[k] (Z ⊗[k] Y))))}
    (e₁ : α₁ = comp (ofSeries P₁) (const ((TensorProduct.assoc k W Z Y).toLinearMap.lTensor V)))
    (e₂ : comp (const ((TensorProduct.assoc k W Z Y).toLinearMap.lTensor V)) α₂ =
      comp (ofSeries P₂) (const ((TensorProduct.assoc k W Z Y).toLinearMap.lTensor V ∘ₗ
        (TensorProduct.assoc k V (W ⊗[k] Z) Y).toLinearMap)))
    (e₃ : comp (const ((TensorProduct.assoc k W Z Y).toLinearMap.lTensor V ∘ₗ
        (TensorProduct.assoc k V (W ⊗[k] Z) Y).toLinearMap)) α₃ =
      comp (ofSeries P₃) (const (((TensorProduct.assoc k W Z Y).toLinearMap.lTensor V ∘ₗ
        (TensorProduct.assoc k V (W ⊗[k] Z) Y).toLinearMap) ∘ₗ
          (TensorProduct.assoc k V W Z).toLinearMap.rTensor Y)))
    (e₄ : β₁ = comp (ofSeries Q₁) (const (TensorProduct.assoc k V W (Z ⊗[k] Y)).toLinearMap))
    (e₅ : comp (const (TensorProduct.assoc k V W (Z ⊗[k] Y)).toLinearMap) β₂ =
      comp (ofSeries Q₂) (const ((TensorProduct.assoc k V W (Z ⊗[k] Y)).toLinearMap ∘ₗ
        (TensorProduct.assoc k (V ⊗[k] W) Z Y).toLinearMap))) :
    comp (comp α₁ α₂) α₃ = comp β₁ β₂ ↔ P₁ * P₂ * P₃ = Q₁ * Q₂ := by
  have hc : ((TensorProduct.assoc k W Z Y).toLinearMap.lTensor V ∘ₗ
      (TensorProduct.assoc k V (W ⊗[k] Z) Y).toLinearMap) ∘ₗ
        (TensorProduct.assoc k V W Z).toLinearMap.rTensor Y =
      (TensorProduct.assoc k V W (Z ⊗[k] Y)).toLinearMap ∘ₗ
        (TensorProduct.assoc k (V ⊗[k] W) Z Y).toLinearMap := by
    apply TensorProduct.ext_fourfold
    intro v w z y
    simp
  rw [e₁, e₄, comp_assoc (ofSeries P₁), e₂, comp_assoc (ofSeries P₁), comp_assoc (ofSeries P₂),
    e₃, ← comp_assoc (ofSeries P₂), ← comp_assoc (ofSeries P₁), ← ofSeries_mul P₂,
    ← ofSeries_mul P₁, ← mul_assoc, hc, comp_assoc (ofSeries Q₁), e₅, ← comp_assoc (ofSeries Q₁),
    ← ofSeries_mul Q₁]
  refine ⟨fun h => ofSeries_injective ?_, fun h => by rw [h]⟩
  funext n
  have hn := congrFun h n
  rw [comp_const, comp_const] at hn
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (TensorProduct.assoc k V W (Z ⊗[k] Y)).surjective x
  obtain ⟨z, rfl⟩ := (TensorProduct.assoc k (V ⊗[k] W) Z Y).surjective y
  exact LinearMap.congr_fun hn z

end FormalHom

namespace TopologicallyFreeLieModule

open UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

section Fourfold

variable (W X Y Z : TopologicallyFreeLieModule k g)

/-- The four commuting actions of `U(g)` on `(W ⊗ (X ⊗ (Y ⊗ Z)))[[ℏ]]`, through each factor. -/
noncomputable def actLeg₄ :
    Fin 4 → (UniversalEnvelopingAlgebra k g →ₐ[k]
      PowerSeries (Module.End k (W.V ⊗[k] (X.V ⊗[k] (Y.V ⊗[k] Z.V))))) :=
  Fin.cases
    ((PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k W.V (X.V ⊗[k] (Y.V ⊗[k] Z.V)))).comp
      W.act)
    fun i => (PowerSeries.mapAlgHom
      (Module.End.lTensorAlgHom k (X.V ⊗[k] (Y.V ⊗[k] Z.V)) W.V)).comp (actLeg₃ X Y Z i)

theorem actLeg₄_zero :
    actLeg₄ W X Y Z 0 =
      (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k W.V (X.V ⊗[k] (Y.V ⊗[k] Z.V)))).comp
        W.act :=
  rfl

theorem actLeg₄_succ (i : Fin 3) :
    actLeg₄ W X Y Z i.succ =
      (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (X.V ⊗[k] (Y.V ⊗[k] Z.V)) W.V)).comp
        (actLeg₃ X Y Z i) :=
  rfl

theorem actLeg₄_commute :
    Pairwise fun i j => ∀ a b, Commute (actLeg₄ W X Y Z i a) (actLeg₄ W X Y Z j b) := by
  intro i j hij a b
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j => exact FormalHom.commute_mapAlgHom_rTensor_lTensor _ _
  | succ i =>
    induction j using Fin.cases with
    | zero => exact (FormalHom.commute_mapAlgHom_rTensor_lTensor _ _).symm
    | succ j =>
      exact (actLeg₃_commute X Y Z (fun h => hij (congrArg Fin.succ h)) a b).map
        (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (X.V ⊗[k] (Y.V ⊗[k] Z.V)) W.V))

/-- The action of `U(g)^{⊗ 4}` on `(W ⊗ (X ⊗ (Y ⊗ Z)))[[ℏ]]`, factor by factor. -/
noncomputable def act₄ :
    (⨂[k] (_ : Fin 4), UniversalEnvelopingAlgebra k g) →ₐ[k]
      PowerSeries (Module.End k (W.V ⊗[k] (X.V ⊗[k] (Y.V ⊗[k] Z.V)))) :=
  PiTensorProduct.liftCommute (actLeg₄ W X Y Z) (actLeg₄_commute W X Y Z)

/-- The action of `U(g)^{⊗ 4}[[ℏ]]` on `(W ⊗ (X ⊗ (Y ⊗ Z)))[[ℏ]]`. -/
noncomputable def actSeries₄ :
    PowerSeries (⨂[k] (_ : Fin 4), UniversalEnvelopingAlgebra k g) →+*
      PowerSeries (Module.End k (W.V ⊗[k] (X.V ⊗[k] (Y.V ⊗[k] Z.V)))) :=
  PowerSeries.extend (act₄ W X Y Z).toRingHom

theorem act₄_legι_zero (x : g) :
    act₄ W X Y Z (legι k g 4 0 x) =
      PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k W.V (X.V ⊗[k] (Y.V ⊗[k] Z.V)))
        (W.ρ x) := by
  rw [legι_apply, act₄, PiTensorProduct.liftCommute_single, actLeg₄_zero, AlgHom.comp_apply,
    act_ι]

theorem act₄_legι_succ (i : Fin 3) (x : g) :
    act₄ W X Y Z (legι k g 4 i.succ x) =
      PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (X.V ⊗[k] (Y.V ⊗[k] Z.V)) W.V)
        (act₃ X Y Z (legι k g 3 i x)) := by
  rw [legι_apply, legι_apply, act₄, PiTensorProduct.liftCommute_single, act₃,
    PiTensorProduct.liftCommute_single, actLeg₄_succ, AlgHom.comp_apply]

theorem act₄_legι_one (x : g) :
    act₄ W X Y Z (legι k g 4 1 x) =
      PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (X.V ⊗[k] (Y.V ⊗[k] Z.V)) W.V)
        (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V)) (X.ρ x)) := by
  rw [← act₃_legι_zero]
  exact act₄_legι_succ W X Y Z 0 x

theorem act₄_legι_two (x : g) :
    act₄ W X Y Z (legι k g 4 2 x) =
      PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (X.V ⊗[k] (Y.V ⊗[k] Z.V)) W.V)
        (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
          (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k Y.V Z.V) (Y.ρ x))) := by
  rw [← act₃_legι_one]
  exact act₄_legι_succ W X Y Z 1 x

theorem act₄_legι_three (x : g) :
    act₄ W X Y Z (legι k g 4 3 x) =
      PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (X.V ⊗[k] (Y.V ⊗[k] Z.V)) W.V)
        (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
          (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Z.V Y.V) (Z.ρ x))) := by
  rw [← act₃_legι_two]
  exact act₄_legι_succ W X Y Z 2 x

section Comparison

/-- The action of `U(g)^{⊗ 3}` on the last three factors of `W ⊗ (X ⊗ (Y ⊗ Z))` is the action of
`U(g)^{⊗ 4}` after the insertion of `1` in the first factor. -/
theorem mapAlgHom_lTensor_comp_act₃ :
    (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (X.V ⊗[k] (Y.V ⊗[k] Z.V)) W.V)).comp
        (act₃ X Y Z) = (act₄ W X Y Z).comp (legs k g (Fin.succEmb 3)) := by
  refine tensorPower_algHom_ext fun i x => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, legs_apply_legι]
  exact (act₄_legι_succ W X Y Z i x).symm

/-- The action of `U(g)^{⊗ 3}` on `W ⊗ (X ⊗ (Y ⊗ Z))` is the action of `U(g)^{⊗ 4}` after the
coproduct in the third factor. -/
theorem act₃_tensorObj_right :
    act₃ W X (tensorObj Y Z) = (act₄ W X Y Z).comp (comulAt k g 2) := by
  refine tensorPower_algHom_ext fun i x => ?_
  fin_cases i
  · change act₃ W X (tensorObj Y Z) (legι k g 3 0 x) =
      act₄ W X Y Z (comulAt k g 2 (legι k g 3 0 x))
    rw [comulAt_two_legι₃_zero, act₃_legι_zero, act₄_legι_zero]
    rfl
  · change act₃ W X (tensorObj Y Z) (legι k g 3 1 x) =
      act₄ W X Y Z (comulAt k g 2 (legι k g 3 1 x))
    rw [comulAt_two_legι₃_one, act₃_legι_one, act₄_legι_one]
    rfl
  · change act₃ W X (tensorObj Y Z) (legι k g 3 2 x) =
      act₄ W X Y Z (comulAt k g 2 (legι k g 3 2 x))
    rw [comulAt_two_legι₃_two, act₃_legι_two, map_add, act₄_legι_two, act₄_legι_three,
      tensorObj_ρ_apply, ← map_add, ← map_add]
    rfl

/-- The reassociation of the last three factors intertwines the action of `U(g)^{⊗ 3}` on
`W ⊗ ((X ⊗ Y) ⊗ Z)` and the action of `U(g)^{⊗ 4}` after the coproduct in the second factor. -/
theorem lTensor_assoc_comp_act₃_tensorObj_middle
    (a : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V))
        (FormalHom.ofSeries (act₃ W (tensorObj X Y) Z a)) =
      FormalHom.comp (FormalHom.ofSeries (act₄ W X Y Z (comulAt k g 1 a)))
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V)) := by
  refine tensorPower_algHom_mem
    ((act₃ W (tensorObj X Y) Z).prod ((act₄ W X Y Z).comp (comulAt k g 1)))
    (FormalHom.intertwiner
      (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V)))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V))
        (FormalHom.ofSeries (act₃ W (tensorObj X Y) Z (legι k g 3 0 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₄ W X Y Z (comulAt k g 1 (legι k g 3 0 x))))
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V))
    rw [comulAt_one_legι₃_zero, act₃_legι_zero, act₄_legι_zero]
    exact FormalHom.lTensor_const_comp_ofSeries_rTensor _ _
  · change FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V))
        (FormalHom.ofSeries (act₃ W (tensorObj X Y) Z (legι k g 3 1 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₄ W X Y Z (comulAt k g 1 (legι k g 3 1 x))))
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V))
    have h := FormalHom.assoc_intertwines (X.ρ x) (Y.ρ x) (0 : PowerSeries (Module.End k Z.V))
    simp only [map_zero, add_zero] at h
    rw [comulAt_one_legι₃_one, act₃_legι_one, map_add, act₄_legι_one, act₄_legι_two,
      tensorObj_ρ_apply, ← map_add]
    exact FormalHom.lTensor_const_comp_ofSeries h
  · change FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V))
        (FormalHom.ofSeries (act₃ W (tensorObj X Y) Z (legι k g 3 2 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₄ W X Y Z (comulAt k g 1 (legι k g 3 2 x))))
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V))
    have h := FormalHom.assoc_intertwines (0 : PowerSeries (Module.End k X.V))
      (0 : PowerSeries (Module.End k Y.V)) (Z.ρ x)
    simp only [map_zero, zero_add] at h
    rw [comulAt_one_legι₃_two, act₃_legι_two, act₄_legι_three]
    exact FormalHom.lTensor_const_comp_ofSeries h

/-- The reassociation intertwines the action of `U(g)^{⊗ 3}` on `(W ⊗ X) ⊗ (Y ⊗ Z)` and the
action of `U(g)^{⊗ 4}` after the coproduct in the first factor. -/
theorem assoc_comp_act₃_tensorObj_left
    (a : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp
        (FormalHom.const (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)).toLinearMap)
        (FormalHom.ofSeries (act₃ (tensorObj W X) Y Z a)) =
      FormalHom.comp (FormalHom.ofSeries (act₄ W X Y Z (comulAt k g 0 a)))
        (FormalHom.const (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)).toLinearMap) := by
  refine tensorPower_algHom_mem
    ((act₃ (tensorObj W X) Y Z).prod ((act₄ W X Y Z).comp (comulAt k g 0)))
    (FormalHom.intertwiner
      (FormalHom.const (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)).toLinearMap))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp
        (FormalHom.const (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)).toLinearMap)
        (FormalHom.ofSeries (act₃ (tensorObj W X) Y Z (legι k g 3 0 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₄ W X Y Z (comulAt k g 0 (legι k g 3 0 x))))
        (FormalHom.const (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)).toLinearMap)
    have h := FormalHom.assoc_intertwines (W.ρ x) (X.ρ x)
      (0 : PowerSeries (Module.End k (Y.V ⊗[k] Z.V)))
    simp only [map_zero, add_zero] at h
    rw [comulAt_zero_legι₃_zero, act₃_legι_zero, map_add, act₄_legι_zero, act₄_legι_one,
      tensorObj_ρ_apply]
    exact h
  · change FormalHom.comp
        (FormalHom.const (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)).toLinearMap)
        (FormalHom.ofSeries (act₃ (tensorObj W X) Y Z (legι k g 3 1 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₄ W X Y Z (comulAt k g 0 (legι k g 3 1 x))))
        (FormalHom.const (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)).toLinearMap)
    have h := FormalHom.assoc_intertwines (0 : PowerSeries (Module.End k W.V))
      (0 : PowerSeries (Module.End k X.V))
      (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k Y.V Z.V) (Y.ρ x))
    simp only [map_zero, zero_add] at h
    rw [comulAt_zero_legι₃_one, act₃_legι_one, act₄_legι_two]
    exact h
  · change FormalHom.comp
        (FormalHom.const (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)).toLinearMap)
        (FormalHom.ofSeries (act₃ (tensorObj W X) Y Z (legι k g 3 2 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₄ W X Y Z (comulAt k g 0 (legι k g 3 2 x))))
        (FormalHom.const (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)).toLinearMap)
    have h := FormalHom.assoc_intertwines (0 : PowerSeries (Module.End k W.V))
      (0 : PowerSeries (Module.End k X.V))
      (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Z.V Y.V) (Z.ρ x))
    simp only [map_zero, zero_add] at h
    rw [comulAt_zero_legι₃_two, act₃_legι_two, act₄_legι_three]
    exact h

/-- The reassociation `(W ⊗ (X ⊗ Y)) ⊗ Z → W ⊗ (X ⊗ (Y ⊗ Z))` intertwines the action of
`U(g)^{⊗ 3}` on the first three factors and the action of `U(g)^{⊗ 4}` after the insertion of `1`
in the last factor. -/
theorem reassoc_comp_mapAlgHom_rTensor_act₃
    (a : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V ∘ₗ
          (TensorProduct.assoc k W.V (X.V ⊗[k] Y.V) Z.V).toLinearMap))
        (FormalHom.ofSeries (PowerSeries.mapAlgHom
          (Module.End.rTensorAlgHom k (W.V ⊗[k] (X.V ⊗[k] Y.V)) Z.V) (act₃ W X Y a))) =
      FormalHom.comp (FormalHom.ofSeries (act₄ W X Y Z (legs k g Fin.castSuccEmb a)))
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V ∘ₗ
          (TensorProduct.assoc k W.V (X.V ⊗[k] Y.V) Z.V).toLinearMap)) := by
  refine tensorPower_algHom_mem
    (((PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k (W.V ⊗[k] (X.V ⊗[k] Y.V)) Z.V)).comp
      (act₃ W X Y)).prod ((act₄ W X Y Z).comp (legs k g Fin.castSuccEmb)))
    (FormalHom.intertwiner
      (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V ∘ₗ
        (TensorProduct.assoc k W.V (X.V ⊗[k] Y.V) Z.V).toLinearMap)))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V ∘ₗ
          (TensorProduct.assoc k W.V (X.V ⊗[k] Y.V) Z.V).toLinearMap))
        (FormalHom.ofSeries (PowerSeries.mapAlgHom
          (Module.End.rTensorAlgHom k (W.V ⊗[k] (X.V ⊗[k] Y.V)) Z.V)
          (act₃ W X Y (legι k g 3 0 x)))) =
      FormalHom.comp
        (FormalHom.ofSeries (act₄ W X Y Z (legs k g Fin.castSuccEmb (legι k g 3 0 x))))
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V ∘ₗ
          (TensorProduct.assoc k W.V (X.V ⊗[k] Y.V) Z.V).toLinearMap))
    have h := FormalHom.assoc_intertwines (W.ρ x) (0 : PowerSeries (Module.End k (X.V ⊗[k] Y.V)))
      (0 : PowerSeries (Module.End k Z.V))
    simp only [map_zero, add_zero] at h
    rw [legs_apply_legι, act₃_legι_zero]
    exact FormalHom.const_comp_comp_eq h
      ((FormalHom.lTensor_const_comp_ofSeries_rTensor _ _).trans
        (by rw [← act₄_legι_zero]; rfl))
  · change FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V ∘ₗ
          (TensorProduct.assoc k W.V (X.V ⊗[k] Y.V) Z.V).toLinearMap))
        (FormalHom.ofSeries (PowerSeries.mapAlgHom
          (Module.End.rTensorAlgHom k (W.V ⊗[k] (X.V ⊗[k] Y.V)) Z.V)
          (act₃ W X Y (legι k g 3 1 x)))) =
      FormalHom.comp
        (FormalHom.ofSeries (act₄ W X Y Z (legs k g Fin.castSuccEmb (legι k g 3 1 x))))
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V ∘ₗ
          (TensorProduct.assoc k W.V (X.V ⊗[k] Y.V) Z.V).toLinearMap))
    have h := FormalHom.assoc_intertwines (0 : PowerSeries (Module.End k W.V))
      (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V) (X.ρ x))
      (0 : PowerSeries (Module.End k Z.V))
    simp only [map_zero, add_zero, zero_add] at h
    have h' := FormalHom.assoc_intertwines (X.ρ x) (0 : PowerSeries (Module.End k Y.V))
      (0 : PowerSeries (Module.End k Z.V))
    simp only [map_zero, add_zero] at h'
    rw [legs_apply_legι, act₃_legι_one]
    exact FormalHom.const_comp_comp_eq h
      ((FormalHom.lTensor_const_comp_ofSeries h').trans (by rw [← act₄_legι_one]; rfl))
  · change FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V ∘ₗ
          (TensorProduct.assoc k W.V (X.V ⊗[k] Y.V) Z.V).toLinearMap))
        (FormalHom.ofSeries (PowerSeries.mapAlgHom
          (Module.End.rTensorAlgHom k (W.V ⊗[k] (X.V ⊗[k] Y.V)) Z.V)
          (act₃ W X Y (legι k g 3 2 x)))) =
      FormalHom.comp
        (FormalHom.ofSeries (act₄ W X Y Z (legs k g Fin.castSuccEmb (legι k g 3 2 x))))
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V ∘ₗ
          (TensorProduct.assoc k W.V (X.V ⊗[k] Y.V) Z.V).toLinearMap))
    have h := FormalHom.assoc_intertwines (0 : PowerSeries (Module.End k W.V))
      (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) (Y.ρ x))
      (0 : PowerSeries (Module.End k Z.V))
    simp only [map_zero, add_zero, zero_add] at h
    have h' := FormalHom.assoc_intertwines (0 : PowerSeries (Module.End k X.V)) (Y.ρ x)
      (0 : PowerSeries (Module.End k Z.V))
    simp only [map_zero, add_zero, zero_add] at h'
    rw [legs_apply_legι, act₃_legι_two]
    exact FormalHom.const_comp_comp_eq h
      ((FormalHom.lTensor_const_comp_ofSeries h').trans (by rw [← act₄_legι_two]; rfl))

end Comparison

section Series

variable (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))

/-- The action of a series in `U(g)^{⊗ 3}` on the last three factors of `W ⊗ (X ⊗ (Y ⊗ Z))` is
the action of the series with `1` inserted in the first factor. -/
theorem mapAlgHom_lTensor_actSeries₃ :
    PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (X.V ⊗[k] (Y.V ⊗[k] Z.V)) W.V)
        (actSeries₃ X Y Z Ψ) =
      actSeries₄ W X Y Z (PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Ψ) := by
  rw [actSeries₃, actSeries₄, PowerSeries.extend_map, PowerSeries.mapAlgHom_apply,
    PowerSeries.map_extend]
  exact congrArg (fun θ : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₐ[k] _ =>
    PowerSeries.extend θ.toRingHom Ψ) (mapAlgHom_lTensor_comp_act₃ W X Y Z)

/-- The action of a series in `U(g)^{⊗ 3}` on `W ⊗ (X ⊗ (Y ⊗ Z))` is the action of its image
under `id ⊗ id ⊗ Δ`. -/
theorem actSeries₃_tensorObj_right :
    actSeries₃ W X (tensorObj Y Z) Ψ =
      actSeries₄ W X Y Z (PowerSeries.map (comulAt k g 2).toRingHom Ψ) := by
  rw [actSeries₃, actSeries₄, PowerSeries.extend_map, act₃_tensorObj_right]
  rfl

/-- The reassociation of the last three factors intertwines the action of a series in
`U(g)^{⊗ 3}` on `W ⊗ ((X ⊗ Y) ⊗ Z)` and the action of its image under `id ⊗ Δ ⊗ id`. -/
theorem lTensor_assoc_comp_actSeries₃_tensorObj_middle :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V))
        (FormalHom.ofSeries (actSeries₃ W (tensorObj X Y) Z Ψ)) =
      FormalHom.comp
        (FormalHom.ofSeries
          (actSeries₄ W X Y Z (PowerSeries.map (comulAt k g 1).toRingHom Ψ)))
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V)) := by
  rw [actSeries₃, actSeries₄, PowerSeries.extend_map]
  exact FormalHom.comp_ofSeries_extend
    (fun a => lTensor_assoc_comp_act₃_tensorObj_middle W X Y Z a) Ψ

/-- The reassociation intertwines the action of a series in `U(g)^{⊗ 3}` on
`(W ⊗ X) ⊗ (Y ⊗ Z)` and the action of its image under `Δ ⊗ id ⊗ id`. -/
theorem assoc_comp_actSeries₃_tensorObj_left :
    FormalHom.comp
        (FormalHom.const (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)).toLinearMap)
        (FormalHom.ofSeries (actSeries₃ (tensorObj W X) Y Z Ψ)) =
      FormalHom.comp
        (FormalHom.ofSeries
          (actSeries₄ W X Y Z (PowerSeries.map (comulAt k g 0).toRingHom Ψ)))
        (FormalHom.const (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)).toLinearMap) := by
  rw [actSeries₃, actSeries₄, PowerSeries.extend_map]
  exact FormalHom.comp_ofSeries_extend (fun a => assoc_comp_act₃_tensorObj_left W X Y Z a) Ψ

/-- The reassociation `(W ⊗ (X ⊗ Y)) ⊗ Z → W ⊗ (X ⊗ (Y ⊗ Z))` intertwines the action of a series
in `U(g)^{⊗ 3}` on the first three factors and the action of the series with `1` inserted in
the last factor. -/
theorem reassoc_comp_rTensor_actSeries₃ :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V ∘ₗ
          (TensorProduct.assoc k W.V (X.V ⊗[k] Y.V) Z.V).toLinearMap))
        (FormalHom.rTensor Z.V (FormalHom.ofSeries (actSeries₃ W X Y Ψ))) =
      FormalHom.comp
        (FormalHom.ofSeries
          (actSeries₄ W X Y Z (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Ψ)))
        (FormalHom.const ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V ∘ₗ
          (TensorProduct.assoc k W.V (X.V ⊗[k] Y.V) Z.V).toLinearMap)) := by
  rw [FormalHom.rTensor_ofSeries, actSeries₃, actSeries₄, PowerSeries.extend_map,
    PowerSeries.mapAlgHom_apply, PowerSeries.map_extend]
  refine FormalHom.comp_ofSeries_extend (fun a => ?_) Ψ
  exact reassoc_comp_mapAlgHom_rTensor_act₃ W X Y Z a

end Series

end Fourfold

/-- The associativity constraints of an invertible invariant series `Φ` satisfy the pentagon
identity on four modules if and only if the two sides of the pentagon relation act on their
tensor product in the same way. -/
theorem pentagon_assocSeries_iff
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (W X Y Z : TopologicallyFreeLieModule k g) :
    FormalHom.comp
        (FormalHom.comp (FormalHom.lTensor W.V (assocSeries Φ X Y Z))
          (assocSeries Φ W (tensorObj X Y) Z))
        (FormalHom.rTensor Z.V (assocSeries Φ W X Y)) =
      FormalHom.comp (assocSeries Φ W X (tensorObj Y Z)) (assocSeries Φ (tensorObj W X) Y Z) ↔
    actSeries₄ W X Y Z (PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ) =
      actSeries₄ W X Y Z
        (PowerSeries.map (comulAt k g 2).toRingHom Φ *
          PowerSeries.map (comulAt k g 0).toRingHom Φ) := by
  simp only [assocSeries, assocUnit_of_isUnit h₁ h₂, map_mul]
  refine FormalHom.pentagon_comp_eq_iff ?_ ?_ ?_ ?_ ?_
  · rw [FormalHom.lTensor_comp, FormalHom.lTensor_ofSeries, mapAlgHom_lTensor_actSeries₃,
      FormalHom.lTensor_const]
  · exact FormalHom.const_comp_comp_const _
      (lTensor_assoc_comp_actSeries₃_tensorObj_middle W X Y Z Φ)
  · exact FormalHom.const_comp_rTensor_comp_const _ (reassoc_comp_rTensor_actSeries₃ W X Y Z Φ)
  · rw [actSeries₃_tensorObj_right]
    rfl
  · exact FormalHom.const_comp_comp_const _ (assoc_comp_actSeries₃_tensorObj_left W X Y Z Φ)

/-- The associativity constraints of an invertible invariant series `Φ` that satisfies the
pentagon relation `Φ₂₃₄ · (id ⊗ Δ ⊗ id)(Φ) · Φ₁₂₃ = (id ⊗ id ⊗ Δ)(Φ) · (Δ ⊗ id ⊗ id)(Φ)` satisfy the
pentagon identity. -/
theorem pentagon_assocSeries
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hp : PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (comulAt k g 2).toRingHom Φ * PowerSeries.map (comulAt k g 0).toRingHom Φ)
    (W X Y Z : TopologicallyFreeLieModule k g) :
    FormalHom.comp
        (FormalHom.comp (FormalHom.lTensor W.V (assocSeries Φ X Y Z))
          (assocSeries Φ W (tensorObj X Y) Z))
        (FormalHom.rTensor Z.V (assocSeries Φ W X Y)) =
      FormalHom.comp (assocSeries Φ W X (tensorObj Y Z)) (assocSeries Φ (tensorObj W X) Y Z) :=
  (pentagon_assocSeries_iff h₁ h₂ W X Y Z).2 (congrArg _ hp)

end TopologicallyFreeLieModule
