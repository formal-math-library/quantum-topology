import Canon.Lemmas.DrinfeldCategory.Action

/-!
# Naturality and the triangle identity of the associativity constraint of a series

The associativity constraint that a series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` gives on the tensor products
of topologically free modules of a Lie algebra `g` is natural in the three modules.  With the
unit constraints it satisfies the triangle identity exactly when the series obtained from `Φ` by
the counit in the middle factor acts as the identity.

## Main results

* `TopologicallyFreeLieModule.comp_tensor_actSeries₃`: the tensor product of three morphisms
  commutes with the action of every series in `U(g)^{⊗ 3}`.
* `TopologicallyFreeLieModule.assocSeries_naturality`: the constraint is natural.
* `TopologicallyFreeLieModule.lTensor_lid_comp_actSeries₃`: on `V ⊗ (k ⊗ W)` a series in
  `U(g)^{⊗ 3}` acts through the counit in the middle factor.
* `TopologicallyFreeLieModule.triangle_assocSeries_iff`: the triangle identity.
* `TopologicallyFreeLieModule.assocSeries_one`, `TopologicallyFreeLieModule.assocUnit_of_not`:
  the constraint of `1` and of series outside the domain.
-/

universe u

open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]

/-- The counit in the middle factor of the third tensor power sends `x ⊗ 1 ⊗ 1` to `x ⊗ 1`. -/
theorem counitAt_one_legι_zero (x : g) :
    counitAt k g (1 : Fin 3) (legι k g 3 0 x) = legι k g 2 0 x := by
  rw [counitAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 2 => some ((1 : Fin 3).succAbove i) = some 0) =
      {0} := by decide
  rw [h, Finset.sum_singleton]

/-- The counit in the middle factor of the third tensor power kills `1 ⊗ x ⊗ 1`. -/
theorem counitAt_one_legι_one (x : g) :
    counitAt k g (1 : Fin 3) (legι k g 3 1 x) = 0 := by
  rw [counitAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 2 => some ((1 : Fin 3).succAbove i) = some 1) =
      ∅ := by decide
  rw [h, Finset.sum_empty]

/-- The counit in the middle factor of the third tensor power sends `1 ⊗ 1 ⊗ x` to `1 ⊗ x`. -/
theorem counitAt_one_legι_two (x : g) :
    counitAt k g (1 : Fin 3) (legι k g 3 2 x) = legι k g 2 1 x := by
  rw [counitAt, tensorPowerMap_apply_legι]
  have h : (Finset.univ.filter fun i : Fin 2 => some ((1 : Fin 3).succAbove i) = some 2) =
      {1} := by decide
  rw [h, Finset.sum_singleton]

end UniversalEnvelopingAlgebra

namespace FormalHom

variable {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- The identification of `V ⊗ (k ⊗ W)` with `V ⊗ W` intertwines a series of endomorphisms of
`V` acting on the first factor of `V ⊗ (k ⊗ W)` and the same series acting on the first factor
of `V ⊗ W`. -/
theorem lTensor_lid_comp_mapAlgHom_rTensor (a : PowerSeries (Module.End k V)) :
    comp (const ((TensorProduct.lid k W).toLinearMap.lTensor V))
        (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V (k ⊗[k] W)) a)) =
      comp (ofSeries (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V W) a))
        (const ((TensorProduct.lid k W).toLinearMap.lTensor V)) := by
  rw [← lTensor_const, ← rTensor_ofSeries, ← rTensor_ofSeries, rTensor_comp_lTensor]

/-- The identification of `V ⊗ (k ⊗ W)` with `V ⊗ W` intertwines a series of endomorphisms of
`W` acting on the last factor of `V ⊗ (k ⊗ W)` and the same series acting on the last factor
of `V ⊗ W`. -/
theorem lTensor_lid_comp_mapAlgHom_lTensor (b : PowerSeries (Module.End k W)) :
    comp (const ((TensorProduct.lid k W).toLinearMap.lTensor V))
        (ofSeries (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (k ⊗[k] W) V)
          (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k W k) b))) =
      comp (ofSeries (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k W V) b))
        (const ((TensorProduct.lid k W).toLinearMap.lTensor V)) := by
  rw [← lTensor_const, ← lTensor_ofSeries, ← lTensor_ofSeries, ← lTensor_ofSeries,
    ← lTensor_comp, ← lTensor_comp, lid_lTensor]

/-- If the identification of `V ⊗ (k ⊗ W)` with `V ⊗ W` intertwines a series `a` of
endomorphisms of `V ⊗ (k ⊗ W)` and a series `b` of endomorphisms of `V ⊗ W`, then the
reassociation followed by `a` satisfies the triangle identity with the unit identifications if
and only if `b = 1`. -/
theorem triangle_ofSeries_comp_const_iff {a : PowerSeries (Module.End k (V ⊗[k] (k ⊗[k] W)))}
    {b : PowerSeries (Module.End k (V ⊗[k] W))}
    (h : comp (const ((TensorProduct.lid k W).toLinearMap.lTensor V)) (ofSeries a) =
      comp (ofSeries b) (const ((TensorProduct.lid k W).toLinearMap.lTensor V))) :
    comp (lTensor V (const (TensorProduct.lid k W).toLinearMap))
        (comp (ofSeries a) (const (TensorProduct.assoc k V k W).toLinearMap)) =
      rTensor W (const (TensorProduct.rid k V).toLinearMap) ↔ b = 1 := by
  have key : comp (lTensor V (const (TensorProduct.lid k W).toLinearMap))
        (comp (ofSeries a) (const (TensorProduct.assoc k V k W).toLinearMap)) =
      comp (ofSeries b) (rTensor W (const (TensorProduct.rid k V).toLinearMap)) := by
    rw [← comp_assoc, lTensor_const, h, comp_assoc, ← lTensor_const, triangle_const]
  have hinv : comp (rTensor W (const (TensorProduct.rid k V).toLinearMap))
        (rTensor W (const (TensorProduct.rid k V).symm.toLinearMap)) = const LinearMap.id := by
    rw [← rTensor_comp, const_comp_const, LinearEquiv.comp_symm, rTensor_const_id]
  rw [key]
  constructor
  · intro h'
    apply ofSeries_injective
    rw [ofSeries_one]
    calc ofSeries b
        = comp (comp (ofSeries b) (rTensor W (const (TensorProduct.rid k V).toLinearMap)))
            (rTensor W (const (TensorProduct.rid k V).symm.toLinearMap)) := by
          rw [comp_assoc, hinv, comp_const_id]
      _ = const LinearMap.id := by rw [h', hinv]
  · intro h'
    rw [h', ofSeries_one, const_id_comp]

end FormalHom

namespace TopologicallyFreeLieModule

open UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

section Naturality

variable {X X' : TopologicallyFreeLieModule k g}

/-- For an equivariant series `f`, the series `f ⊗ id ⊗ id` commutes with the action of every
element of `U(g)^{⊗ 3}`. -/
theorem comp_rTensor_act₃ {f : ℕ → (X.V →ₗ[k] X'.V)} (hf : IsEquivariant X X' f)
    (Y Z : TopologicallyFreeLieModule k g)
    (a : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp (FormalHom.rTensor (Y.V ⊗[k] Z.V) f) (FormalHom.ofSeries (act₃ X Y Z a)) =
      FormalHom.comp (FormalHom.ofSeries (act₃ X' Y Z a))
        (FormalHom.rTensor (Y.V ⊗[k] Z.V) f) := by
  refine tensorPower_algHom_mem ((act₃ X Y Z).prod (act₃ X' Y Z))
    (FormalHom.intertwiner (FormalHom.rTensor (Y.V ⊗[k] Z.V) f)) (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp (FormalHom.rTensor (Y.V ⊗[k] Z.V) f)
        (FormalHom.ofSeries (act₃ X Y Z (legι k g 3 0 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₃ X' Y Z (legι k g 3 0 x)))
        (FormalHom.rTensor (Y.V ⊗[k] Z.V) f)
    rw [act₃_legι_zero, act₃_legι_zero, ← FormalHom.rTensor_ofSeries,
      ← FormalHom.rTensor_ofSeries, ← FormalHom.rTensor_comp, ← FormalHom.rTensor_comp, hf x]
  · change FormalHom.comp (FormalHom.rTensor (Y.V ⊗[k] Z.V) f)
        (FormalHom.ofSeries (act₃ X Y Z (legι k g 3 1 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₃ X' Y Z (legι k g 3 1 x)))
        (FormalHom.rTensor (Y.V ⊗[k] Z.V) f)
    rw [act₃_legι_one, act₃_legι_one, ← FormalHom.lTensor_ofSeries,
      ← FormalHom.lTensor_ofSeries, FormalHom.rTensor_comp_lTensor]
  · change FormalHom.comp (FormalHom.rTensor (Y.V ⊗[k] Z.V) f)
        (FormalHom.ofSeries (act₃ X Y Z (legι k g 3 2 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₃ X' Y Z (legι k g 3 2 x)))
        (FormalHom.rTensor (Y.V ⊗[k] Z.V) f)
    rw [act₃_legι_two, act₃_legι_two, ← FormalHom.lTensor_ofSeries,
      ← FormalHom.lTensor_ofSeries, ← FormalHom.lTensor_ofSeries, ← FormalHom.lTensor_ofSeries,
      FormalHom.rTensor_comp_lTensor]

/-- For an equivariant series `f`, the series `id ⊗ f ⊗ id` commutes with the action of every
element of `U(g)^{⊗ 3}`. -/
theorem comp_lTensor_rTensor_act₃ (Y : TopologicallyFreeLieModule k g)
    {f : ℕ → (X.V →ₗ[k] X'.V)} (hf : IsEquivariant X X' f) (Z : TopologicallyFreeLieModule k g)
    (a : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp (FormalHom.lTensor Y.V (FormalHom.rTensor Z.V f))
        (FormalHom.ofSeries (act₃ Y X Z a)) =
      FormalHom.comp (FormalHom.ofSeries (act₃ Y X' Z a))
        (FormalHom.lTensor Y.V (FormalHom.rTensor Z.V f)) := by
  refine tensorPower_algHom_mem ((act₃ Y X Z).prod (act₃ Y X' Z))
    (FormalHom.intertwiner (FormalHom.lTensor Y.V (FormalHom.rTensor Z.V f))) (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp (FormalHom.lTensor Y.V (FormalHom.rTensor Z.V f))
        (FormalHom.ofSeries (act₃ Y X Z (legι k g 3 0 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₃ Y X' Z (legι k g 3 0 x)))
        (FormalHom.lTensor Y.V (FormalHom.rTensor Z.V f))
    rw [act₃_legι_zero, act₃_legι_zero, ← FormalHom.rTensor_ofSeries,
      ← FormalHom.rTensor_ofSeries, FormalHom.rTensor_comp_lTensor]
  · change FormalHom.comp (FormalHom.lTensor Y.V (FormalHom.rTensor Z.V f))
        (FormalHom.ofSeries (act₃ Y X Z (legι k g 3 1 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₃ Y X' Z (legι k g 3 1 x)))
        (FormalHom.lTensor Y.V (FormalHom.rTensor Z.V f))
    rw [act₃_legι_one, act₃_legι_one, ← FormalHom.lTensor_ofSeries,
      ← FormalHom.lTensor_ofSeries, ← FormalHom.rTensor_ofSeries, ← FormalHom.rTensor_ofSeries,
      ← FormalHom.lTensor_comp, ← FormalHom.lTensor_comp, ← FormalHom.rTensor_comp,
      ← FormalHom.rTensor_comp, hf x]
  · change FormalHom.comp (FormalHom.lTensor Y.V (FormalHom.rTensor Z.V f))
        (FormalHom.ofSeries (act₃ Y X Z (legι k g 3 2 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₃ Y X' Z (legι k g 3 2 x)))
        (FormalHom.lTensor Y.V (FormalHom.rTensor Z.V f))
    rw [act₃_legι_two, act₃_legι_two, ← FormalHom.lTensor_ofSeries,
      ← FormalHom.lTensor_ofSeries, ← FormalHom.lTensor_ofSeries, ← FormalHom.lTensor_ofSeries,
      ← FormalHom.lTensor_comp, ← FormalHom.lTensor_comp, FormalHom.rTensor_comp_lTensor]

/-- For an equivariant series `f`, the series `id ⊗ id ⊗ f` commutes with the action of every
element of `U(g)^{⊗ 3}`. -/
theorem comp_lTensor_lTensor_act₃ (Y Z : TopologicallyFreeLieModule k g)
    {f : ℕ → (X.V →ₗ[k] X'.V)} (hf : IsEquivariant X X' f)
    (a : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp (FormalHom.lTensor Y.V (FormalHom.lTensor Z.V f))
        (FormalHom.ofSeries (act₃ Y Z X a)) =
      FormalHom.comp (FormalHom.ofSeries (act₃ Y Z X' a))
        (FormalHom.lTensor Y.V (FormalHom.lTensor Z.V f)) := by
  refine tensorPower_algHom_mem ((act₃ Y Z X).prod (act₃ Y Z X'))
    (FormalHom.intertwiner (FormalHom.lTensor Y.V (FormalHom.lTensor Z.V f))) (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp (FormalHom.lTensor Y.V (FormalHom.lTensor Z.V f))
        (FormalHom.ofSeries (act₃ Y Z X (legι k g 3 0 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₃ Y Z X' (legι k g 3 0 x)))
        (FormalHom.lTensor Y.V (FormalHom.lTensor Z.V f))
    rw [act₃_legι_zero, act₃_legι_zero, ← FormalHom.rTensor_ofSeries,
      ← FormalHom.rTensor_ofSeries, FormalHom.rTensor_comp_lTensor]
  · change FormalHom.comp (FormalHom.lTensor Y.V (FormalHom.lTensor Z.V f))
        (FormalHom.ofSeries (act₃ Y Z X (legι k g 3 1 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₃ Y Z X' (legι k g 3 1 x)))
        (FormalHom.lTensor Y.V (FormalHom.lTensor Z.V f))
    rw [act₃_legι_one, act₃_legι_one, ← FormalHom.lTensor_ofSeries,
      ← FormalHom.lTensor_ofSeries, ← FormalHom.rTensor_ofSeries, ← FormalHom.rTensor_ofSeries,
      ← FormalHom.lTensor_comp, ← FormalHom.lTensor_comp, FormalHom.rTensor_comp_lTensor]
  · change FormalHom.comp (FormalHom.lTensor Y.V (FormalHom.lTensor Z.V f))
        (FormalHom.ofSeries (act₃ Y Z X (legι k g 3 2 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₃ Y Z X' (legι k g 3 2 x)))
        (FormalHom.lTensor Y.V (FormalHom.lTensor Z.V f))
    rw [act₃_legι_two, act₃_legι_two, ← FormalHom.lTensor_ofSeries,
      ← FormalHom.lTensor_ofSeries, ← FormalHom.lTensor_ofSeries, ← FormalHom.lTensor_ofSeries,
      ← FormalHom.lTensor_comp, ← FormalHom.lTensor_comp, ← FormalHom.lTensor_comp,
      ← FormalHom.lTensor_comp, hf x]

/-- For an equivariant series `f`, the series `f ⊗ id ⊗ id` commutes with the action of every
series in `U(g)^{⊗ 3}`. -/
theorem comp_rTensor_actSeries₃ {f : ℕ → (X.V →ₗ[k] X'.V)} (hf : IsEquivariant X X' f)
    (Y Z : TopologicallyFreeLieModule k g)
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp (FormalHom.rTensor (Y.V ⊗[k] Z.V) f)
        (FormalHom.ofSeries (actSeries₃ X Y Z Ψ)) =
      FormalHom.comp (FormalHom.ofSeries (actSeries₃ X' Y Z Ψ))
        (FormalHom.rTensor (Y.V ⊗[k] Z.V) f) :=
  FormalHom.comp_ofSeries_extend (fun a => comp_rTensor_act₃ hf Y Z a) Ψ

/-- For an equivariant series `f`, the series `id ⊗ f ⊗ id` commutes with the action of every
series in `U(g)^{⊗ 3}`. -/
theorem comp_lTensor_rTensor_actSeries₃ (Y : TopologicallyFreeLieModule k g)
    {f : ℕ → (X.V →ₗ[k] X'.V)} (hf : IsEquivariant X X' f) (Z : TopologicallyFreeLieModule k g)
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp (FormalHom.lTensor Y.V (FormalHom.rTensor Z.V f))
        (FormalHom.ofSeries (actSeries₃ Y X Z Ψ)) =
      FormalHom.comp (FormalHom.ofSeries (actSeries₃ Y X' Z Ψ))
        (FormalHom.lTensor Y.V (FormalHom.rTensor Z.V f)) :=
  FormalHom.comp_ofSeries_extend (fun a => comp_lTensor_rTensor_act₃ Y hf Z a) Ψ

/-- For an equivariant series `f`, the series `id ⊗ id ⊗ f` commutes with the action of every
series in `U(g)^{⊗ 3}`. -/
theorem comp_lTensor_lTensor_actSeries₃ (Y Z : TopologicallyFreeLieModule k g)
    {f : ℕ → (X.V →ₗ[k] X'.V)} (hf : IsEquivariant X X' f)
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp (FormalHom.lTensor Y.V (FormalHom.lTensor Z.V f))
        (FormalHom.ofSeries (actSeries₃ Y Z X Ψ)) =
      FormalHom.comp (FormalHom.ofSeries (actSeries₃ Y Z X' Ψ))
        (FormalHom.lTensor Y.V (FormalHom.lTensor Z.V f)) :=
  FormalHom.comp_ofSeries_extend (fun a => comp_lTensor_lTensor_act₃ Y Z hf a) Ψ

/-- The tensor product of three equivariant series commutes with the action of every series in
`U(g)^{⊗ 3}`. -/
theorem comp_tensor_actSeries₃ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : TopologicallyFreeLieModule k g}
    {f₁ : ℕ → (X₁.V →ₗ[k] Y₁.V)} {f₂ : ℕ → (X₂.V →ₗ[k] Y₂.V)} {f₃ : ℕ → (X₃.V →ₗ[k] Y₃.V)}
    (h₁ : IsEquivariant X₁ Y₁ f₁) (h₂ : IsEquivariant X₂ Y₂ f₂) (h₃ : IsEquivariant X₃ Y₃ f₃)
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp
        (FormalHom.comp
          (FormalHom.lTensor Y₁.V
            (FormalHom.comp (FormalHom.lTensor Y₂.V f₃) (FormalHom.rTensor X₃.V f₂)))
          (FormalHom.rTensor (X₂.V ⊗[k] X₃.V) f₁))
        (FormalHom.ofSeries (actSeries₃ X₁ X₂ X₃ Ψ)) =
      FormalHom.comp (FormalHom.ofSeries (actSeries₃ Y₁ Y₂ Y₃ Ψ))
        (FormalHom.comp
          (FormalHom.lTensor Y₁.V
            (FormalHom.comp (FormalHom.lTensor Y₂.V f₃) (FormalHom.rTensor X₃.V f₂)))
          (FormalHom.rTensor (X₂.V ⊗[k] X₃.V) f₁)) := by
  rw [FormalHom.lTensor_comp, FormalHom.comp_assoc, comp_rTensor_actSeries₃ h₁ X₂ X₃,
    FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.lTensor Y₁.V (FormalHom.rTensor X₃.V f₂)),
    comp_lTensor_rTensor_actSeries₃ Y₁ h₂ X₃, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.lTensor Y₁.V (FormalHom.lTensor Y₂.V f₃)),
    comp_lTensor_lTensor_actSeries₃ Y₁ Y₂ h₃, FormalHom.comp_assoc, FormalHom.comp_assoc]

/-- The associativity constraint of a series is natural in the three modules. -/
theorem assocSeries_naturality
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : TopologicallyFreeLieModule k g}
    {f₁ : ℕ → (X₁.V →ₗ[k] Y₁.V)} {f₂ : ℕ → (X₂.V →ₗ[k] Y₂.V)} {f₃ : ℕ → (X₃.V →ₗ[k] Y₃.V)}
    (h₁ : IsEquivariant X₁ Y₁ f₁) (h₂ : IsEquivariant X₂ Y₂ f₂) (h₃ : IsEquivariant X₃ Y₃ f₃) :
    FormalHom.comp (assocSeries Φ Y₁ Y₂ Y₃)
        (FormalHom.comp (FormalHom.lTensor (Y₁.V ⊗[k] Y₂.V) f₃)
          (FormalHom.rTensor X₃.V
            (FormalHom.comp (FormalHom.lTensor Y₁.V f₂) (FormalHom.rTensor X₂.V f₁)))) =
      FormalHom.comp
        (FormalHom.comp
          (FormalHom.lTensor Y₁.V
            (FormalHom.comp (FormalHom.lTensor Y₂.V f₃) (FormalHom.rTensor X₃.V f₂)))
          (FormalHom.rTensor (X₂.V ⊗[k] X₃.V) f₁))
        (assocSeries Φ X₁ X₂ X₃) := by
  have hc : FormalHom.comp
        (FormalHom.const (TensorProduct.assoc k Y₁.V Y₂.V Y₃.V).toLinearMap)
        (FormalHom.comp (FormalHom.lTensor (Y₁.V ⊗[k] Y₂.V) f₃)
          (FormalHom.rTensor X₃.V
            (FormalHom.comp (FormalHom.lTensor Y₁.V f₂) (FormalHom.rTensor X₂.V f₁)))) =
      FormalHom.comp
        (FormalHom.comp
          (FormalHom.lTensor Y₁.V
            (FormalHom.comp (FormalHom.lTensor Y₂.V f₃) (FormalHom.rTensor X₃.V f₂)))
          (FormalHom.rTensor (X₂.V ⊗[k] X₃.V) f₁))
        (FormalHom.const (TensorProduct.assoc k X₁.V X₂.V X₃.V).toLinearMap) := by
    rw [FormalHom.rTensor_comp, FormalHom.lTensor_comp, ← FormalHom.comp_assoc,
      FormalHom.assoc_lTensor, FormalHom.comp_assoc, ← FormalHom.comp_assoc (FormalHom.const _),
      FormalHom.assoc_rTensor_lTensor, FormalHom.comp_assoc, FormalHom.assoc_rTensor_rTensor,
      FormalHom.comp_assoc, FormalHom.comp_assoc]
  rw [assocSeries, assocSeries, FormalHom.comp_assoc, hc, ← FormalHom.comp_assoc,
    ← comp_tensor_actSeries₃ h₁ h₂ h₃, FormalHom.comp_assoc]

end Naturality

section Triangle

/-- The identification of `V ⊗ (k ⊗ W)` with `V ⊗ W` intertwines the action of an element of
`U(g)^{⊗ 3}` on the tensor product of `V`, the unit and `W`, and the action of the element
obtained by the counit in the middle factor. -/
theorem lTensor_lid_comp_act₃ (X Y : TopologicallyFreeLieModule k g)
    (a : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (act₃ X (unit k g) Y a)) =
      FormalHom.comp
        (FormalHom.ofSeries (act₂ X Y (counitAt k g 1 a)))
        (FormalHom.const ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V)) := by
  refine tensorPower_algHom_mem
    ((act₃ X (unit k g) Y).prod ((act₂ X Y).comp (counitAt k g 1)))
    (FormalHom.intertwiner
      (FormalHom.const ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V)))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp
        (FormalHom.const ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (act₃ X (unit k g) Y (legι k g 3 0 x))) =
      FormalHom.comp
        (FormalHom.ofSeries (act₂ X Y (counitAt k g 1 (legι k g 3 0 x))))
        (FormalHom.const ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V))
    rw [counitAt_one_legι_zero, act₃_legι_zero, act₂_legι_zero]
    exact FormalHom.lTensor_lid_comp_mapAlgHom_rTensor (X.ρ x)
  · change FormalHom.comp
        (FormalHom.const ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (act₃ X (unit k g) Y (legι k g 3 1 x))) =
      FormalHom.comp
        (FormalHom.ofSeries (act₂ X Y (counitAt k g 1 (legι k g 3 1 x))))
        (FormalHom.const ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V))
    rw [counitAt_one_legι_one, map_zero, act₃_legι_one, unit_ρ_apply, map_zero, map_zero]
    exact (FormalHom.intertwiner _).zero_mem
  · change FormalHom.comp
        (FormalHom.const ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (act₃ X (unit k g) Y (legι k g 3 2 x))) =
      FormalHom.comp
        (FormalHom.ofSeries (act₂ X Y (counitAt k g 1 (legι k g 3 2 x))))
        (FormalHom.const ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V))
    rw [counitAt_one_legι_two, act₃_legι_two, act₂_legι_one]
    exact FormalHom.lTensor_lid_comp_mapAlgHom_lTensor (Y.ρ x)

/-- The identification of `V ⊗ (k ⊗ W)` with `V ⊗ W` intertwines the action of a series in
`U(g)^{⊗ 3}` on the tensor product of `V`, the unit and `W`, and the action of the series
obtained by the counit in the middle factor. -/
theorem lTensor_lid_comp_actSeries₃ (X Y : TopologicallyFreeLieModule k g)
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (actSeries₃ X (unit k g) Y Ψ)) =
      FormalHom.comp
        (FormalHom.ofSeries (actSeries₂ X Y (PowerSeries.map (counitAt k g 1).toRingHom Ψ)))
        (FormalHom.const ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V)) := by
  rw [actSeries₂, actSeries₃, PowerSeries.extend_map]
  exact FormalHom.comp_ofSeries_extend (fun a => lTensor_lid_comp_act₃ X Y a) Ψ

/-- The associativity constraint of an invertible invariant series `Φ` and the unit constraints
satisfy the triangle identity for the modules `V`, `W` if and only if the series obtained from
`Φ` by the counit in the middle factor acts on `V ⊗ W` as the identity. -/
theorem triangle_assocSeries_iff
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (X Y : TopologicallyFreeLieModule k g) :
    FormalHom.comp
        (FormalHom.lTensor X.V (FormalHom.const (TensorProduct.lid k Y.V).toLinearMap))
        (assocSeries Φ X (unit k g) Y) =
      FormalHom.rTensor Y.V (FormalHom.const (TensorProduct.rid k X.V).toLinearMap) ↔
    actSeries₂ X Y (PowerSeries.map (counitAt k g 1).toRingHom Φ) = 1 := by
  rw [assocSeries, assocUnit_of_isUnit h₁ h₂]
  exact FormalHom.triangle_ofSeries_comp_const_iff (lTensor_lid_comp_actSeries₃ X Y Φ)

end Triangle

section Default

/-- The series used for the constraint of `1` is `1`. -/
theorem assocUnit_one :
    (assocUnit (1 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
      PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 1 := by
  unfold assocUnit
  split_ifs with h
  · exact h.1.unit_spec
  · rfl

/-- For `Φ = 1` the associativity constraint is the constant series of the reassociation. -/
theorem assocSeries_one (X Y Z : TopologicallyFreeLieModule k g) :
    assocSeries (1 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) X Y Z =
      FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap := by
  rw [assocSeries, assocUnit_one, map_one, FormalHom.ofSeries_one, FormalHom.const_id_comp]

/-- For `Φ = 1` the inverse constraint is the constant series of the inverse reassociation. -/
theorem assocInvSeries_one (X Y Z : TopologicallyFreeLieModule k g) :
    assocInvSeries (1 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) X Y Z =
      FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap := by
  have h : ((assocUnit (1 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)))⁻¹ :
      (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) = 1 := by
    rw [inv_eq_one]
    exact Units.ext assocUnit_one
  rw [assocInvSeries, h, Units.val_one, map_one, FormalHom.ofSeries_one,
    FormalHom.comp_const_id]

/-- A series that is not invertible, or that has a coefficient that is not invariant, is
replaced by `1` in the associativity constraint. -/
theorem assocUnit_of_not {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : ¬ (IsUnit Φ ∧
      ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)) :
    assocUnit Φ = 1 :=
  dif_neg h

end Default

end TopologicallyFreeLieModule
