import Canon.DrinfeldCategory.Braiding
import Canon.DrinfeldCategory.Constraint
import Canon.Lemmas.FormalHom.Intertwiner
import Canon.Lemmas.Lie.TensorPower

/-!
# The action of tensor powers of the enveloping algebra on tensor products of modules

For topologically free modules of a Lie algebra `g`, this file gives the values of the actions of
`U(g)^{⊗ 2}` and `U(g)^{⊗ 3}` on the generators, shows that morphisms commute with the actions of
all elements and of all series, and compares the actions on iterated tensor products: the
action on `V ⊗ (W ⊗ Z)` of a series in `U(g)^{⊗ 2}` is the action of its image under `id ⊗ Δ`, and
so on.  The exchanges of two factors of `V ⊗ (W ⊗ Z)` intertwine the action of a series in
`U(g)^{⊗ 3}` and the action of the series with the same two factors exchanged.

## Main results

* `TopologicallyFreeLieModule.comp_rTensor_actSeries₂`,
  `TopologicallyFreeLieModule.comp_lTensor_actSeries₂`: morphisms commute with the action of
  series in `U(g)^{⊗ 2}`.
* `TopologicallyFreeLieModule.actSeries₂_tensorObj_right`,
  `TopologicallyFreeLieModule.assoc_comp_actSeries₂_tensorObj_left`: a series in `U(g)^{⊗ 2}`
  acts on `V ⊗ (W ⊗ Z)` and on `(V ⊗ W) ⊗ Z` through `id ⊗ Δ` and `Δ ⊗ id`.
* `TopologicallyFreeLieModule.leftComm_comp_actSeries₃`,
  `TopologicallyFreeLieModule.lTensor_comm_comp_actSeries₃`: the action of `U(g)^{⊗ 3}[[ℏ]]` and
  the exchanges of factors.
-/

universe u

open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

open UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

section Generators

variable (X Y Z : TopologicallyFreeLieModule k g) (x : g)

theorem act₂_legι_zero :
    act₂ X Y (legι k g 2 0 x) =
      PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V) (X.ρ x) := by
  rw [legι_apply, act₂, PiTensorProduct.liftCommute_single]
  change PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V) (X.act (ι k x)) = _
  rw [act_ι]

theorem act₂_legι_one :
    act₂ X Y (legι k g 2 1 x) =
      PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) (Y.ρ x) := by
  rw [legι_apply, act₂, PiTensorProduct.liftCommute_single]
  change PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) (Y.act (ι k x)) = _
  rw [act_ι]

theorem act₃_legι_zero :
    act₃ X Y Z (legι k g 3 0 x) =
      PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V)) (X.ρ x) := by
  rw [legι_apply, act₃, PiTensorProduct.liftCommute_single]
  change PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V))
    (X.act (ι k x)) = _
  rw [act_ι]

theorem act₃_legι_one :
    act₃ X Y Z (legι k g 3 1 x) =
      PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
        (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k Y.V Z.V) (Y.ρ x)) := by
  rw [legι_apply, act₃, PiTensorProduct.liftCommute_single]
  change PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
    (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k Y.V Z.V) (Y.act (ι k x))) = _
  rw [act_ι]

theorem act₃_legι_two :
    act₃ X Y Z (legι k g 3 2 x) =
      PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
        (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Z.V Y.V) (Z.ρ x)) := by
  rw [legι_apply, act₃, PiTensorProduct.liftCommute_single]
  change PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
    (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Z.V Y.V) (Z.act (ι k x))) = _
  rw [act_ι]

end Generators

section Naturality

variable {X X' : TopologicallyFreeLieModule k g}

/-- An equivariant series of linear maps commutes with the action of every element of the
enveloping algebra. -/
theorem comp_act {f : ℕ → (X.V →ₗ[k] X'.V)} (hf : IsEquivariant X X' f)
    (a : UniversalEnvelopingAlgebra k g) :
    FormalHom.comp f (FormalHom.ofSeries (X.act a)) =
      FormalHom.comp (FormalHom.ofSeries (X'.act a)) f :=
  algHom_mem_of_forall_ι (X.act.prod X'.act) (FormalHom.intertwiner f)
    (fun x => by
      rw [AlgHom.prod_apply, act_ι, act_ι]
      exact hf x) a

/-- For an equivariant series `f`, the series `f ⊗ id` commutes with the action of every
element of `U(g) ⊗ U(g)`. -/
theorem comp_rTensor_act₂ {f : ℕ → (X.V →ₗ[k] X'.V)} (hf : IsEquivariant X X' f)
    (Y : TopologicallyFreeLieModule k g)
    (a : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp (FormalHom.rTensor Y.V f) (FormalHom.ofSeries (act₂ X Y a)) =
      FormalHom.comp (FormalHom.ofSeries (act₂ X' Y a)) (FormalHom.rTensor Y.V f) := by
  refine tensorPower_algHom_mem ((act₂ X Y).prod (act₂ X' Y))
    (FormalHom.intertwiner (FormalHom.rTensor Y.V f)) (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp (FormalHom.rTensor Y.V f)
        (FormalHom.ofSeries (act₂ X Y (legι k g 2 0 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₂ X' Y (legι k g 2 0 x))) (FormalHom.rTensor Y.V f)
    rw [act₂_legι_zero, act₂_legι_zero, ← FormalHom.rTensor_ofSeries,
      ← FormalHom.rTensor_ofSeries, ← FormalHom.rTensor_comp, ← FormalHom.rTensor_comp, hf x]
  · change FormalHom.comp (FormalHom.rTensor Y.V f)
        (FormalHom.ofSeries (act₂ X Y (legι k g 2 1 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₂ X' Y (legι k g 2 1 x))) (FormalHom.rTensor Y.V f)
    rw [act₂_legι_one, act₂_legι_one, ← FormalHom.lTensor_ofSeries,
      ← FormalHom.lTensor_ofSeries, FormalHom.rTensor_comp_lTensor]

/-- For an equivariant series `f`, the series `id ⊗ f` commutes with the action of every
element of `U(g) ⊗ U(g)`. -/
theorem comp_lTensor_act₂ (Y : TopologicallyFreeLieModule k g) {f : ℕ → (X.V →ₗ[k] X'.V)}
    (hf : IsEquivariant X X' f) (a : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp (FormalHom.lTensor Y.V f) (FormalHom.ofSeries (act₂ Y X a)) =
      FormalHom.comp (FormalHom.ofSeries (act₂ Y X' a)) (FormalHom.lTensor Y.V f) := by
  refine tensorPower_algHom_mem ((act₂ Y X).prod (act₂ Y X'))
    (FormalHom.intertwiner (FormalHom.lTensor Y.V f)) (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp (FormalHom.lTensor Y.V f)
        (FormalHom.ofSeries (act₂ Y X (legι k g 2 0 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₂ Y X' (legι k g 2 0 x))) (FormalHom.lTensor Y.V f)
    rw [act₂_legι_zero, act₂_legι_zero, ← FormalHom.rTensor_ofSeries,
      ← FormalHom.rTensor_ofSeries, FormalHom.rTensor_comp_lTensor]
  · change FormalHom.comp (FormalHom.lTensor Y.V f)
        (FormalHom.ofSeries (act₂ Y X (legι k g 2 1 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₂ Y X' (legι k g 2 1 x))) (FormalHom.lTensor Y.V f)
    rw [act₂_legι_one, act₂_legι_one, ← FormalHom.lTensor_ofSeries,
      ← FormalHom.lTensor_ofSeries, ← FormalHom.lTensor_comp, ← FormalHom.lTensor_comp, hf x]

/-- For an equivariant series `f`, the series `f ⊗ id` commutes with the action of every series
in `U(g) ⊗ U(g)`. -/
theorem comp_rTensor_actSeries₂ {f : ℕ → (X.V →ₗ[k] X'.V)} (hf : IsEquivariant X X' f)
    (Y : TopologicallyFreeLieModule k g)
    (Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp (FormalHom.rTensor Y.V f) (FormalHom.ofSeries (actSeries₂ X Y Ψ)) =
      FormalHom.comp (FormalHom.ofSeries (actSeries₂ X' Y Ψ)) (FormalHom.rTensor Y.V f) :=
  FormalHom.comp_ofSeries_extend (fun a => comp_rTensor_act₂ hf Y a) Ψ

/-- For an equivariant series `f`, the series `id ⊗ f` commutes with the action of every series
in `U(g) ⊗ U(g)`. -/
theorem comp_lTensor_actSeries₂ (Y : TopologicallyFreeLieModule k g)
    {f : ℕ → (X.V →ₗ[k] X'.V)} (hf : IsEquivariant X X' f)
    (Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp (FormalHom.lTensor Y.V f) (FormalHom.ofSeries (actSeries₂ Y X Ψ)) =
      FormalHom.comp (FormalHom.ofSeries (actSeries₂ Y X' Ψ)) (FormalHom.lTensor Y.V f) :=
  FormalHom.comp_ofSeries_extend (fun a => comp_lTensor_act₂ Y hf a) Ψ

end Naturality

section Iterated

variable (X Y Z : TopologicallyFreeLieModule k g)

/-- The action of `U(g) ⊗ U(g)` on `V ⊗ (W ⊗ Z)` is the action of `U(g)^{⊗ 3}` after the
coproduct in the second factor. -/
theorem act₂_tensorObj_right :
    act₂ X (tensorObj Y Z) = (act₃ X Y Z).comp (comulAt k g 1) := by
  refine tensorPower_algHom_ext fun i x => ?_
  fin_cases i
  · change act₂ X (tensorObj Y Z) (legι k g 2 0 x) = act₃ X Y Z (comulAt k g 1 (legι k g 2 0 x))
    rw [comulAt_one_legι_zero, act₂_legι_zero, act₃_legι_zero]
    rfl
  · change act₂ X (tensorObj Y Z) (legι k g 2 1 x) = act₃ X Y Z (comulAt k g 1 (legι k g 2 1 x))
    rw [comulAt_one_legι_one, act₂_legι_one, map_add, act₃_legι_one, act₃_legι_two,
      tensorObj_ρ_apply]
    exact map_add (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)) _ _

/-- The action of a series in `U(g) ⊗ U(g)` on `V ⊗ (W ⊗ Z)` is the action of its image under
`id ⊗ Δ`. -/
theorem actSeries₂_tensorObj_right
    (Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    actSeries₂ X (tensorObj Y Z) Ψ =
      actSeries₃ X Y Z (PowerSeries.map (comulAt k g 1).toRingHom Ψ) := by
  rw [actSeries₂, actSeries₃, PowerSeries.extend_map, act₂_tensorObj_right]
  rfl

/-- The action of `U(g) ⊗ U(g)` on the last two factors of `V ⊗ (W ⊗ Z)` is the action of
`U(g)^{⊗ 3}` after the insertion of `1` in the first factor. -/
theorem mapAlgHom_lTensor_comp_act₂ :
    (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)).comp (act₂ Y Z) =
      (act₃ X Y Z).comp (legs k g (Fin.succEmb 2)) := by
  refine tensorPower_algHom_ext fun i x => ?_
  fin_cases i
  · change PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
        (act₂ Y Z (legι k g 2 0 x)) = act₃ X Y Z (legs k g (Fin.succEmb 2) (legι k g 2 0 x))
    rw [legs_apply_legι, act₂_legι_zero]
    exact (act₃_legι_one X Y Z x).symm
  · change PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
        (act₂ Y Z (legι k g 2 1 x)) = act₃ X Y Z (legs k g (Fin.succEmb 2) (legι k g 2 1 x))
    rw [legs_apply_legι, act₂_legι_one]
    exact (act₃_legι_two X Y Z x).symm

/-- The action of a series in `U(g) ⊗ U(g)` on the last two factors of `V ⊗ (W ⊗ Z)` is the
action of the series with `1` inserted in the first factor. -/
theorem mapAlgHom_lTensor_actSeries₂
    (Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V) (actSeries₂ Y Z Ψ) =
      actSeries₃ X Y Z (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom Ψ) := by
  rw [actSeries₂, actSeries₃, PowerSeries.extend_map, PowerSeries.mapAlgHom_apply,
    PowerSeries.map_extend]
  exact congrArg (fun θ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k] _ =>
    PowerSeries.extend θ.toRingHom Ψ) (mapAlgHom_lTensor_comp_act₂ X Y Z)

/-- The reassociation intertwines the action of `U(g) ⊗ U(g)` on the first two factors of
`(V ⊗ W) ⊗ Z` and the action of `U(g)^{⊗ 3}` after the insertion of `1` in the last factor. -/
theorem assoc_comp_mapAlgHom_rTensor_act₂
    (a : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
        (FormalHom.ofSeries (PowerSeries.mapAlgHom
          (Module.End.rTensorAlgHom k (X.V ⊗[k] Y.V) Z.V) (act₂ X Y a))) =
      FormalHom.comp (FormalHom.ofSeries (act₃ X Y Z (legs k g Fin.castSuccEmb a)))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := by
  refine tensorPower_algHom_mem
    (((PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k (X.V ⊗[k] Y.V) Z.V)).comp
      (act₂ X Y)).prod ((act₃ X Y Z).comp (legs k g Fin.castSuccEmb)))
    (FormalHom.intertwiner (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
        (FormalHom.ofSeries (PowerSeries.mapAlgHom
          (Module.End.rTensorAlgHom k (X.V ⊗[k] Y.V) Z.V) (act₂ X Y (legι k g 2 0 x)))) =
      FormalHom.comp
        (FormalHom.ofSeries (act₃ X Y Z (legs k g Fin.castSuccEmb (legι k g 2 0 x))))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
    have h := FormalHom.assoc_intertwines (X.ρ x) (0 : PowerSeries (Module.End k Y.V))
      (0 : PowerSeries (Module.End k Z.V))
    simp only [map_zero, add_zero] at h
    rw [legs_apply_legι, act₂_legι_zero]
    exact h.trans (by rw [← act₃_legι_zero]; rfl)
  · change FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
        (FormalHom.ofSeries (PowerSeries.mapAlgHom
          (Module.End.rTensorAlgHom k (X.V ⊗[k] Y.V) Z.V) (act₂ X Y (legι k g 2 1 x)))) =
      FormalHom.comp
        (FormalHom.ofSeries (act₃ X Y Z (legs k g Fin.castSuccEmb (legι k g 2 1 x))))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
    have h := FormalHom.assoc_intertwines (0 : PowerSeries (Module.End k X.V)) (Y.ρ x)
      (0 : PowerSeries (Module.End k Z.V))
    simp only [map_zero, add_zero, zero_add] at h
    rw [legs_apply_legι, act₂_legι_one]
    exact h.trans (by rw [← act₃_legι_one]; rfl)

/-- The reassociation intertwines the action of a series in `U(g) ⊗ U(g)` on the first two
factors of `(V ⊗ W) ⊗ Z` and the action of the series with `1` inserted in the last factor. -/
theorem assoc_comp_rTensor_actSeries₂
    (Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
        (FormalHom.rTensor Z.V (FormalHom.ofSeries (actSeries₂ X Y Ψ))) =
      FormalHom.comp
        (FormalHom.ofSeries
          (actSeries₃ X Y Z (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Ψ)))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := by
  rw [FormalHom.rTensor_ofSeries, actSeries₂, actSeries₃, PowerSeries.extend_map,
    PowerSeries.mapAlgHom_apply, PowerSeries.map_extend]
  refine FormalHom.comp_ofSeries_extend (fun a => ?_) Ψ
  exact assoc_comp_mapAlgHom_rTensor_act₂ X Y Z a

/-- The reassociation intertwines the action of `U(g) ⊗ U(g)` on `(V ⊗ W) ⊗ Z` and the action
of `U(g)^{⊗ 3}` after the coproduct in the first factor. -/
theorem assoc_comp_act₂_tensorObj_left
    (a : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
        (FormalHom.ofSeries (act₂ (tensorObj X Y) Z a)) =
      FormalHom.comp (FormalHom.ofSeries (act₃ X Y Z (comulAt k g 0 a)))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := by
  refine tensorPower_algHom_mem
    ((act₂ (tensorObj X Y) Z).prod ((act₃ X Y Z).comp (comulAt k g 0)))
    (FormalHom.intertwiner (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  fin_cases i
  · change FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
        (FormalHom.ofSeries (act₂ (tensorObj X Y) Z (legι k g 2 0 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₃ X Y Z (comulAt k g 0 (legι k g 2 0 x))))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
    have h := FormalHom.assoc_intertwines (X.ρ x) (Y.ρ x) (0 : PowerSeries (Module.End k Z.V))
    simp only [map_zero, add_zero] at h
    rw [comulAt_zero_legι_zero, act₂_legι_zero, map_add, act₃_legι_zero, act₃_legι_one,
      tensorObj_ρ_apply]
    exact h
  · change FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
        (FormalHom.ofSeries (act₂ (tensorObj X Y) Z (legι k g 2 1 x))) =
      FormalHom.comp (FormalHom.ofSeries (act₃ X Y Z (comulAt k g 0 (legι k g 2 1 x))))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
    have h := FormalHom.assoc_intertwines (0 : PowerSeries (Module.End k X.V))
      (0 : PowerSeries (Module.End k Y.V)) (Z.ρ x)
    simp only [map_zero, zero_add] at h
    rw [comulAt_zero_legι_one, act₂_legι_one, act₃_legι_two]
    exact h

/-- The reassociation intertwines the action of a series in `U(g) ⊗ U(g)` on `(V ⊗ W) ⊗ Z` and
the action of its image under `Δ ⊗ id`. -/
theorem assoc_comp_actSeries₂_tensorObj_left
    (Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
        (FormalHom.ofSeries (actSeries₂ (tensorObj X Y) Z Ψ)) =
      FormalHom.comp
        (FormalHom.ofSeries
          (actSeries₃ X Y Z (PowerSeries.map (comulAt k g 0).toRingHom Ψ)))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := by
  rw [actSeries₂, actSeries₃, PowerSeries.extend_map]
  exact FormalHom.comp_ofSeries_extend (fun a => assoc_comp_act₂_tensorObj_left X Y Z a) Ψ

end Iterated

section Permutations

variable (X Y Z : TopologicallyFreeLieModule k g)

/-- The exchange of the first two factors of `V ⊗ (W ⊗ Z)` intertwines the action of an element
of `U(g)^{⊗ 3}` and the action of the element with its first two factors exchanged. -/
theorem leftComm_comp_act₃ (a : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap)
        (FormalHom.ofSeries (act₃ X Y Z a)) =
      FormalHom.comp
        (FormalHom.ofSeries (act₃ Y X Z (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding a)))
        (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap) := by
  refine tensorPower_algHom_mem
    ((act₃ X Y Z).prod ((act₃ Y X Z).comp (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding)))
    (FormalHom.intertwiner
      (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  change FormalHom.comp (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap)
      (FormalHom.ofSeries (act₃ X Y Z (legι k g 3 i x))) =
    FormalHom.comp
      (FormalHom.ofSeries
        (act₃ Y X Z (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding (legι k g 3 i x))))
      (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap)
  rw [legs_apply_legι]
  refine FormalHom.const_comp_eq_comp_const fun n => ?_
  fin_cases i
  · change (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap ∘ₗ
        FormalHom.ofSeries (act₃ X Y Z (legι k g 3 0 x)) n =
      FormalHom.ofSeries (act₃ Y X Z (legι k g 3 1 x)) n ∘ₗ
        (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap
    rw [act₃_legι_zero, act₃_legι_one]
    simp only [FormalHom.ofSeries_apply, FormalHom.coeff_mapAlgHom_lTensor,
      FormalHom.coeff_mapAlgHom_rTensor]
    apply TensorProduct.ext_threefold'
    intro u v w
    simp
  · change (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap ∘ₗ
        FormalHom.ofSeries (act₃ X Y Z (legι k g 3 1 x)) n =
      FormalHom.ofSeries (act₃ Y X Z (legι k g 3 0 x)) n ∘ₗ
        (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap
    rw [act₃_legι_zero, act₃_legι_one]
    simp only [FormalHom.ofSeries_apply, FormalHom.coeff_mapAlgHom_lTensor,
      FormalHom.coeff_mapAlgHom_rTensor]
    apply TensorProduct.ext_threefold'
    intro u v w
    simp
  · change (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap ∘ₗ
        FormalHom.ofSeries (act₃ X Y Z (legι k g 3 2 x)) n =
      FormalHom.ofSeries (act₃ Y X Z (legι k g 3 2 x)) n ∘ₗ
        (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap
    rw [act₃_legι_two, act₃_legι_two]
    simp only [FormalHom.ofSeries_apply, FormalHom.coeff_mapAlgHom_lTensor]
    apply TensorProduct.ext_threefold'
    intro u v w
    simp

/-- The exchange of the last two factors of `V ⊗ (W ⊗ Z)` intertwines the action of an element
of `U(g)^{⊗ 3}` and the action of the element with its last two factors exchanged. -/
theorem lTensor_comm_comp_act₃ (a : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (act₃ X Y Z a)) =
      FormalHom.comp
        (FormalHom.ofSeries (act₃ X Z Y (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding a)))
        (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V)) := by
  refine tensorPower_algHom_mem
    ((act₃ X Y Z).prod ((act₃ X Z Y).comp (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding)))
    (FormalHom.intertwiner
      (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V)))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  change FormalHom.comp
      (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V))
      (FormalHom.ofSeries (act₃ X Y Z (legι k g 3 i x))) =
    FormalHom.comp
      (FormalHom.ofSeries
        (act₃ X Z Y (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding (legι k g 3 i x))))
      (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V))
  rw [legs_apply_legι]
  refine FormalHom.const_comp_eq_comp_const fun n => ?_
  fin_cases i
  · change (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V ∘ₗ
        FormalHom.ofSeries (act₃ X Y Z (legι k g 3 0 x)) n =
      FormalHom.ofSeries (act₃ X Z Y (legι k g 3 0 x)) n ∘ₗ
        (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V
    rw [act₃_legι_zero, act₃_legι_zero]
    simp only [FormalHom.ofSeries_apply, FormalHom.coeff_mapAlgHom_rTensor]
    apply TensorProduct.ext_threefold'
    intro u v w
    simp
  · change (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V ∘ₗ
        FormalHom.ofSeries (act₃ X Y Z (legι k g 3 1 x)) n =
      FormalHom.ofSeries (act₃ X Z Y (legι k g 3 2 x)) n ∘ₗ
        (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V
    rw [act₃_legι_one, act₃_legι_two]
    simp only [FormalHom.ofSeries_apply, FormalHom.coeff_mapAlgHom_lTensor,
      FormalHom.coeff_mapAlgHom_rTensor]
    apply TensorProduct.ext_threefold'
    intro u v w
    simp
  · change (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V ∘ₗ
        FormalHom.ofSeries (act₃ X Y Z (legι k g 3 2 x)) n =
      FormalHom.ofSeries (act₃ X Z Y (legι k g 3 1 x)) n ∘ₗ
        (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V
    rw [act₃_legι_two, act₃_legι_one]
    simp only [FormalHom.ofSeries_apply, FormalHom.coeff_mapAlgHom_lTensor,
      FormalHom.coeff_mapAlgHom_rTensor]
    apply TensorProduct.ext_threefold'
    intro u v w
    simp

/-- The exchange of the first two factors of `V ⊗ (W ⊗ Z)` intertwines the action of a series
in `U(g)^{⊗ 3}` and the action of the series with its first two factors exchanged. -/
theorem leftComm_comp_actSeries₃
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap)
        (FormalHom.ofSeries (actSeries₃ X Y Z Ψ)) =
      FormalHom.comp
        (FormalHom.ofSeries (actSeries₃ Y X Z
          (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom Ψ)))
        (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap) := by
  rw [actSeries₃, actSeries₃, PowerSeries.extend_map]
  refine FormalHom.comp_ofSeries_extend (fun a => ?_) Ψ
  exact leftComm_comp_act₃ X Y Z a

/-- The exchange of the last two factors of `V ⊗ (W ⊗ Z)` intertwines the action of a series
in `U(g)^{⊗ 3}` and the action of the series with its last two factors exchanged. -/
theorem lTensor_comm_comp_actSeries₃
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (actSeries₃ X Y Z Ψ)) =
      FormalHom.comp
        (FormalHom.ofSeries (actSeries₃ X Z Y
          (PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom Ψ)))
        (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V)) := by
  rw [actSeries₃, actSeries₃, PowerSeries.extend_map]
  refine FormalHom.comp_ofSeries_extend (fun a => ?_) Ψ
  exact lTensor_comm_comp_act₃ X Y Z a

end Permutations

end TopologicallyFreeLieModule
