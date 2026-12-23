import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Canon.Lemmas.DrinfeldCategory.Action
import Canon.Lemmas.DrinfeldCategory.Monoidal

/-!
# The braiding of topologically free modules for the trivial associator

The braiding morphism of a tensor `t`, the exchange of factors composed with the action of
`R = exp(ℏ t / 2)`, is an isomorphism and is natural in both factors.  For the series `Φ = 1` the
two hexagon identities hold as soon as `t` is invariant and `(id ⊗ Δ)(R) = R₁₃ R₁₂` and
`(Δ ⊗ id)(R) = R₁₃ R₂₃`; this is the case when the legs `t₁₂`, `t₁₃`, `t₂₃` of `t` commute, in
particular when the Lie algebra is abelian, and for `t = 0`.

## Main results

* `TopologicallyFreeLieModule.braidIso`: the braiding morphism as an isomorphism.
* `TopologicallyFreeLieModule.hexagon_forward_braidSeries`,
  `TopologicallyFreeLieModule.hexagon_reverse_braidSeries`: the hexagon identities.
* `TopologicallyFreeLieModule.exists_braidedCategory_one_of_commute`: the structure of `Φ = 1`
  with the braiding morphisms of an invariant tensor with commuting legs is that of a braided
  monoidal category.
* `TopologicallyFreeLieModule.exists_braidedCategory_one_of_isLieAbelian`: the case of an abelian
  Lie algebra and any tensor.
* `TopologicallyFreeLieModule.exists_braidedCategory_one_zero`: the case `t = 0`, where the
  braiding is the exchange of factors.
-/

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

open UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]

omit [Algebra ℚ k] in
/-- An invariant tensor is used unchanged for the braiding. -/
theorem braidTensor_of_invariant {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) :
    braidTensor t = t :=
  if_pos ht

section Iso

variable (t : g ⊗[k] g) (X Y : TopologicallyFreeLieModule k g)

/-- The series of linear maps `V ⊗ W → W ⊗ V` of the braiding morphism of `t`: the action of
`exp(ℏ t / 2)` followed by the exchange of the two factors. -/
noncomputable def braidSeries : ℕ → (X.V ⊗[k] Y.V →ₗ[k] Y.V ⊗[k] X.V) :=
  FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
    (FormalHom.ofSeries (actSeries₂ X Y (expHalf k g (braidTensor t))))

theorem braidHom_val : (braidHom k g t X Y).1 = braidSeries t X Y :=
  rfl

/-- The series of linear maps `W ⊗ V → V ⊗ W` inverse to the braiding morphism of `t`: the
exchange of the two factors followed by the action of `exp(-ℏ t / 2)`. -/
noncomputable def braidInvSeries : ℕ → (Y.V ⊗[k] X.V →ₗ[k] X.V ⊗[k] Y.V) :=
  FormalHom.comp (FormalHom.ofSeries (actSeries₂ X Y (expHalf k g (-braidTensor t))))
    (FormalHom.const (TensorProduct.comm k X.V Y.V).symm.toLinearMap)

theorem braidInvSeries_comp_braidSeries :
    FormalHom.comp (braidInvSeries t X Y) (braidSeries t X Y) = FormalHom.const LinearMap.id := by
  have h : (TensorProduct.comm k X.V Y.V).symm.toLinearMap ∘ₗ
      (TensorProduct.comm k X.V Y.V).toLinearMap = LinearMap.id := by
    ext v w
    simp
  rw [braidSeries, braidInvSeries, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.const _) (FormalHom.const _),
    FormalHom.const_comp_const, h, FormalHom.const_id_comp, ← FormalHom.ofSeries_mul, ← map_mul,
    expHalf_neg_mul, map_one, FormalHom.ofSeries_one]

theorem braidSeries_comp_braidInvSeries :
    FormalHom.comp (braidSeries t X Y) (braidInvSeries t X Y) = FormalHom.const LinearMap.id := by
  have h : (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ
      (TensorProduct.comm k X.V Y.V).symm.toLinearMap = LinearMap.id := by
    ext v w
    simp
  rw [braidSeries, braidInvSeries, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.ofSeries _) (FormalHom.ofSeries _),
    ← FormalHom.ofSeries_mul, ← map_mul, expHalf_mul_neg, map_one, FormalHom.ofSeries_one,
    FormalHom.const_id_comp, FormalHom.const_comp_const, h]

theorem isEquivariant_braidInvSeries :
    IsEquivariant (tensorObj Y X) (tensorObj X Y) (braidInvSeries t X Y) := fun x =>
  FormalHom.comp_eq_comp_of_inverse ((braidHom k g t X Y).2 x)
    (braidInvSeries_comp_braidSeries t X Y) (braidSeries_comp_braidInvSeries t X Y)

/-- The braiding morphism of a tensor `t` is an isomorphism. -/
noncomputable def braidIso : tensorObj X Y ≅ tensorObj Y X where
  hom := braidHom k g t X Y
  inv := ⟨braidInvSeries t X Y, isEquivariant_braidInvSeries t X Y⟩
  hom_inv_id := Subtype.ext (braidInvSeries_comp_braidSeries t X Y)
  inv_hom_id := Subtype.ext (braidSeries_comp_braidInvSeries t X Y)

end Iso

section Naturality

variable (t : g ⊗[k] g)

/-- The braiding morphisms are natural in the second factor. -/
theorem braidSeries_comp_lTensor (X : TopologicallyFreeLieModule k g)
    {Y Z : TopologicallyFreeLieModule k g} {f : ℕ → (Y.V →ₗ[k] Z.V)}
    (hf : IsEquivariant Y Z f) :
    FormalHom.comp (braidSeries t X Z) (FormalHom.lTensor X.V f) =
      FormalHom.comp (FormalHom.rTensor X.V f) (braidSeries t X Y) := by
  rw [braidSeries, braidSeries, FormalHom.comp_assoc, ← comp_lTensor_actSeries₂ X hf,
    ← FormalHom.comp_assoc, FormalHom.comm_lTensor, FormalHom.comp_assoc]

/-- The braiding morphisms are natural in the first factor. -/
theorem braidSeries_comp_rTensor {X Y : TopologicallyFreeLieModule k g}
    {f : ℕ → (X.V →ₗ[k] Y.V)} (hf : IsEquivariant X Y f)
    (Z : TopologicallyFreeLieModule k g) :
    FormalHom.comp (braidSeries t Y Z) (FormalHom.rTensor Z.V f) =
      FormalHom.comp (FormalHom.lTensor Z.V f) (braidSeries t X Z) := by
  rw [braidSeries, braidSeries, FormalHom.comp_assoc, ← comp_rTensor_actSeries₂ hf Z,
    ← FormalHom.comp_assoc, FormalHom.comm_rTensor, FormalHom.comp_assoc]

end Naturality

section Hexagon

variable {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) (X Y Z : TopologicallyFreeLieModule k g)

include ht

/-- The braiding morphism of `V` and `W ⊗ Z` is the action of `(id ⊗ Δ)(R)` followed by the
exchange of `V` and `W ⊗ Z`. -/
theorem braidSeries_tensorObj_right :
    braidSeries t X (tensorObj Y Z) =
      FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V (Y.V ⊗[k] Z.V)).toLinearMap)
        (FormalHom.ofSeries (actSeries₃ X Y Z
          (PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t)))) := by
  rw [braidSeries, actSeries₂_tensorObj_right, braidTensor_of_invariant ht]
  rfl

/-- The morphism `c ⊗ id` of the first hexagon, followed by the reassociation, in terms of
the action of `R₁₂` on `V ⊗ (W ⊗ Z)`. -/
theorem assoc_comp_rTensor_braidSeries :
    FormalHom.comp (FormalHom.const (TensorProduct.assoc k Y.V X.V Z.V).toLinearMap)
        (FormalHom.rTensor Z.V (braidSeries t X Y)) =
      FormalHom.comp (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap)
        (FormalHom.comp
          (FormalHom.ofSeries (actSeries₃ X Y Z
            (PowerSeries.halfExp k (legPair k g 3 0 1 t))))
          (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)) := by
  have hl : (TensorProduct.assoc k Y.V X.V Z.V).toLinearMap ∘ₗ
      (TensorProduct.comm k X.V Y.V).toLinearMap.rTensor Z.V =
      (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap ∘ₗ
        (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap := by
    apply TensorProduct.ext_threefold
    intro u v w
    simp
  rw [braidSeries, braidTensor_of_invariant ht, FormalHom.rTensor_comp, FormalHom.rTensor_const,
    ← FormalHom.comp_assoc, FormalHom.const_comp_const, hl, ← FormalHom.const_comp_const,
    FormalHom.comp_assoc, assoc_comp_rTensor_actSeries₂, map_legs_expHalf]
  rfl

/-- The morphism `id ⊗ c` of the first hexagon, after the exchange of the first two factors of
`V ⊗ (W ⊗ Z)`, in terms of the action of `R₁₃` on `V ⊗ (W ⊗ Z)`. -/
theorem lTensor_braidSeries_comp_leftComm :
    FormalHom.comp (FormalHom.lTensor Y.V (braidSeries t X Z))
        (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap) =
      FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k X.V Z.V).toLinearMap.lTensor Y.V ∘ₗ
          (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap))
        (FormalHom.ofSeries (actSeries₃ X Y Z
          (PowerSeries.halfExp k (legPair k g 3 0 2 t)))) := by
  have h := leftComm_comp_actSeries₃ X Y Z (PowerSeries.halfExp k (legPair k g 3 0 2 t))
  rw [PowerSeries.map_halfExp, legs_apply_legPair] at h
  rw [braidSeries, braidTensor_of_invariant ht, FormalHom.lTensor_comp, FormalHom.lTensor_const,
    FormalHom.lTensor_ofSeries, mapAlgHom_lTensor_actSeries₂, map_legs_expHalf,
    FormalHom.comp_assoc, ← FormalHom.const_comp_const, FormalHom.comp_assoc]
  exact congrArg _ h.symm

/-- The first hexagon identity for the reassociations and the braiding morphisms of an
invariant tensor `t` such that `(id ⊗ Δ)(R) = R₁₃ R₁₂` for `R = exp(ℏ t / 2)`. -/
theorem hexagon_forward_braidSeries
    (hR : PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) =
      PowerSeries.halfExp k (legPair k g 3 0 2 t) * PowerSeries.halfExp k (legPair k g 3 0 1 t)) :
    FormalHom.comp
        (FormalHom.comp (FormalHom.const (TensorProduct.assoc k Y.V Z.V X.V).toLinearMap)
          (braidSeries t X (tensorObj Y Z)))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) =
      FormalHom.comp
        (FormalHom.comp (FormalHom.lTensor Y.V (braidSeries t X Z))
          (FormalHom.const (TensorProduct.assoc k Y.V X.V Z.V).toLinearMap))
        (FormalHom.rTensor Z.V (braidSeries t X Y)) := by
  have hl : (TensorProduct.assoc k Y.V Z.V X.V).toLinearMap ∘ₗ
      (TensorProduct.comm k X.V (Y.V ⊗[k] Z.V)).toLinearMap =
      (TensorProduct.comm k X.V Z.V).toLinearMap.lTensor Y.V ∘ₗ
        (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap := by
    apply TensorProduct.ext_threefold'
    intro u v w
    simp
  rw [FormalHom.comp_assoc (FormalHom.lTensor Y.V (braidSeries t X Z)),
    assoc_comp_rTensor_braidSeries ht, ← FormalHom.comp_assoc,
    lTensor_braidSeries_comp_leftComm ht, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.ofSeries _) (FormalHom.ofSeries _),
    ← FormalHom.ofSeries_mul, ← map_mul, ← hR, braidSeries_tensorObj_right ht]
  change FormalHom.comp
      (FormalHom.comp (FormalHom.const (TensorProduct.assoc k Y.V Z.V X.V).toLinearMap)
        (FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V (Y.V ⊗[k] Z.V)).toLinearMap)
          (FormalHom.ofSeries (actSeries₃ X Y Z
            (PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t))))))
      (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) = _
  rw [← FormalHom.comp_assoc (FormalHom.const _) (FormalHom.const _), FormalHom.const_comp_const,
    hl, FormalHom.comp_assoc]

/-- The braiding morphism of `V ⊗ W` and `Z`, after the inverse reassociation, is the action of
`(Δ ⊗ id)(R)` on `V ⊗ (W ⊗ Z)` followed by the inverse reassociation and the exchange of `V ⊗ W`
and `Z`. -/
theorem braidSeries_tensorObj_left_comp_assoc_symm :
    FormalHom.comp (braidSeries t (tensorObj X Y) Z)
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap) =
      FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).toLinearMap ∘ₗ
          (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap))
        (FormalHom.ofSeries (actSeries₃ X Y Z
          (PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t)))) := by
  have h := FormalHom.comp_const_symm_of_const_comp (TensorProduct.assoc k X.V Y.V Z.V)
    (assoc_comp_actSeries₂_tensorObj_left X Y Z (expHalf k g t))
  rw [braidSeries, braidTensor_of_invariant ht]
  change FormalHom.comp
      (FormalHom.comp (FormalHom.const (TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).toLinearMap)
        (FormalHom.ofSeries (actSeries₂ (tensorObj X Y) Z (expHalf k g t))))
      (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap) = _
  rw [FormalHom.comp_assoc, h, ← FormalHom.comp_assoc, FormalHom.const_comp_const]

/-- The morphism `id ⊗ c` of the second hexagon is the action of `R₂₃` on `V ⊗ (W ⊗ Z)`
followed by the exchange of the last two factors. -/
theorem lTensor_braidSeries :
    FormalHom.lTensor X.V (braidSeries t Y Z) =
      FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (actSeries₃ X Y Z
          (PowerSeries.halfExp k (legPair k g 3 1 2 t)))) := by
  rw [braidSeries, braidTensor_of_invariant ht, FormalHom.lTensor_comp, FormalHom.lTensor_const,
    FormalHom.lTensor_ofSeries, mapAlgHom_lTensor_actSeries₂, map_legs_expHalf]
  rfl

/-- The morphism `c ⊗ id` of the second hexagon, after the inverse reassociation, in terms of
the action of `R₁₂` on `V ⊗ (Z ⊗ W)`. -/
theorem rTensor_braidSeries_comp_assoc_symm :
    FormalHom.comp (FormalHom.rTensor Y.V (braidSeries t X Z))
        (FormalHom.const (TensorProduct.assoc k X.V Z.V Y.V).symm.toLinearMap) =
      FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k X.V Z.V).toLinearMap.rTensor Y.V ∘ₗ
          (TensorProduct.assoc k X.V Z.V Y.V).symm.toLinearMap))
        (FormalHom.ofSeries (actSeries₃ X Z Y
          (PowerSeries.halfExp k (legPair k g 3 0 1 t)))) := by
  have h := FormalHom.comp_const_symm_of_const_comp (TensorProduct.assoc k X.V Z.V Y.V)
    (assoc_comp_rTensor_actSeries₂ X Z Y (expHalf k g t))
  rw [map_legs_expHalf] at h
  rw [braidSeries, braidTensor_of_invariant ht, FormalHom.rTensor_comp, FormalHom.rTensor_const,
    FormalHom.comp_assoc]
  change FormalHom.comp (FormalHom.const ((TensorProduct.comm k X.V Z.V).toLinearMap.rTensor Y.V))
      (FormalHom.comp (FormalHom.rTensor Y.V (FormalHom.ofSeries (actSeries₂ X Z (expHalf k g t))))
        (FormalHom.const (TensorProduct.assoc k X.V Z.V Y.V).symm.toLinearMap)) = _
  rw [h, ← FormalHom.comp_assoc, FormalHom.const_comp_const]
  rfl

/-- The second hexagon identity for the reassociations and the braiding morphisms of an
invariant tensor `t` such that `(Δ ⊗ id)(R) = R₁₃ R₂₃` for `R = exp(ℏ t / 2)`. -/
theorem hexagon_reverse_braidSeries
    (hR : PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) =
      PowerSeries.halfExp k (legPair k g 3 0 2 t) * PowerSeries.halfExp k (legPair k g 3 1 2 t)) :
    FormalHom.comp
        (FormalHom.comp (FormalHom.const (TensorProduct.assoc k Z.V X.V Y.V).symm.toLinearMap)
          (braidSeries t (tensorObj X Y) Z))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap) =
      FormalHom.comp
        (FormalHom.comp (FormalHom.rTensor Y.V (braidSeries t X Z))
          (FormalHom.const (TensorProduct.assoc k X.V Z.V Y.V).symm.toLinearMap))
        (FormalHom.lTensor X.V (braidSeries t Y Z)) := by
  have hl : (TensorProduct.assoc k Z.V X.V Y.V).symm.toLinearMap ∘ₗ
      ((TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).toLinearMap ∘ₗ
        (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap) =
      ((TensorProduct.comm k X.V Z.V).toLinearMap.rTensor Y.V ∘ₗ
        (TensorProduct.assoc k X.V Z.V Y.V).symm.toLinearMap) ∘ₗ
        (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V := by
    apply TensorProduct.ext_threefold'
    intro u v w
    simp
  have h : FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (actSeries₃ X Y Z (PowerSeries.halfExp k (legPair k g 3 0 2 t)))) =
      FormalHom.comp
        (FormalHom.ofSeries (actSeries₃ X Z Y (PowerSeries.halfExp k (legPair k g 3 0 1 t))))
        (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V)) := by
    have h' := lTensor_comm_comp_actSeries₃ X Y Z (PowerSeries.halfExp k (legPair k g 3 0 2 t))
    rw [PowerSeries.map_halfExp, legs_apply_legPair] at h'
    exact h'
  rw [rTensor_braidSeries_comp_assoc_symm ht, lTensor_braidSeries ht, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (FormalHom.ofSeries _) (FormalHom.const _),
    ← h, FormalHom.comp_assoc (FormalHom.const _) (FormalHom.ofSeries _),
    ← FormalHom.ofSeries_mul, ← map_mul, ← hR, ← FormalHom.comp_assoc,
    FormalHom.const_comp_const, ← hl]
  refine (FormalHom.comp_assoc _ _ _).trans ?_
  refine (congrArg
    (FormalHom.comp (FormalHom.const (TensorProduct.assoc k Z.V X.V Y.V).symm.toLinearMap))
    (braidSeries_tensorObj_left_comp_assoc_symm ht X Y Z)).trans ?_
  rw [← FormalHom.comp_assoc, FormalHom.const_comp_const]

end Hexagon

section Braided

variable (k g) in
/-- The braiding of the monoidal category of `Φ = 1` by the braiding morphisms of an invariant
tensor `t` whose legs `t₁₂`, `t₁₃` and `t₁₃`, `t₂₃` commute. -/
@[instance_reducible]
noncomputable def braidedOne {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (h₁ : Commute (legPair k g 3 0 1 t) (legPair k g 3 0 2 t))
    (h₂ : Commute (legPair k g 3 0 2 t) (legPair k g 3 1 2 t)) :
    @BraidedCategory (TopologicallyFreeLieModule k g) _ (monoidalOne k g) :=
  letI := monoidalOne k g
  { braiding := fun X Y => braidIso t X Y
    braiding_naturality_right := fun X {Y Z} f => Subtype.ext <| by
      change FormalHom.comp (braidSeries t X Z) (FormalHom.lTensor X.V f.1) =
        FormalHom.comp (FormalHom.rTensor X.V f.1) (braidSeries t X Y)
      exact braidSeries_comp_lTensor t X f.2
    braiding_naturality_left := fun {X Y} f Z => Subtype.ext <| by
      change FormalHom.comp (braidSeries t Y Z) (FormalHom.rTensor Z.V f.1) =
        FormalHom.comp (FormalHom.lTensor Z.V f.1) (braidSeries t X Z)
      exact braidSeries_comp_rTensor t f.2 Z
    hexagon_forward := fun X Y Z => Subtype.ext <| by
      change FormalHom.comp
          (FormalHom.comp (assocSeries 1 Y Z X) (braidSeries t X (tensorObj Y Z)))
          (assocSeries 1 X Y Z) =
        FormalHom.comp
          (FormalHom.comp (FormalHom.lTensor Y.V (braidSeries t X Z)) (assocSeries 1 Y X Z))
          (FormalHom.rTensor Z.V (braidSeries t X Y))
      rw [assocSeries_one, assocSeries_one, assocSeries_one]
      exact hexagon_forward_braidSeries ht X Y Z (map_comulAt_one_expHalf k g h₁)
    hexagon_reverse := fun X Y Z => Subtype.ext <| by
      change FormalHom.comp
          (FormalHom.comp (assocInvSeries 1 Z X Y) (braidSeries t (tensorObj X Y) Z))
          (assocInvSeries 1 X Y Z) =
        FormalHom.comp
          (FormalHom.comp (FormalHom.rTensor Y.V (braidSeries t X Z)) (assocInvSeries 1 X Z Y))
          (FormalHom.lTensor X.V (braidSeries t Y Z))
      rw [assocInvSeries_one, assocInvSeries_one, assocInvSeries_one]
      exact hexagon_reverse_braidSeries ht X Y Z (map_comulAt_zero_expHalf k g h₂) }

/-- The structure of `Φ = 1` with the braiding morphisms of an invariant tensor `t` whose legs
`t₁₂`, `t₁₃` and `t₁₃`, `t₂₃` commute is that of a braided monoidal category. -/
theorem exists_braidedCategory_one_of_commute {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (h₁ : Commute (legPair k g 3 0 1 t) (legPair k g 3 0 2 t))
    (h₂ : Commute (legPair k g 3 0 2 t) (legPair k g 3 1 2 t)) :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      M.toMonoidalCategoryStruct = drinfeldStruct k g 1 ∧
        ∀ X Y : TopologicallyFreeLieModule k g,
          HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
            (braidHom k g t X Y) :=
  ⟨monoidalOne k g, braidedOne k g ht h₁ h₂, rfl, fun _ _ => HEq.rfl⟩

/-- For an abelian Lie algebra, the structure of `Φ = 1` with the braiding morphisms of any
tensor `t` is that of a braided monoidal category. -/
theorem exists_braidedCategory_one_of_isLieAbelian [IsLieAbelian g] (t : g ⊗[k] g) :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      M.toMonoidalCategoryStruct = drinfeldStruct k g 1 ∧
        ∀ X Y : TopologicallyFreeLieModule k g,
          HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
            (braidHom k g t X Y) :=
  exists_braidedCategory_one_of_commute
    (fun x => TensorProduct.lie_eq_zero_of_isLieAbelian x t) (commute_of_isLieAbelian _ _)
    (commute_of_isLieAbelian _ _)

omit [Algebra ℚ k] in
theorem braidTensor_zero : braidTensor (0 : g ⊗[k] g) = 0 := by
  unfold braidTensor
  exact ite_self 0

/-- The braiding morphism of `t = 0` is the constant series of the exchange of factors. -/
theorem braidHom_zero_val (X Y : TopologicallyFreeLieModule k g) :
    (braidHom k g 0 X Y).1 = FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap := by
  rw [braidHom_val, braidSeries, braidTensor_zero, UniversalEnvelopingAlgebra.expHalf_zero,
    map_one, FormalHom.ofSeries_one, FormalHom.comp_const_id]

/-- The structure of `Φ = 1` with the braiding morphisms of `t = 0` is that of a braided
monoidal category. -/
theorem exists_braidedCategory_one_zero :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      M.toMonoidalCategoryStruct = drinfeldStruct k g 1 ∧
        ∀ X Y : TopologicallyFreeLieModule k g,
          HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
            (braidHom k g 0 X Y) :=
  exists_braidedCategory_one_of_commute (fun x => lie_zero x)
    (by rw [map_zero]; exact Commute.zero_left _) (by rw [map_zero]; exact Commute.zero_left _)

end Braided

end TopologicallyFreeLieModule
