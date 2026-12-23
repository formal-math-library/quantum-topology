import Canon.Lemmas.DrinfeldCategory.Braided
import Canon.Lemmas.Lie.AssociatorAxioms
import Canon.Lemmas.Lie.Cabling.Series

/-!
# The hexagon identities of the constraints of a series and an invariant tensor

For topologically free modules of a Lie algebra `g`, the two hexagon identities for the
associativity constraints of a series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` and the braiding morphisms of an
invariant tensor `t` are equivalent to identities between the actions of two series of the third
tensor power of `U(g)`: the two sides of the relations
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` and
`Ψ^{312} · (Δ ⊗ id)(R) · Ψ = R₁₃ · Ψ^{132} · R₂₃`, for `R = exp(ℏ t / 2)` and the inverse `Ψ` of
`Φ`.

## Main results

* `TopologicallyFreeLieModule.hexagon_forward_iff`: the first hexagon identity.
* `TopologicallyFreeLieModule.hexagon_reverse_iff`: the second hexagon identity.
-/

universe u

open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace FormalHom

variable {k : Type*} [CommRing k]
variable {V W Z Y : Type*}
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable [AddCommGroup Z] [Module k Z] [AddCommGroup Y] [Module k Y]

/-- Constant series of an injective map on the left and of a surjective map on the right can be
cancelled. -/
private theorem const_comp_comp_const_inj {p : W →ₗ[k] Z} (hp : Function.Injective p)
    {q : Y →ₗ[k] V} (hq : Function.Surjective q) {F G : ℕ → (V →ₗ[k] W)} :
    comp (const p) (comp F (const q)) = comp (const p) (comp G (const q)) ↔ F = G := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  funext n
  have hn := congrFun h n
  rw [const_comp, const_comp, comp_const, comp_const] at hn
  have h1 : F n ∘ₗ q = G n ∘ₗ q := by
    ext y
    exact hp (LinearMap.congr_fun hn y)
  ext v
  obtain ⟨y, rfl⟩ := hq v
  exact LinearMap.congr_fun h1 y

/-- The constant series of an injective map can be cancelled on the left. -/
private theorem const_comp_inj {p : W →ₗ[k] Z} (hp : Function.Injective p)
    {F G : ℕ → (V →ₗ[k] W)} :
    comp (const p) F = comp (const p) G ↔ F = G := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  funext n
  have hn := congrFun h n
  rw [const_comp, const_comp] at hn
  ext v
  exact hp (LinearMap.congr_fun hn v)

end FormalHom

namespace UniversalEnvelopingAlgebra

variable (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]

/-- Exchanging the first two of three tensor factors is a cabling map. -/
private theorem legs_swap_zero_one :
    legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding =
      pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) :=
  legs_eq_pull k g _ _ (by decide)

/-- Exchanging the last two of three tensor factors is a cabling map. -/
private theorem legs_swap_one_two :
    legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding =
      pull k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3)) :=
  legs_eq_pull k g _ _ (by decide)

end UniversalEnvelopingAlgebra

namespace TopologicallyFreeLieModule

open UniversalEnvelopingAlgebra

section Permutations

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

section Cyclic

variable (X Y Z : TopologicallyFreeLieModule k g)

/-- The cyclic permutation `u ⊗ (v ⊗ w) ↦ v ⊗ (w ⊗ u)` intertwines the action of a series in
`U(g)^{⊗ 3}` and the action of the series with its factors permuted in the same way. -/
theorem cycle_comp_actSeries₃
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k X.V Z.V).toLinearMap.lTensor Y.V ∘ₗ
          (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap))
        (FormalHom.ofSeries (actSeries₃ X Y Z Ψ)) =
      FormalHom.comp
        (FormalHom.ofSeries (actSeries₃ Y Z X
          (PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom
            (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom Ψ))))
        (FormalHom.const ((TensorProduct.comm k X.V Z.V).toLinearMap.lTensor Y.V ∘ₗ
          (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap)) := by
  rw [← FormalHom.const_comp_const, FormalHom.comp_assoc, leftComm_comp_actSeries₃,
    ← FormalHom.comp_assoc, lTensor_comm_comp_actSeries₃ Y X Z, FormalHom.comp_assoc]

/-- The cyclic permutation `u ⊗ (v ⊗ w) ↦ v ⊗ (w ⊗ u)` intertwines the action of `Φ^{231}` on
`V ⊗ (W ⊗ Z)` and the action of `Φ` on `W ⊗ (Z ⊗ V)`. -/
theorem cycle_comp_actSeries₃_map
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k X.V Z.V).toLinearMap.lTensor Y.V ∘ₗ
          (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap))
        (FormalHom.ofSeries (actSeries₃ X Y Z
          (PowerSeries.map
            (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
            Φ))) =
      FormalHom.comp (FormalHom.ofSeries (actSeries₃ Y Z X Φ))
        (FormalHom.const ((TensorProduct.comm k X.V Z.V).toLinearMap.lTensor Y.V ∘ₗ
          (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap)) := by
  have h : PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom
      (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom
        (PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
          Φ)) = Φ := by
    rw [legs_swap_one_two, legs_swap_zero_one, ← pull_fin, map_pull_map_pull]
    exact map_pull_map_pull_eq_self k g _ _ (by decide) Φ
  rw [cycle_comp_actSeries₃, h]

/-- The cyclic permutation `u ⊗ (v ⊗ w) ↦ w ⊗ (u ⊗ v)` intertwines the action of a series in
`U(g)^{⊗ 3}` and the action of the series with its factors permuted in the same way. -/
theorem cycle'_comp_actSeries₃
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.leftComm k X.V Z.V Y.V).toLinearMap ∘ₗ
          (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (actSeries₃ X Y Z Ψ)) =
      FormalHom.comp
        (FormalHom.ofSeries (actSeries₃ Z X Y
          (PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom
            (PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom Ψ))))
        (FormalHom.const ((TensorProduct.leftComm k X.V Z.V Y.V).toLinearMap ∘ₗ
          (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V)) := by
  rw [← FormalHom.const_comp_const, FormalHom.comp_assoc, lTensor_comm_comp_actSeries₃,
    ← FormalHom.comp_assoc, leftComm_comp_actSeries₃ X Z Y, FormalHom.comp_assoc]

/-- The cyclic permutation `u ⊗ (v ⊗ w) ↦ w ⊗ (u ⊗ v)` intertwines the action of `Ψ^{312}` on
`V ⊗ (W ⊗ Z)` and the action of `Ψ` on `Z ⊗ (V ⊗ W)`. -/
theorem cycle'_comp_actSeries₃_map
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.leftComm k X.V Z.V Y.V).toLinearMap ∘ₗ
          (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (actSeries₃ X Y Z
          (PowerSeries.map
            (tensorPowerMap k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom
            Ψ))) =
      FormalHom.comp (FormalHom.ofSeries (actSeries₃ Z X Y Ψ))
        (FormalHom.const ((TensorProduct.leftComm k X.V Z.V Y.V).toLinearMap ∘ₗ
          (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V)) := by
  have h : PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom
      (PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom
        (PowerSeries.map
          (tensorPowerMap k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom
          Ψ)) = Ψ := by
    rw [legs_swap_zero_one, legs_swap_one_two, ← pull_fin, map_pull_map_pull]
    exact map_pull_map_pull_eq_self k g _ _ (by decide) Ψ
  rw [cycle'_comp_actSeries₃, h]

/-- The exchange of the first two factors of `V ⊗ (W ⊗ Z)` intertwines the action of `Φ^{213}` on
`V ⊗ (W ⊗ Z)` and the action of `Φ` on `W ⊗ (V ⊗ Z)`. -/
theorem leftComm_comp_actSeries₃_map
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap)
        (FormalHom.ofSeries (actSeries₃ X Y Z
          (PowerSeries.map
            (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
            Φ))) =
      FormalHom.comp (FormalHom.ofSeries (actSeries₃ Y X Z Φ))
        (FormalHom.const (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap) := by
  have h : PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom
      (PowerSeries.map
        (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
        Φ) = Φ := by
    rw [legs_swap_zero_one, ← pull_fin]
    exact map_pull_map_pull_eq_self k g _ _ (by decide) Φ
  rw [leftComm_comp_actSeries₃, h]

/-- The exchange of the last two factors of `V ⊗ (W ⊗ Z)` intertwines the action of `Ψ^{132}` on
`V ⊗ (W ⊗ Z)` and the action of `Ψ` on `V ⊗ (Z ⊗ W)`. -/
theorem lTensor_comm_comp_actSeries₃_map
    (Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (actSeries₃ X Y Z
          (PowerSeries.map
            (tensorPowerMap k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom
            Ψ))) =
      FormalHom.comp (FormalHom.ofSeries (actSeries₃ X Z Y Ψ))
        (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V)) := by
  have h : PowerSeries.map (legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom
      (PowerSeries.map
        (tensorPowerMap k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom
        Ψ) = Ψ := by
    rw [legs_swap_one_two, ← pull_fin]
    exact map_pull_map_pull_eq_self k g _ _ (by decide) Ψ
  rw [lTensor_comm_comp_actSeries₃, h]

end Cyclic

section Constraint

variable {Φ Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}

/-- The associativity constraint of an invertible invariant series `Φ` is the reassociation
followed by the action of `Φ`. -/
theorem assocSeries_of_isUnit (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (X Y Z : TopologicallyFreeLieModule k g) :
    assocSeries Φ X Y Z =
      FormalHom.comp (FormalHom.ofSeries (actSeries₃ X Y Z Φ))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := by
  rw [assocSeries, assocUnit_of_isUnit h₁ h₂]

/-- The inverse of the associativity constraint of an invariant series `Φ` with inverse `Ψ` is
the action of `Ψ` followed by the inverse reassociation. -/
theorem assocInvSeries_of_mul_eq_one
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hΦΨ : Φ * Ψ = 1) (hΨΦ : Ψ * Φ = 1) (X Y Z : TopologicallyFreeLieModule k g) :
    assocInvSeries Φ X Y Z =
      FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap)
        (FormalHom.ofSeries (actSeries₃ X Y Z Ψ)) := by
  have h₁ : IsUnit Φ := ⟨⟨Φ, Ψ, hΦΨ, hΨΦ⟩, rfl⟩
  have h : (((assocUnit Φ)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = Ψ := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [assocUnit_of_isUnit h₁ h₂]
    exact hΦΨ
  rw [assocInvSeries, h]

end Constraint

end Permutations

section Hexagon

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The first hexagon identity for the associativity constraints of an invertible invariant
series `Φ` and the braiding morphisms of an invariant tensor `t` holds for the modules `V`, `W`,
`Z` if and only if the two sides of `Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂`, with
`R = exp(ℏ t / 2)`, act in the same way on `V ⊗ (W ⊗ Z)`. -/
theorem hexagon_forward_iff {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (X Y Z : TopologicallyFreeLieModule k g) :
    FormalHom.comp
        (FormalHom.comp (assocSeries Φ Y Z X) (braidSeries t X (tensorObj Y Z)))
        (assocSeries Φ X Y Z) =
      FormalHom.comp
        (FormalHom.comp (FormalHom.lTensor Y.V (braidSeries t X Z)) (assocSeries Φ Y X Z))
        (FormalHom.rTensor Z.V (braidSeries t X Y)) ↔
    actSeries₃ X Y Z
        (PowerSeries.map
            (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
          PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ) =
      actSeries₃ X Y Z
        (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
          PowerSeries.map
            (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t)) := by
  have hP : (TensorProduct.assoc k Y.V Z.V X.V).toLinearMap ∘ₗ
      (TensorProduct.comm k X.V (Y.V ⊗[k] Z.V)).toLinearMap =
      (TensorProduct.comm k X.V Z.V).toLinearMap.lTensor Y.V ∘ₗ
        (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap := by
    apply TensorProduct.ext_threefold'
    intro u v w
    simp
  have hL : FormalHom.comp
        (FormalHom.comp (assocSeries Φ Y Z X) (braidSeries t X (tensorObj Y Z)))
        (assocSeries Φ X Y Z) =
      FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k X.V Z.V).toLinearMap.lTensor Y.V ∘ₗ
          (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap))
        (FormalHom.comp
          (FormalHom.ofSeries (actSeries₃ X Y Z
            (PowerSeries.map
                (tensorPowerMap k g
                  (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
              PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ)))
          (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)) := by
    rw [assocSeries_of_isUnit h₁ h₂, assocSeries_of_isUnit h₁ h₂, braidSeries_tensorObj_right ht,
      map_mul, map_mul, FormalHom.ofSeries_mul, FormalHom.ofSeries_mul]
    change FormalHom.comp
        (FormalHom.comp
          (FormalHom.comp (FormalHom.ofSeries (actSeries₃ Y Z X Φ))
            (FormalHom.const (TensorProduct.assoc k Y.V Z.V X.V).toLinearMap))
          (FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V (Y.V ⊗[k] Z.V)).toLinearMap)
            (FormalHom.ofSeries (actSeries₃ X Y Z
              (PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t))))))
        (FormalHom.comp (FormalHom.ofSeries (actSeries₃ X Y Z Φ))
          (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)) = _
    simp only [FormalHom.comp_assoc]
    conv_rhs => rw [← FormalHom.comp_assoc, cycle_comp_actSeries₃_map, FormalHom.comp_assoc]
    rw [← FormalHom.comp_assoc (FormalHom.const _) (FormalHom.const _), FormalHom.const_comp_const,
      hP]
  have hR : FormalHom.comp
        (FormalHom.comp (FormalHom.lTensor Y.V (braidSeries t X Z)) (assocSeries Φ Y X Z))
        (FormalHom.rTensor Z.V (braidSeries t X Y)) =
      FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k X.V Z.V).toLinearMap.lTensor Y.V ∘ₗ
          (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap))
        (FormalHom.comp
          (FormalHom.ofSeries (actSeries₃ X Y Z
            (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
              PowerSeries.map
                (tensorPowerMap k g
                  (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
              PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t))))
          (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)) := by
    rw [assocSeries_of_isUnit h₁ h₂, map_mul, map_mul, FormalHom.ofSeries_mul,
      FormalHom.ofSeries_mul, map_legs_expHalf, map_legs_expHalf]
    simp only [FormalHom.comp_assoc]
    rw [assoc_comp_rTensor_braidSeries ht,
      ← FormalHom.comp_assoc (FormalHom.ofSeries _) (FormalHom.const _),
      ← leftComm_comp_actSeries₃_map, FormalHom.comp_assoc,
      ← FormalHom.comp_assoc (FormalHom.lTensor _ _) (FormalHom.const _),
      lTensor_braidSeries_comp_leftComm ht, FormalHom.comp_assoc]
    rfl
  have hinj : Function.Injective ((TensorProduct.comm k X.V Z.V).toLinearMap.lTensor Y.V ∘ₗ
      (TensorProduct.leftComm k X.V Y.V Z.V).toLinearMap) := by
    rw [← hP]
    exact (TensorProduct.assoc k Y.V Z.V X.V).injective.comp
      (TensorProduct.comm k X.V (Y.V ⊗[k] Z.V)).injective
  rw [hL, hR, FormalHom.const_comp_comp_const_inj hinj
    (TensorProduct.assoc k X.V Y.V Z.V).surjective, FormalHom.ofSeries_injective.eq_iff]

/-- The second hexagon identity for the associativity constraints of an invariant series `Φ`
with inverse `Ψ` and the braiding morphisms of an invariant tensor `t` holds for the modules `V`,
`W`, `Z` if and only if the two sides of `Ψ^{312} · (Δ ⊗ id)(R) · Ψ = R₁₃ · Ψ^{132} · R₂₃`, with
`R = exp(ℏ t / 2)`, act in the same way on `V ⊗ (W ⊗ Z)`. -/
theorem hexagon_reverse_iff {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    {Φ Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hΦΨ : Φ * Ψ = 1) (hΨΦ : Ψ * Φ = 1) (X Y Z : TopologicallyFreeLieModule k g) :
    FormalHom.comp
        (FormalHom.comp (assocInvSeries Φ Z X Y) (braidSeries t (tensorObj X Y) Z))
        (assocInvSeries Φ X Y Z) =
      FormalHom.comp
        (FormalHom.comp (FormalHom.rTensor Y.V (braidSeries t X Z)) (assocInvSeries Φ X Z Y))
        (FormalHom.lTensor X.V (braidSeries t Y Z)) ↔
    actSeries₃ X Y Z
        (PowerSeries.map
            (tensorPowerMap k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ *
          PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) * Ψ) =
      actSeries₃ X Y Z
        (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
          PowerSeries.map
            (tensorPowerMap k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom Ψ *
          PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t)) := by
  have hQ : (TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).toLinearMap ∘ₗ
      (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap =
      (TensorProduct.leftComm k X.V Z.V Y.V).toLinearMap ∘ₗ
        (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V := by
    apply TensorProduct.ext_threefold'
    intro u v w
    simp
  have hK : ((TensorProduct.comm k X.V Z.V).toLinearMap.rTensor Y.V ∘ₗ
        (TensorProduct.assoc k X.V Z.V Y.V).symm.toLinearMap) ∘ₗ
        (TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V =
      (TensorProduct.assoc k Z.V X.V Y.V).symm.toLinearMap ∘ₗ
        ((TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).toLinearMap ∘ₗ
          (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap) := by
    apply TensorProduct.ext_threefold'
    intro u v w
    simp
  have hL : FormalHom.comp
        (FormalHom.comp (assocInvSeries Φ Z X Y) (braidSeries t (tensorObj X Y) Z))
        (assocInvSeries Φ X Y Z) =
      FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k Z.V X.V Y.V).symm.toLinearMap ∘ₗ
          ((TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).toLinearMap ∘ₗ
            (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap)))
        (FormalHom.ofSeries (actSeries₃ X Y Z
          (PowerSeries.map
              (tensorPowerMap k g
                (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ *
            PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) * Ψ))) := by
    rw [assocInvSeries_of_mul_eq_one h₂ hΦΨ hΨΦ, assocInvSeries_of_mul_eq_one h₂ hΦΨ hΨΦ,
      map_mul, map_mul, FormalHom.ofSeries_mul, FormalHom.ofSeries_mul]
    have key : ∀ B : ℕ → ((X.V ⊗[k] Y.V) ⊗[k] Z.V →ₗ[k] Z.V ⊗[k] (X.V ⊗[k] Y.V)),
        FormalHom.comp B
            (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap) =
          FormalHom.comp
            (FormalHom.const ((TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).toLinearMap ∘ₗ
              (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap))
            (FormalHom.ofSeries (actSeries₃ X Y Z
              (PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t)))) →
        FormalHom.comp
            (FormalHom.comp
              (FormalHom.comp
                (FormalHom.const (TensorProduct.assoc k Z.V X.V Y.V).symm.toLinearMap)
                (FormalHom.ofSeries (actSeries₃ Z X Y Ψ))) B)
            (FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap)
              (FormalHom.ofSeries (actSeries₃ X Y Z Ψ))) =
          FormalHom.comp
            (FormalHom.const ((TensorProduct.assoc k Z.V X.V Y.V).symm.toLinearMap ∘ₗ
              ((TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).toLinearMap ∘ₗ
                (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap)))
            (FormalHom.comp
              (FormalHom.comp
                (FormalHom.ofSeries (actSeries₃ X Y Z
                  (PowerSeries.map
                    (tensorPowerMap k g
                      (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ)))
                (FormalHom.ofSeries (actSeries₃ X Y Z
                  (PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t)))))
              (FormalHom.ofSeries (actSeries₃ X Y Z Ψ))) := by
      intro B hB
      simp only [FormalHom.comp_assoc]
      rw [← FormalHom.comp_assoc B, hB, hQ, FormalHom.comp_assoc,
        ← FormalHom.comp_assoc (FormalHom.ofSeries _) (FormalHom.const _),
        ← cycle'_comp_actSeries₃_map, FormalHom.comp_assoc,
        ← FormalHom.comp_assoc (FormalHom.const _) (FormalHom.const _), FormalHom.const_comp_const]
    exact key _ (braidSeries_tensorObj_left_comp_assoc_symm ht X Y Z)
  have h₁₃ : FormalHom.comp
        (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V))
        (FormalHom.ofSeries (actSeries₃ X Y Z (PowerSeries.halfExp k (legPair k g 3 0 2 t)))) =
      FormalHom.comp
        (FormalHom.ofSeries (actSeries₃ X Z Y (PowerSeries.halfExp k (legPair k g 3 0 1 t))))
        (FormalHom.const ((TensorProduct.comm k Y.V Z.V).toLinearMap.lTensor X.V)) := by
    have h' := lTensor_comm_comp_actSeries₃ X Y Z (PowerSeries.halfExp k (legPair k g 3 0 2 t))
    rw [PowerSeries.map_halfExp, legs_apply_legPair] at h'
    exact h'
  have hR : FormalHom.comp
        (FormalHom.comp (FormalHom.rTensor Y.V (braidSeries t X Z)) (assocInvSeries Φ X Z Y))
        (FormalHom.lTensor X.V (braidSeries t Y Z)) =
      FormalHom.comp
        (FormalHom.const ((TensorProduct.assoc k Z.V X.V Y.V).symm.toLinearMap ∘ₗ
          ((TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).toLinearMap ∘ₗ
            (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap)))
        (FormalHom.ofSeries (actSeries₃ X Y Z
          (PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
            PowerSeries.map
              (tensorPowerMap k g
                (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom Ψ *
            PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t)))) := by
    rw [assocInvSeries_of_mul_eq_one h₂ hΦΨ hΨΦ, lTensor_braidSeries ht, map_mul, map_mul,
      FormalHom.ofSeries_mul, FormalHom.ofSeries_mul, map_legs_expHalf, map_legs_expHalf]
    simp only [FormalHom.comp_assoc]
    rw [← FormalHom.comp_assoc (FormalHom.rTensor _ _) (FormalHom.const _),
      rTensor_braidSeries_comp_assoc_symm ht, FormalHom.comp_assoc,
      ← FormalHom.comp_assoc (FormalHom.ofSeries (actSeries₃ X Z Y Ψ)) (FormalHom.const _),
      ← lTensor_comm_comp_actSeries₃_map, FormalHom.comp_assoc,
      ← FormalHom.comp_assoc (FormalHom.ofSeries _) (FormalHom.const _), ← h₁₃,
      FormalHom.comp_assoc, ← FormalHom.comp_assoc (FormalHom.const _) (FormalHom.const _),
      FormalHom.const_comp_const, hK]
    rfl
  have hinj : Function.Injective ((TensorProduct.assoc k Z.V X.V Y.V).symm.toLinearMap ∘ₗ
      ((TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).toLinearMap ∘ₗ
        (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap)) :=
    (TensorProduct.assoc k Z.V X.V Y.V).symm.injective.comp
      ((TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V).injective.comp
        (TensorProduct.assoc k X.V Y.V Z.V).symm.injective)
  rw [hL, hR, FormalHom.const_comp_inj hinj, FormalHom.ofSeries_injective.eq_iff]

end Hexagon

end TopologicallyFreeLieModule
