import Canon.AlgebraicGeometry.Group.Reductive.RootDatum
import Mathlib.Algebra.Ring.Int.Field

open TensorProduct

noncomputable section

namespace RootDatumWidening.DiscriminantOverRing

/-- The multiplication pairing `ℤ × ℤ → ℤ` is perfect.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.10, pdf p. 20.
Catalogue: nt-def-discriminant-of-a-reductive-group-root-system. -/
scoped instance mulPerfPairInt : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
  bijective_right := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩

/-- The roots `±2` of `SL₂` in `X^*(T) = ℤ`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.10, pdf p. 20.
Catalogue: nt-def-discriminant-of-a-reductive-group-root-system. -/
def sl2Root : Fin 2 ↪ ℤ :=
  ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The coroots `±1` of `SL₂` in `X_*(T) = ℤ`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.10, pdf p. 20.
Catalogue: nt-def-discriminant-of-a-reductive-group-root-system. -/
def sl2Coroot : Fin 2 ↪ ℤ :=
  ⟨![1, -1], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The roots of `SL₂` as a vector.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.10, pdf p. 20.
Catalogue: nt-def-discriminant-of-a-reductive-group-root-system. -/
@[simp] lemma sl2Root_apply (i : Fin 2) : sl2Root i = ![2, -2] i := rfl

/-- The coroots of `SL₂` as a vector.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.10, pdf p. 20.
Catalogue: nt-def-discriminant-of-a-reductive-group-root-system. -/
@[simp] lemma sl2Coroot_apply (i : Fin 2) : sl2Coroot i = ![1, -1] i := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.10, pdf p. 20.
Catalogue: nt-def-discriminant-of-a-reductive-group-root-system. -/
def sl2 : RootPairing (Fin 2) ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := sl2Root
  coroot := sl2Coroot
  root_coroot_two i := by fin_cases i <;> norm_num
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]

/-- The probe: over the ring `ℤ`, which is not a field (the source's `k` is a field), the
discriminant of `SL₂` is defined and takes at the coroot `α^∨ = 1` the value
`D_G(α^∨) = ⟨2, 1⟩ · ⟨-2, 1⟩ = -4`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.10, pdf p. 20.
Catalogue: nt-def-discriminant-of-a-reductive-group-root-system. -/
theorem discriminant_sl2_int :
    ¬ IsField ℤ ∧
      SymmetricAlgebra.lift (Module.Dual.baseChange ℤ (sl2.toLinearMap.flip 1))
        (sl2.discriminant ℤ) = -4 := by
  refine ⟨Int.not_isField, ?_⟩
  norm_num [RootPairing.discriminant, map_prod, SymmetricAlgebra.lift_ι_apply, Fin.prod_univ_two,
    sl2]

/-- The printed case given back: over the field `ℚ` the discriminant of `SL₂` takes the same value
`-4` at `α^∨`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.10, pdf p. 20.
Catalogue: nt-def-discriminant-of-a-reductive-group-root-system. -/
theorem discriminant_sl2_rat :
    IsField ℚ ∧
      SymmetricAlgebra.lift (Module.Dual.baseChange ℚ (sl2.toLinearMap.flip 1))
        (sl2.discriminant ℚ) = -4 := by
  refine ⟨Semifield.toIsField ℚ, ?_⟩
  norm_num [RootPairing.discriminant, map_prod, SymmetricAlgebra.lift_ι_apply, Fin.prod_univ_two,
    sl2]

end RootDatumWidening.DiscriminantOverRing
