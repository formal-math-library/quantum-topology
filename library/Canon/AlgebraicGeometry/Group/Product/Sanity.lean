import Canon.AlgebraicGeometry.Group.Product
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

universe v u

namespace CategoryTheory.GrpObj

open Limits MonoidalCategory CartesianMonoidalCategory MonObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (X : C) [GrpObj X] [IsCommMonObj X]

/-- AHS's example `μ_23(a₁, a₂, a₃) = a₂ a₃`: on `X^3`, `μ_{1,2}` multiplies the second and third
factors. -/
theorem piMul_pair_fin3 [HasProduct fun _ : Fin 3 => X] :
    piMul X ({1, 2} : Finset (Fin 3)) =
      lift (Pi.π (fun _ : Fin 3 => X) 1) (Pi.π (fun _ : Fin 3 => X) 2) ≫ μ := by
  rw [piMul, Finset.prod_pair (by decide)]
  rfl

/-- The iterated multiplication over a single index is the projection onto that factor:
`μ_{j} = π_j`. -/
theorem piMul_singleton {I : Type*} [HasProduct fun _ : I => X] (j : I) :
    piMul X ({j} : Finset I) = Pi.π (fun _ : I => X) j := by
  rw [piMul, Finset.prod_singleton]

/-- The iterated multiplication over the empty set is the identity section composed with the
structure map: `μ_∅ = 0 ∘ π`, i.e. `toUnit ≫ η`. -/
theorem piMul_empty_eq_toUnit_comp_one {I : Type*} [HasProduct fun _ : I => X] :
    piMul X (∅ : Finset I) = toUnit (∏ᶜ fun _ : I => X) ≫ η[X] := by
  rw [piMul, Finset.prod_empty, Hom.one_def]

/-- Agreement with the source's definition: `μ_J` is `π_J : X^I ⟶ X^J` followed by the
multiplication of all factors of `X^J`. -/
theorem piMul_eq_proj_comp_piMul_univ {I : Type*} [HasProduct fun _ : I => X] (J : Finset I)
    [HasProduct fun _ : ↥(↑J : Set I) => X] :
    (Pi.map' Subtype.val fun _ => 𝟙 X) ≫ piMul X (Finset.univ : Finset ↥(↑J : Set I)) =
      piMul X J := by
  let φ : ((∏ᶜ fun _ : ↥(↑J : Set I) => X) ⟶ X) →* ((∏ᶜ fun _ : I => X) ⟶ X) :=
    { toFun g := (Pi.map' Subtype.val fun _ => 𝟙 X) ≫ g
      map_one' := comp_one _
      map_mul' g h := comp_mul _ g h }
  change φ (∏ j : ↥(↑J : Set I), Pi.π _ j) = _
  rw [map_prod]
  simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Pi.map'_comp_π, Category.comp_id]
  exact Finset.prod_coe_sort J fun j => Pi.π (fun _ : I => X) j

/-- AHS's example `μ̂_23(a₁, a₂, a₃) = (a₂ a₃, a₁)`: on `X^3`, the first component of `μ̂_{1,2}`
multiplies the second and third factors and the second component keeps the first factor. -/
theorem piMulHat_pair_fin3 [HasProduct fun _ : Fin 3 => X]
    [HasProduct fun _ : ↥(↑({1, 2} : Finset (Fin 3)) : Set (Fin 3))ᶜ => X] :
    piMulHat X ({1, 2} : Finset (Fin 3)) ≫ fst _ _ =
        lift (Pi.π (fun _ : Fin 3 => X) 1) (Pi.π (fun _ : Fin 3 => X) 2) ≫ μ ∧
      piMulHat X ({1, 2} : Finset (Fin 3)) ≫ snd _ _ ≫ Pi.π _ ⟨0, by decide⟩ =
        Pi.π (fun _ : Fin 3 => X) 0 := by
  refine ⟨?_, ?_⟩
  · rw [piMulHat, lift_fst, piMul_pair_fin3]
  · rw [piMulHat, lift_snd_assoc, Pi.map'_comp_π, Category.comp_id]

/-- The empty case: `μ̂_∅ = (0 ∘ π, id)` — the first component is the unit and the second keeps
every factor. -/
theorem piMulHat_empty {I : Type*} [HasProduct fun _ : I => X]
    [HasProduct fun _ : ↥(↑(∅ : Finset I) : Set I)ᶜ => X] (i : I) :
    piMulHat X (∅ : Finset I) ≫ fst _ _ = toUnit (∏ᶜ fun _ : I => X) ≫ η[X] ∧
      piMulHat X (∅ : Finset I) ≫ snd _ _ ≫ Pi.π _ ⟨i, by simp⟩ = Pi.π (fun _ : I => X) i := by
  refine ⟨?_, ?_⟩
  · rw [piMulHat, lift_fst, piMul_empty_eq_toUnit_comp_one]
  · rw [piMulHat, lift_snd_assoc, Pi.map'_comp_π, Category.comp_id]

end CategoryTheory.GrpObj
