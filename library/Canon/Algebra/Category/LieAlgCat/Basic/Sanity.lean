import Canon.Algebra.Category.LieAlgCat.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Trace

open CategoryTheory

universe v u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgCatExample

/-- `gl_2(ℚ) = End_ℚ(ℚ²)` with the commutator bracket `[X, Y] = XY - YX`. -/
abbrev gl2Rat : LieAlgCat.{0} ℚ := LieAlgCat.of ℚ (Module.End ℚ (Fin 2 → ℚ))

/-- The abelian Lie algebra `ℚ` (bracket `ab - ba = 0`). -/
abbrev ratLie : LieAlgCat.{0} ℚ := LieAlgCat.of ℚ ℚ

/-- `ℚ × ℚ` as an abelian Lie algebra over the ring `ℚ × ℚ`. -/
abbrev ratProdLie : LieAlgCat.{0} (ℚ × ℚ) := LieAlgCat.of (ℚ × ℚ) (ℚ × ℚ)

/-- `E₁₂ ∈ gl_2(ℚ)`, `(x, y) ↦ (y, 0)`. -/
def e12 : Module.End ℚ (Fin 2 → ℚ) := LinearMap.single ℚ (fun _ => ℚ) 0 ∘ₗ LinearMap.proj 1

/-- `E₂₁ ∈ gl_2(ℚ)`, `(x, y) ↦ (0, x)`. -/
def e21 : Module.End ℚ (Fin 2 → ℚ) := LinearMap.single ℚ (fun _ => ℚ) 1 ∘ₗ LinearMap.proj 0

/-- `[E₁₂, E₂₁] = E₁₁ - E₂₂` sends `(1, 0)` to `(1, 0)`. -/
theorem lie_e12_e21_apply :
    (⁅e12, e21⁆ : Module.End ℚ (Fin 2 → ℚ)) (Pi.single 0 1) 0 = 1 := by
  simp [Ring.lie_def, e12, e21]

/-- The `ℚ`-linear map `X ↦ 2X` of `gl_2(ℚ)` is not a morphism of `LieAlg_ℚ`:
`2[X, Y] ≠ [2X, 2Y] = 4[X, Y]` at `X = E₁₂`, `Y = E₂₁`.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem not_exists_hom_gl2Rat_two_smul :
    ¬ ∃ f : gl2Rat ⟶ gl2Rat, ∀ x : Module.End ℚ (Fin 2 → ℚ), f x = (2 : ℚ) • x := by
  rintro ⟨f, hf⟩
  have H : (2 : ℚ) • ⁅e12, e21⁆ = (4 : ℚ) • (⁅e12, e21⁆ : Module.End ℚ (Fin 2 → ℚ)) :=
    calc (2 : ℚ) • ⁅e12, e21⁆ = f.hom ⁅e12, e21⁆ := (hf _).symm
      _ = ⁅f.hom e12, f.hom e21⁆ := f.hom.map_lie e12 e21
      _ = ⁅(2 : ℚ) • e12, (2 : ℚ) • e21⁆ := by rw [← hf e12, ← hf e21]
      _ = (4 : ℚ) • ⁅e12, e21⁆ := by
        rw [Ring.lie_def, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, smul_sub]
        norm_num
  have h0 := congrArg (fun g : Module.End ℚ (Fin 2 → ℚ) => g (Pi.single 0 1) 0) H
  simp only [LinearMap.smul_apply, Pi.smul_apply, lie_e12_e21_apply, smul_eq_mul] at h0
  norm_num at h0

/-- The trace `gl_2(ℚ) → ℚ` is a morphism of `LieAlg_ℚ` to the abelian Lie algebra `ℚ`, since
`tr(XY - YX) = 0`.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem exists_hom_gl2Rat_trace :
    ∃ f : gl2Rat ⟶ ratLie, ∀ x : Module.End ℚ (Fin 2 → ℚ), f x = LinearMap.trace ℚ _ x :=
  ⟨LieAlgCat.ofHom
    { LinearMap.trace ℚ (Fin 2 → ℚ) with
      map_lie' := fun {x y} => by
        change LinearMap.trace ℚ _ (x * y - y * x) = _
        rw [map_sub, LinearMap.trace_mul_comm, sub_self, Ring.lie_def, mul_comm, sub_self] },
    fun _ => rfl⟩

/-- The trace `gl_2(ℚ) → ℚ` as a morphism of `LieAlg_ℚ` (`tr(XY - YX) = 0`).
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
noncomputable def gl2RatTrace : LieAlgCat.Hom gl2Rat ratLie :=
  ⟨{ LinearMap.trace ℚ (Fin 2 → ℚ) with
      map_lie' := fun {x y} => by
        change LinearMap.trace ℚ _ (x * y - y * x) = _
        rw [map_sub, LinearMap.trace_mul_comm, sub_self, Ring.lie_def, mul_comm, sub_self] }⟩

/-- The coordinate swap of `ℚ × ℚ`, additive and bracket-preserving (the bracket is zero), is not a
morphism of `LieAlg_{ℚ × ℚ}`: it is not `ℚ × ℚ`-linear.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem not_exists_hom_ratProdLie_swap :
    ¬ ∃ f : ratProdLie ⟶ ratProdLie, ∀ x : ℚ × ℚ, f x = x.swap := by
  rintro ⟨f, hf⟩
  have h := map_smul f.hom ((1, 0) : ℚ × ℚ) ((1, 1) : ℚ × ℚ)
  have h1 : f.hom (((1, 0) : ℚ × ℚ) • ((1, 1) : ℚ × ℚ)) = ((0, 1) : ℚ × ℚ) := by
    rw [show ((1, 0) : ℚ × ℚ) • ((1, 1) : ℚ × ℚ) = (1, 0) by ext <;> simp]
    exact hf (1, 0)
  rw [h1, show f.hom ((1, 1) : ℚ × ℚ) = (1, 1) from hf (1, 1)] at h
  have := congrArg Prod.fst h
  simp at this

/-- The zero Lie algebra is terminal in `LieAlg_k`: every object has exactly one morphism to it.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem nonempty_unique_hom_punit {R : Type u} [CommRing R] (A : LieAlgCat.{v} R) :
    Nonempty (Unique (A ⟶ LieAlgCat.of R PUnit.{v + 1})) :=
  ⟨{ default := ConcreteCategory.ofHom (C := LieAlgCat R) 0
     uniq := fun _ => LieAlgCat.hom_ext (LieHom.ext fun _ => Subsingleton.elim _ _) }⟩

/-- The product `gl_2(ℚ) × ℚ` in `LieAlg_ℚ` (`ℚ` the target of the trace `gl2RatTrace`): its two
projections send a pair to its first and its second coordinate.
Catalogue: nt-not-categories-of-linear-algebraic-groups-and-lie-algebras-over. -/
theorem prodFan_fst_snd_apply (x : Module.End ℚ (Fin 2 → ℚ) × ℚ) :
    (LieAlgCat.binaryProductFan gl2Rat ratLie).fst x = x.1 ∧
      (LieAlgCat.binaryProductFan gl2Rat ratLie).snd x = x.2 :=
  ⟨rfl, rfl⟩

end LieAlgCatExample
