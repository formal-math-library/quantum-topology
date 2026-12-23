/-
Sheet numbers of maps lifted by potentials.
-/
import Canon.Lemmas.Covering.TransportLifts
import Canon.Lemmas.DiscEmbedding.SheetCount

/-!
# Sheet numbers from potentials

For the covering of a path transport and lifts given by potentials, the sheet of a common point
is the quotient of the two potentials, so a sheet number is a sum of signs over common points
with a given quotient.

## Main results

* `DiscEmbedding.sheetNumber_mk_potential`
-/

open scoped Manifold
open Manifold

noncomputable section

namespace DiscEmbedding

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {G : Type*} [Group G] {τ : PathTransport N G}
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {f : A → N} {g : B → N} {ℓ : A → G} {ℓ' : B → G}

omit [FiniteDimensional ℝ EN] in
open scoped Classical in
/-- **The sheet of a common point is the quotient of the potentials.** -/
theorem sheetNumber_mk_potential (x : G) :
    sheetNumber oA oB oN f g (fun a => (⟨f a, ℓ a⟩ : τ.Cover)) (fun b => ⟨g b, ℓ' b⟩) x =
      ∑ᶠ q : A × B,
        if ℓ q.1 * (ℓ' q.2)⁻¹ = x then intersectionSign oA oB oN f g q.1 q.2 else 0 := by
  refine finsum_congr fun q => ?_
  by_cases h : f q.1 = g q.2
  · exact if_congr (PathTransport.Cover.mk_eq_smul_mk_iff.trans
      ((and_iff_right h).trans mul_inv_eq_iff_eq_mul.symm)) rfl rfl
  · simp [intersectionSign_of_ne h]

end DiscEmbedding
