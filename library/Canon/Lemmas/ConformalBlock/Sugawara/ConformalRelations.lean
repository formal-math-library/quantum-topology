/-
Vector fields acting on conformal blocks.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.Coinvariants
import Canon.Lemmas.ConformalBlock.Sugawara.VectorFields

/-!
# Vector fields acting on conformal blocks

Let a tuple `c` of Laurent vector fields map the expansions of the functions holomorphic off the
marked points to themselves, as the expansions of a meromorphic vector field do.  The sum over the
points of the operators of the `c i` then preserves the relations of conformal blocks, and two
such sums commute up to the one of the bracket and a number.  This is the algebraic core of the
projectively flat connection on conformal blocks.

## Main definitions

* `CFT.tupleOperator`: the sum over the points of operators on the factors.

## Main results

* `CFT.tupleOperator_mem_tupleRelations`.
* `CFT.tupleOperator_mem_conformalRelations`.
* `CFT.tupleOperator_seriesOperator_commutator`.
-/

open scoped TensorProduct Manifold ContDiff
open Function LieAlgebra Submodule

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CFT

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {ι : Type*} [DecidableEq ι] [Fintype ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]

variable (H) in
/-- Operators on the factors, summed over the factors. -/
def tupleOperator : (∀ i, Module.End ℂ (H i)) →ₗ[ℂ] Module.End ℂ (⨂[ℂ] i, H i) :=
  ∑ i, (factorMap H i).comp (LinearMap.proj i)

/-- The sum over the factors as a formula. -/
theorem tupleOperator_apply (D : ∀ i, Module.End ℂ (H i)) :
    tupleOperator H D = ∑ i, factorMap H i (D i) := by
  simp [tupleOperator]

/-- Sums over the factors commute factor by factor. -/
theorem tupleOperator_commutator (A B : ∀ i, Module.End ℂ (H i)) :
    tupleOperator H A * tupleOperator H B - tupleOperator H B * tupleOperator H A =
      tupleOperator H (A * B - B * A) := by
  simp only [tupleOperator_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => factorMap H i (B i) * factorMap H j (A j)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
    (fun j _ hj => by rw [factorMap_commute hj.symm, sub_self])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp [factorMap_mul]

/-- A tuple of loops acts as a sum over the factors. -/
theorem tupleOperator_loop (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i))
    (c : ι → LaurentSeries ℂ) (x : g) :
    tupleOperator H (fun i => (ρ i).toLieHom (AffineLaurent.loop hκ hκs (c i ⊗ₜ x))) =
      tupleAction ρ c x := by
  rw [tupleOperator_apply, tupleAction_apply]
  rfl

/-- Operators acting on loops through maps of series which preserve a space of tuples preserve
its relations. -/
theorem tupleOperator_mem_tupleRelations (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i))
    {E : Submodule ℂ (ι → LaurentSeries ℂ)} {D : ∀ i, Module.End ℂ (H i)}
    {δ : ι → LaurentSeries ℂ → LaurentSeries ℂ} (hE : ∀ f ∈ E, (fun i => δ i (f i)) ∈ E)
    (hD : ∀ i (f : LaurentSeries ℂ) (x : g),
      D i * (ρ i).toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x)) -
        (ρ i).toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x)) * D i =
      (ρ i).toLieHom (AffineLaurent.loop hκ hκs (δ i f ⊗ₜ x)))
    {w : ⨂[ℂ] i, H i} (hw : w ∈ tupleRelations ρ E) :
    tupleOperator H D w ∈ tupleRelations ρ E := by
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨f, hf, x, v, rfl⟩ := hw
    have hc : tupleOperator H D * tupleAction ρ f x - tupleAction ρ f x * tupleOperator H D =
        tupleAction ρ (fun i => δ i (f i)) x := by
      rw [← tupleOperator_loop, tupleOperator_commutator, ← tupleOperator_loop]
      exact congrArg _ (funext fun i => hD i (f i) x)
    rw [← Module.End.mul_apply, sub_eq_iff_eq_add.1 hc, LinearMap.add_apply, Module.End.mul_apply]
    exact add_mem (subset_span ⟨_, hE f hf, x, v, rfl⟩) (subset_span ⟨f, hf, x, _, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact smul_mem _ r ha

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The relations of conformal blocks are those of the expansions of the global functions. -/
theorem conformalRelations_eq_tupleRelations (P : InsertionData X ι)
    (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i)) :
    conformalRelations P ρ = tupleRelations ρ P.expansions := by
  refine congrArg _ (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨x, f, c, v, hf, hc, rfl⟩
    exact ⟨c, ⟨f, hf, hc⟩, x, v, by rw [tupleAction_apply, LinearMap.sum_apply]; rfl⟩
  · rintro ⟨c, ⟨f, hf, hc⟩, x, v, rfl⟩
    exact ⟨x, f, c, v, hf, hc, by rw [tupleAction_apply, LinearMap.sum_apply]; rfl⟩

/-- **Vector fields act on conformal blocks.**  A tuple of series which maps the expansions of the
global functions to themselves as vector fields preserves the relations of conformal blocks. -/
theorem tupleOperator_mem_conformalRelations (P : InsertionData X ι)
    (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i))
    (hρ : ∀ i, AffineLaurent.IsSmoothModule (ρ i))
    {L : ∀ i, ℤ → Module.End ℂ (H i)} (hL : ∀ i, ∀ v, ∃ N : ℤ, ∀ n, N < n → L i n v = 0)
    (hloop : ∀ i n (f : LaurentSeries ℂ) (x : g),
      L i n * (ρ i).toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x)) -
        (ρ i).toLieHom (AffineLaurent.loop hκ hκs (f ⊗ₜ x)) * L i n =
      -(ρ i).toLieHom (AffineLaurent.loop hκ hκs
        ((HahnSeries.single n (1 : ℂ) * LaurentSeries.eulerDerivation ℂ f) ⊗ₜ x)))
    {c : ι → LaurentSeries ℂ}
    (hc : ∀ f ∈ P.expansions,
      (fun i => c i * LaurentSeries.eulerDerivation ℂ (f i)) ∈ P.expansions)
    {w : ⨂[ℂ] i, H i} (hw : w ∈ conformalRelations P ρ) :
    tupleOperator H (fun i => LaurentSeries.seriesOperator (hL i) (c i)) w ∈
      conformalRelations P ρ := by
  rw [conformalRelations_eq_tupleRelations] at hw ⊢
  refine tupleOperator_mem_tupleRelations ρ
    (δ := fun i f => (-1 : ℂ) • (c i * LaurentSeries.eulerDerivation ℂ f))
    (fun f hf => P.expansions.smul_mem (-1) (hc f hf)) (fun i f x => ?_) hw
  rw [AffineLaurent.seriesOperator_commutator_loop (ρ i) (hρ i) (hL i) (hloop i),
    ← TensorProduct.smul_tmul', map_smul, map_smul, neg_one_smul]

/-- **Two vector fields on the blocks commute up to their bracket and a number.** -/
theorem tupleOperator_seriesOperator_commutator
    {L : ∀ i, ℤ → Module.End ℂ (H i)} (hL : ∀ i, ∀ v, ∃ N : ℤ, ∀ n, N < n → L i n v = 0)
    {z : ℂ} (hvir : ∀ i m n, L i m * L i n - L i n * L i m =
      ((m - n : ℤ) : ℂ) • L i (m + n) +
        (if m + n = 0 then z / 12 * ((m ^ 3 - m : ℤ) : ℂ) else 0) • 1)
    (c d : ι → LaurentSeries ℂ) :
    tupleOperator H (fun i => LaurentSeries.seriesOperator (hL i) (c i)) *
          tupleOperator H (fun i => LaurentSeries.seriesOperator (hL i) (d i)) -
        tupleOperator H (fun i => LaurentSeries.seriesOperator (hL i) (d i)) *
          tupleOperator H (fun i => LaurentSeries.seriesOperator (hL i) (c i)) =
      tupleOperator H (fun i => LaurentSeries.seriesOperator (hL i)
          (LaurentSeries.witt (c i) (d i))) +
        (z / 12 * ∑ i, LaurentSeries.virasoroForm (c i) (d i)) • 1 := by
  rw [tupleOperator_commutator, Finset.mul_sum, Finset.sum_smul, tupleOperator_apply,
    tupleOperator_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((fun i => LaurentSeries.seriesOperator (hL i) (c i)) *
      (fun i => LaurentSeries.seriesOperator (hL i) (d i)) -
      (fun i => LaurentSeries.seriesOperator (hL i) (d i)) *
      (fun i => LaurentSeries.seriesOperator (hL i) (c i))) i = _ from
    LaurentSeries.seriesOperator_commutator (hL i) (hvir i) (c i) (d i), map_add, map_smul,
    factorMap_one]

end CFT
