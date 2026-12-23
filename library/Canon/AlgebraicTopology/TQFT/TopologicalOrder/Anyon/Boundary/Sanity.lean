import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon.Boundary
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon.Sanity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Contractible

universe v u u₂ v₂ u₃

noncomputable section

namespace CategoryTheory

open MonoidalCategory Limits MonoidalCategory.MonoidalLeftAction

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- A localization on the zero-dimensional qudit `W = 0` forces `⊕_a Hom(a, X) = 0`: the
embeddings `τ_n` are injective. -/
theorem AnyonLocalization.subsingleton_of_zero [BraidedCategory C] {X : C}
    (L : AnyonLocalization X 0) : Subsingleton (∀ a : SimpleClass C, anyonSpace X a.1.out 1) := by
  have : Subsingleton (Matrix (Fin 1 → Fin 0) (Fin 1 → Fin 0) ℂ) :=
    ⟨fun a b => Matrix.ext fun i => ((i 0).elim0 : _)⟩
  have := (L.τ_injective 1).subsingleton
  have h1 : (1 : Module.End ℂ (∀ a : SimpleClass C, anyonSpace X a.1.out 1)) = 0 := by
    simpa only [OneMemClass.coe_one, ZeroMemClass.coe_zero] using congrArg Subtype.val
      (Subsingleton.elim (1 : Algebra.adjoin ℂ (Set.range (braidStatisticsTotal X 1))) 0)
  have key : ∀ v : (∀ a : SimpleClass C, anyonSpace X a.1.out 1), v = 0 := fun v => by
    simpa only [Module.End.one_apply, LinearMap.zero_apply] using
      congrArg (fun T : Module.End ℂ _ => T v) h1
  exact ⟨fun v w => (key v).trans (key w).symm⟩

/-- A localization intertwines `ρ_X` and `ρ_R` on every positive braid word `σ_{i₁} ⋯ σ_{iₖ}`:
`τ_n(ρ_X(σ_{i₁} ⋯ σ_{iₖ})) = R_{i₁} ⋯ R_{iₖ}`. -/
theorem AnyonLocalization.τ_braidStatisticsTotal_prod [BraidedCategory C] {X : C} {d : ℕ}
    (L : AnyonLocalization X d) (n : ℕ) (w : List (Fin (n - 1))) :
    L.τ n ⟨braidStatisticsTotal X n (w.map FreeGroup.of).prod,
        Algebra.subset_adjoin ⟨_, rfl⟩⟩ = (w.map (L.R.twoSiteAt n)).prod := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rw [← map_one (L.τ n)]
    exact congrArg (L.τ n) (Subtype.ext (braidStatisticsTotal_one X n))
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← L.τ_of n i, ← ih, ← map_mul]
    exact congrArg (L.τ n) (Subtype.ext (braidStatisticsTotal_mul X n _ _))

end MonoidalCategory

namespace BraidedCategory

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [Linear ℂ B]

/-- The zero object is never Lagrangian (a Lagrangian algebra is connected). -/
theorem not_isLagrangianAlgebra_of_isZero {A : B} [MonObj A] (hA : IsZero A) :
    ¬ IsLagrangianAlgebra A := fun h => by
  have : Subsingleton (𝟙_ B ⟶ A) := ⟨fun f g => hA.eq_of_tgt f g⟩
  have := h.finrank_unit
  rw [Module.finrank_zero_of_subsingleton] at this
  exact zero_ne_one this

/-- When `End(𝟙)` is one-dimensional, the vacuum `𝟙` (multiplication `λ_𝟙`) is commutative,
connected and separable, so it is Lagrangian iff `FPdim(𝟙)² = FPdim(B)` (i.e. `B` is trivial). -/
theorem isLagrangianAlgebra_unit_iff (h : Module.finrank ℂ (𝟙_ B ⟶ 𝟙_ B) = 1) :
    IsLagrangianAlgebra (𝟙_ B) ↔
      frobeniusPerronDim ℂ (𝟙_ B) ^ 2 = frobeniusPerronDimCat ℂ B := by
  refine ⟨fun hL => hL.frobeniusPerronDim_sq, fun hd => ⟨?_, h, ⟨(λ_ (𝟙_ B)).inv, ?_, ?_, ?_⟩, hd⟩⟩
  · simp only [MonObj.mul, braiding_tensorUnit_left, unitors_equal, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  · simp only [MonObj.mul, Iso.inv_hom_id]
  · simp only [MonObj.mul]; monoidal_coherence
  · simp only [MonObj.mul]; monoidal_coherence

end BraidedCategory

section Boundary

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- A gapped boundary is a nonzero condensate: its Lagrangian algebra is not the zero object. -/
theorem GappedBoundary.not_isZero [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (G : GappedBoundary C) : ¬ IsZero G.algebra :=
  fun h => BraidedCategory.not_isLagrangianAlgebra_of_isZero h G.isLagrangian

/-- Degenerate case: if every object of `Z(C)` is zero, `C` has no gapped boundary. -/
theorem GappedBoundary.isEmpty_of_isZero [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (h : ∀ Z : Center C, IsZero Z) : IsEmpty (GappedBoundary C) :=
  ⟨fun G => G.not_isZero (h G.algebra)⟩

end Boundary

end CategoryTheory

namespace CategoryTheory

open MonoidalCategory

namespace BraidedCategory

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  [Linear ℂ B]

/-- At the binders of `IsLagrangianAlgebra`: over infinitely many simple classes of nonzero
`FPdim`, the finsum `FPdim(B)` takes its conventional value `0`. -/
theorem frobeniusPerronDimCat_eq_zero_of_infinite [Infinite (SimpleClass B)]
    (hFP : ∀ X : SimpleClass B, frobeniusPerronDim ℂ X.1.out ≠ 0) :
    frobeniusPerronDimCat ℂ B = 0 := by
  unfold frobeniusPerronDimCat
  apply finsum_of_infinite_support
  convert Set.infinite_univ (α := SimpleClass B)
  ext X
  simp [hFP X]

/-- `IsLagrangianAlgebra` is wider than the source: over infinitely many simple classes of nonzero
`FPdim`, a Lagrangian algebra has the conventional `FPdim(A) = 0`. -/
theorem IsLagrangianAlgebra.frobeniusPerronDim_eq_zero_of_infinite {A : B} [MonObj A]
    (h : IsLagrangianAlgebra A) [Infinite (SimpleClass B)]
    (hFP : ∀ X : SimpleClass B, frobeniusPerronDim ℂ X.1.out ≠ 0) :
    frobeniusPerronDim ℂ A = 0 := by
  have h2 := h.frobeniusPerronDim_sq
  rw [frobeniusPerronDimCat_eq_zero_of_infinite hFP] at h2
  exact (pow_eq_zero_iff two_ne_zero).mp h2

end BraidedCategory

section BoundaryFinite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [Linear ℂ C] [MonoidalLinear ℂ C]

/-- The junk regime is unreachable: a gapped boundary has finitely many simple classes in `Z(C)`,
so `FPdim(Z(C))` in its Lagrangian clause is a finite sum. -/
theorem GappedBoundary.frobeniusPerronDimCat_junk_unreachable (G : GappedBoundary C) :
    Finite (SimpleClass (Center C)) :=
  G.finite_simpleClass

/-- Conditional row (no such `C` exhibited): if `Z(C)` has infinitely many simple classes, `C`
has no gapped boundary (without the finiteness, a gapped boundary there whose simple classes
have nonzero `FPdim` has a condensate of quantum dimension `0`). -/
theorem GappedBoundary.isEmpty_of_infinite [Infinite (SimpleClass (Center C))] :
    IsEmpty (GappedBoundary C) :=
  ⟨fun G => (not_finite_iff_infinite.mpr inferInstance) G.finite_simpleClass⟩

/-- In the finite regime nothing is shut out: every Lagrangian algebra of `Z(C)` is the algebra of
a gapped boundary when `Z(C)` has finitely many simple classes. -/
theorem GappedBoundary.exists_algebra_eq_of_finite [Finite (SimpleClass (Center C))]
    (A : Center C) [MonObj A] (hA : BraidedCategory.IsLagrangianAlgebra A) :
    ∃ G : GappedBoundary C, G.algebra = A :=
  ⟨⟨A, hA, inferInstance⟩, rfl⟩

end BoundaryFinite

end CategoryTheory

