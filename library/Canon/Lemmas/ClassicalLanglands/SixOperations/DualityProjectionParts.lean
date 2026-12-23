import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartComplex
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjectionTransfer
import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChartExists
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftFibreChart
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing

/-!
# The parts of the two schemes of a smooth morphism

For `f : X ⟶ Y` smooth of relative dimension `d` the parts of degree `j` of `D_Y ⊗ ω⁻¹[dim]` and
of degree `j - d` of `D_X ⊗ ω⁻¹[dim]` live over one open and closed subset of `Y`, and the lift of
`D_{X→Y} ⊗ -` takes the one supported there to modules supported over it.

## Main results

* `ClassicalLanglands.mem_dualityLocus_sub_iff`
* `ClassicalLanglands.isStalkLocalAlong_transferLiftTensor`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement SheafOfModules

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

section Locus

variable (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

omit [CharZero k] in
/-- On the part of dimension `n` only degree `-n` occurs. -/
theorem mem_dualityLocus_iff {n : ℕ} {x : X.left} (hx : x ∈ dimensionLocus X n) {j : ℤ} :
    x ∈ dualityLocus X j ↔ j = -(n : ℤ) := by
  refine ⟨fun h => by_contra fun hj => notMem_dualityLocus le_rfl hj hx h, fun h => ?_⟩
  exact h ▸ le_dualityLocus_neg le_rfl hx

omit [CharZero k] in
/-- The part of each degree is closed. -/
theorem isClosed_dualityLocus (j : ℤ) : IsClosed (dualityLocus X j : Set X.left) := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_)
  obtain ⟨n, V, hV, hxV, -⟩ := exists_coordinateChart (X := X) (x := x) (U := ⊤) trivial
  exact ⟨V, fun y hy hyj => hx ((mem_dualityLocus_iff X (hV hxV).2).2
    ((mem_dualityLocus_iff X (hV hy).2).1 hyj)), V.isOpen, hxV⟩

omit [CharZero k] in
/-- Every point lies in some part. -/
theorem exists_mem_dualityLocus (x : X.left) : ∃ j : ℤ, x ∈ dualityLocus X j := by
  obtain ⟨n, V, hV, hxV, -⟩ := exists_coordinateChart (X := X) (x := x) (U := ⊤) trivial
  exact ⟨-(n : ℤ), le_dualityLocus_neg le_rfl (hV hxV).2⟩

end Locus

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) (d : ℕ)
  [SmoothOfRelativeDimension d f.left]

omit [CharZero k] in
/-- A point lies over a part of dimension `n` in the part of dimension `n + d`. -/
theorem exists_mem_dimensionLocus_add (x : X.left) :
    ∃ n : ℕ, f.left x ∈ dimensionLocus Y n ∧ x ∈ dimensionLocus X (n + d) := by
  obtain ⟨c, hx, -, -⟩ := SixOperations.exists_fibreChart_subset f d (W := ⊤) (W' := ⊤) (x := x)
    trivial trivial
  exact ⟨c.dim, c.target_le_dimensionLocus (c.source_le hx), c.source_le_dimensionLocus hx⟩

omit [CharZero k] in
/-- The part of degree `j - d` of `X` is the preimage of that of degree `j` of `Y`. -/
theorem mem_dualityLocus_sub_iff (x : X.left) (j : ℤ) :
    x ∈ dualityLocus X (j - d) ↔ f.left x ∈ dualityLocus Y j := by
  obtain ⟨n, hy, hx⟩ := exists_mem_dimensionLocus_add f d x
  rw [mem_dualityLocus_iff X hx, mem_dualityLocus_iff Y hy]
  omega

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The lift of `D_{X→Y} ⊗ -` is local on stalks. -/
theorem isStalkLocalAlong_transferLiftTensor :
    IsStalkLocalAlong f.left.base (transferLiftTensor f) := fun _ _ g x h =>
  isStalkLocalAlong_sheafTensor (S := differentialOperatorSheaf X)
    (R := differentialOperatorSheaf Y) (transferBimodule f)
    ((SheafOfModules.restrictScalars (secondFactor Y)).map g) x h

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- The lift of `D_{X→Y} ⊗ -` takes a module with stalk zero at a point to one with stalk zero
above it. -/
theorem isZero_stalkAb_transferLiftTensor {N : SheafOfModules.{u} (biOperatorSheaf Y)} {x : X.left}
    (h : IsZero ((stalkAb (biOperatorSheaf Y) (f.left x)).obj N)) :
    IsZero ((stalkAb (pairSheaf (operatorConstants X)
      ((operatorConstants Y).pullback f.left.base)) x).obj ((transferLiftTensor f).obj N)) := by
  have e := isStalkLocalAlong_transferLiftTensor f (0 : N ⟶ N) x (by
    rw [Functor.map_zero]
    exact (ConcreteCategory.isIso_iff_bijective _).1 (h.isIso h _))
  rw [Functor.map_zero, Functor.map_zero] at e
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => e.1 rfl⟩

end ClassicalLanglands

end
