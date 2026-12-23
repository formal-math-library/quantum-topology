/-
The invariant of a level on surfaces times the circle.
-/
import Canon.Bordism.Extended
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.Sum
import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.Value
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.ReshetikhinTuraev.Diffeomorphic
import Canon.Lemmas.Verlinde.KacPeterson
import Canon.Lemmas.Verlinde.SMatrix
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides

/-!
# The invariant of a level on surfaces times the circle

For a modular category over `ℂ` the invariant of a manifold homeomorphic to the product of a
surface of genus `g` with the circle is `∑ (D / dim s) ^ (2 g - 2)` over the classes of simple
objects.  For the category of a quantum group at a level `k` and the positive root `D` this is the
Verlinde number.

## Main results

* `ReshetikhinTuraev.IsInvariant.eq_sum_of_homeomorph_prod_circle`: the value.
* `Verlinde.eq_number_of_isInvariant`: the value at a level.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped Manifold ContDiff

universe v u

namespace Verlinde

open QuantumGroup ReshetikhinTuraev BordismB

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ} {s : ℂˣ}
  [BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
  [RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
  {θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
    𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))}

/-- **The invariant of a level on a surface times the circle is the Verlinde number.** -/
theorem eq_number_of_isInvariant (hC : C.IsSimple)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) {w : ℝ}
    (hw : (w : ℂ) = TensorCat.premodularDim ℂ θ) {M : ClosedOrientedManifold 3} {z : ℂ}
    (hz : IsInvariant ℂ θ ((√w : ℝ) : ℂ) M.carrier M.orientation z) {g : ℕ} {T : Type}
    [TopologicalSpace T] (hT : Surface.IsOfType T g 0 0)
    (h : Nonempty (M.carrier ≃ₜ T × Circle)) : z = number C k g := by
  classical
  obtain ⟨e, hd, -⟩ := exists_equiv_sMatrix_eq C hC k hs hθ
  let _ := Fintype.ofEquiv _ e
  have hsum : w = ∑ τ ∈ levelWeights C k,
      C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) τ ^ 2 := by
    refine Complex.ofReal_injective ?_
    rw [hw, hz.1.1.1.premodularDim_eq_sum, ← e.sum_comp, ← Finset.sum_coe_sort (levelWeights C k)]
    simp only [hd, Complex.ofReal_sum, Complex.ofReal_pow]
  rw [hz.eq_sum_of_homeomorph_prod_circle hT h, number_eq_sum_zpow hC, ← hsum, ← e.sum_comp,
    ← Finset.sum_coe_sort (levelWeights C k)]
  simp only [hd]

/-- The invariant of a level on a closed bordism that is a surface times the circle is the
Verlinde number. -/
theorem eq_number_of_isInvariant_closedBordism (hC : C.IsSimple)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) {w : ℝ}
    (hw : (w : ℂ) = TensorCat.premodularDim ℂ θ)
    {X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty} {z : ℂ}
    (hz : IsInvariant ℂ θ ((√w : ℝ) : ℂ) X.toBordismB.carrier X.toBordismB.orientation z) {g : ℕ}
    {T : Type} [TopologicalSpace T] (hT : Surface.IsOfType T g 0 0)
    (h : Nonempty (X.toBordismB.carrier ≃ₜ T × Circle)) : z = number C k g := by
  have : IsEmpty ExtendedSurface.empty.surface.toOther.carrier := inferInstanceAs (IsEmpty Empty)
  obtain ⟨M, κ, hκ⟩ := X.toBordismB.toOther.exists_closedOrientedManifold_diffeomorph
  have hψ : (Manifold.Orientation.ofOther M.orientation).Preserves X.toBordismB.orientation
      (κ.trans X.toBordismB.toOtherDiffeomorph.symm) := fun x =>
    (Manifold.ModelChange.preserves_equiv_symm _ _ X.toBordismB.orientation (κ x)).comp
      (((Manifold.Orientation.ofOther M.orientation).preserves_toOther_iff
        (OverCollarModel.orientation X.toBordismB.carrier X.toBordismB.orientation) κ).1 hκ x)
      (X.toBordismB.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
      (κ.mdifferentiable (by simp) _)
  obtain ⟨f⟩ := h
  exact eq_number_of_isInvariant hC hs hθ hw (M := ClosedOrientedManifold.ofOther M)
    (hz.map_diffeomorph _ hψ.diffeomorph_symm finrank_euclideanSpace_fin) hT
    ⟨(κ.trans X.toBordismB.toOtherDiffeomorph.symm).toHomeomorph.trans f⟩

end Verlinde

end
