import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe

open CategoryTheory GInnerProductSpace

noncomputable section

namespace EvalActionWidening

/-- The sign line of `ℤ`: `ℝ`, the generator acting by `x ↦ -x`.
See more: Schwede, Global homotopy theory, §1.1, unnumbered.
Catalogue: ht-con-induced-g-action-on-the-value-of-an-orthogonal-space-at-a-re. -/
abbrev zsign : GInnerProductSpace.{0, 0} (Multiplicative ℤ) :=
  { carrier := ℝ, act := zpowersHom _ (LinearIsometryEquiv.neg ℝ),
    continuous_act := fun _ => continuous_of_discreteTopology }

/-- The identity orthogonal space `V ↦ V`.
See more: Schwede, Global homotopy theory, §1.1, unnumbered.
Catalogue: ht-con-induced-g-action-on-the-value-of-an-orthogonal-space-at-a-re. -/
def forgetY : EuclideanSpaceCat.{0} ⥤ TopCat.{0} where
  obj V := TopCat.of V
  map {V W} (f : V →ₗᵢ[ℝ] W) := TopCat.ofHom ⟨f, f.continuous⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `forgetY` is continuous on `L(V, W) × V`.
See more: Schwede, Global homotopy theory, §1.1, unnumbered.
Catalogue: ht-con-induced-g-action-on-the-value-of-an-orthogonal-space-at-a-re. -/
theorem continuous_forgetY (V W : EuclideanSpaceCat.{0}) :
    Continuous fun p : (V ⟶ W) × forgetY.obj V => forgetY.map p.1 p.2 :=
  have h : @Continuous (V ⟶ W) (V →L[ℝ] W) _ _ fun f => LinearIsometry.toContinuousLinearMap f :=
    continuous_induced_dom
  isBoundedBilinearMap_apply.continuous.comp (h.prodMap continuous_id)

/-- The source's standing assumption fails: the discrete group `ℤ` is not compact (a compact
discrete space is finite).
See more: Schwede, Global homotopy theory, §1.1, unnumbered.
Catalogue: ht-con-induced-g-action-on-the-value-of-an-orthogonal-space-at-a-re. -/
theorem not_compactSpace_int : ¬ CompactSpace (Multiplicative ℤ) := fun _ =>
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  not_finite (Multiplicative ℤ)

/-- The declaration at the named instance: the generator of `ℤ` acts on `Y(ℝ^σ) = ℝ`, `Y = id`,
by `x ↦ -x`.
See more: Schwede, Global homotopy theory, §1.1, unnumbered.
Catalogue: ht-con-induced-g-action-on-the-value-of-an-orthogonal-space-at-a-re. -/
theorem evalAction_zsign (x : ℝ) :
    TopCat.Hom.hom ((evalAction forgetY continuous_forgetY zsign).obj.ρ
      (Multiplicative.ofAdd 1)) x = -x := by
  change (LinearIsometryEquiv.neg ℝ ^ (1 : ℤ)) x = -x
  rw [zpow_one]
  rfl

/-- The induced action of the non-compact group `ℤ` on `Y(ℝ^σ)`, with
the generator acting by `x ↦ -x`, not the identity.
See more: Schwede, Global homotopy theory, §1.1, unnumbered.
Catalogue: ht-con-induced-g-action-on-the-value-of-an-orthogonal-space-at-a-re. -/
theorem widening_witness : ¬ CompactSpace (Multiplicative ℤ) ∧
    TopCat.Hom.hom ((evalAction forgetY continuous_forgetY zsign).obj.ρ
      (Multiplicative.ofAdd 1)) (1 : ℝ) ≠ (1 : ℝ) :=
  ⟨not_compactSpace_int, fun h =>
    absurd ((evalAction_zsign 1).symm.trans h) (by norm_num : (-1 : ℝ) ≠ 1)⟩

end EvalActionWidening
