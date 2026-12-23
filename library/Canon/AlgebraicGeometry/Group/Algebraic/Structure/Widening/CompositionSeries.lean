import Canon.AlgebraicGeometry.Group.Algebraic.Structure
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.FiniteType

namespace AlgebraicGeometry.GroupScheme.WideningProbe

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

/-- Over any field `k`, the group scheme `G = Spec k[ℕ →₀ ℤ]` has a composition series of length
`1`, namely `1 ◁ G`, and `G ⟶ Spec k` is not locally of finite type, so `G` is not an algebraic
group. -/
theorem exists_compositionSeries_spec_freeAbelian (k : Type) [Field k] :
    (∃ s : CompositionSeries ((Spec (.of (AddMonoidAlgebra k (ℕ →₀ ℤ)))).asOver (Spec (.of k))),
      s.length = 1) ∧
    ¬ LocallyOfFiniteType
      ((Spec (.of (AddMonoidAlgebra k (ℕ →₀ ℤ)))).asOver (Spec (.of k))).hom := by
  have hfg : ¬ AddGroup.FG (ℕ →₀ ℤ) := fun h => by
    have : Module.Finite ℤ (ℕ →₀ ℤ) := Module.Finite.iff_addGroup_fg.mpr h
    have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℤ _)
    exact not_finite ℕ
  have hlft : ¬ LocallyOfFiniteType
      ((Spec (.of (AddMonoidAlgebra k (ℕ →₀ ℤ)))).asOver (Spec (.of k))).hom := fun h => by
    have h' : LocallyOfFiniteType
        (Spec (.of (AddMonoidAlgebra k (ℕ →₀ ℤ))) ↘ Spec (.of k)) := h
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h'
    have h'' : Algebra.FiniteType k (AddMonoidAlgebra k (ℕ →₀ ℤ)) := by
      simpa [RingHom.finiteType_algebraMap] using h'
    exact hfg (AddMonoidAlgebra.finiteType_iff_group_fg.mp h'')
  refine ⟨?_, hlft⟩
  have key : ∀ (G : Over (Spec (.of k))) [GrpObj G] [IsSeparated G.hom],
      ∃ s : CompositionSeries G, s.length = 1 := by
    intro G _ _
    let whole : ClosedSubgroup G :=
      { X := G, incl := 𝟙 G, isClosedImmersion := by rw [Over.id_left]; infer_instance }
    have whole_points : ∀ T, whole.points T = ⊤ := fun T =>
      eq_top_iff.mpr fun x _ => ⟨x, Category.comp_id x⟩
    let unit : ClosedSubgroup G :=
      { X := 𝟙_ (Over (Spec (.of k)))
        incl := η[G]
        isClosedImmersion := by
          have : IsClosedImmersion (η[G].left ≫ G.hom) := by
            rw [Over.w]
            exact inferInstanceAs (IsClosedImmersion (𝟙 (Spec (.of k))))
          exact IsClosedImmersion.of_comp _ G.hom }
    have unit_points : ∀ T, unit.points T = ⊥ := fun T =>
      eq_bot_iff.mpr fun _ ⟨y, hy⟩ => Subgroup.mem_bot.mpr (by
        rw [← hy, Hom.one_def, toUnit_unique y (toUnit T)]; rfl)
    have hN : unit.NormalIn whole :=
      ⟨fun T => (unit_points T).trans_le bot_le, fun T => by
        rw [unit_points, Subgroup.bot_subgroupOf]
        infer_instance⟩
    exact ⟨{ length := 1
             toFun := ![unit, whole]
             step := fun i => by
               fin_cases i
               exact hN
             head_points := fun T => by exact unit_points T
             last_points := fun T => by exact whole_points T }, rfl⟩
  have : IsSeparated
      ((Spec (.of (AddMonoidAlgebra k (ℕ →₀ ℤ)))).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsSeparated (Spec.map _))
  exact key _

end AlgebraicGeometry.GroupScheme.WideningProbe
