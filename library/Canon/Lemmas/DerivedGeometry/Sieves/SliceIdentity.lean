import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceInitial
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# The identity among the arrows out of a point

In a quasicategory the degenerate arrow at `s` is strongly initial among the arrows out of `s`.

## Main results

* `InfinityCat.LeftLocalization.isStronglyInitial_identityArrow`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S : SSet.{u}}

/-- The degenerate arrow at `s`, as an arrow out of `s`. -/
def identityArrow (s : S _⦋0⦌) : (slice s) _⦋0⦌ :=
  SSet.yonedaEquiv (sliceLift (Z := (Δ[0] : SSet.{u})) (SSet.const s) (SSet.comp_const _ _))

/-- The degenerate arrow ends at `s`. -/
theorem sliceEnd_identityArrow (s : S _⦋0⦌) : (sliceEnd s).app _ (identityArrow s) = s := by
  rw [identityArrow, ← SSet.yonedaEquiv_comp, ← endIncl_one_sliceEval]
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_const s)
  have h : sliceLift (Z := (Δ[0] : SSet.{u})) (SSet.const s) (SSet.comp_const _ _) ≫
      endIncl 1 (slice s) = endIncl 1 _ ≫ (Δ[1] ◁ sliceLift (SSet.const s) (SSet.comp_const _ _)) := by
    ext m z <;> rfl
  rw [← Category.assoc, h, Category.assoc, whiskerLeft_sliceLift_sliceEval, SSet.comp_const]

/-- **The degenerate arrow is strongly initial.** -/
theorem isStronglyInitial_identityArrow [SSet.Quasicategory S] (s : S _⦋0⦌) :
    IsStronglyInitial (identityArrow s) := by
  intro n σ hσ
  obtain ⟨l, hl, hl₀⟩ := HomInitial.exists_extension_zero
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
    (fun b => by simp [SSet.boundary_obj_eq_univ]) ((Δ[1] ◁ σ) ≫ sliceEval s) (SSet.const s)
    (by rw [lift_const_whiskerLeft_sliceEval, SSet.comp_const])
    (fun k b hb hbA => by
      refine ⟨s, ?_⟩
      have hb0 : (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b =
          SSet.stdSimplex.obj₀Equiv.symm 0 := by
        obtain ⟨i, hi⟩ := not_not.1 hbA 0
        exact SSet.stdSimplex.ext _ _ fun o => le_antisymm
          (hi ▸ (SSet.stdSimplex.asOrderHom b).monotone (Fin.zero_le i)) (Fin.zero_le _)
      have hv : (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b,
          by simp [SSet.boundary_obj_eq_univ]⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) =
          boundaryVertex n 0 := Subtype.ext hb0
      rw [hv, lift_whiskerLeft_assoc, SSet.const_comp, hσ, identityArrow]
      have hd : (SSet.const (SSet.yonedaEquiv (sliceLift (Z := (Δ[0] : SSet.{u})) (SSet.const s)
            (SSet.comp_const _ _))) : Δ[1] ⟶ slice s) =
          SSet.stdSimplex.isTerminalObj₀.from _ ≫ sliceLift (SSet.const s)
            (SSet.comp_const _ _) := by
        rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})),
          ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      rw [hd, ← lift_whiskerLeft_assoc, whiskerLeft_sliceLift_sliceEval, SSet.comp_const]
      exact (congrArg (fun φ => S.map φ s) (congrArg Quiver.Hom.op
        (Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)))))
  refine ⟨sliceLift l hl₀, slice_hom_ext ?_⟩
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_sliceLift_sliceEval, hl]

end InfinityCat.LeftLocalization
