import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.IdealModule
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.PointClass

/-!
# The class of the ideal sheaf of a point

Exchanging the charts of a model reduces a point of the first chart to one of the second. So the
ideal sheaf of a point of either chart is a line bundle whose class is inverse to that of the
point.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Model.swap`, `nonempty_toBundle_swap_iso`.
* `ClassicalLanglands.Picard.TwoChartCurve.Model.exists_mk_toBundle_idealModule₁`,
  `exists_mk_toBundle_idealModule₀`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct

noncomputable section

namespace ClassicalLanglands.Picard.TwoChartCurve.Model

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  {Y : Scheme.{u}} (M : C.Model R Y)

/-- A model with the two charts exchanged. -/
def swap : C.swap.Model R Y where
  U₀ := M.U₁
  U₁ := M.U₀
  isAffineOpen₀ := M.isAffineOpen₁
  isAffineOpen₁ := M.isAffineOpen₀
  isAffineOpen := inf_comm M.U₀ M.U₁ ▸ M.isAffineOpen
  sup_eq_top := (sup_comm _ _).trans M.sup_eq_top
  e₀ := M.e₁
  e₁ := M.e₀
  e := M.e.trans (RingEquiv.ofBijective
    (Y.presheaf.map (homOfLE (inf_comm M.U₁ M.U₀).le).op).hom
    (Y.map_bijective_of_le _ (inf_comm M.U₀ M.U₁).le))
  map_e₀ a := (ConcreteCategory.congr_hom (Y.presheaf.map_comp
      (homOfLE (inf_le_right : M.U₀ ⊓ M.U₁ ≤ M.U₁)).op
      (homOfLE (inf_comm M.U₁ M.U₀).le).op) (M.e₁ a)).trans
    (congrArg (Y.presheaf.map (homOfLE (inf_comm M.U₁ M.U₀).le).op) (M.map_e₁ a))
  map_e₁ a := (ConcreteCategory.congr_hom (Y.presheaf.map_comp
      (homOfLE (inf_le_left : M.U₀ ⊓ M.U₁ ≤ M.U₀)).op
      (homOfLE (inf_comm M.U₁ M.U₀).le).op) (M.e₀ a)).trans
    (congrArg (Y.presheaf.map (homOfLE (inf_comm M.U₁ M.U₀).le).op) (M.map_e₀ a))

/-- The bundle of a line bundle does not depend on the order of the charts. -/
theorem nonempty_toBundle_swap_iso {L : Y.Modules} (hL : L.IsInvertible) :
    Nonempty (Bundle.Iso (M.toBundle L hL) (M.swap.toBundle L hL).unswap) := by
  have hle : M.U₁ ⊓ M.U₀ ≤ M.U₀ ⊓ M.U₁ := (inf_comm _ _).le
  let φ : (M.toBundle L hL).M →ₗ[R ⊗[k] C.A] (M.swap.toBundle L hL).unswap.M :=
    { toFun := L.res hle
      map_add' := map_add _
      map_smul' := fun a x ↦ Scheme.Modules.res_smul hle (M.e a) x }
  have hφ : Function.Bijective φ :=
    ⟨Scheme.Modules.res_injective_of_le hle (inf_comm M.U₀ M.U₁).le, fun y ↦
      ⟨L.res (inf_comm M.U₀ M.U₁).le y,
        (Scheme.Modules.res_res _ hle _).trans (Scheme.Modules.res_self y)⟩⟩
  exact ⟨{
    equiv₀ :=
      { toFun := id, invFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    equiv₁ :=
      { toFun := id, invFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    equiv := LinearEquiv.ofBijective φ hφ
    equiv_ι₀ := fun x ↦ Scheme.Modules.res_res inf_le_left hle x
    equiv_ι₁ := fun x ↦ Scheme.Modules.res_res inf_le_right hle x }⟩

variable [IsAlgClosed k] {i : Spec (.of R) ⟶ Y} [IsAffineHom i]

/-- The ideal sheaf of a point of the second chart has the inverse of the class of the point. -/
theorem exists_mk_toBundle_idealModule₁ {e : C.A₁ →ₐ[k] R} (hi : ⊤ ≤ i ⁻¹ᵁ M.U₁)
    (he : ∀ x, i.appLE M.U₁ ⊤ hi (M.e₁ x) =
      (Scheme.ΓSpecIso (.of R)).inv (C.evalSection₁ e x)) :
    ∃ hL : (Scheme.Modules.idealModule i).IsInvertible,
      BundleClass.mk (M.toBundle _ hL) = (BundleClass.ofPoint C (.inl e))⁻¹ :=
  ⟨M.isInvertible_idealModule hi he,
    (BundleClass.mk_eq_mk_iff.2 (M.nonempty_toBundle_idealModule_iso hi he _)).trans
      (inv_inv _).symm⟩

/-- The ideal sheaf of a point of the first chart has the inverse of the class of the point. -/
theorem exists_mk_toBundle_idealModule₀ {e : C.A₀ →ₐ[k] R} (hi : ⊤ ≤ i ⁻¹ᵁ M.U₀)
    (he : ∀ x, i.appLE M.U₀ ⊤ hi (M.e₀ x) =
      (Scheme.ΓSpecIso (.of R)).inv (C.swap.evalSection₁ e x)) :
    ∃ hL : (Scheme.Modules.idealModule i).IsInvertible,
      BundleClass.mk (M.toBundle _ hL) = (BundleClass.ofPoint C (.inr e))⁻¹ := by
  have hL := M.swap.isInvertible_idealModule hi he
  obtain ⟨g⟩ := M.nonempty_toBundle_swap_iso hL
  obtain ⟨g'⟩ := M.swap.nonempty_toBundle_idealModule_iso hi he hL
  exact ⟨hL, ((BundleClass.mk_eq_mk_iff.2 ⟨g⟩).trans
    (BundleClass.mk_eq_mk_iff.2 ⟨g'.unswap⟩)).trans (inv_inv _).symm⟩

end ClassicalLanglands.Picard.TwoChartCurve.Model
