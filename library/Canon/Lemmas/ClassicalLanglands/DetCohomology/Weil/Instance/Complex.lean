import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.TwoCover
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.ChartInclusion
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Bundle

/-!
# The complexes on two charts are those of two affine opens

The sections of the twists on a chart are the restrictions of the sections on its box, and for a
bundle the complex of the two charts is isomorphic to the complex of the two boxes.

## Main statements

* `AlgebraicGeometry.DetCohomology.spanX_chartSections`,
  `AlgebraicGeometry.DetCohomology.spanZ_chartSections`.
* `AlgebraicGeometry.DetCohomology.chartSquare`,
  `AlgebraicGeometry.DetCohomology.isQuis_chartSquare`.
-/

noncomputable section

universe u v

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard

namespace DetCohomology

variable {R : Type u} [CommRing R] {M₀ M₁ N₀ N₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁}

/-- A map of complexes with bijective components is bijective on cohomology. -/
theorem Square.isQuis_of_bijective_components (φ : Square d d') (h₀ : Function.Bijective φ.φ₀)
    (h₁ : Function.Bijective φ.φ₁) : φ.IsQuis where
  inj₀ m _ h := h₀.1 (h.trans (map_zero φ.φ₀).symm)
  surj₀ n hn := by
    obtain ⟨m, rfl⟩ := h₀.2 n
    exact ⟨m, h₁.1 ((φ.comm m).symm.trans (hn.trans (map_zero φ.φ₁).symm)), rfl⟩
  inj₁ y n hy := by
    obtain ⟨m, rfl⟩ := h₀.2 n
    exact ⟨m, (h₁.1 (hy.trans (φ.comm m))).symm⟩
  surj₁ n := by
    obtain ⟨y, rfl⟩ := h₁.2 n
    exact ⟨y, 0, by simp⟩

end DetCohomology

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {V : S.left.Opens} {r : ℕ} {U U' : X.Opens}
  {E L M : (Total f S).Modules}

/-- The products of sections on a box restrict to the sections of the tensor product. -/
theorem spanX_chartSections [E.IsQuasicoherent] [L.IsQuasicoherent] (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : U' ≤ U) :
    (boxTriple E L r U' V).spanX (chartSections V E h) (chartSections V L h) =
      chartSections V (Scheme.Modules.tensorObj E L) h := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨tmulLinear E L _ (v ⊗ₜ y), res_tmul (box_mono h le_rfl) v y⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := (bijective_tmulLinear (M := E) (N := L) (isAffineOpen_box hU hV)).2 z
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul v y =>
      exact Submodule.subset_span ⟨_, ⟨v, rfl⟩, _, ⟨y, rfl⟩, (res_tmul (box_mono h le_rfl) v y).symm⟩
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb

/-- The products of wedges and sections on a box restrict to the sections of the twist of the
determinant. -/
theorem spanZ_chartSections (hE : E.IsVectorBundle) [L.IsQuasicoherent] (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : U' ≤ U) :
    (boxTriple E L r U' V).spanZ (chartSections V E h) (chartSections V L h) =
      chartSections V (Scheme.Modules.tensorObj (Scheme.Modules.det E r) L) h := by
  have := (hE.det r).isQuasicoherent
  have hwedge : ∀ v : Fin r → Γ(E, box f S U V),
      resSec (Scheme.Modules.det E r) (box_mono h le_rfl)
          (wedge (exteriorPower.ιMulti _ r v)) =
        (boxSetting E r U' V).α fun i => resSec E (box_mono h le_rfl) (v i) := fun v =>
    res_wedge_ιMulti (box_mono h le_rfl) v
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨v, hv, _, ⟨y, rfl⟩, rfl⟩
    choose w hw using hv
    refine ⟨tmulLinear _ L _ (wedge (exteriorPower.ιMulti _ r w) ⊗ₜ y), ?_⟩
    refine (res_tmul (box_mono h le_rfl) _ y).trans ?_
    rw [show sectionRes (Scheme.Modules.det E r) (box_mono h le_rfl)
      (wedge (exteriorPower.ιMulti _ r w)) = _ from hwedge w, show (fun i => _) = v from funext hw]
    rfl
  · rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := (bijective_tmulLinear (M := Scheme.Modules.det E r) (N := L)
      (isAffineOpen_box hU hV)).2 z
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul c y =>
      obtain ⟨d, rfl⟩ := (hE.bijective_wedge r (isAffineOpen_box hU hV)).2 c
      have hd : d ∈ Submodule.span Γ(Total f S, box f S U V)
          (Set.range (exteriorPower.ιMulti Γ(Total f S, box f S U V) r
            (M := Γ(E, box f S U V)))) :=
        (exteriorPower.ιMulti_span _ r _).ge Submodule.mem_top
      induction hd using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨v, rfl⟩ := hx
        refine Submodule.subset_span ⟨_, fun i => ⟨v i, rfl⟩, _, ⟨y, rfl⟩, ?_⟩
        refine Eq.trans ?_ (res_tmul (box_mono h le_rfl) _ y).symm
        exact congrArg (fun c => tmulLinear _ L _ (c ⊗ₜ _)) (hwedge v).symm
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, TensorProduct.add_tmul, map_add, map_add]; exact add_mem ha hb
      | smul c x _ hx =>
        rw [LinearMap.map_smul, ← TensorProduct.smul_tmul', LinearMap.map_smul,
          resBox_smul_resFunBox]
        exact Submodule.smul_mem _ (⟨_, c, rfl⟩ : (resFunBox (f := f) (V := V) h).range) hx
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb

variable (V) in
/-- The map from the complex of two boxes to that of two charts, negating the first component. -/
def chartSquare (M : (Total f S).Modules) (U₀ U₁ : X.Opens) :
    Square (pairDiff M V U₀ U₁)
      (Weil.cech ((chartSections V M (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).restrictScalars Γ(S.left, V))
        ((chartSections V M (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).restrictScalars Γ(S.left, V))) where
  φ₀ :=
    ((-resBox (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).codRestrict _ fun m =>
      (neg_mem ⟨m, rfl⟩ : -(_ : Γ(M, box f S (U₀ ⊓ U₁) V)) ∈
        chartSections V M (inf_le_left : U₀ ⊓ U₁ ≤ U₀))).prodMap
    ((resBox (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).codRestrict _ fun m => ⟨m, rfl⟩)
  φ₁ := LinearMap.id
  comm p := by
    simp [pairDiff, sub_eq_neg_add]

/-- The complexes of two boxes and of two charts have the same cohomology when sections restrict
injectively. -/
theorem isQuis_chartSquare {U₀ U₁ : X.Opens}
    (h₀ : Function.Injective (resSec M (box_mono (f := f) (V' := V)
      (inf_le_left : U₀ ⊓ U₁ ≤ U₀) le_rfl)))
    (h₁ : Function.Injective (resSec M (box_mono (f := f) (V' := V)
      (inf_le_right : U₀ ⊓ U₁ ≤ U₁) le_rfl))) :
    (chartSquare V M U₀ U₁).IsQuis := by
  refine Square.isQuis_of_bijective_components _ ⟨fun p q e => ?_, fun y => ?_⟩ Function.bijective_id
  · have e₀ := congrArg (fun z => (z.1 : Γ(M, box f S (U₀ ⊓ U₁) V))) e
    have e₁ := congrArg (fun z => (z.2 : Γ(M, box f S (U₀ ⊓ U₁) V))) e
    exact Prod.ext (h₀ (neg_injective e₀)) (h₁ e₁)
  · obtain ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩ := y
    exact ⟨(-a, b), Prod.ext (Subtype.ext (show -resSec M _ (-a) = _ by rw [map_neg, neg_neg]))
      (Subtype.ext rfl)⟩

end AlgebraicGeometry.DetCohomology
