/-
Cohomology of associated bundles on a curve as that of two-chart families.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.GlobalSections
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation

/-!
# Sections and cohomology of bundles realised by two-chart families

For a family realising a torsor on `X × Spec R` the global sections of the bundle of a
representation are the sections of the family for the contragredient comatrix. For a torsor `E`
on the curve itself and a family realising its pullback to `X × Spec k`, the `H¹` of the bundle
of `E` is the cokernel of the Čech map of the family.

## Main definitions

* `ClassicalLanglands.BunG.IsRealisation.sectionsEquiv`: global sections on `X × Spec R`.
* `ClassicalLanglands.BunG.IsRealisation.curveCohomologyOneEquiv`: the case of the curve.
-/

noncomputable section

universe w₁ w₂ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCover)
open scoped TensorProduct

namespace ClassicalLanglands.BunG

/-- Without a twist the Čech map is the difference of the restrictions of rows. -/
theorem TwoChartTorsor.cech_zero {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {C : Picard.TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
    (T : TwoChartTorsor H C R) {n : ℕ} (c : Fin n → Fin n → H) :
    T.cech c 0 = Chart.rowsDiff T.ι₀ T.ι₁ c :=
  LinearMap.ext fun x ↦ by simp [cech, Chart.rowsDiff]

namespace IsRealisation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V)

section Family

variable {R : Type u} [CommRing R] [Algebra k R]
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {T : TwoChartTorsor H C.toTwoChartCurve R} {q₀ : T.P₀.torsor.tot ⟶ E.tot}
  {q₁ : T.P₁.torsor.tot ⟶ E.tot} (h : IsRealisation E T q₀ q₁)

include h in
/-- **Global sections on `X × Spec R` are the sections of the family.** -/
def sectionsEquiv :
    (Scheme.Modules.sectionsFunctor (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).hom).obj
        (E.associatedBundle V) ≃ₗ[k]
      T.sections (fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i)) 0 :=
  (Chart.sectionsEquiv b T.ι₀ T.ι₁ (C.isOpenPair_chart R) (C.isPullback_chart R)
      h.isBaseChange₀ h.isBaseChange₁ h.comm).trans
    (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (T.cech_zero _)).symm)

end Family

section Curve

variable {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X}
  {T : TwoChartTorsor H C.toTwoChartCurve k}
  {q₀ : T.P₀.torsor.tot ⟶
    (E.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))).tot}
  {q₁ : T.P₁.torsor.tot ⟶
    (E.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))).tot}
  (h : IsRealisation (E.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))) T q₀ q₁)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The projection of `X × Spec k` is an isomorphism. -/
theorem isIso_fst_point : IsIso (fst X ((Spec (.of k)).asOver (Spec (.of k)))) := by
  have : IsIso ((Spec (.of k)).asOver (Spec (.of k))).hom := by
    show IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
    rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 _ from rfl, Spec.map_id]
    infer_instance
  have : IsIso ((Over.forget _).map (fst X ((Spec (.of k)).asOver (Spec (.of k))))) :=
    inferInstanceAs (IsIso (pullback.fst X.hom ((Spec (.of k)).asOver (Spec (.of k))).hom))
  exact isIso_of_reflects_iso _ (Over.forget _)

omit [Algebra.FinitePresentation k H] [CommRing H] [HopfAlgebra k H] in
/-- The charts of `X × Spec k` followed by the projection cover the curve. -/
theorem isOpenPair_curve :
    IsOpenPair (C.chart₀ k ≫ fst X _) (C.chart₁ k ≫ fst X _) := by
  have := isIso_fst_point (X := X)
  have hp := C.isOpenPair_chart k
  have := hp.left
  have := hp.right
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · have : IsIso (fst X ((Spec (.of k)).asOver (Spec (.of k)))).left :=
      inferInstanceAs (IsIso ((Over.forget _).map (fst X ((Spec (.of k)).asOver (Spec (.of k))))))
    exact inferInstanceAs (IsOpenImmersion ((C.chart₀ k).left ≫ _))
  · have : IsIso (fst X ((Spec (.of k)).asOver (Spec (.of k)))).left :=
      inferInstanceAs (IsIso ((Over.forget _).map (fst X ((Spec (.of k)).asOver (Spec (.of k))))))
    exact inferInstanceAs (IsOpenImmersion ((C.chart₁ k).left ≫ _))
  · obtain ⟨y, hy⟩ : ∃ y, (fst X ((Spec (.of k)).asOver (Spec (.of k)))).left y = x :=
      ⟨(inv (fst X ((Spec (.of k)).asOver (Spec (.of k))))).left x,
        congrArg (fun m : X ⟶ X ↦ m.left x)
          (IsIso.inv_hom_id (fst X ((Spec (.of k)).asOver (Spec (.of k)))))⟩
    subst hy
    rcases hp.covers y with ⟨z, rfl⟩ | ⟨z, rfl⟩
    exacts [.inl ⟨z, rfl⟩, .inr ⟨z, rfl⟩]

omit [Algebra.FinitePresentation k H] [CommRing H] [HopfAlgebra k H] in
/-- Their overlap is the affine overlap. -/
theorem isPullback_curve :
    IsPullback (algHomEquivSpec ((C.toTwoChartCurve.res₀ k).restrictScalars k))
      (algHomEquivSpec ((C.toTwoChartCurve.res₁ k).restrictScalars k))
      (C.chart₀ k ≫ fst X _) (C.chart₁ k ≫ fst X _) := by
  have := isIso_fst_point (X := X)
  exact (C.isPullback_chart k).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso (fst X _)) (by simp) (by simp) (by simp) (by simp)

include h in
/-- The first torsor restricts that of the curve. -/
theorem isBaseChange_curve₀ :
    IsBaseChange T.P₀.torsor E (C.chart₀ k ≫ fst X _) (q₀ ≫ E.pullbackFst _) :=
  h.isBaseChange₀.comp (isBaseChange_pullbackFst E _)

include h in
/-- The second torsor restricts that of the curve. -/
theorem isBaseChange_curve₁ :
    IsBaseChange T.P₁.torsor E (C.chart₁ k ≫ fst X _) (q₁ ≫ E.pullbackFst _) :=
  h.isBaseChange₁.comp (isBaseChange_pullbackFst E _)

include h in
/-- The restrictions agree on the overlap. -/
theorem comm_curve :
    T.ι₀.specMap ≫ q₀ ≫ E.pullbackFst _ = T.ι₁.specMap ≫ q₁ ≫ E.pullbackFst _ := by
  rw [← Category.assoc, h.comm, Category.assoc]

variable [HasDerivedCategory.{w₁} X.left.Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} (CommRingCat.of k))]

include h in
/-- **`H¹` of the bundle on the curve is the cokernel of the Čech map of the family.** -/
def curveCohomologyOneEquiv :
    (T.P.rows (fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i)) ⧸
        LinearMap.range
          (T.cech (fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i)) 0)) ≃ₗ[k]
      Scheme.Modules.cohomologyModule X.hom (E.associatedBundle V) 1 :=
  haveI : X.left.IsSeparated := by
    constructor
    rw [terminal.hom_ext (terminal.from X.left) (X.hom ≫ terminal.from _)]
    infer_instance
  (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (T.cech_zero _))).trans
    (Chart.cohomologyOneEquiv b T.ι₀ T.ι₁ isOpenPair_curve isPullback_curve h.isBaseChange_curve₀
      h.isBaseChange_curve₁ h.comm_curve)

end Curve

end IsRealisation

end ClassicalLanglands.BunG
