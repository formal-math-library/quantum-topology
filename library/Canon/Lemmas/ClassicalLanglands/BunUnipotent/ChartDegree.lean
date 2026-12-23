import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartFrame
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RootLineDegree
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.CurveCharts

/-!
# The degree of the line of a character from two affine charts

Two charts of a curve given as spectra of the functions on affine opens, with sections of a torus
torsor, give sections on the opens with the same transition functions.

## Main results

* `BunUnipotent.TwoCharts.exists_characterDegree`: the degree of the line of a character.
-/

universe w₁ w₂ u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace Module
open ClassicalLanglands ClassicalLanglands.CurveBridge AlgebraicGeometry.SplitTorus
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))}

/-- An affine open subscheme is the spectrum of its functions, over the constants. -/
def openToChart {U : C.left.Opens} (hU : IsAffineOpen U) : openOver U ⟶ chartSpec U :=
  Over.homMk hU.isoSpec.hom (by
    have h : hU.fromSpec ≫ C.hom = (chartSpec U).hom := Over.w (chartι hU)
    refine (congrArg (hU.isoSpec.hom ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ C.hom) (show hU.isoSpec.hom ≫ hU.fromSpec = U.ι by
        rw [← hU.isoSpec_inv_ι, Iso.hom_inv_id_assoc]))))

/-- The identification lies over the scheme. -/
@[reassoc (attr := simp)]
theorem openToChart_chartι {U : C.left.Opens} (hU : IsAffineOpen U) :
    openToChart hU ≫ chartι hU = openι U :=
  Over.OverMorphism.ext (show hU.isoSpec.hom ≫ hU.fromSpec = U.ι by
    rw [← hU.isoSpec_inv_ι, Iso.hom_inv_id_assoc])

/-- The identifications commute with restriction. -/
@[reassoc]
theorem openToChart_chartRes {U V : C.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) : openToChart hV ≫ chartRes h = openRes h ≫ openToChart hU := by
  have : Mono (chartι hU).left := inferInstanceAs (Mono hU.fromSpec)
  have : Mono (chartι hU) := Over.mono_of_mono_left (chartι hU)
  rw [← cancel_mono (chartι hU), Category.assoc, Category.assoc, chartRes_chartι hU hV h,
    openToChart_chartι, openToChart_chartι, openRes_openι]

variable {M : Type u} [AddCommGroup M]

/-- The functions of a point given by its characters on the spectrum of an affine open. -/
theorem charFun_openToChart {W : C.left.Opens} (hW : IsAffineOpen W)
    (t : Multiplicative M →* chartAlg C.hom W) (m : Multiplicative M) :
    charFun W (openToChart hW ≫ BunUnipotent.charPoint t) m = t m := by
  let := globalAlgebra (openOver W)
  let a : Multiplicative M →* (Γ((openOver W).left, ⊤))ˣ :=
    (Units.map W.topIso.inv.hom.toMonoidHom).comp
      ((show Multiplicative M →* Γ(C.left, W) from t).toHomUnits)
  have hleft : CommRingCat.ofHom (AddMonoidAlgebra.lift k (chartAlg C.hom W) M t).toRingHom ≫
      W.topIso.inv =
        CommRingCat.ofHom (convEquiv k Γ((openOver W).left, ⊤) a).ofConv.toRingHom := by
    refine CommRingCat.hom_ext (AddMonoidAlgebra.ringHom_ext (fun c ↦ ?_) (fun x ↦ ?_))
    · change W.topIso.inv (AddMonoidAlgebra.lift k (chartAlg C.hom W) M t
          (AddMonoidAlgebra.single 0 c)) =
        AddMonoidAlgebra.lift k Γ((openOver W).left, ⊤) M ((Units.coeHom _).comp a)
          (AddMonoidAlgebra.single 0 c)
      rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single, ofAdd_zero, map_one, map_one,
        ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
      refine congrArg (fun φ ↦ φ.hom c) (show ((Scheme.ΓSpecIso (.of k)).inv ≫ C.hom.appTop ≫
        C.left.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op) ≫ W.topIso.inv =
          (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (W.ι ≫ C.hom).appTop from ?_)
      rw [← cancel_mono W.topIso.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      simp only [Scheme.Hom.appTop, Scheme.Opens.topIso_hom, Scheme.Hom.comp_app, Scheme.Opens.ι_app]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ ·) ?_
      refine Eq.trans (congrArg (C.hom.app ⊤ ≫ ·) ?_) (Category.assoc _ _ _).symm
      exact C.left.presheaf.map_comp _ _
    · change W.topIso.inv (AddMonoidAlgebra.lift k (chartAlg C.hom W) M t
          (AddMonoidAlgebra.single x 1)) =
        AddMonoidAlgebra.lift k Γ((openOver W).left, ⊤) M ((Units.coeHom _).comp a)
          (AddMonoidAlgebra.single x 1)
      rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single, one_smul, one_smul]
      rfl
  have h : openToChart hW ≫ BunUnipotent.charPoint t = (charactersEquiv M (openOver W)).symm a := by
    refine Over.OverMorphism.ext ?_
    change hW.isoSpec.hom ≫ Spec.map _ = (openOver W).left.toSpecΓ ≫ Spec.map _
    rw [IsAffineOpen.isoSpec_hom, ← hleft]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Spec.map_comp _ _).symm)
    exact Category.assoc _ _ _
  change W.topIso.hom (charactersEquiv M _ (openToChart hW ≫ BunUnipotent.charPoint t) m :
    Γ((openOver W).left, ⊤)) = t m
  rw [h, MulEquiv.apply_symm_apply]
  exact W.topIso.inv_hom_id_apply _

end AlgebraicGeometry.SplitTorus

namespace BunUnipotent.TwoCharts

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom] [IsIntegral C.left]
  [IsLocallyNoetherian C.left] {F : SchemeTorsor (scheme k M) C}

/-- **The degree of the line of a character** for two charts of a curve given by affine opens. -/
theorem exists_characterDegree [HasDerivedCategory.{w₁} C.left.Modules]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} (CommRingCat.of k))] {U₀ U₁ : C.left.Opens}
    [Nonempty ↑(U₀ ⊓ U₁)] (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (h₀₁ : IsAffineOpen (U₀ ⊓ U₁)) (hcov : U₀ ⊔ U₁ = ⊤)
    (c : TwoCharts M C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
      (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right))
    (hc₀ : c.chart₀ = chartι h₀) (hc₁ : c.chart₁ = chartι h₁) :
    ∃ d : M → ℤ, ∀ χ : M,
      let L := F.associatedBundle (FDComod.character k χ)
      let D := lineDifference (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀))
        (chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) (c.point (Multiplicative.ofAdd χ))
      (∃ (U : C.left.Opens) (s : Γ(L, U)), s ≠ 0) ∧
        (∀ (U : C.left.Opens) (s : Γ(L, U)), s ≠ 0 → L.sectionDegree C.hom s = d χ) ∧
        FiniteDimensional k (LinearMap.ker D) ∧
        FiniteDimensional k (chartAlg C.hom (U₀ ⊓ U₁) ⧸ LinearMap.range D) ∧
        (finrank k (chartAlg C.hom (U₀ ⊓ U₁) ⧸ LinearMap.range D) : ℤ) -
            finrank k (LinearMap.ker D) =
          (finrank k (Scheme.Modules.cohomologyModule C.hom
            (SheafOfModules.unit C.left.ringCatSheaf) 1) : ℤ) - 1 - d χ := by
  have hσ₀ : (openToChart h₀ ≫ c.sect₀) ≫ F.proj = openι U₀ := by
    exact (Category.assoc _ _ _).trans ((congrArg (openToChart h₀ ≫ ·)
      (c.sect₀_proj.trans hc₀)).trans (openToChart_chartι h₀))
  have hσ₁ : (openToChart h₁ ≫ c.sect₁) ≫ F.proj = openι U₁ := by
    exact (Category.assoc _ _ _).trans ((congrArg (openToChart h₁ ≫ ·)
      (c.sect₁_proj.trans hc₁)).trans (openToChart_chartι h₁))
  obtain ⟨d, hd⟩ := SplitTorus.exists_characterDegree F h₀ h₁ h₀₁ hcov hσ₀ hσ₁
    (openToChart h₀₁ ≫ charPoint c.point) (by
      have h := openToChart h₀₁ ≫= c.transition
      exact (openToChart_chartRes_assoc h₁ h₀₁ inf_le_right c.sect₁).symm.trans (h.trans
        ((comp_lift_assoc _ _ _ _).trans (congrArg (fun z ↦ lift z _ ≫ F.act)
          (openToChart_chartRes_assoc h₀ h₀₁ inf_le_left c.sect₀)))))
  refine ⟨d, fun χ ↦ ?_⟩
  have h := hd χ
  rw [charFun_openToChart h₀₁] at h
  exact h

end BunUnipotent.TwoCharts
