import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.QCohSections

/-!
# Quasi-coherent sheaves form a stable cocomplete infinity-category

When the modules over semifree algebras form presentable stable infinity-categories and base
change is left adjoint to restriction of scalars, the quasi-coherent sheaves on every prestack
form a stable infinity-category with all small colimits, and these are detected by the
evaluations at the points (Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*,
I.3.1.2).

## Main results

* `DerivedGeometry.Prestack.exists_qcohIso`: sheaves as coCartesian sections of modules.
* `DerivedGeometry.Prestack.qcoh_stable_cocomplete`: stability, colimits and their detection.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Quasi-coherent sheaves are the coCartesian sections of the modules along the algebras of the
points, compatibly with the evaluations. -/
theorem exists_qcohIso (hM : IsCoCartesianFibration (moduleFamilyProj k)) (Y : Prestack k) :
    ∃ Ψ : (coCartesianSections (moduleOneProj k)
        (fst _ (Δ[0] : SSet.{u + 1}) ≫ dgPoints.algebra Y) : SSet.{u + 1}) ≅
          (QCoh Y : SSet.{u + 1}),
      ∀ y, (Ψ.hom ≫ underlyingEvaluation Y y ≫ (moduleFibreIso _).inv) ≫
          (InfinityCat.fibre (moduleOneProj k) _).ι =
        coCartesianSectionsEval (moduleOneProj k) (fst _ _ ≫ dgPoints.algebra Y) y := by
  let pt := NFin.pt.{u + 1} 1
  let g : (dgPoints Y : SSet.{u + 1}) ⊗ Δ[0] ⟶ DGAlgebra k := fst _ _ ≫ dgPoints.algebra Y
  obtain ⟨ψ, hψ, hψι⟩ := exists_isIso_coCartesianSections_of_isPullback
    (isPullback_moduleOneProj (k := k)) hM g
  obtain ⟨χ, hχ, hχe⟩ := exists_isIso_coCartesianSections_fibre (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ NFin.{u + 1}) pt
  have hg : g ≫ lift (𝟙 (DGAlgebra k)) (SSet.const pt) =
      (dgPoints Y : SSet.{u + 1}) ◁ (SSet.const pt : (Δ[0] : SSet.{u + 1}) ⟶ NFin.{u + 1}) ≫
        dgPoints.algebra Y ▷ NFin.{u + 1} := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [g]
  have hev : ∀ y, ψ ≫ coCartesianSectionsEval (moduleFamilyProj k) _ y =
      coCartesianSectionsEval (moduleOneProj k) g y ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) pt).ι := fun y => by
    rw [coCartesianSectionsEval, coCartesianSectionsEval, comp_lift_const_assoc,
      ← MonoidalClosed.uncurry_natural_left, reassoc_of% hψι, whiskerRight_fst,
      Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc]
  revert ψ
  rw [hg]
  intro ψ hψ _ hev
  refine ⟨asIso ψ ≪≫ @asIso _ _ _ _ χ hχ, fun y => ?_⟩
  rw [← cancel_mono (InfinityCat.fibre (moduleFamilyToNFin k) pt).ι]
  have he : underlyingEvaluation Y y ≫ (moduleFibreIso ((dgPoints.algebra Y).app _ y)).inv ≫
      (InfinityCat.fibre (moduleOneProj k) _).ι ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) pt).ι =
      (QCoh Y).ι ≫ evaluation Y y ≫ (Mod _).ι := by
    rw [← fibreFibreIso_hom_ι]
    refine (congrArg (underlyingEvaluation Y y ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans ?_
    exact (Subcomplex.lift_ι_assoc _ _ _).trans (Category.assoc _ _ _)
  simp only [Category.assoc, Iso.trans_hom, asIso_hom]
  rw [he, ← hev, show evaluation Y y ≫ (Mod _).ι = coCartesianSectionsEval (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ NFin.{u + 1}) y from Subcomplex.lift_ι _ _]
  exact congrArg (ψ ≫ ·) (hχe y)

/-- **Quasi-coherent sheaves form a stable infinity-category with small colimits, detected by the
evaluations.** -/
theorem qcoh_stable_cocomplete [Quasicategory (DGAlgebra k)]
    (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)
    (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
    (hadj : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
        (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
        IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
          F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
            (underlying (modProj (algebraVertex R))).ι ≫ F ∧
          ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
            Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
              (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
                (InducedCategory.homMk G)))
    (Y : Prestack k) :
    IsStableCategory (QCoh Y : SSet.{u + 1}) ∧
      HasSmallColimits.{u} (QCoh Y : SSet.{u + 1}) ∧
      ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
        (d : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1}))
        (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌), ι₁ ≫ d = const x →
          (InfinityCat.IsColimitCocone d x ↔
            ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
              InfinityCat.IsColimitCocone (d ≫ underlyingEvaluation Y y)
                ((underlyingEvaluation Y y).app _ x)) := by
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have hsmall : ∀ (i : Fin 3) (n : SimplexCategoryᵒᵖ),
      Small.{u} ((Λ[2, i] : SSet.{u + 1}).obj n) := fun i n => by
    have : Finite ((Λ[2, i] : SSet.{u + 1}).obj n) := Subtype.finite
    exact Countable.toSmall _
  have hT := fun {s t : (DGAlgebra k) _⦋0⦌} (f : Edge s t) =>
    exists_isAssociatedFunctor_moduleOne hpres hM hst hadj f
  have hcol : ∀ (K : SSet.{u + 1}), (∀ n, Small.{u} (K.obj n)) → ∀ {s t : (DGAlgebra k) _⦋0⦌}
      (f : Edge s t), ∃ F, IsAssociatedFunctor (moduleOneProj k) f F ∧
        PreservesColimitsOfShape K F := fun K hK {s t} f =>
    let ⟨F, hF, hFc, _⟩ := hT f
    ⟨F, hF, hFc K hK⟩
  obtain ⟨Ψ, hΨ⟩ := exists_qcohIso hM Y
  have hS : IsStableCategory (QCoh Y : SSet.{u + 1}) :=
    isStableCategory_of_iso Ψ (isStableCategory_coCartesianSections hq rfl
      (isStableCategory_moduleOne hst)
      (fun v => exists_isFinalCone_moduleOne hpres v (hsmall 2))
      (fun v => hasColimitsOfShape_moduleOne hpres v (hsmall 0))
      (fun f => by
        obtain ⟨F, hF, hFc, hF₀⟩ := hT f
        exact ⟨F, hF, hFc _ (hsmall 0), hF₀⟩))
  refine ⟨hS, fun K hK p => ?_, fun K hK d x hx => ?_⟩
  · have := hS.quasicategory
    obtain ⟨h, x, rfl, hh⟩ := HasColimitsOfShape.of_iso Ψ (hasColimitsOfShape_coCartesianSections
      (L := K) hq rfl (fun v => hasColimitsOfShape_moduleOne hpres v hK) (hcol K hK)) p
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    rw [← hc, ← ha] at hh
    exact ⟨c, hh.sset⟩
  · rw [← isColimitCocone_comp_iso_iff Ψ.inv d x,
      isColimitCocone_coCartesianSections_iff (L := K) hq rfl
        (fun v => hasColimitsOfShape_moduleOne hpres v hK) (hcol K hK)
        (fun y => Ψ.hom ≫ underlyingEvaluation Y y ≫ (moduleFibreIso _).inv) hΨ
        (ι₁_comp_comp_eq_const Ψ.inv hx)]
    refine forall_congr' fun y => ?_
    rw [← isColimitCocone_comp_iso_iff (moduleFibreIso ((dgPoints.algebra Y).app _ y)).inv
      (d ≫ underlyingEvaluation Y y) _]
    refine iff_of_eq (congrArg₂ IsColimitCocone
      (by rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]) ?_)
    exact congrArg (fun z => (moduleFibreIso _).inv.app _ ((underlyingEvaluation Y y).app _ z))
      (ConcreteCategory.congr_hom (NatTrans.congr_app Ψ.inv_hom_id (op ⦋0⦌)) x)

end DerivedGeometry.Prestack
