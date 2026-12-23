import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.QCohSections

/-!
# Sections of modules over a family of semifree algebras

For a map `g : K ⟶ DGAlgebra k` the coCartesian sections of the family of modules over `g` and
pointed finite sets have as underlying infinity-category the coCartesian sections of the modules
over `g`, compatibly with the values at the vertices of `K`.

## Main definitions and results

* `DerivedGeometry.moduleSectionsEval g a`: the value at `a`;
* `DerivedGeometry.exists_moduleSectionsIso`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u + 1}}

/-- The coCartesian sections of the family of modules over `g` and pointed finite sets. -/
noncomputable abbrev moduleSections (g : K ⟶ DGAlgebra k) :
    ((ihom K).obj (moduleFamily k) ⊗ NFin.{u + 1}).Subcomplex :=
  coCartesianSections (moduleFamilyProj k) (g ▷ NFin.{u + 1})

/-- Their underlying simplicial set: the sections with one position. -/
noncomputable abbrev moduleSectionsUnderlying (g : K ⟶ DGAlgebra k) :=
  underlying (coCartesianSectionsProj (moduleFamilyProj k) (g ▷ NFin.{u + 1}))

/-- The value of a section at a vertex, over the algebra there. -/
theorem range_moduleSectionsValue_le (g : K ⟶ DGAlgebra k) (a : K _⦋0⦌) :
    Subcomplex.range ((moduleSectionsUnderlying g).ι ≫
        coCartesianSectionsEval (moduleFamilyProj k) (g ▷ NFin.{u + 1}) a) ≤
      Mod (g.app _ a) := by
  refine range_le_fibre _ _ _ ?_
  rw [← lift_fst (moduleFamilyToAlgebra k) (moduleFamilyToNFin k), ← Category.assoc,
    ← moduleFamilyProj, Category.assoc, Category.assoc,
    reassoc_of% coCartesianSectionsEval_comp (moduleFamilyProj k) (g ▷ NFin.{u + 1}) a,
    whiskerRight_fst, lift_fst_assoc, SSet.const_comp, comp_const]

/-- The value at a vertex of the sections with one position. -/
noncomputable def moduleSectionsEval (g : K ⟶ DGAlgebra k) (a : K _⦋0⦌) :
    (moduleSectionsUnderlying g : SSet.{u + 1}) ⟶
      (underlying (modProj (g.app _ a)) : SSet.{u + 1}) :=
  Subcomplex.lift (Subcomplex.lift _ (range_moduleSectionsValue_le g a)) (range_le_fibre _ _ _ (by
    rw [modProj, Subcomplex.lift_ι_assoc, Category.assoc,
      ← lift_snd (moduleFamilyToAlgebra k) (moduleFamilyToNFin k), ← moduleFamilyProj,
      ← Category.assoc (coCartesianSectionsEval _ _ _), coCartesianSectionsEval_comp,
      Category.assoc, whiskerRight_snd, lift_snd]
    exact fibre_ι_comp _ _))

/-- The value is that of the family. -/
theorem moduleSectionsEval_ι (g : K ⟶ DGAlgebra k) (a : K _⦋0⦌) :
    moduleSectionsEval g a ≫ (underlying (modProj (g.app _ a))).ι ≫ (Mod (g.app _ a)).ι =
      (moduleSectionsUnderlying g).ι ≫
        coCartesianSectionsEval (moduleFamilyProj k) (g ▷ NFin.{u + 1}) a := by
  rw [moduleSectionsEval, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]

/-- The sections with one position are the coCartesian sections of the modules, compatibly with
the values. -/
theorem exists_moduleSectionsIso (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (g : K ⟶ DGAlgebra k) :
    ∃ Ψ : (coCartesianSections (moduleOneProj k) (fst _ (Δ[0] : SSet.{u + 1}) ≫ g) :
        SSet.{u + 1}) ≅ (moduleSectionsUnderlying g : SSet.{u + 1}),
      ∀ a, (Ψ.hom ≫ moduleSectionsEval g a ≫ (moduleFibreIso _).inv) ≫
          (InfinityCat.fibre (moduleOneProj k) _).ι =
        coCartesianSectionsEval (moduleOneProj k) (fst _ _ ≫ g) a := by
  let pt := NFin.pt.{u + 1} 1
  let g₀ : K ⊗ Δ[0] ⟶ DGAlgebra k := fst _ _ ≫ g
  obtain ⟨ψ, hψ, hψι⟩ := exists_isIso_coCartesianSections_of_isPullback
    (isPullback_moduleOneProj (k := k)) hM g₀
  obtain ⟨χ, hχ, hχe⟩ := exists_isIso_coCartesianSections_fibre (moduleFamilyProj k)
    (g ▷ NFin.{u + 1}) pt
  have hg : g₀ ≫ lift (𝟙 (DGAlgebra k)) (SSet.const pt) =
      K ◁ (SSet.const pt : (Δ[0] : SSet.{u + 1}) ⟶ NFin.{u + 1}) ≫ g ▷ NFin.{u + 1} := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [g₀]
  have hev : ∀ a, ψ ≫ coCartesianSectionsEval (moduleFamilyProj k) _ a =
      coCartesianSectionsEval (moduleOneProj k) g₀ a ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) pt).ι := fun a => by
    rw [coCartesianSectionsEval, coCartesianSectionsEval, comp_lift_const_assoc,
      ← MonoidalClosed.uncurry_natural_left, reassoc_of% hψι, whiskerRight_fst,
      Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc]
  revert ψ
  rw [hg]
  intro ψ hψ _ hev
  refine ⟨asIso ψ ≪≫ @asIso _ _ _ _ χ hχ, fun a => ?_⟩
  rw [← cancel_mono (InfinityCat.fibre (moduleFamilyToNFin k) pt).ι]
  have he : moduleSectionsEval g a ≫ (moduleFibreIso (g.app _ a)).inv ≫
      (InfinityCat.fibre (moduleOneProj k) _).ι ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) pt).ι =
      (moduleSectionsUnderlying g).ι ≫
        coCartesianSectionsEval (moduleFamilyProj k) (g ▷ NFin.{u + 1}) a := by
    rw [← moduleSectionsEval_ι, ← fibreFibreIso_hom_ι]
    exact congrArg (moduleSectionsEval g a ≫ ·) (Iso.inv_hom_id_assoc _ _)
  simp only [Category.assoc, Iso.trans_hom, asIso_hom]
  rw [he, ← hev]
  exact congrArg (ψ ≫ ·) (hχe a)

end DerivedGeometry
