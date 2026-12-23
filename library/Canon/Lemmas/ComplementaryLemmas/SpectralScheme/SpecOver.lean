import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.Spec

/-!
# Spectra of ring spectra over a base

The derived scheme `Spec B` of a ring spectrum `B` under `R` is a derived scheme over `R`,
functorially in `B`.

## Main definitions

* `ComplementaryLemmas.SpectralScheme.specMap`: the map `Spec B → Spec A` of a map `A → B`.
* `ComplementaryLemmas.SpectralScheme.specOver`: the derived schemes `Spec B` over `R`.
-/

open CategoryTheory Opposite TopologicalSpace FurtherNotions AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

/-- The map `Spec B → Spec A` of a map `A → B` of ring spectra. -/
def specMap {A B : CommutativeRingSpectrum} (φ : A ⟶ B) : spec B ⟶ spec A :=
  InducedCategory.homMk
    { left := Spec.map (homotopyRing.map φ)
      right :=
        { base := 𝟙 _
          c := { app _ := φ
                 naturality _ _ _ := (Category.id_comp φ).trans (Category.comp_id φ).symm } }
      w := PresheafedSpace.hext _ _ rfl (heq_of_eq (NatTrans.ext (funext fun U => by
        have h := (Spec.map (homotopyRing.map φ)).naturality
          (homOfLE (le_top : (Opens.map (toPointSpace A).base).obj U.unop ≤ ⊤)).op
        refine (Category.assoc _ _ _).trans ((congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) h).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (Scheme.ΓSpecIso_inv_naturality (homotopyRing.map φ)).symm).trans ?_)
        exact Category.assoc _ _ _))) }

/-- The derived schemes `Spec B` over `R` of the ring spectra `B` under `R`. -/
def specOver (R : CommutativeRingSpectrum) : (Under R)ᵒᵖ ⥤ CostructuredArrow functions (op R) where
  obj B := CostructuredArrow.mk (Y := spec B.unop.right) B.unop.hom.op
  map f := CostructuredArrow.homMk (specMap f.unop.right)
    (congrArg Quiver.Hom.op (Under.w f.unop))
  map_id _ := CostructuredArrow.hom_ext _ _ (InducedCategory.hom_ext (CommaMorphism.ext
    ((congrArg Spec.map (homotopyRing.map_id _)).trans (Spec.map_id _)) rfl))
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (InducedCategory.hom_ext (CommaMorphism.ext
    ((congrArg Spec.map (homotopyRing.map_comp _ _)).trans (Spec.map_comp _ _))
    (PresheafedSpace.hext _ _ rfl (heq_of_eq (NatTrans.ext (funext fun _ => rfl))))))

end ComplementaryLemmas.SpectralScheme
