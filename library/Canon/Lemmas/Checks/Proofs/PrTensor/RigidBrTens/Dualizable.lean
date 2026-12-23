/-
3-dualizability of a presented RigidBrTens over BrTens.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.LabelEquiv
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.LabelFunctor
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.ObjectDuals
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.TwoCells

/-!
# A presented `RigidBrTens` is 3-dualizable

Let a space presented as `RigidBrTens` map to one presented as `BrTens`, labels to labels. When
labelled 1-morphisms have adjoints and are equivalences as soon as their images are, the space is
3-dualizable.

* `BraidedDualizability.RigidSpace.nonempty_iso_iff`: 1-morphisms between labels are isomorphic
  exactly when they label one morphism of the category on points.
* `BraidedDualizability.RigidSpace.isIso_of_isIso_map`: the map detects invertible endomorphisms.
* `BraidedDualizability.RigidSpace.isKDualizable_three`: 3-dualizability.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*.
-/

universe v u

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace PrTensor
open scoped Bicategory

namespace BraidedDualizability.RigidSpace

open Reading FramedPart FramedPointing BrTensModel

section Labels

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation S A) {X Y Z : (oneLabels P).Bicat (oneComparison P)}

/-- The morphism of the category on points labelled by a 1-morphism between labels. -/
noncomputable abbrev pointHom (f : X ⟶ Y) :
    Objects.objLabel P X.val ⟶ Objects.objLabel P Y.val :=
  Objects.arrLabel P ((oneLabels P).label (oneComparison P) f)

/-- 1-morphisms between labels are isomorphic exactly when they label one morphism. -/
theorem nonempty_iso_iff (f g : X ⟶ Y) : Nonempty (f ≅ g) ↔ pointHom P f = pointHom P g := by
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  let L := oneLabels P
  refine ⟨fun ⟨i⟩ => ?_, fun h => ?_⟩
  · exact congrArg (hoPointsFunctor P.monoidal 1).map (hoCat.homMk_eq_of_isEquivalentObj
      (isEquivalentObj_of_hoCat_iso (isComplete_oneHom P X.val Y.val)
        ⟨L.cellHom _ i.hom, L.cellHom _ i.inv, congrArg (L.cellHom _) i.hom_inv_id,
          congrArg (L.cellHom _) i.inv_hom_id⟩))
  · obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isComplete_oneHom P X.val Y.val) _ _).2
        (π₀_mk_eq_of_homMk_eq P.complete ((hoPointsFunctor P.monoidal 1).map_injective h)))
    exact ⟨⟨L.cell _ i.hom, L.cell _ i.inv, L.cellHom_injective _ i.hom_inv_id,
      L.cellHom_injective _ i.inv_hom_id⟩⟩

/-- A composite labels the composite. -/
theorem pointHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pointHom P (f ≫ g) = pointHom P f ≫ pointHom P g :=
  (Objects.arrLabel_composite P (oneComposite S ((oneLabels P).label (oneComparison P) f)
    ((oneLabels P).label (oneComparison P) g)).2).symm

/-- An identity labels the identity. -/
theorem pointHom_id : pointHom P (𝟙 X) = 𝟙 _ :=
  Objects.arrLabel_regular P X.val

end Labels

variable {k : Type u} [Field k] {S : SubBrTens k} {A' A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P' : BrTensPresentation S A'} {P : BrTensPresentation (⊤ : SubBrTens k) A} {F : A' ⟶ A}

variable (h : P'.toBrTensLabels.IsCarried P.toBrTensLabels F)
  (heq : ∀ {X : LabelBicat P'} (f : X ⟶ X),
    (∃ g : topIndex P X ⟶ topIndex P X,
      Nonempty (topHom P f ≫ g ≅ 𝟙 _) ∧ Nonempty (g ≫ topHom P f ≅ 𝟙 _)) →
    ∃ g : X ⟶ X, Nonempty (f ≫ g ≅ 𝟙 X) ∧ Nonempty (g ≫ f ≅ 𝟙 X))

include h heq in
/-- When 1-morphisms between labels are equivalences as soon as their images are, the map detects
invertible endomorphisms of the category on points. -/
theorem isIso_of_isIso_map {x : gammaLevel (hoPointsDiagram P'.monoidal.1) 1} (a : x ⟶ x)
    (ha : IsIso ((gammaFunctor (hoPointsMap P'.monoidal.1 P.monoidal.1 F) 1).map a)) :
    IsIso a := by
  obtain ⟨X, ⟨i⟩⟩ := Objects.exists_objLabel_iso P' x
  obtain ⟨C, hC⟩ := Objects.arrLabel_surjective P' (i.hom ≫ a ≫ i.inv)
  let f : (⟨X⟩ : LabelBicat P') ⟶ ⟨X⟩ := C
  have hf : IsIso (pointHom P (topHom P f)) := by
    let G := gammaFunctor (hoPointsMap P'.monoidal.1 P.monoidal.1 F) 1
    have e : pointHom P (topHom P f) = ((labelIso h X).symm ≪≫
        (G.mapIso i ≪≫ @asIso _ _ _ _ (G.map a) ha ≪≫ G.mapIso i.symm) ≪≫ labelIso h X).hom := by
      rw [Iso.trans_hom, Iso.symm_hom, Iso.eq_inv_comp]
      refine (map_arrLabel h C).symm.trans ?_
      rw [hC]
      simp [G]
    exact e ▸ Iso.isIso_hom _
  obtain ⟨D, hD⟩ := Objects.arrLabel_surjective P (inv (pointHom P (topHom P f)))
  let g : topIndex P (⟨X⟩ : LabelBicat P') ⟶ topIndex P (⟨X⟩ : LabelBicat P') := D
  have hg : pointHom P g = inv (pointHom P (topHom P f)) := hD
  obtain ⟨g', h₁, h₂⟩ := heq f ⟨g, (nonempty_iso_iff P _ _).2 (by
      rw [pointHom_comp, pointHom_id, hg, IsIso.hom_inv_id]),
    (nonempty_iso_iff P _ _).2 (by rw [pointHom_comp, pointHom_id, hg, IsIso.inv_hom_id])⟩
  rw [nonempty_iso_iff, pointHom_comp, pointHom_id] at h₁ h₂
  have hb : IsIso (i.hom ≫ a ≫ i.inv) := hC ▸ ⟨pointHom P' g', h₁, h₂⟩
  have := IsIso.of_isIso_comp_left i.hom (a ≫ i.inv)
  exact IsIso.of_isIso_comp_right a i.inv

include h heq in
/-- **A presented `RigidBrTens` is 3-dualizable** when it maps to a presented `BrTens`, labels to
labels, its labelled 1-morphisms have adjoints, and they are equivalences as soon as their images
are. -/
theorem isKDualizable_three (hS : S.IsRigidBrTens)
    (hadj : ∀ {X Y : LabelBicat P'} (f : X ⟶ Y),
      (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f)) : IsKDualizable 3 A' := by
  refine ⟨admitsAdjoints_one_deloopingSpace P'.monoidal.1
    (exists_exactPairing_of_carriesLabels hS h (isIso_of_isIso_map h heq)), fun j hj hj' => ?_⟩
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  · refine AdmitsAdjointCells.admitsAdjoints (fun m => P'.complete.2.1 m.unop)
      (admitsAdjointCells_one_of_markedBicat P'.complete (Set.range P'.obj)
        (fun x => (P'.obj_essSurj x).elim fun X e => ⟨_, ⟨X, rfl⟩, e⟩) ?_)
    rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩ f
    exact exists_adjunctions_oneBicat P' hadj f
  · exact (admitsAdjointCells_two hS P').admitsAdjoints fun m => P'.complete.2.1 m.unop

end BraidedDualizability.RigidSpace
