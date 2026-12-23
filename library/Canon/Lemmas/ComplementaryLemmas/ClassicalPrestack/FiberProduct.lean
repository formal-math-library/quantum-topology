import Canon.DerivedGeometry.ClassicalStack
import Mathlib.Algebra.Category.CommAlgCat.Monoidal

/-!
# Equivalences between fibre products of prestacks in groupoids

## Main results

* `ComplementaryLemmas.ClassicalPrestack.isEquivalence_fiberProductFst`: a base change of an equivalence
  is an equivalence.
* `ComplementaryLemmas.ClassicalPrestack.isEquivalence_fiberProductExtend`: a fibre product over a full
  subprestack is the fibre product over the whole.
* `ComplementaryLemmas.ClassicalPrestack.full_faithful_toFinal_spec`: the spectrum of the ground ring is
  final.
-/

namespace ComplementaryLemmas.ClassicalPrestack

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k]

/-- A base change of an equivalence of prestacks in groupoids is an equivalence. -/
theorem isEquivalence_fiberProductFst {X Y Z : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory) (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    [G.toFunctor.IsEquivalence] : (fiberProductFst F G).toFunctor.IsEquivalence := by
  have hff : (fiberProductFst F G).toFunctor.FullyFaithful :=
    { preimage {P Q} m :=
        { fst := m
          snd := G.toFunctor.preimage (P.iso.inv ≫ F.map m ≫ Q.iso.hom)
          w := by
            rw [G.toFunctor.map_preimage, P.iso.hom_inv_id_assoc]
            rfl }
      map_preimage m := rfl
      preimage_map {P Q} m := FiberProductPoint.Hom.ext rfl (G.toFunctor.map_injective (by
        rw [G.toFunctor.map_preimage]
        exact (Iso.inv_comp_eq _).2 m.w)) }
  have : (fiberProductFst F G).toFunctor.Full := hff.full
  have : (fiberProductFst F G).toFunctor.Faithful := hff.faithful
  have : (fiberProductFst F G).toFunctor.EssSurj := by
    refine ⟨fun x => ?_⟩
    let y := G.toFunctor.objPreimage (F.obj x)
    let e : G.obj y ≅ F.obj x := G.toFunctor.objObjPreimageIso (F.obj x)
    let f : Y.p.obj y ⟶ X.p.obj x :=
      eqToHom (G.w_obj y).symm ≫ Z.p.map e.hom ≫ eqToHom (F.w_obj x)
    have he : Z.p.IsHomLift f e.hom := inferInstance
    have : IsIso f := IsHomLift.isIso_of_lift_isIso Z.p f e.hom
    obtain ⟨y', φ, hφ⟩ := Y.exists_lift y f
    have := Y.isStronglyCocartesian_of_isHomLift f φ
    have : IsIso φ := Functor.IsStronglyCocartesian.isIso_of_base_isIso Y.p f φ
    have hG : Z.p.IsHomLift f (G.map φ) := inferInstance
    have hi : Z.p.IsHomLift (inv f) e.inv := IsIso.Iso.inv_hom e ▸ IsHomLift.inv Z.p f e.hom
    have h : Z.p.IsHomLift (inv f ≫ f) (e.inv ≫ G.map φ) := IsHomLift.comp Z.p _ _ _ _
    rw [IsIso.inv_hom_id] at h
    exact ⟨⟨x, y', e.symm ≪≫ G.toFunctor.mapIso (asIso φ), h⟩, ⟨Iso.refl _⟩⟩
  exact ⟨‹_›, ‹_›, ‹_›⟩

/-- Points of a fibre product over `Z` as points of the fibre product over a larger prestack. -/
def fiberProductExtend {X Y Z Z' : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory) (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (H : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory) :
    (fiberProduct F G).toBasedCategory ⥤ᵇ (fiberProduct (F.comp H) (G.comp H)).toBasedCategory where
  obj P := ⟨P.fst, P.snd, H.toFunctor.mapIso P.iso, by
    have := P.isHomLift
    exact (inferInstance : Z'.p.IsHomLift (𝟙 (X.p.obj P.fst)) (H.map P.iso.hom))⟩
  map m := ⟨m.fst, m.snd, (H.toFunctor.map_comp _ _).symm.trans
    ((congrArg H.toFunctor.map m.w).trans (H.toFunctor.map_comp _ _))⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- A fibre product over a full subprestack is the fibre product over the whole. -/
theorem isEquivalence_fiberProductExtend {X Y Z Z' : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory) (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (H : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory) [H.toFunctor.Full] [H.toFunctor.Faithful] :
    (fiberProductExtend F G H).toFunctor.IsEquivalence := by
  have hff : (fiberProductExtend F G H).toFunctor.FullyFaithful :=
    { preimage {P Q} m := ⟨m.fst, m.snd, H.toFunctor.map_injective
        ((H.toFunctor.map_comp _ _).trans (m.w.trans (H.toFunctor.map_comp _ _).symm))⟩
      map_preimage m := rfl
      preimage_map m := rfl }
  have : (fiberProductExtend F G H).toFunctor.Full := hff.full
  have : (fiberProductExtend F G H).toFunctor.Faithful := hff.faithful
  have : (fiberProductExtend F G H).toFunctor.EssSurj := by
    refine ⟨fun Q => ?_⟩
    obtain ⟨x, y, t, ht⟩ := Q
    obtain ⟨e, rfl⟩ : ∃ e : F.obj x ≅ G.obj y, H.toFunctor.mapIso e = t :=
      ⟨H.toFunctor.preimageIso t, Iso.ext (H.toFunctor.map_preimage t.hom)⟩
    exact ⟨⟨x, y, e, (H.isHomLift_iff _ _).1 ht⟩, ⟨Iso.refl _⟩⟩
  exact ⟨‹_›, ‹_›, ‹_›⟩

/-- `Spec k` is the final prestack over `k`. -/
theorem full_faithful_toFinal_spec :
    (ofFunctor (coyoneda.obj (op (CommAlgCat.of k k)))).toFinal.toFunctor.Full ∧
      (ofFunctor (coyoneda.obj (op (CommAlgCat.of k k)))).toFinal.toFunctor.Faithful := by
  have hff : (CategoryOfElements.π (coyoneda.obj (op (CommAlgCat.of k k)))).FullyFaithful :=
    { preimage {p q} m := CategoryOfElements.homMk p q m (CommAlgCat.isInitialSelf.hom_ext _ _) }
  exact ⟨hff.full, hff.faithful⟩

/-- There is one morphism to the final prestack. -/
theorem eq_toFinal {X : ClassicalPrestack k} (F : X.toBasedCategory ⥤ᵇ (base k).toBasedCategory) :
    F = X.toFinal := by
  obtain ⟨F, hF⟩ := F
  have : F = X.p := hF
  subst this
  rfl

end ComplementaryLemmas.ClassicalPrestack
