import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ArcClasses
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CurveIso
import Canon.Other.Proofs.Lemmas.TQFT.Extended.PointAutomorphism

/-!
# Automorphisms of elbows

An elbow between two points has no automorphisms: bent into an automorphism of the identity of a
point, one is trivial. A framed 2-cell from a framed elbow to itself with invertible oriented
class is therefore the identity.

## Main results

* `CobordismLow.eq_id_of_isIso_evaluation`, `CobordismLow.eq_id_of_isIso_coevaluation`.
* `CobordismLow.FramedTwoCell.eq_id_of_isIso_oriented`, `eq_of_isIso_oriented`: the framed form.
* `CobordismLow.FramedTwoCell.isIso_of_isIso_oriented`: invertible oriented classes between
  connected bordisms of arcs come from invertible classes.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

open Canon Canon.Bord2.Oriented SymmetricMonoidalBicategoryData

/-- An invertible 2-cell from the evaluation of a point to itself is the identity. -/
theorem eq_id_of_isIso_evaluation (a : ℤˣ) (t : (pointCellData a).ev ⟶ (pointCellData a).ev)
    [IsIso t] : t = 𝟙 _ := by
  let d := (pointCellData a).dualData (isCoherent_pointCellData a)
  have := d.isEquivalence_evFunctor d.dual
  let F := d.evFunctor d.dual
  let ι : F.obj (𝟙 d.dual) ≅ d.ev :=
    whiskerRightIso (tensorId (pointCellData a).plus d.dual) _ ≪≫ λ_ d.ev
  let t' : d.ev ≅ d.ev := @asIso _ _ _ _ t ‹IsIso t›
  have h : F.preimage (ι.hom ≫ t'.hom ≫ ι.inv) = 𝟙 (𝟙 d.dual) :=
    BordismPoints.hom_eq_id_of_iso (-a) (F.preimageIso (ι ≪≫ t' ≪≫ ι.symm))
  have ht : ι.hom ≫ t'.hom ≫ ι.inv = 𝟙 _ := by
    rw [← F.map_preimage (ι.hom ≫ t'.hom ≫ ι.inv), h, F.map_id]
  change t'.hom = 𝟙 d.ev
  rw [← cancel_epi ι.hom, ← cancel_mono ι.inv, Category.assoc, ht]
  simp

/-- An invertible 2-cell from the coevaluation of a point to itself is the identity. -/
theorem eq_id_of_isIso_coevaluation (a : ℤˣ)
    (t : (pointCellData a).coev ⟶ (pointCellData a).coev) [IsIso t] : t = 𝟙 _ := by
  let adj := (pointCellData a).coevAdjunction (isCoherent_pointCellData a)
  refine (Bicategory.conjugateEquiv adj adj).injective ?_
  rw [Bicategory.conjugateEquiv_id]
  exact eq_id_of_isIso_evaluation a _

/-- Having no automorphisms is invariant under isomorphisms. -/
theorem eq_id_of_isIso_of_iso {C : Type*} [Category C] {A B : C} (e : A ≅ B)
    (h : ∀ t : B ⟶ B, IsIso t → t = 𝟙 _) (t : A ⟶ A) (ht : IsIso t) : t = 𝟙 _ := by
  have := h (e.inv ≫ t ≫ e.hom) inferInstance
  rw [← cancel_epi e.inv, ← cancel_mono e.hom, Category.assoc, this]
  simp

/-- Where an image has no automorphisms, a morphism with invertible image, moved along
isomorphisms to objects with equal images, has the image of an equality. -/
theorem map_eq_eqToHom_of_isIso {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B A' B' : C}
    (i : A' ≅ A) (j : B' ≅ B) (he : F.obj A' = F.obj B')
    (h : ∀ t : F.obj A ⟶ F.obj A, IsIso t → t = 𝟙 _) (x : A ⟶ B) [IsIso (F.map x)] :
    F.map (i.hom ≫ x ≫ j.inv) = eqToHom he := by
  have hz : IsIso (F.map (i.hom ≫ x ≫ j.inv) ≫ eqToHom he.symm) := by
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  have := eq_id_of_isIso_of_iso (F.mapIso i) h _ hz
  rw [← cancel_mono (eqToHom he.symm), this]
  simp

/-- Framings of one surface with positive change have the same orientation. -/
theorem FramedSurface.orientation_eq_of_det2_pos {S T : FramedSurface}
    (hc : S.carrier = T.carrier)
    (hdet : ∀ q ∈ S.carrier, 0 < det2 (FramedSurface.changeMatrix S T q)) :
    T.orientation = S.orientation :=
  FramedSurface.orientation_eq hc.symm fun q hq ↦ by
    have hq' : q ∈ S.carrier := hc ▸ hq
    have hd : 0 < (Matrix.of (FramedSurface.changeMatrix S T q)).det := by
      rw [Matrix.det_fin_two]
      exact hdet q hq'
    exact ⟨hq', _, hd.ne', (FramedSurface.recombine_changeMatrix hc q).symm,
      (detSign_of_pos hd).symm⟩

/-- Connected framed bordisms are isomorphic to two with the same oriented bordism. -/
theorem FramedBordism.exists_iso_oriented_eq {X Y : FramedPoints} {M N : FramedBordism X Y}
    (hM : IsPreconnected M.curve) (hN : IsPreconnected N.curve) (hne : M.curve.Nonempty)
    (hne' : N.curve.Nonempty) :
    ∃ (M₁ N₁ : FramedBordism X Y) (_ : M₁ ≅ M) (_ : N₁ ≅ N),
      M₁.toSurface = M.toSurface ∧ M₁.oriented = N₁.oriented := by
  obtain ⟨M₀, M', hs, hc, hdet, ⟨i⟩, ⟨j⟩⟩ := exists_iso_reframed hM hN hne hne'
  refine ⟨M₀.withLength _ (le_max_left M₀.length M'.length),
    M'.withLength _ (le_max_right M₀.length M'.length),
    FramedTwoCell.shapeIso _ M₀ rfl ≪≫ i, FramedTwoCell.shapeIso _ M' rfl ≪≫ j, hs, ?_⟩
  exact Canon.MooreBordism.ext rfl (eq_of_cylinder_eq
    ((cylinder_oriented _).trans ((FramedSurface.orientation_eq_of_det2_pos hc.symm hdet).symm.trans
      (cylinder_oriented _).symm)))

namespace FramedTwoCell

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

/-- Where the oriented bordism has no automorphisms, a framed 2-cell from a bordism of arcs to
itself with invertible oriented class is the identity. -/
theorem eq_id_of_isIso_oriented (hM : M.toSurface.ReachesEnds)
    (hrigid : ∀ t : M.oriented ⟶ M.oriented, IsIso t → t = 𝟙 _) (x : M ⟶ M)
    (h : IsIso (FramedTwoCell.oriented x)) : x = 𝟙 M :=
  eq_id_of_oriented hM x (hrigid _ h)

/-- Where the oriented bordism of the source has no automorphisms, a framed 2-cell out of arcs
with invertible oriented class is equal to every invertible one. -/
theorem eq_of_isIso_oriented (hM : M.toSurface.ReachesEnds)
    (hrigid : ∀ t : M.oriented ⟶ M.oriented, IsIso t → t = 𝟙 _) (x y : M ⟶ N) [IsIso y]
    (h : IsIso (FramedTwoCell.oriented x)) : x = y := by
  have hiso : IsIso ((orientedFunctor X Y).map (x ≫ inv y)) := by
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' h inferInstance
  calc x = (x ≫ inv y) ≫ y := by simp
    _ = y := by
      rw [eq_id_of_isIso_oriented hM hrigid (x ≫ inv y) (orientedFunctor_map (x ≫ inv y) ▸ hiso),
        Category.id_comp]

/-- Between connected bordisms of arcs without oriented automorphisms a framed 2-cell with
invertible oriented class is invertible. -/
theorem isIso_of_isIso_oriented (hM : M.toSurface.ReachesEnds) (hc : IsPreconnected M.curve)
    (hc' : IsPreconnected N.curve) (hne : M.curve.Nonempty) (hne' : N.curve.Nonempty)
    (hrigid : ∀ t : M.oriented ⟶ M.oriented, IsIso t → t = 𝟙 _) (x : M ⟶ N)
    (h : IsIso (FramedTwoCell.oriented x)) : IsIso x := by
  obtain ⟨M₁, N₁, i, j, hs, he⟩ := FramedBordism.exists_iso_oriented_eq hc hc' hne hne'
  have hx : IsIso ((orientedFunctor X Y).map x) := h
  have := isIso_of_oriented_eq_eqToHom (hs ▸ hM) (i.hom ≫ x ≫ j.inv) he
    (map_eq_eqToHom_of_isIso (orientedFunctor X Y) i j he hrigid x)
  rw [show x = i.inv ≫ (i.hom ≫ x ≫ j.inv) ≫ j.hom by simp]
  infer_instance

end FramedTwoCell

end CobordismLow
