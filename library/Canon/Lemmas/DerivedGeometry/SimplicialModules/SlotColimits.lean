import Canon.Lemmas.Algebra.SimplicialModules.TensorAdjunction
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PairTransport
import Canon.Lemmas.DerivedGeometry.SimplicialModules.TensorTransport
import Canon.Lemmas.InfinityCat.AdjunctionFinal

/-!
# Transports of pairs of modules over a simplicial algebra preserve colimits

Tensoring with a fixed module is, on complexes of modules over a simplicial algebra, a left
adjoint with a derived right adjoint.  So the transport of pairs with a fixed member is, on
localisations, a left adjoint and preserves colimits.

## Main results

* `DerivedGeometry.exists_adjunction_slotTransport`.
* `DerivedGeometry.preservesColimitsOfShape_of_slotTransport`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization SimplicialDifferential CobordismGeneral.Localisation

namespace DerivedGeometry

/-- Let `fr` resolve the objects of `E` by those of `B`, up to arrows `δ` that `l` inverts.  A map
that is `T` on resolutions is `Φ` when `Φ` is `T` on resolutions, up to such arrows `ε`. -/
theorem areNaturallyEquivalent_of_resolution {E B : Type (u + 1)} [Category.{u} E] [Category.{u} B]
    {D : SSet.{u + 1}} [Quasicategory D] {l : nerve E ⟶ D} {W : MorphismProperty E}
    (hl : ∀ e, nerveEdges W e → D.IsInvertibleEdge (l.app _ e)) {fc : E ⥤ B} {fr : B ⥤ E}
    {T : B ⥤ B} {Φ : E ⥤ E} (δ : fc ⋙ fr ⟶ 𝟭 E) (hδ : ∀ X, W (δ.app X))
    (ε : (fc ⋙ fr) ⋙ (fc ⋙ T) ⋙ fr ⟶ Φ) (hε : ∀ X, W (ε.app X)) {L : D ⟶ D}
    (hL : AreNaturallyEquivalent ((nerveMap fr ≫ l) ≫ L)
      (nerveMap ((fr ⋙ fc) ⋙ T) ≫ nerveMap fr ≫ l)) :
    AreNaturallyEquivalent (l ≫ L) (nerveMap Φ ≫ l) := by
  have h₁ := areNaturallyEquivalent_of_natEquiv (natEquiv_nerveMap_comp_of_app hl δ hδ)
  have h₂ := areNaturallyEquivalent_of_natEquiv (natEquiv_nerveMap_comp_of_app hl ε hε)
  have e₁ : nerveMap (fc ⋙ fr) = nerveMap fc ≫ nerveMap fr := rfl
  have e₂ : nerveMap ((fc ⋙ fr) ⋙ (fc ⋙ T) ⋙ fr) =
    nerveMap fc ≫ nerveMap ((fr ⋙ fc) ⋙ T) ≫ nerveMap fr := rfl
  have e₃ : nerveMap (𝟭 E) = 𝟙 (nerve E) := rfl
  rw [e₁, e₃, Category.id_comp, Category.assoc] at h₁
  rw [e₂, Category.assoc, Category.assoc] at h₂
  have h₃ := hL.comp_left (nerveMap fc)
  rw [← Category.assoc] at h₃
  exact (h₁.symm.comp_right L).trans (h₃.trans h₂)

/-- Let `fr` and `fc` pass between `E` and resolutions in `B`, up to arrows that are inverted.  A
functor on `E` that is on resolutions a left adjoint with a derived right adjoint is, on
localisations, a left adjoint. -/
theorem exists_adjunction_of_resolution {E B : Type (u + 1)} [Category.{u} E] [Category.{u} B]
    {D : SSet.QCat.{u + 1}} {l : nerve E ⟶ D.obj} {V : MorphismProperty E}
    (hl : IsLocalizationAt (nerveEdges V) l) {W : MorphismProperty B} [W.IsStableUnderComposition]
    (hW : ∀ {P Q : B} (f : P ⟶ Q) [IsIso f], W f) {fc : E ⥤ B} {fr : B ⥤ E}
    (hj : IsLocalizationAt (nerveEdges W) (nerveMap fr ≫ l))
    (hfc : ∀ {X Y : E} (f : X ⟶ Y), V f ↔ W (fc.map f))
    (hfr : ∀ {P Q : B} (f : P ⟶ Q), W f → V (fr.map f)) (ρ : fr ⋙ fc ⟶ 𝟭 B)
    (hρ : ∀ K, W (ρ.app K)) (δ : fc ⋙ fr ⟶ 𝟭 E) (hδ : ∀ X, fc.map (δ.app X) = ρ.app (fc.obj X))
    {T r C : B ⥤ B} (adj : T ⊣ r) (c : 𝟭 B ⟶ C) (hc : ∀ K, W (c.app K))
    (hCr : ∀ ⦃P Q : B⦄ (f : P ⟶ Q), W f → W (r.map (C.map f)))
    (hrc : ∀ K, W (r.map (c.app (C.obj K)))) {Φ : E ⥤ E}
    (hΦ : ∀ {X Y : E} (f : X ⟶ Y), V f → V (Φ.map f)) (β : fc ⋙ T ≅ Φ ⋙ fc) :
    ∃ (L R : D ⟶ D), AreNaturallyEquivalent (l ≫ L.hom) (nerveMap Φ ≫ l) ∧
      Nonempty (InfinityCat.Adjunction L R) := by
  have := D.property
  have hT {X Y : E} (f : X ⟶ Y) (hf : V f) : W (T.map (fc.map f)) := by
    have e : T.map (fc.map f) = β.hom.app X ≫ fc.map (Φ.map f) ≫ β.inv.app Y :=
      (NatIso.naturality_2 β f).symm
    rw [e]
    exact W.comp_mem _ _ (hW _) (W.comp_mem _ _ ((hfc _).1 (hΦ f hf)) (hW _))
  have hδ' X : V (δ.app X) := (hfc _).2 (hδ X ▸ hρ _)
  have hV {X Y Z : E} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : V f) (hg : V g) : V (f ≫ g) :=
    (hfc _).2 (fc.map_comp f g ▸ W.comp_mem _ _ ((hfc f).1 hf) ((hfc g).1 hg))
  let j : nerveQCat B ⟶ D := ObjectProperty.homMk (nerveMap fr ≫ l)
  have hj : IsLocalizationAt (nerveEdges W) j.hom := hj
  obtain ⟨L, R, hL, -, hadj⟩ := exists_adjunction_of_replacements hj hj adj (𝟙 _) ρ c
    (fun K => hW (𝟙 K)) hρ hc (fun _ _ f hf => hT (fr.map f) (hfr f hf)) hCr
    (fun K => by rw [NatTrans.id_app, T.map_id]; exact hW _)
    (fun K => hδ (fr.obj K) ▸ hT _ (hδ' _)) hrc
  let ε : (fc ⋙ fr) ⋙ (fc ⋙ T) ⋙ fr ⟶ Φ :=
    Functor.whiskerLeft (fc ⋙ fr) (Functor.whiskerRight β.hom fr) ≫
      Functor.whiskerLeft (fc ⋙ fr) (Functor.whiskerLeft Φ δ) ≫ Functor.whiskerRight δ Φ
  exact ⟨L, R, areNaturallyEquivalent_of_resolution hl.1 δ hδ' ε (fun X =>
    hV (hfr _ (hW (β.hom.app _))) (hV (hδ' _) (hΦ _ (hδ' X)))) hL, hadj⟩

open SimplicialModuleTuple

variable {k : Type u} [CommRing k] {A : SimplicialObject (CommAlgCat.{u} k)}
  {F : (base k).Fiber (A, FinPtd.of.{u + 1} 2) ⥤ (base k).Fiber (singleBase A)}
  (ι : 𝟭 _ ⋙ Functor.Fiber.fiberInclusion ⟶ F ⋙ Functor.Fiber.fiberInclusion)
  (hι : ∀ X, (base k).IsStronglyCocartesian (positionBase A (FinPtd.fold 2)) (ι.app X))
include ι hι

/-- **The transport of pairs with a fixed member is, on localisations, a left adjoint.** -/
theorem exists_adjunction_slotTransport (N : (base k).Fiber (singleBase A))
    {D : SSet.QCat.{u + 1}} {l : nerve ((base k).Fiber (singleBase A)) ⟶ D.obj}
    (hl : IsLocalizationAt
      (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) l) :
    ∃ (L R : D ⟶ D), AreNaturallyEquivalent (l ≫ L.hom) (nerveMap (slotTransport F N) ≫ l) ∧
      Nonempty (InfinityCat.Adjunction L R) := by
  have := D.property
  obtain ⟨β⟩ := exists_iso_tensorWith_slotTransport N ι hι
  have := isLeftAdjoint_tensorWith ((fibreComplex A).obj N)
  let adj := Adjunction.ofIsLeftAdjoint (tensorWith ((fibreComplex A).obj N))
  obtain ⟨C, c, hc, hCr, hrc⟩ :=
    exists_replacement_rightAdjoint_tensorWith (fun q n => flat_degreeTerm (A := A) N q n) adj
  exact exists_adjunction_of_resolution hl
    (fun f _ => quasiIso_le_totalQuasiIsos f (show QuasiIso f from inferInstance))
    (isLocalizationAt_nerveMap_fibreResolution_comp A hl) verticalQuasiIso_iff_fibreComplex
    (fun _ => verticalQuasiIso_fibreResolution_map) (resolutionCounit A)
    (fun K => quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit K))
    { app := tupleCounit, naturality := fun _ _ g => tupleCounit_naturality g }
    fibreComplex_map_tupleCounit adj c hc hCr hrc
    (fun _ => verticalQuasiIso_slotTransport_map N ι hι) β

/-- Maps of localisations induced by transports of pairs preserve colimits. -/
theorem preservesColimitsOfShape_of_slotTransport (N : (base k).Fiber (singleBase A))
    {D : SSet.{u + 1}} [Quasicategory D] {l : nerve ((base k).Fiber (singleBase A)) ⟶ D}
    (hl : IsLocalizationAt
      (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) l)
    {G : D ⟶ D} (hG : AreNaturallyEquivalent (l ≫ G) (nerveMap (slotTransport F N) ≫ l))
    (K : SSet.{u + 1}) : PreservesColimitsOfShape K G := fun h x hh => by
  obtain ⟨L, R, hL, ⟨adj⟩⟩ := exists_adjunction_slotTransport ι hι N (D := ⟨D, ‹_›⟩) hl
  have e : AreNaturallyEquivalent L.hom G := areNaturallyEquivalent_of_natEquiv
    (natEquiv_of_comp hl ‹_› (natEquiv_of_areNaturallyEquivalent (hL.trans hG.symm)))
  exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hh.1).1
    (adj.isColimitCocone_comp hh)

end DerivedGeometry
