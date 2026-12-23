import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Natural equivalence of maps and localisations

Natural equivalence of maps into a quasicategory, read as an isomorphism in the homotopy category
of the simplicial set of maps, agrees between quasicategories with the existence of an invertible
homotopy.  The universal property of a localisation is restated for it.

## Main results

* `CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent`,
  `CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv`: between quasicategories
  natural equivalence is the existence of an invertible homotopy.
* `CobordismGeneral.Localisation.exists_extension`,
  `CobordismGeneral.Localisation.natEquiv_of_comp`: the universal property.
* `CobordismGeneral.Localisation.isLocalizationAt_of_natEquiv`: being a localisation only depends
  on the map up to natural equivalence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SimplicialCategory SSet

noncomputable section

namespace CobordismGeneral.Localisation

variable {A B D E : SSet.{u}}

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCat (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- Natural equivalence is isomorphism of the vertices of maps in the homotopy category. -/
theorem natEquiv_iff_vertexIso (f g : A ⟶ B) :
    NatEquiv f g ↔ ((ihom A).obj B).VertexIso (diagramVertex f) (diagramVertex g) :=
  Iff.rfl

/-- Natural equivalence is symmetric. -/
theorem natEquiv_symm {f g : A ⟶ B} (h : NatEquiv f g) : NatEquiv g f :=
  ⟨h.some.symm⟩

/-- Natural equivalence is transitive. -/
theorem natEquiv_trans {f g k : A ⟶ B} (h : NatEquiv f g) (h' : NatEquiv g k) : NatEquiv f k :=
  ⟨h.some ≪≫ h'.some⟩

/-- Natural equivalence passes to composites with a map out of the target. -/
theorem natEquiv_comp_right {f g : A ⟶ B} (h : NatEquiv f g) (k : B ⟶ D) :
    NatEquiv (f ≫ k) (g ≫ k) := by
  have h' : ((ihom A).obj D).VertexIso _ _ :=
    nonempty_hoIso_map ((ihom A).map k) (a := diagramVertex f) (b := diagramVertex g) h
  rw [ihom_map_app_diagramVertex, ihom_map_app_diagramVertex] at h'
  exact h'

/-- Natural equivalence passes to composites with a map into the source. -/
theorem natEquiv_comp_left (k : D ⟶ A) {f g : A ⟶ B} (h : NatEquiv f g) :
    NatEquiv (k ≫ f) (k ≫ g) := by
  have h' : ((ihom D).obj B).VertexIso _ _ :=
    nonempty_hoIso_map ((pre k).app B) (a := diagramVertex f) (b := diagramVertex g) h
  rw [pre_app_diagramVertex, pre_app_diagramVertex] at h'
  exact h'

/-- A homotopy with invertible components between maps of quasicategories is an invertible edge
of the simplicial set of maps. -/
theorem natEquiv_of_areNaturallyEquivalent [Quasicategory A] [Quasicategory B] {f g : A ⟶ B}
    (h : InfinityCat.AreNaturallyEquivalent f g) : NatEquiv f g := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  let f' : (⟨A, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk f
  let g' : (⟨A, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk g
  let ε : Edge (X := (ihom A).obj B) (diagramVertex f) (diagramVertex g) :=
    InfinityCat.TwoCells.edgeOf (f := f') (g := g') H h₀ h₁
  have hε : IsIso (Truncated.HomotopyCategory.homMk ε.toTruncated) := by
    have := InfinityCat.TwoCells.isIso_twoCell (f := f') (g := g') H h₀ h₁ hH
    obtain ⟨k, hk, hk'⟩ := this.1
    exact ⟨CatEnrichedOrdinary.Hom.base k, congrArg CatEnrichedOrdinary.Hom.base hk,
      congrArg CatEnrichedOrdinary.Hom.base hk'⟩
  exact ⟨@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk ε.toTruncated) hε⟩

/-- An isomorphism between two maps of quasicategories in the homotopy category of the
simplicial set of maps gives a homotopy with invertible components. -/
theorem areNaturallyEquivalent_of_natEquiv [Quasicategory A] [Quasicategory B] {f g : A ⟶ B}
    (h : NatEquiv f g) : InfinityCat.AreNaturallyEquivalent f g := by
  obtain ⟨e⟩ := h
  let f' : (⟨A, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk f
  let g' : (⟨A, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk g
  let e' : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom A B))
      (InfinityCat.TwoCells.vertex f') ≅
      Truncated.HomotopyCategory.mk (InfinityCat.TwoCells.vertex g') := e
  let m : f' ⟶ g' := CatEnrichedOrdinary.Hom.mk e'.hom
  let m' : g' ⟶ f' := CatEnrichedOrdinary.Hom.mk e'.inv
  have : IsIso m :=
    ⟨m', CatEnrichedOrdinary.Hom.ext _ _ e'.hom_inv_id,
      CatEnrichedOrdinary.Hom.ext _ _ e'.inv_hom_id⟩
  obtain ⟨H, h₀, h₁, hm⟩ := InfinityCat.TwoCells.exists_twoCell_eq m
  have : IsIso (InfinityCat.TwoCells.twoCell H h₀ h₁) := by rw [hm]; infer_instance
  exact ⟨H, h₀, h₁, InfinityCat.TwoCells.isInvertibleTransformation_of_isIso_twoCell H h₀ h₁⟩

/-- A map out of the source of a localisation that inverts the class extends, up to natural
equivalence. -/
theorem exists_extension {S : A _⦋1⦌ → Prop} {i : A ⟶ B} (hi : IsLocalizationAt S i)
    (hE : E.Quasicategory) (f : A ⟶ E) (hf : ∀ e, S e → E.IsInvertibleEdge (f.app _ e)) :
    ∃ g : B ⟶ E, NatEquiv (i ≫ g) f := by
  have key := (hi.2 E hE).2.2 (diagramVertex f)
  rw [homOfVertex_diagramVertex_eq] at key
  obtain ⟨Y, ⟨e⟩⟩ := key.2 hf
  obtain ⟨w, rfl⟩ := exists_hoFunctor_obj_eq _ Y
  refine ⟨homOfVertex w, (natEquiv_iff_vertexIso _ _).2 ?_⟩
  rw [← pre_app_diagramVertex, diagramVertex_homOfVertex_eq]
  exact ⟨e⟩

/-- Maps out of a localisation that are naturally equivalent on its source are naturally
equivalent. -/
theorem natEquiv_of_comp {S : A _⦋1⦌ → Prop} {i : A ⟶ B} (hi : IsLocalizationAt S i)
    (hE : E.Quasicategory) {f g : B ⟶ E} (h : NatEquiv (i ≫ f) (i ≫ g)) : NatEquiv f g := by
  obtain ⟨hfull, hfaith, -⟩ := hi.2 E hE
  have h' : ((ihom A).obj E).VertexIso (diagramVertex (i ≫ f)) (diagramVertex (i ≫ g)) := h
  rw [← pre_app_diagramVertex, ← pre_app_diagramVertex] at h'
  obtain ⟨e⟩ := h'
  exact ⟨(hoFunctor.map ((pre i).app E)).toFunctor.preimageIso e⟩

/-- A map naturally equivalent to a localisation is a localisation at the same class. -/
theorem isLocalizationAt_of_natEquiv {S : A _⦋1⦌ → Prop} {i j : A ⟶ B}
    (hA : A.Quasicategory) (hB : B.Quasicategory) (hi : IsLocalizationAt S i)
    (h : NatEquiv i j) : IsLocalizationAt S j := by
  refine ⟨?_, fun E hE => ?_⟩
  · have hd := h
    obtain ⟨m⟩ := hd
    intro e he
    have := InfinityCat.LocalizationExistence.invertsEdges_of_iso (G := diagramVertex i)
      (G' := diagramVertex j) m
      (by rw [homOfVertex_diagramVertex_eq]; exact hi.1)
    rw [homOfVertex_diagramVertex_eq] at this
    exact this e he
  · obtain ⟨η⟩ := InfinityCat.LocalizationExistence.nonempty_iso_hoFunctor_pre (E := E)
      (areNaturallyEquivalent_of_natEquiv h)
    obtain ⟨hfull, hfaith, hess⟩ := hi.2 E hE
    refine ⟨Functor.Full.of_iso η, Functor.Faithful.of_iso η, fun G => Iff.trans ?_ (hess G)⟩
    exact ⟨fun ⟨Y, ⟨m⟩⟩ => ⟨Y, ⟨η.app Y ≪≫ m⟩⟩, fun ⟨Y, ⟨m⟩⟩ => ⟨Y, ⟨(η.app Y).symm ≪≫ m⟩⟩⟩

end CobordismGeneral.Localisation

end
