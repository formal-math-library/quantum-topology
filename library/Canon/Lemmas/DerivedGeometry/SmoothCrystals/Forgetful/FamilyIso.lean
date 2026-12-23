import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineFamily
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveQCat
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Isomorphic diagrams of tuples give equivalent families of modules

An isomorphism of two diagrams of tuples on spectra that is the identity on the spectra and the
positions gives a natural equivalence, over the algebras and the positions, of their families of
modules: both are restrictions of the family of a diagram on the product with a pair of isomorphic
objects.

## Main results

* `DerivedGeometry.affineFamily_comp`: restriction of the family;
* `DerivedGeometry.areNaturallyEquivalentOver_affineFamily`: the natural equivalence.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet

noncomputable section

namespace DerivedGeometry

/-- A diagram on the product with two isomorphic objects, from an isomorphism of diagrams. -/
def isoDiagram {C T : Type*} [Category C] [Category T] {G G' : C ⥤ T} (e : G ≅ G') :
    C × Codiscrete Bool ⥤ T :=
  let σ (x : C × Codiscrete Bool) : G.obj x.1 ≅ (bif x.2.as then G' else G).obj x.1 :=
    match x with
    | (c, ⟨true⟩) => e.app c
    | (c, ⟨false⟩) => Iso.refl (G.obj c)
  { obj := fun x => (bif x.2.as then G' else G).obj x.1
    map := fun {x y} f => (σ x).inv ≫ G.map f.1 ≫ (σ y).hom
    map_id := fun x => by simp
    map_comp := fun {x y z} f g => by simp }

variable {k : Type u} [Field k] [CharZero k] {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]

/-- The algebras of the diagram, from an isomorphism of the schemes with the spectra. -/
private def tuplesAlgebras {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C]
    {G : C ⥤ Scheme.KFlatTuple (qcsSchemes k)} {b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1}}
    (θ : b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) ≅ G ⋙ Scheme.KFlatTuple.proj) :
    (b ⋙ CategoryTheory.Prod.fst _ _) ⋙ degreeZeroAlgebras k ≅
      (G ⋙ Scheme.KFlatTuple.globalSections (qcsSchemes k)) ⋙ ModuleTuple.toAlgebra :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (b ⋙ CategoryTheory.Prod.fst _ _)
      (affineFunctionsIso k)) (degreeZeroAlgebras k) ≪≫
    Functor.isoWhiskerRight θ
      (CategoryTheory.Prod.fst _ _ ⋙ functionsFunctor k ⋙ degreeZeroAlgebras k) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Eq.trans (ObjectProperty.hom_ext _ rfl) (Category.id_comp _).symm)

/-- The tuples of a restricted diagram are the restricted tuples. -/
private theorem comp_affineTuples {k : Type u} [Field k] {C D : Type (u + 1)} [Category.{u} C]
    [Category.{u} D] (φ : D ⥤ C) (G : C ⥤ Scheme.KFlatTuple (qcsSchemes k))
    (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
    (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) :
    φ ⋙ affineTuples G b h = affineTuples (φ ⋙ G) (φ ⋙ b) (congrArg (φ ⋙ ·) h) := by
  have e : ∀ {H K : C ⥤ (qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1}} (e : H = K),
      Functor.isoWhiskerLeft φ (eqToIso e) = eqToIso (congrArg (φ ⋙ ·) e) := by
    rintro _ _ rfl
    rfl
  have w : ∀ θ : b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) ≅ G ⋙ Scheme.KFlatTuple.proj,
      Functor.isoWhiskerLeft φ (tuplesAlgebras θ) =
        tuplesAlgebras (G := φ ⋙ G) (b := φ ⋙ b) (Functor.isoWhiskerLeft φ θ) := fun _ => rfl
  have r : ∀ θ : b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) ≅ G ⋙ Scheme.KFlatTuple.proj,
      φ ⋙ ModuleTuple.retarget (G ⋙ Scheme.KFlatTuple.globalSections (qcsSchemes k))
        (tuplesAlgebras θ) _ (affineTuples_positions G b h) =
      ModuleTuple.retarget ((φ ⋙ G) ⋙ Scheme.KFlatTuple.globalSections (qcsSchemes k))
        (Functor.isoWhiskerLeft φ (tuplesAlgebras θ)) _
        (affineTuples_positions (φ ⋙ G) (φ ⋙ b) (congrArg (φ ⋙ ·) h)) := fun _ => rfl
  exact (r (eqToIso h.symm)).trans (congrArg (fun θ => ModuleTuple.retarget
    ((φ ⋙ G) ⋙ Scheme.KFlatTuple.globalSections (qcsSchemes k)) θ _
      (affineTuples_positions (φ ⋙ G) (φ ⋙ b) (congrArg (φ ⋙ ·) h)))
    ((w _).trans (congrArg tuplesAlgebras (e h.symm))))

/-- The family of a restricted diagram is the restricted family. -/
theorem affineFamily_comp (φ : D ⥤ C) (G : C ⥤ Scheme.KFlatTuple (qcsSchemes k))
    (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
    (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
    (h' : (φ ⋙ G) ⋙ Scheme.KFlatTuple.proj =
      (φ ⋙ b) ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) :
    nerveMap φ ≫ affineFamily G b h = affineFamily (φ ⋙ G) (φ ⋙ b) h' := by
  have hn : ∀ {E T : Type (u + 1)} [Category.{u} E] [Category.{u} T] (M : C ⥤ E) (N : E ⥤ T),
      nerveMap φ ≫ nerveMap (M ⋙ N) = nerveMap ((φ ⋙ M) ⋙ N) := fun _ _ => rfl
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ SemifreeTuples.toFamily k)
    ((hn (affineTuples G b h) (ModuleTuple.toSemifreeTuples k)).trans
      (congrArg (fun F => nerveMap (F ⋙ ModuleTuple.toSemifreeTuples k))
        (comp_affineTuples φ G b h))))

/-- **Isomorphic diagrams have equivalent families.** -/
theorem areNaturallyEquivalentOver_affineFamily {G G' : C ⥤ Scheme.KFlatTuple (qcsSchemes k)}
    (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
    (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
    (h' : G' ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
    (e : G ≅ G')
    (he : Functor.whiskerRight e.hom Scheme.KFlatTuple.proj = eqToHom (h.trans h'.symm)) :
    AreNaturallyEquivalentOver (moduleFamilyProj k) (affineFamily G b h)
      (affineFamily G' b h') := by
  let J := isoDiagram e
  let i (t : Bool) : C ⥤ C × Codiscrete Bool := CategoryTheory.Prod.sectL C (Codiscrete.mk t)
  have hi₀ : i false ⋙ J = G := CategoryTheory.Functor.hext (fun _ => rfl) fun x y f =>
    heq_of_eq ((Category.id_comp _).trans (Category.comp_id _))
  have hi₁ : i true ⋙ J = G' := CategoryTheory.Functor.hext (fun _ => rfl) fun x y f =>
    heq_of_eq ((congrArg (e.inv.app x ≫ ·) (e.hom.naturality f)).trans
      (by rw [Iso.inv_hom_id_app_assoc]))
  have hobj : ∀ x, Scheme.KFlatTuple.proj.obj (J.obj x) =
      (CategoryTheory.Prod.fst C (Codiscrete Bool) ⋙ b ⋙
        (affineSchemes k).prod (𝟭 FinPtd.{u + 1})).obj x := fun x =>
    match x with
    | (c, ⟨true⟩) => Functor.congr_obj h' c
    | (c, ⟨false⟩) => Functor.congr_obj h c
  have hs : ∀ c, Scheme.KFlatTuple.proj.map (e.hom.app c) =
      eqToHom (Functor.congr_obj (h.trans h'.symm) c) := fun c =>
    ((congrArg (fun t => t.app c) he).trans (eqToHom_app _ _) :)
  have hs' : ∀ c, Scheme.KFlatTuple.proj.map (e.inv.app c) =
      eqToHom (Functor.congr_obj (h'.trans h.symm) c) := fun c => by
    have h₁ : Scheme.KFlatTuple.proj.map (e.hom.app c ≫ e.inv.app c) =
        Scheme.KFlatTuple.proj.map (𝟙 (G.obj c)) := by rw [e.hom_inv_id_app]
    rw [Functor.map_comp, hs, CategoryTheory.Functor.map_id] at h₁
    exact ((eqToHom_comp_iff _ _ _).1 h₁).trans (Category.comp_id _)
  have hJ : J ⋙ Scheme.KFlatTuple.proj =
      (CategoryTheory.Prod.fst C (Codiscrete Bool) ⋙ b) ⋙
        (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) := by
    refine CategoryTheory.Functor.ext hobj ?_
    have key' : ∀ {X Y : Scheme.KFlatTuple (qcsSchemes k)} {c c' : C} (f : c ⟶ c')
        (a : X ⟶ G.obj c) (a' : G.obj c' ⟶ Y) (ea : Scheme.KFlatTuple.proj.obj X = _)
        (ea' : Scheme.KFlatTuple.proj.obj (G.obj c') = _),
        Scheme.KFlatTuple.proj.map a = eqToHom ea → Scheme.KFlatTuple.proj.map a' = eqToHom ea' →
        Scheme.KFlatTuple.proj.map (a ≫ G.map f ≫ a') =
          eqToHom (ea.trans (Functor.congr_obj h c)) ≫
            ((affineSchemes k).prod (𝟭 FinPtd.{u + 1})).map (b.map f) ≫
              eqToHom ((Functor.congr_obj h c').symm.trans ea') := by
      intro X Y c c' f a a' ea ea' ha ha'
      rw [Functor.map_comp, Functor.map_comp, ha, ha',
        show Scheme.KFlatTuple.proj.map (G.map f) = _ from Functor.congr_hom h f]
      simp
    rintro ⟨c, ⟨s⟩⟩ ⟨c', ⟨t⟩⟩ f
    cases s <;> cases t
    · exact key' f.1 (𝟙 _) (𝟙 _) rfl rfl (CategoryTheory.Functor.map_id _ _)
        (CategoryTheory.Functor.map_id _ _)
    · exact key' f.1 (𝟙 _) (e.hom.app c') rfl _ (CategoryTheory.Functor.map_id _ _) (hs c')
    · exact key' f.1 (e.inv.app c) (𝟙 _) _ rfl (hs' c) (CategoryTheory.Functor.map_id _ _)
    · exact key' f.1 (e.inv.app c) (e.hom.app c') _ _ (hs' c) (hs c')
  have key : ∀ (H : C ⥤ Scheme.KFlatTuple (qcsSchemes k))
      (hH : H ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) (t : Bool),
      i t ⋙ J = H →
      nerveMap (i t) ≫ affineFamily J (CategoryTheory.Prod.fst C (Codiscrete Bool) ⋙ b) hJ =
        affineFamily H b hH := by
    intro H hH t e
    subst e
    exact affineFamily_comp (i t) J _ hJ hH
  let η : i false ≅ i true := NatIso.ofComponents
    (fun c => Iso.prod (Iso.refl c) (Codiscrete.iso (Codiscrete.mk false) (Codiscrete.mk true)))
    fun f => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) rfl
  have := (isCoCartesianFibration_moduleFamilyProj (k := k)).1
  refine areNaturallyEquivalentOver_of_transformation
    (nerveHomotopy η.hom ≫ affineFamily J (CategoryTheory.Prod.fst C (Codiscrete Bool) ⋙ b) hJ)
    ?_ ?_ ?_ fun c => ?_
  · rw [ι₀_nerveHomotopy_assoc]
    exact key G h false hi₀
  · rw [ι₁_nerveHomotopy_assoc]
    exact key G' h' true hi₁
  · rw [Category.assoc, affineFamily_proj, affineFamily_proj]
    have hη : Functor.whiskerRight η.hom (CategoryTheory.Prod.fst C (Codiscrete Bool) ⋙ b) =
        𝟙 b := by ext c : 2; exact b.map_id c
    rw [← Category.assoc, nerveHomotopy_comp_nerveMap_eq_whiskerRight]
    refine (congrArg (fun t => t ≫ (affinePairs k).hom ≫ resolvedPoints k ▷ NFin.{u + 1})
      ((congrArg nerveHomotopy hη).trans (nerveHomotopy_id b))).trans ?_
    exact Category.assoc _ _ _
  · refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map
        (affineFamily J (CategoryTheory.Prod.fst C (Codiscrete Bool) ⋙ b) hJ))
      ?_ (((isInvertibleTransformation_nerveHomotopy_iff η.hom).2 (fun _ => inferInstance) c).map _)
    rw [Edge.map_edge]
    exact ((SSet.yonedaEquiv_comp (lift (SSet.const c) (𝟙 Δ[1]) ≫ nerveHomotopy η.hom)
      (affineFamily J (CategoryTheory.Prod.fst C (Codiscrete Bool) ⋙ b) hJ)).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)) :)

end DerivedGeometry

end
