/-
The category of filtered diagrams in a category is its ind-completion.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Functor
import Canon.Lemmas.PrTensor.IndObjects
import Canon.PrTensor.IndCompletion

/-!
# Filtered diagrams and ind-objects

* `CategoryTheory.IndDiagram.embed`: the objects of `M` as diagrams with one index.
* `CategoryTheory.IndDiagram.isColimitCocone`: a diagram is the colimit of its members.
* `CategoryTheory.IndDiagram.isIndCompletion_embed`: the category of small filtered diagrams in `M`
  is the ind-completion of `M`.
-/

universe v u

namespace CategoryTheory.IndDiagram

open Limits Opposite

variable {M : Type u} [Category.{v} M]

/-- The objects of a category, as diagrams with one index. -/
def embed : M ⥤ IndDiagram M where
  obj := ofObj
  map f := level (fun i => i) (fun _ => f) fun u => ⟨u, by simp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem rep_embed_map {m n : M} (f : m ⟶ n) :
    Rep (X := ofObj m) (Y := ofObj n) (j := ⟨⟨⟩⟩) (k := ⟨⟨⟩⟩) (embed.map f) f :=
  rfl

/-- The maps from an object to a diagram are the morphisms of diagrams. -/
def Point.equivHom (m : M) (X : IndDiagram M) : Point m X ≃ (ofObj m ⟶ X) where
  toFun x := Hom.mk (fun _ => x) fun _ => by simp
  invFun s := Hom.at' s ⟨⟨⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The members of a diagram map to it. -/
def cocone (X : IndDiagram M) : Cocone (X.F ⋙ embed) where
  pt := X
  ι :=
    { app := fun j => Point.equivHom _ X (Point.mk (𝟙 (X.F.obj j)))
      naturality := fun j j' u => hom_ext fun _ => by
        change Point.mk (X.F.map u ≫ 𝟙 _) = Point.mk (𝟙 (X.F.obj j) ≫ 𝟙 _)
        rw [Category.comp_id, ← Category.id_comp (X.F.map u), Point.mk_map, Category.comp_id] }

/-- A diagram is the colimit of its members. -/
def isColimitCocone (X : IndDiagram M) : IsColimit X.cocone where
  desc s := Hom.mk (fun j => (Point.equivHom _ _).symm (s.ι.app j)) fun u =>
    congrArg (Point.equivHom _ _).symm (s.w u)
  fac _ _ := hom_ext fun _ => Point.pre_id _
  uniq _ _ h := hom_ext fun j =>
    (Point.pre_id _).symm.trans (congrArg (Point.equivHom _ _).symm (h j))

/-- The presheaf of maps to a diagram. -/
def presheaf : IndDiagram M ⥤ Mᵒᵖ ⥤ Type v where
  obj X :=
    { obj := fun m => Point m.unop X
      map := fun g => ↾(Point.pre g.unop)
      map_id := fun m => by
        ext x
        exact Point.pre_id x
      map_comp := fun g h => by
        ext x
        exact (Point.pre_pre g.unop h.unop x).symm }
  map s :=
    { app := fun m => ↾(Hom.post s)
      naturality := fun m m' g => by
        ext x
        exact Hom.post_pre s g.unop x }
  map_id X := by
    ext m x
    induction x using Point.ind with
    | h k f => exact congrArg Point.mk (Category.comp_id f)
  map_comp s t := by
    ext m x
    induction x using Point.ind with
    | h k f => exact (Hom.post_pre t f (Hom.at' s k)).symm

/-- A morphism of diagrams is the same as a transformation of the presheaves of maps to them. -/
def presheafFullyFaithful : (presheaf (M := M)).FullyFaithful where
  preimage {X Y} τ := Hom.mk (fun j => τ.app (op (X.F.obj j)) (Point.mk (𝟙 (X.F.obj j)))) <| by
    intro j _ u
    refine (ConcreteCategory.congr_hom (τ.naturality (X.F.map u).op) _).symm.trans ?_
    refine congrArg (τ.app (op (X.F.obj j))) ?_
    change Point.mk (X.F.map u ≫ 𝟙 _) = _
    rw [Category.comp_id, ← Category.id_comp (X.F.map u), Point.mk_map]
  map_preimage {X Y} τ := by
    ext m x
    induction x using Point.ind with
    | h k f =>
      refine (ConcreteCategory.congr_hom (τ.naturality f.op) _).symm.trans ?_
      exact congrArg (τ.app m) (congrArg Point.mk (Category.comp_id f))
  preimage_map _ := hom_ext fun _ => Point.pre_id _

/-- The members of a diagram, as representable presheaves. -/
def presheafCocone (X : IndDiagram M) : Cocone (X.F ⋙ yoneda) where
  pt := presheaf.obj X
  ι :=
    { app := fun j => { app := fun m => ↾(fun f => Point.mk f) }
      naturality := fun j j' u => by
        ext m f
        exact Point.mk_map f u }

/-- The presheaf of maps to a diagram is the colimit of the presheaves of the members. -/
def isColimitPresheafCocone (X : IndDiagram M) : IsColimit X.presheafCocone where
  desc s :=
    { app := fun m => ↾(Quot.lift (fun p => (s.ι.app p.1).app m p.2) (by
        rintro ⟨k, f⟩ ⟨k', f'⟩ ⟨u, hu⟩
        dsimp only at u hu
        subst hu
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (s.w u) m) f).symm))
      naturality := fun m m' g => by
        ext x
        induction x using Point.ind with
        | h k f => exact ConcreteCategory.congr_hom ((s.ι.app k).naturality g) f }
  fac s j := rfl
  uniq s t h := by
    ext m x
    induction x using Point.ind with
    | h k f => exact ConcreteCategory.congr_hom (NatTrans.congr_app (h k) m) f

/-- The presheaf of maps to a diagram is an ind-object. -/
theorem isIndObject_presheaf (X : IndDiagram M) : IsIndObject (presheaf.obj X) :=
  ⟨⟨.ofCocone X.presheafCocone X.isColimitPresheafCocone⟩⟩

/-- The ind-object of a diagram. -/
noncomputable def toInd : IndDiagram M ⥤ Ind M :=
  ObjectProperty.lift _ presheaf isIndObject_presheaf ⋙ (Ind.equivalence M).inverse

/-- The ind-object of a diagram is the presheaf of maps to it. -/
noncomputable def toIndCompInclusion : toInd ⋙ Ind.inclusion M ≅ presheaf :=
  Functor.isoWhiskerLeft (ObjectProperty.lift _ presheaf isIndObject_presheaf)
    (Functor.isoWhiskerRight (Ind.equivalence M).counitIso (ObjectProperty.ι _))

instance : (toInd (M := M)).Full :=
  have := (presheafFullyFaithful (M := M)).full
  Functor.Full.of_comp_faithful_iso toIndCompInclusion

instance : (toInd (M := M)).Faithful :=
  have := (presheafFullyFaithful (M := M)).faithful
  Functor.Faithful.of_comp_iso toIndCompInclusion

instance : (toInd (M := M)).EssSurj where
  mem_essImage A := by
    let P := Ind.presentation A
    let X : IndDiagram M := { J := P.I, F := P.F }
    exact ⟨X, ⟨(Ind.inclusion.fullyFaithful (C := M)).preimageIso
      (toIndCompInclusion.app X ≪≫
        X.isColimitPresheafCocone.coconePointUniqueUpToIso P.coconeIsColimit)⟩⟩

instance : (toInd (M := M)).IsEquivalence where

/-- The presheaf of an object, as a diagram, is representable. -/
def embedCompPresheaf : embed ⋙ presheaf ≅ yoneda (C := M) :=
  (NatIso.ofComponents fun m => NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun f => Point.mk (Y := ofObj m) (k := ⟨⟨⟩⟩) f
      invFun := Quot.lift (fun p => p.2) (by
        rintro ⟨k, f⟩ ⟨k', f'⟩ ⟨u, hu⟩
        exact (hu.trans (Category.comp_id f)).symm)
      left_inv := fun _ => rfl
      right_inv := fun x => by
        induction x using Point.ind with
        | h k f => rfl })).symm

/-- Under the equivalence with ind-objects the objects of `M` are the representable ones. -/
noncomputable def embedCompToInd : embed ⋙ toInd ≅ Ind.yoneda (C := M) :=
  ((Ind.inclusion.fullyFaithful (C := M)).whiskeringRight M).preimageIso
    (Functor.isoWhiskerLeft embed toIndCompInclusion ≪≫ embedCompPresheaf ≪≫
      Ind.yonedaCompInclusion.symm)

/-- The category of small filtered diagrams in `M` is the ind-completion of `M`. -/
theorem isIndCompletion_embed {M : Type (v + 1)} [Category.{v} M] :
    PrTensor.IsIndCompletion (embed (M := M)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := PrTensorLemmas.indCompletion_of_equivalence embed Ind.yoneda
    toInd.asEquivalence embedCompToInd (M₀ := M)
    PrTensorLemmas.isFinitelyPresentable_indYoneda_obj PrTensorLemmas.exists_isColimit_indYoneda
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

end CategoryTheory.IndDiagram
