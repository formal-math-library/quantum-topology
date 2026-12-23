/-
Right exact functors as displayed functors between displayed categories with readings.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LabelFunctor

/-!
# Displayed categories labelled by categories

A displayed category over `⟨1⟩` of a finitely cocomplete linear category, with an identification of
this category with a given one, is labelled by the latter. Right exact functors between the labels
are the right exact displayed functors, with their composition.

## Main definitions

* `FurtherProofs.CatC.Displayed.Labelled V A`: an identification of the category of `V` with `A`.
* `FurtherProofs.CatC.Displayed.Labelled.label`: right exact functors as displayed functors.
* `FurtherProofs.CatC.Displayed.Labelled.transIso`: composites of labels.
-/

open CategoryTheory Bicategory HigherCat HigherFusion

noncomputable section

namespace FurtherProofs.CatC.Displayed

/-- An identification of the category of a displayed category over `⟨1⟩` with a given one. -/
structure Labelled (V : Displayed (1 : ℕ) (Fin 1)) (A : CatCObj) where
  isRexFamily : V.IsRexFamily
  /-- The identification. -/
  functor : V.cat ⥤ A
  isReading : IsReading functor

namespace Labelled

variable {V V' V'' : Displayed (1 : ℕ) (Fin 1)} {A B E : CatCObj} (a : Labelled V A)
  (b : Labelled V' B) (c : Labelled V'' E)

/-- The functor to the label of the target that a right exact displayed functor gives. -/
abbrev read : RexHom V V' ⥤ V.cat ⥤ B :=
  RexHom.functor ⋙ (Functor.whiskeringRight _ _ _).obj b.functor

/-- The functor that a right exact functor between the labels gives. -/
@[simps]
def precomp : (A ⟶ B) ⥤ V.cat ⥤ B where
  obj F := a.functor ⋙ F.functor
  map η := Functor.whiskerLeft a.functor η

instance : (a.precomp (B := B)).Full where
  map_surjective η := by
    have := a.isReading.isEquivalence
    obtain ⟨θ, rfl⟩ := ((Functor.whiskeringLeft V.cat A B).obj a.functor).map_surjective η
    exact ⟨θ, rfl⟩

instance : (a.precomp (B := B)).Faithful where
  map_injective h := by
    have := a.isReading.isEquivalence
    exact ((Functor.whiskeringLeft V.cat A B).obj a.functor).map_injective h

theorem exists_label : ∃ L : (A ⟶ B) ⥤ RexHom V V', L.IsEquivalence ∧
    Nonempty (L ⋙ b.read ≅ a.precomp) := by
  obtain ⟨L, φ, hL, hφ⟩ :=
    exists_labelFunctor a.isRexFamily b.isRexFamily a.isReading b.isReading
  exact ⟨L, hL, ⟨NatIso.ofComponents φ hφ⟩⟩

/-- Right exact functors as displayed functors. -/
def label : (A ⟶ B) ⥤ RexHom V V' :=
  (a.exists_label b).choose

instance : (a.label b).IsEquivalence :=
  (a.exists_label b).choose_spec.1

/-- A label is read as the given functor. -/
def labelIso : a.label b ⋙ b.read ≅ a.precomp :=
  (a.exists_label b).choose_spec.2.some

/-- Displayed functors are known by the functors that they give. -/
def readIso : b.read (V := V) ≅ (a.label b).inv ⋙ a.precomp :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (a.label b).asEquivalence.counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (a.labelIso b)

include a in
theorem full_read : (b.read (V := V)).Full :=
  Functor.Full.of_iso (a.readIso b).symm

include a in
theorem faithful_read : (b.read (V := V)).Faithful :=
  Functor.Faithful.of_iso (a.readIso b).symm

/-- Composites of labels are read as composites of the given functors. -/
def readTransIso (F : A ⟶ B) (G : B ⟶ E) :
    c.read.obj ((RexHom.trans.obj ((a.label b).obj F)).obj ((b.label c).obj G)) ≅
      a.precomp.obj (F ≫ G) :=
  Functor.isoWhiskerLeft (RexHom.functor.obj ((a.label b).obj F)) ((b.labelIso c).app G) ≪≫
    Functor.isoWhiskerRight ((a.labelIso b).app F) G.functor

theorem readTransIso_naturality {F F' : A ⟶ B} {G G' : B ⟶ E} (η : F ⟶ F') (θ : G ⟶ G') :
    c.read.map ((RexHom.trans.map ((a.label b).map η)).app _ ≫
        (RexHom.trans.obj _).map ((b.label c).map θ)) ≫ (a.readTransIso b c F' G').hom =
      (a.readTransIso b c F G).hom ≫ a.precomp.map ((η ▷ G) ≫ (F' ◁ θ)) := by
  ext x
  let F₁ := (a.label b).obj F
  let F₂ := (a.label b).obj F'
  let G₁ := (b.label c).obj G
  let G₂ := (b.label c).obj G'
  let s : F₁ ⟶ F₂ := (a.label b).map η
  let t : G₁ ⟶ G₂ := (b.label c).map θ
  let φ : b.functor.obj ((RexHom.functor.obj F₁).obj x) ⟶ F.functor.obj (a.functor.obj x) :=
    ((a.labelIso b).hom.app F).app x
  let φ' : b.functor.obj ((RexHom.functor.obj F₂).obj x) ⟶ F'.functor.obj (a.functor.obj x) :=
    ((a.labelIso b).hom.app F').app x
  let ψ (y : V'.cat) : c.functor.obj ((RexHom.functor.obj G₁).obj y) ⟶
      G.functor.obj (b.functor.obj y) := ((b.labelIso c).hom.app G).app y
  let ψ' (y : V'.cat) : c.functor.obj ((RexHom.functor.obj G₂).obj y) ⟶
      G'.functor.obj (b.functor.obj y) := ((b.labelIso c).hom.app G').app y
  have h₁ : b.functor.map ((RexHom.functor.map s).app x) ≫ φ' =
      φ ≫ η.app (a.functor.obj x) :=
    congrArg (fun t => t.app x) ((a.labelIso b).hom.naturality η)
  have h₂ (y : V'.cat) : c.functor.map ((RexHom.functor.map t).app y) ≫ ψ' y =
      ψ y ≫ θ.app (b.functor.obj y) :=
    congrArg (fun t => t.app y) ((b.labelIso c).hom.naturality θ)
  have h₃ {y z : V'.cat} (f : y ⟶ z) : c.functor.map ((RexHom.functor.obj G₁).map f) ≫ ψ z =
      ψ y ≫ G.functor.map (b.functor.map f) :=
    ((b.labelIso c).hom.app G).naturality f
  change c.functor.map ((RexHom.functor.obj G₁).map ((RexHom.functor.map s).app x) ≫
      (RexHom.functor.map t).app ((RexHom.functor.obj F₂).obj x)) ≫ ψ' _ ≫ G'.functor.map φ' =
    (ψ _ ≫ G.functor.map φ) ≫ G.functor.map (η.app (a.functor.obj x)) ≫ θ.app _
  rw [Functor.map_comp, Category.assoc, reassoc_of% (h₂ ((RexHom.functor.obj F₂).obj x)),
    ← θ.naturality φ', reassoc_of% (h₃ ((RexHom.functor.map s).app x)),
    ← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, Category.assoc]

/-- A displayed functor that is read as a given functor is its label. -/
def isoLabel {G : RexHom V V'} {F : A ⟶ B} (φ : b.read.obj G ≅ a.precomp.obj F) :
    G ≅ (a.label b).obj F :=
  have := a.full_read b
  have := a.faithful_read b
  b.read.preimageIso (φ ≪≫ ((a.labelIso b).app F).symm)

theorem read_map_isoLabel {G : RexHom V V'} {F : A ⟶ B} (φ : b.read.obj G ≅ a.precomp.obj F) :
    b.read.map (a.isoLabel b φ).hom = φ.hom ≫ (a.labelIso b).inv.app F :=
  have := a.full_read b
  b.read.map_preimage _

theorem isoLabel_naturality {G G' : RexHom V V'} {F F' : A ⟶ B}
    (φ : b.read.obj G ≅ a.precomp.obj F) (φ' : b.read.obj G' ≅ a.precomp.obj F') {s : G ⟶ G'}
    {η : F ⟶ F'} (h : b.read.map s ≫ φ'.hom = φ.hom ≫ a.precomp.map η) :
    s ≫ (a.isoLabel b φ').hom = (a.isoLabel b φ).hom ≫ (a.label b).map η := by
  have := a.faithful_read b
  refine b.read.map_injective ?_
  rw [b.read.map_comp s, b.read.map_comp (a.isoLabel b φ).hom, read_map_isoLabel,
    read_map_isoLabel, ← Category.assoc, h, Category.assoc, Category.assoc]
  exact congrArg _ ((a.labelIso b).inv.naturality _)

/-- Composites of labels are labels of composites. -/
def transIso (F : A ⟶ B) (G : B ⟶ E) :
    (RexHom.trans.obj ((a.label b).obj F)).obj ((b.label c).obj G) ≅ (a.label c).obj (F ≫ G) :=
  a.isoLabel c (a.readTransIso b c F G)

theorem transIso_naturality {F F' : A ⟶ B} {G G' : B ⟶ E} (η : F ⟶ F') (θ : G ⟶ G') :
    ((RexHom.trans.map ((a.label b).map η)).app _ ≫
        (RexHom.trans.obj _).map ((b.label c).map θ)) ≫ (a.transIso b c F' G').hom =
      (a.transIso b c F G).hom ≫ (a.label c).map ((η ▷ G) ≫ (F' ◁ θ)) :=
  a.isoLabel_naturality c _ _ (a.readTransIso_naturality b c η θ)

end Labelled

end FurtherProofs.CatC.Displayed
