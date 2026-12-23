/-
The marked bicategory of a space over a hub read in bimodule functors.
-/
import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TwoReading
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetTransfer

/-!
# Readings in bimodule functors

A reading of one bicategory in another sends 1-morphisms between given objects to 1-morphisms
between given objects, functorially in the 2-cells, composites to composites naturally and
identities to identities; nothing is asked of associators.  Readings compose, conjugate along
equivalences of objects and invert when their functors are equivalences.

Let the cells of the space of 1-morphisms of a presentation and a marked space both map to the
cells of a hub, the first by a weak equivalence.  Then at marks whose images are equivalent to
those of bimodule categories the marked space is read in bimodule functors.

## Main results

* `FusionFieldTheory.Handles.HomReading`: readings, with `comp`, `conj` and `inverse`.
* `FusionFieldTheory.Handles.exists_bimoduleReading`: **the reading in bimodule functors.**
-/

open CategoryTheory CategoryTheory.Bicategory HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

universe w

noncomputable section

namespace FusionFieldTheory.Handles

/-- Horizontal composition as a functor of two variables. -/
abbrev compPair {B : Type*} [Bicategory B] (a b c : B) : (a ⟶ b) × (b ⟶ c) ⥤ (a ⟶ c) :=
  Functor.uncurry.obj (precomposing a b c)

section Generic

variable {S T U : Type*} [Bicategory S] [Bicategory T] [Bicategory U] {ι : Type*}

/-- Functors between categories of morphisms which take composites to composites, naturally, and
identities to identities. -/
structure HomReading (a : ι → S) (c : ι → T) where
  /-- The functors. -/
  hom : ∀ i j, (a i ⟶ a j) ⥤ (c i ⟶ c j)
  /-- Composites go to composites. -/
  comp : ∀ i j l, (hom i j).prod (hom j l) ⋙ compPair (c i) (c j) (c l) ≅
    compPair (a i) (a j) (a l) ⋙ hom i l
  /-- Identities go to identities. -/
  idIso : ∀ i, 𝟙 (c i) ≅ (hom i i).obj (𝟙 (a i))

namespace HomReading

variable {a : ι → S} {c : ι → T} {d : ι → U}

/-- The comparison at two 1-morphisms. -/
abbrev compIso (E : HomReading a c) {i j l : ι} (f : a i ⟶ a j) (g : a j ⟶ a l) :
    (E.hom i j).obj f ≫ (E.hom j l).obj g ≅ (E.hom i l).obj (f ≫ g) :=
  (E.comp i j l).app (f, g)

/-- The comparison is natural in the first 1-morphism. -/
theorem compIso_natural_left (E : HomReading a c) {i j l : ι} {f f' : a i ⟶ a j} (η : f ⟶ f')
    (g : a j ⟶ a l) :
    (E.hom i j).map η ▷ (E.hom j l).obj g ≫ (E.compIso f' g).hom =
      (E.compIso f g).hom ≫ (E.hom i l).map (η ▷ g) := by
  simpa [precomposing, precomp] using (E.comp i j l).hom.naturality (Prod.mkHom η (𝟙 g))

/-- The comparison is natural in the second 1-morphism. -/
theorem compIso_natural_right (E : HomReading a c) {i j l : ι} (f : a i ⟶ a j)
    {g g' : a j ⟶ a l} (θ : g ⟶ g') :
    (E.hom i j).obj f ◁ (E.hom j l).map θ ≫ (E.compIso f g').hom =
      (E.compIso f g).hom ≫ (E.hom i l).map (f ◁ θ) := by
  simpa [precomposing, precomp] using (E.comp i j l).hom.naturality (Prod.mkHom (𝟙 f) θ)

/-- The composite of two readings. -/
def trans (E : HomReading a c) (E' : HomReading c d) : HomReading a d where
  hom i j := E.hom i j ⋙ E'.hom i j
  comp i j l := Functor.isoWhiskerLeft ((E.hom i j).prod (E.hom j l)) (E'.comp i j l) ≪≫
    Functor.isoWhiskerRight (E.comp i j l) (E'.hom i l)
  idIso i := E'.idIso i ≪≫ (E'.hom i i).mapIso (E.idIso i)

/-- A reading by equivalences, backwards. -/
def inverse (E : HomReading a c) [∀ i j, (E.hom i j).IsEquivalence] : HomReading c a where
  hom i j := (E.hom i j).inv
  comp i j l :=
    let F := fun i j => (E.hom i j).asEquivalence
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft ((F i j).inverse.prod (F j l).inverse ⋙ compPair _ _ _)
        (F i l).unitIso ≪≫
      Functor.isoWhiskerRight
        (Functor.isoWhiskerLeft ((F i j).inverse.prod (F j l).inverse) (E.comp i j l).symm ≪≫
          Functor.isoWhiskerRight
            (NatIso.prod (F i j).counitIso (F j l).counitIso :
              (F i j).inverse.prod (F j l).inverse ⋙ (F i j).functor.prod (F j l).functor ≅
                𝟭 ((c i ⟶ c j) × (c j ⟶ c l)))
            (compPair (c i) (c j) (c l)))
        (E.hom i l).inv
  idIso i := (E.hom i i).asEquivalence.unitIso.app _ ≪≫
    (E.hom i i).inv.mapIso (E.idIso i).symm

/-- Conjugation of 1-morphisms along equivalences of their ends. -/
def conjFunctor {x x' y y' : T} (e : Equivalence x' x) (e' : Equivalence y' y) :
    (x ⟶ y) ⥤ (x' ⟶ y') :=
  postcomp x e'.inv ⋙ precomp y' e.hom

/-- Conjugation along equivalences is an equivalence of categories. -/
theorem isEquivalence_conjFunctor {x x' y y' : T} (e : Equivalence x' x) (e' : Equivalence y' y) :
    (conjFunctor e e').IsEquivalence := by
  have hp : (postcomp x e'.inv).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (postcomp x e'.inv) (postcomp x e'.hom)
      ((rightUnitorNatIso x y).symm ≪≫ (postcomposing x y y).mapIso e'.counit.symm ≪≫
        (associatorNatIsoLeft x e'.inv e'.hom).symm)
      (associatorNatIsoLeft x e'.hom e'.inv ≪≫ (postcomposing x y' y').mapIso e'.unit.symm ≪≫
        rightUnitorNatIso x y')).isEquivalence_functor
  have hq : (precomp y' e.hom).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (precomp y' e.hom) (precomp y' e.inv)
      ((leftUnitorNatIso x y').symm ≪≫ (precomposing x x y').mapIso e.counit.symm ≪≫
        associatorNatIsoRight e.inv e.hom y')
      ((associatorNatIsoRight e.hom e.inv y').symm ≪≫
        (precomposing x' x' y').mapIso e.unit.symm ≪≫
        leftUnitorNatIso x' y')).isEquivalence_functor
  exact Functor.isEquivalence_trans (postcomp x e'.inv) (precomp y' e.hom)

/-- Conjugates compose. -/
def conjCompIso {x x' y y' z z' : T} (e : Equivalence x' x) (e' : Equivalence y' y)
    (e'' : Equivalence z' z) (f : x ⟶ y) (g : y ⟶ z) :
    (e.hom ≫ f ≫ e'.inv) ≫ (e'.hom ≫ g ≫ e''.inv) ≅ e.hom ≫ (f ≫ g) ≫ e''.inv :=
  α_ _ _ _ ≪≫ whiskerLeftIso e.hom (α_ _ _ _ ≪≫
    whiskerLeftIso f ((α_ _ _ _).symm ≪≫
      whiskerRightIso e'.counit (g ≫ e''.inv) ≪≫ λ_ _) ≪≫ (α_ _ _ _).symm)

/-- The comparison of conjugates is natural in the first 1-morphism. -/
theorem conjCompIso_natural_left {x x' y y' z z' : T} (e : Equivalence x' x)
    (e' : Equivalence y' y) (e'' : Equivalence z' z) {f f' : x ⟶ y} (η : f ⟶ f') (g : y ⟶ z) :
    (e.hom ◁ η ▷ e'.inv) ▷ (e'.hom ≫ g ≫ e''.inv) ≫ (conjCompIso e e' e'' f' g).hom =
      (conjCompIso e e' e'' f g).hom ≫ e.hom ◁ (η ▷ g) ▷ e''.inv := by
  simp only [conjCompIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  calc
    _ = 𝟙 _ ⊗≫ e.hom ◁ ((η ▷ (e'.inv ≫ e'.hom) ≫ f' ◁ e'.counit.hom) ▷ (g ≫ e''.inv)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- The comparison of conjugates is natural in the second 1-morphism. -/
theorem conjCompIso_natural_right {x x' y y' z z' : T} (e : Equivalence x' x)
    (e' : Equivalence y' y) (e'' : Equivalence z' z) (f : x ⟶ y) {g g' : y ⟶ z} (θ : g ⟶ g') :
    (e.hom ≫ f ≫ e'.inv) ◁ (e'.hom ◁ θ ▷ e''.inv) ≫ (conjCompIso e e' e'' f g').hom =
      (conjCompIso e e' e'' f g).hom ≫ e.hom ◁ (f ◁ θ) ▷ e''.inv := by
  simp only [conjCompIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  calc
    _ = 𝟙 _ ⊗≫ e.hom ◁ f ◁ (((e'.inv ≫ e'.hom) ◁ θ ≫ e'.counit.hom ▷ g') ▷ e''.inv) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- A reading conjugated along equivalences of the objects. -/
def conj {c' : ι → T} (E : HomReading a c) (e : ∀ i, Equivalence (c' i) (c i)) :
    HomReading a c' :=
  E.trans
    { hom := fun i j => conjFunctor (e i) (e j)
      comp := fun i j l => NatIso.ofComponents
        (fun fg => conjCompIso (e i) (e j) (e l) fg.1 fg.2)
        fun {fg fg'} ψ => by
          change (((e i).hom ◁ ψ.1 ▷ (e j).inv) ▷ _ ≫ _ ◁ ((e j).hom ◁ ψ.2 ▷ (e l).inv)) ≫ _ =
            _ ≫ (e i).hom ◁ (ψ.1 ▷ fg.2 ≫ fg'.1 ◁ ψ.2) ▷ (e l).inv
          rw [Category.assoc, conjCompIso_natural_right (e i) (e j) (e l) fg'.1 ψ.2,
            ← Category.assoc, conjCompIso_natural_left (e i) (e j) (e l) ψ.1 fg.2,
            Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight]
      idIso := fun i => (e i).unit ≪≫ whiskerLeftIso _ (λ_ _).symm }

/-- A pseudofunctor reads every family of objects in its images. -/
def ofPseudofunctor (F : Pseudofunctor S T) (a : ι → S) :
    HomReading a fun i => F.obj (a i) where
  hom i j := F.toPrelaxFunctor.mapFunctor (a i) (a j)
  comp i j l := NatIso.ofComponents (fun fg => (F.mapComp fg.1 fg.2).symm)
    fun {fg fg'} ψ => by
      simp [precomposing, precomp, PrelaxFunctor.mapFunctor, F.map₂_whisker_left,
        F.map₂_whisker_right]
  idIso i := (F.mapId (a i)).symm

/-- A family is read in a second one when both map to one bicategory, the second by equivalences
of categories of morphisms, with equivalent images; carried there, the reading is the map of the
first conjugated along the equivalences of the images. -/
theorem exists_of_equivalences {R : Type*} [Bicategory R] {M : ι → R} {x : ι → S}
    (E : HomReading M x) (G : Pseudofunctor S T) (hE : ∀ i j, (E.hom i j).IsEquivalence)
    (hG : ∀ i j, (G.toPrelaxFunctor.mapFunctor (x i) (x j)).IsEquivalence)
    (F : Pseudofunctor U T) (a : ι → U) (e : ∀ i, Equivalence (G.obj (x i)) (F.obj (a i))) :
    ∃ E' : HomReading a M, ∀ i j, Nonempty (E'.hom i j ⋙ E.hom i j ⋙
        G.toPrelaxFunctor.mapFunctor (x i) (x j) ≅
      F.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ conjFunctor (e i) (e j)) := by
  let E' := E.trans (ofPseudofunctor G x)
  have : ∀ i j, (E'.hom i j).IsEquivalence := fun i j =>
    have := hE i j
    have := hG i j
    Functor.isEquivalence_trans (E.hom i j) (G.toPrelaxFunctor.mapFunctor (x i) (x j))
  exact ⟨((ofPseudofunctor F a).conj e).trans E'.inverse, fun i j =>
    ⟨Functor.associator (F.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ conjFunctor (e i) (e j))
        (E'.hom i j).inv (E'.hom i j) ≪≫
      Functor.isoWhiskerLeft _ (E'.hom i j).asEquivalence.counitIso ≪≫ Functor.rightUnitor _⟩⟩

end HomReading

end Generic

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k} {ι : Type}

/-- Bimodule functors read in the homotopy bicategory of the space of 1-morphisms. -/
def twoReading (M : ι → FinBimodCat k C D) :
    HomReading M fun i => Dualizable.twoPt P (M i) where
  hom i j := Dualizable.twoLabelFunctor P (M i) (M j)
  comp i j l := NatIso.ofComponents
    (fun fg => (Dualizable.exists_twoCompIso P (M i) (M j) (M l)).choose fg.1 fg.2)
    fun {fg fg'} ψ => by
      have h := (Dualizable.exists_twoCompIso P (M i) (M j) (M l)).choose_spec ψ.1 ψ.2
      rw [Dualizable.horHom_eq] at h
      exact h
  idIso i := (Dualizable.twoTransfer P M).idIso i

instance (M : ι → FinBimodCat k C D) (i j : ι) : ((twoReading P M).hom i j).IsEquivalence :=
  inferInstanceAs (Dualizable.twoLabelFunctor P (M i) (M j)).IsEquivalence

variable {H : NUpleSimplicialSpace.{w} 2} (hH : IsCompleteNFoldSegal H)
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ H)

/-- The map of the cells of 1-morphisms to those of the hub. -/
def hubMap : MarkMap (Dualizable.isMarked_cells (isCompleteNFoldSegal_oneHom P C D))
    (Dualizable.isMarked_cells hH) :=
  pinnedMarkMap (HigherCat.Bridge.cellsMap 1 Φ)
    (fun a => (isCompleteNFoldSegal_oneHom P C D).1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => (isCompleteNFoldSegal_oneHom P C D).1.1.isSegalSpace_cells_column
      one_pos (by omega) b)
    (fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b)

/-- A map of a space to the cells of the hub, as a map of marked spaces. -/
def markMapToHub {Y : SimplicialObject (SimplicialObject SSet.{w})}
    (hr : ∀ a, IsSegalSpace (Y.obj a))
    (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) (ψ : Y ⟶ H.cells 1) :
    MarkMap (isMarked_pinned hr hc) (Dualizable.isMarked_cells hH) :=
  pinnedMarkMap ψ hr hc (fun b => hH.1.1.isSegalSpace_cells_row (by omega) b)
    (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b)

include hH in
/-- The map to a hub by a weak equivalence is an equivalence on categories of morphisms. -/
theorem isEquivalence_hubMap (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
    (x y : MarkedBicat (Dualizable.isMarked_cells (isCompleteNFoldSegal_oneHom P C D))) :
    ((hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor x y).IsEquivalence :=
  isEquivalence_homFunctor_of_isWeakEquivalence
    (fun a => (isCompleteNFoldSegal_oneHom P C D).1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => (isCompleteNFoldSegal_oneHom P C D).1.1.isSegalSpace_cells_column
      one_pos (by omega) b)
    (fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b) (fun _ _ => hΦ _) x y

/-- **The reading in bimodule functors.**  A marked space over the cells of a hub is read in
bimodule functors at marks whose images are equivalent to those of bimodule categories, when the
space of 1-morphisms maps to the hub by a weak equivalence; carried to the hub, the reading is the
map of the marked space conjugated along these equivalences. -/
theorem exists_bimoduleReading (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
    {Y : SimplicialObject (SimplicialObject SSet.{w})} {hr : ∀ a, IsSegalSpace (Y.obj a)}
    {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} (ψ : Y ⟶ H.cells 1)
    (a : ι → MarkedBicat (isMarked_pinned hr hc)) (M : ι → FinBimodCat k C D)
    (e : ∀ i, Equivalence ((hubMap P hH Φ).pseudofunctor.obj (Dualizable.twoPt P (M i)))
      ((markMapToHub hH hr hc ψ).pseudofunctor.obj (a i))) :
    ∃ E : HomReading a M, ∀ i j, Nonempty (E.hom i j ⋙ (twoReading P M).hom i j ⋙
        (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ≅
      (markMapToHub hH hr hc ψ).pseudofunctor.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙
        HomReading.conjFunctor (e i) (e j)) :=
  (twoReading P M).exists_of_equivalences (hubMap P hH Φ).pseudofunctor
    (fun i j => inferInstance) (fun i j => isEquivalence_hubMap P hH Φ hΦ _ _)
    (markMapToHub hH hr hc ψ).pseudofunctor a e

end FusionFieldTheory.Handles
