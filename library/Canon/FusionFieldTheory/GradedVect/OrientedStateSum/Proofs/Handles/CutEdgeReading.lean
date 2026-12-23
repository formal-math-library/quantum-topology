/-
Edges over a hub read by the components of their images.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PairAdjoints
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ImageTwoCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.BimoduleReading
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedEdges
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Canon.Lemmas.FusionFieldTheory.Converse.VectInvertible

/-!
# The readings of cut edges

A 1-morphism with edge in the component of the edge of the image of a 1-morphism `s` is that
image between invertible 1-morphisms.  So a reading through the images reads it as `s` between
invertible 1-morphisms of the labels, and reads a composite of two of them through a regular mark
as the composite of their labels: the label of a cut circle.

## Main results

* `FusionFieldTheory.Handles.HomReading.exists_iso_cut_of_image`: readings of composites.
* `FusionFieldTheory.Handles.mapPoint_pinnedι_arr_image`: the point under the image of an arrow.
* `FusionFieldTheory.Handles.exists_reading_iso_conj`: **an edge in the component of an arrow.**
* `FusionFieldTheory.Handles.exists_reading_iso_cut`: **the reading of a cut edge.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open TensorCat (FinTensorCat FinBimodCat TCPresentation oneHom)
open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

namespace HomReading

variable {R S T : Type*} [Bicategory R] [Bicategory S] [Bicategory T] {ι : Type*} {a : ι → S}
  {M : ι → R} {x y : ι → T} (I : HomReading M x) [∀ i j, (I.hom i j).IsEquivalence]

/-- A reading by equivalences takes invertible 1-morphisms to all invertible ones. -/
theorem exists_isInvertible_iso {i j : ι} {g : x i ⟶ x j} (hg : IsInvertible g) :
    ∃ u : M i ⟶ M j, IsInvertible u ∧ Nonempty ((I.hom i j).obj u ≅ g) := by
  obtain ⟨g', ⟨k⟩, ⟨l⟩⟩ := hg
  let u := (I.hom i j).objPreimage g
  let u' := (I.hom j i).objPreimage g'
  let eu : (I.hom i j).obj u ≅ g := (I.hom i j).objObjPreimageIso g
  let eu' : (I.hom j i).obj u' ≅ g' := (I.hom j i).objObjPreimageIso g'
  refine ⟨u, ⟨u', ⟨(I.hom i i).preimageIso ((I.idIso i).symm ≪≫ k ≪≫
      whiskerRightIso eu.symm g' ≪≫ whiskerLeftIso _ eu'.symm ≪≫ I.compIso u u')⟩,
    ⟨(I.hom j j).preimageIso ((I.compIso u' u).symm ≪≫
      whiskerRightIso eu' _ ≪≫ whiskerLeftIso g' eu ≪≫ l ≪≫ I.idIso j)⟩⟩, ⟨eu⟩⟩

variable (E : HomReading a M) (F : ∀ i j, (a i ⟶ a j) ⥤ (y i ⟶ y j))
  (δ : ∀ i, Equivalence (x i) (y i))
  (h : ∀ i j, Nonempty (E.hom i j ⋙ I.hom i j ≅ F i j ⋙ conjFunctor (δ i) (δ j)))

include h in
/-- **An image between invertible 1-morphisms is read so.** -/
theorem exists_iso_conj_of_image {i j : ι} (f : a i ⟶ a j) (s : M i ⟶ M j) {p : y i ⟶ x i}
    {q : x j ⟶ y j} (hp : IsInvertible p) (hq : IsInvertible q)
    (e : (F i j).obj f ≅ p ≫ (I.hom i j).obj s ≫ q) :
    ∃ (u : M i ⟶ M i) (v : M j ⟶ M j), IsInvertible u ∧ IsInvertible v ∧
      Nonempty ((E.hom i j).obj f ≅ u ≫ s ≫ v) := by
  obtain ⟨u, hu, ⟨eu⟩⟩ := I.exists_isInvertible_iso
    (IsInvertible.comp ⟨(δ i).inv, ⟨(δ i).unit⟩, ⟨(δ i).counit⟩⟩ hp)
  obtain ⟨v, hv, ⟨ev⟩⟩ := I.exists_isInvertible_iso
    (hq.comp (g := (δ j).inv) ⟨(δ j).hom, ⟨(δ j).counit.symm⟩, ⟨(δ j).unit.symm⟩⟩)
  obtain ⟨θ⟩ := h i j
  exact ⟨u, v, hu, hv, ⟨(I.hom i j).preimageIso (θ.app f ≪≫
    whiskerLeftIso (δ i).hom (whiskerRightIso e (δ j).inv ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso p (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso eu.symm _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ev.symm ≪≫
      I.compIso s v) ≪≫ I.compIso u (s ≫ v))⟩⟩

include h in
/-- **A composite of two images through a rigid object is read as the composite of the labels.**
-/
theorem exists_iso_cut_of_image {i l j : ι}
    (hl : ∀ w : M l ⟶ M l, IsInvertible w → Nonempty (w ≅ 𝟙 (M l)))
    (f : a i ⟶ a l) (g : a l ⟶ a j) (t : M i ⟶ M l) (s : M l ⟶ M j)
    {p : y i ⟶ x i} {q : x l ⟶ y l} {p' : y l ⟶ x l} {q' : x j ⟶ y j} (hp : IsInvertible p)
    (hq : IsInvertible q) (hp' : IsInvertible p') (hq' : IsInvertible q')
    (e : (F i l).obj f ≅ p ≫ (I.hom i l).obj t ≫ q)
    (e' : (F l j).obj g ≅ p' ≫ (I.hom l j).obj s ≫ q') :
    ∃ (u : M i ⟶ M i) (v : M j ⟶ M j), IsInvertible u ∧ IsInvertible v ∧
      Nonempty ((E.hom i j).obj (f ≫ g) ≅ (u ≫ t) ≫ (s ≫ v)) := by
  obtain ⟨u, w, hu, hw, ⟨i₁⟩⟩ := I.exists_iso_conj_of_image E F δ h f t hp hq e
  obtain ⟨w', v, hw', hv, ⟨i₂⟩⟩ := I.exists_iso_conj_of_image E F δ h g s hp' hq' e'
  obtain ⟨k⟩ := hl w hw
  obtain ⟨k'⟩ := hl w' hw'
  exact ⟨u, v, hu, hv, ⟨(E.compIso f g).symm ≪≫ whiskerRightIso i₁ _ ≪≫
    whiskerLeftIso _ i₂ ≪≫ whiskerRightIso (whiskerLeftIso u
      (whiskerLeftIso t k ≪≫ ρ_ t)) _ ≪≫ whiskerLeftIso _ (whiskerRightIso k' _ ≪≫ λ_ _)⟩⟩

end HomReading

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{0, 0, 1} k}
  {H : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ H)

/-- The component of the place of an edge of a hub. -/
abbrev edgePlace (z : (H.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌) :
    SSet.π₀ (((H.cells 1).obj (op ⦋1⦌)).obj (op ⦋0⦌)) :=
  SSet.π₀.mk ((H.map ((cellPlaceIso (n := 0) ⦋1⦌ ⦋0⦌).inv ≫ (consFunctor 1).map
    ((𝟙 ⦋1⦌, toZero ((onePlace 0).obj ⦋0⦌)) :
      (⦋1⦌, (onePlace 0).obj ⦋0⦌) ⟶ (⦋1⦌, zeroIndex 1))).op).app (op ⦋0⦌) z)

/-- The component of the arrow of a bimodule functor in a hub. -/
abbrev arrowComponent {M N : FinBimodCat k C D} (s : M ⟶ N) :
    SSet.π₀ (H.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) :=
  SSet.π₀.mk ((Φ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
    (((TCPresentation.homSpaceArrow (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) (P.one M)
      (P.one N)).app (op (zeroIndex 1))).app (op ⦋0⦌) (P.two s)))

/-- The point under the image of an arrow of a space is the image of the arrow. -/
theorem mapPoint_pinnedι_arr_image {X X' : NUpleSimplicialSpace.{0} 2}
    (hX : IsCompleteNFoldSegal X) (φ : X ⟶ X') {x y : X.Obj} (p : (X.homSpace x y).Obj) :
    mapPoint (pinnedι (X'.cells 1))
        (mapPoint (pinnedMap (HigherCat.Bridge.cellsMap 1 φ))
          ((Dualizable.arrFunctor hX x y).obj (hoCat.mk p)).edge) =
      (X'.map ((cellPlaceIso (n := 0) ⦋1⦌ ⦋0⦌).inv ≫ (consFunctor 1).map
        ((𝟙 ⦋1⦌, toZero ((onePlace 0).obj ⦋0⦌)) :
          (⦋1⦌, (onePlace 0).obj ⦋0⦌) ⟶ (⦋1⦌, zeroIndex 1))).op).app (op ⦋0⦌)
        ((φ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
          (((TCPresentation.homSpaceArrow X x y).app (op (zeroIndex 1))).app (op ⦋0⦌) p)) :=
  (mapPoint_pinnedι_pinnedMap _ _).trans ((congrArg (mapPoint (HigherCat.Bridge.cellsMap 1 φ))
    (mapPoint_pinnedι_pairPins_objZero X x y p)).trans
    (congrArg (fun t : X.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) ⟶
        X'.obj (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌))) => t.app (op ⦋0⦌)
          (((TCPresentation.homSpaceArrow X x y).app (op (zeroIndex 1))).app (op ⦋0⦌) p))
      (φ.naturality ((cellPlaceIso (n := 0) ⦋1⦌ ⦋0⦌).inv ≫ (consFunctor 1).map
        ((𝟙 ⦋1⦌, toZero ((onePlace 0).obj ⦋0⦌)) :
          (⦋1⦌, (onePlace 0).obj ⦋0⦌) ⟶ (⦋1⦌, zeroIndex 1))).op)))

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  (ψ : Y ⟶ H.cells 1) {ι : Type} {a : ι → MarkedBicat (isMarked_pinned hr hc)}
  {M : ι → FinBimodCat k C D}

include hH in
/-- An edge over the hub in the component of an arrow is the image of the arrow between invertible
1-morphisms. -/
theorem exists_conj_of_arrowComponent {i j : ι} (f : a i ⟶ a j) (s : M i ⟶ M j)
    (z : (H.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌)
    (hf : SSet.π₀.mk (mapPoint ψ (mapPoint (pinnedι Y) f.edge)) = edgePlace z)
    (hz : SSet.π₀.mk z = arrowComponent P Φ s) :
    ∃ (p : (markMapToHub hH hr hc ψ).pseudofunctor.obj (a i) ⟶
        (hubMap P hH Φ).pseudofunctor.obj (Dualizable.twoPt P (M i)))
      (q : (hubMap P hH Φ).pseudofunctor.obj (Dualizable.twoPt P (M j)) ⟶
        (markMapToHub hH hr hc ψ).pseudofunctor.obj (a j)),
      IsInvertible p ∧ IsInvertible q ∧
      Nonempty (((markMapToHub hH hr hc ψ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _).obj f ≅
        p ≫ (((hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _).obj
          ((Dualizable.twoLabelFunctor P (M i) (M j)).obj s)) ≫ q) :=
  TwoDim.exists_conj_of_π₀_pinnedι_eq
    (hrows := fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
    (hcols := fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b) _ _
    (((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinnedMap ψ f.edge)).trans hf).trans
      ((π₀_mk_app_eq _ hz).trans (congrArg SSet.π₀.mk
        (mapPoint_pinnedι_arr_image (isCompleteNFoldSegal_oneHom P C D) Φ (P.two s)).symm)))

variable {e : ∀ i, Equivalence ((hubMap P hH Φ).pseudofunctor.obj (Dualizable.twoPt P (M i)))
    ((markMapToHub hH hr hc ψ).pseudofunctor.obj (a i))}
  (E : HomReading a M) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (hE : ∀ i j, Nonempty (E.hom i j ⋙ (twoReading P M).hom i j ⋙
      (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ≅
    (markMapToHub hH hr hc ψ).pseudofunctor.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙
      HomReading.conjFunctor (e i) (e j)))

/-- The reading of bimodule functors in a hub. -/
abbrev hubReading (M : ι → FinBimodCat k C D) : HomReading M
    fun i => (hubMap P hH Φ).pseudofunctor.obj (Dualizable.twoPt P (M i)) :=
  (twoReading P M).trans (HomReading.ofPseudofunctor (hubMap P hH Φ).pseudofunctor
    fun i => Dualizable.twoPt P (M i))

include hΦ in
/-- The reading of bimodule functors in a hub is by equivalences. -/
theorem isEquivalence_hubReading (M : ι → FinBimodCat k C D) (i j : ι) :
    ((hubReading P hH Φ M).hom i j).IsEquivalence :=
  have := isEquivalence_hubMap P hH Φ hΦ (Dualizable.twoPt P (M i)) (Dualizable.twoPt P (M j))
  Functor.isEquivalence_trans ((twoReading P M).hom i j)
    ((hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor
      (Dualizable.twoPt P (M i)) (Dualizable.twoPt P (M j)))

include hΦ hE in
/-- **An edge in the component of an arrow is read as it between invertible 1-morphisms.** -/
theorem exists_reading_iso_conj {i j : ι} (f : a i ⟶ a j) (s : M i ⟶ M j)
    (z : (H.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌)
    (hf : SSet.π₀.mk (mapPoint ψ (mapPoint (pinnedι Y) f.edge)) = edgePlace z)
    (hz : SSet.π₀.mk z = arrowComponent P Φ s) :
    ∃ (u : M i ⟶ M i) (v : M j ⟶ M j), IsInvertible u ∧ IsInvertible v ∧
      Nonempty ((E.hom i j).obj f ≅ u ≫ s ≫ v) := by
  have := isEquivalence_hubReading P hH Φ hΦ M
  obtain ⟨p, q, hp, hq, ⟨k⟩⟩ := exists_conj_of_arrowComponent P hH Φ ψ f s z hf hz
  exact (hubReading P hH Φ M).exists_iso_conj_of_image E _ e hE f s hp hq k

include hΦ hE in
/-- **The reading of a cut edge.** A composite through a regular mark of edges in the components of
the arrows of `t` and `s` is read as `(u ≫ t) ≫ (s ≫ v)` for invertible `u` and `v`. -/
theorem exists_reading_iso_cut {i l j : ι}
    (hl : ∀ w : M l ⟶ M l, IsInvertible w → Nonempty (w ≅ 𝟙 (M l)))
    (f : a i ⟶ a l) (g : a l ⟶ a j) (t : M i ⟶ M l) (s : M l ⟶ M j)
    (z z' : (H.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌)
    (hf : SSet.π₀.mk (mapPoint ψ (mapPoint (pinnedι Y) f.edge)) = edgePlace z)
    (hz : SSet.π₀.mk z = arrowComponent P Φ t)
    (hg : SSet.π₀.mk (mapPoint ψ (mapPoint (pinnedι Y) g.edge)) = edgePlace z')
    (hz' : SSet.π₀.mk z' = arrowComponent P Φ s) :
    ∃ (u : M i ⟶ M i) (v : M j ⟶ M j), IsInvertible u ∧ IsInvertible v ∧
      Nonempty ((E.hom i j).obj (f ≫ g) ≅ (u ≫ t) ≫ (s ≫ v)) := by
  have := isEquivalence_hubReading P hH Φ hΦ M
  obtain ⟨p, q, hp, hq, ⟨k₁⟩⟩ := exists_conj_of_arrowComponent P hH Φ ψ f t z hf hz
  obtain ⟨p', q', hp', hq', ⟨k₂⟩⟩ := exists_conj_of_arrowComponent P hH Φ ψ g s z' hg hz'
  exact (hubReading P hH Φ M).exists_iso_cut_of_image E _ e hE hl f g t s hp hq hp' hq' k₁ k₂

omit [PerfectField k] in
/-- An invertible bimodule functor of vector spaces into themselves is isomorphic to the
identity: the hypothesis at a regular mark. -/
theorem nonempty_iso_id_of_isInvertible_vect {w : regular (vect k) ⟶ regular (vect k)}
    (hw : IsInvertible w) : Nonempty (w ≅ 𝟙 (regular (vect k))) :=
  let ⟨_, ⟨i⟩, _⟩ := hw
  nonempty_iso_id_of_comp_iso_id i.symm

end FusionFieldTheory.Handles
