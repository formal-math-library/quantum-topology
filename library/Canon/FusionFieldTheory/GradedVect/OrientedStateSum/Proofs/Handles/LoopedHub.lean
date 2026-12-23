/-
The looped target in a hub of closed cells of dimension one.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PinsNaturality
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoopClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.BimoduleReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutTarget

/-!
# The looped target in a hub

A map of fold Segal spaces carries the category of 1-morphisms at an object to that at its image
as the map of the spaces of arrows does, up to conjugation along one equivalence of the marks.
So in the hub of closed cells of dimension one of the resolution of a target, bimodule functors of
vector spaces, read as 1-morphisms at the empty slices, are the looped target.

## Main results

* `FusionFieldTheory.Handles.nonempty_edgeFunctor_map`: edges of arrows are natural.
* `FusionFieldTheory.Handles.exists_conj_arrFunctor_iso`: **so are the categories of arrows
  between objects.**
* `FusionFieldTheory.Handles.exists_hubLoops`: **the looped target in the hub.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart TensorCat
open FusionFieldTheory.Dualizable (pt isMarked_cells edgeFunctor arrFunctor zeroFunctor pairPins
  levelsMap objMark)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

/-- Morphisms of points with one class, up to equalities of the ends. -/
theorem comp_eqToHom_of_arrow_eq {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {p p' q q' : HoPoint hZ} (hp : p = p') (hq : q = q') {f : p ⟶ q} {g : p' ⟶ q'}
    (h : HoPoint.arrow f = HoPoint.arrow g) : f ≫ eqToHom hq = eqToHom hp ≫ g := by
  subst hp hq
  simp [HoPoint.arrow_injective h]

/-- A map of spaces with one index at the levels with no other entries. -/
theorem levelsMap_app_onePlace {Y Y' : NUpleSimplicialSpace.{0} 1} (G : Y ⟶ Y')
    (b : SimplexCategoryᵒᵖ) :
    (levelsMap G).app b = G.app ((onePlace 0).op.obj b) :=
  rfl

variable {X X' : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
  (hX' : IsCompleteNFoldSegal X') (φ : X ⟶ X')

/-- **The edges of arrows are natural in maps of spaces.** -/
theorem nonempty_edgeFunctor_map {x y : X.Obj} {x' y' : X'.Obj} (hx : objMap φ x = x')
    (hy : objMap φ y = y') :
    Nonempty (edgeFunctor hX x y ⋙
        HoPoint.map (hZ' := (isMarked_cells hX').isPinned.segal 1)
          ((pinnedMap (HigherCat.Bridge.cellsMap 1 φ)).app (op ⦋1⦌)) ≅
      hoCat.map (homSpaceMapOfEq φ hx hy) ⋙ edgeFunctor hX' x' y') := by
  have hnat : levelsMap (homSpaceMapOfEq φ hx hy) ≫ pairPins X' x' y' =
      pairPins X x y ≫ (pinnedMap (HigherCat.Bridge.cellsMap 1 φ)).app (op ⦋1⦌) :=
    NatTrans.ext (funext fun b => by
      exact (congrArg (fun t => t ≫ (pairPins X' x' y').app b) (levelsMap_app_onePlace _ b)).trans
        (Dualizable.homSpaceMapOfEq_comp_pairPins φ hx hy b))
  have hobj : ∀ p, (edgeFunctor hX x y ⋙
      HoPoint.map (hZ' := (isMarked_cells hX').isPinned.segal 1)
        ((pinnedMap (HigherCat.Bridge.cellsMap 1 φ)).app (op ⦋1⦌))).obj p =
      (hoCat.map (homSpaceMapOfEq φ hx hy) ⋙ edgeFunctor hX' x' y').obj p := fun p => by
    obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 p
    exact congrArg HoPoint.mk (Dualizable.mapPoint_edge_arrFunctor φ hx hy hX hX' a)
  refine ⟨NatIso.ofComponents (fun p => eqToIso (hobj p)) fun {p q} f => ?_⟩
  rw [eqToIso.hom, eqToIso.hom]
  refine comp_eqToHom_of_arrow_eq (hobj p) (hobj q) ?_
  simp only [Functor.comp_map, edgeFunctor, HoPoint.arrow_map,
    Colour.arrow_zeroFunctor_map_hoCat_map (isCompleteNFoldSegal_homSpace hX x y), HoArrow.map_map,
    hnat]

/-- The underlying point of a 1-morphism, as a functor. -/
def pointFunctor {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} (a b : MarkedBicat h) :
    (a ⟶ b) ⥤ HoPoint (h.isPinned.segal 1) where
  obj f := f.point
  map η := η

instance {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} (a b : MarkedBicat h) :
    (pointFunctor a b).Full :=
  ⟨fun f => ⟨f, rfl⟩⟩

instance {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} (a b : MarkedBicat h) :
    (pointFunctor a b).Faithful :=
  ⟨fun e => e⟩

/-- A map of marked spaces acts on underlying points as on edges. -/
def mapFunctorPointIso {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
    {h' : IsMarked σ'} (G : MarkMap h h') (a b : MarkedBicat h) :
    G.pseudofunctor.toPrelaxFunctor.mapFunctor a b ⋙ pointFunctor _ _ ≅
      pointFunctor a b ⋙ HoPoint.map (hZ' := h'.isPinned.segal 1) (G.space.app (op ⦋1⦌)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => (Category.comp_id _).trans
    (Category.id_comp _).symm

/-- The point of an arrow is its edge. -/
def arrFunctorPointIso {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
    (x y : X.Obj) : arrFunctor hX x y ⋙ pointFunctor _ _ ≅ edgeFunctor hX x y :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => (Category.comp_id _).trans
    (Category.id_comp _).symm

/-- Categories of 1-morphisms between equal objects are compared by conjugation along
equivalences of the objects. -/
theorem exists_conj_iso_of_eq {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {ι : Type*}
    {a a' : ι → MarkedBicat h} (ha : a' = a) :
    ∃ e : ∀ i, Equivalence (a' i) (a i), ∀ (i j : ι) {C : Type} [Category.{0} C]
      (F : C ⥤ (a i ⟶ a j)) (F' : C ⥤ (a' i ⟶ a' j)),
      (F ⋙ pointFunctor (a i) (a j) ≅ F' ⋙ pointFunctor (a' i) (a' j)) →
        Nonempty (F ⋙ HomReading.conjFunctor (e i) (e j) ≅ F') := by
  subst ha
  refine ⟨fun i => Equivalence.id (a' i), fun i j C _ F F' t => ⟨Functor.isoWhiskerLeft F
    (NatIso.ofComponents (fun f => (λ_ (f ≫ 𝟙 (a' j))) ≪≫ ρ_ f) fun {f g} η => ?_) ≪≫
      Functor.rightUnitor F ≪≫
      ((Functor.FullyFaithful.ofFullyFaithful (pointFunctor (a' i) (a' j))).whiskeringRight
        C).preimageIso t⟩⟩
  change 𝟙 (a' i) ◁ (η ▷ 𝟙 (a' j)) ≫ (λ_ (g ≫ 𝟙 (a' j))).hom ≫ (ρ_ g).hom =
    ((λ_ (f ≫ 𝟙 (a' j))).hom ≫ (ρ_ f).hom) ≫ η
  bicategory

/-- **A map carries arrows between objects to arrows between their images.** -/
theorem exists_conj_arrFunctor_iso {ι : Type*} (x : ι → X.Obj) {z : ι → X'.Obj}
    (hz : ∀ i, objMap φ (x i) = z i) :
    ∃ e : ∀ i, Equivalence (pt hX' (z i))
      ((pinnedMarkMap (HigherCat.Bridge.cellsMap 1 φ)
        (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
        (fun a => hX'.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hX'.1.1.isSegalSpace_cells_column one_pos (by omega) b)).pseudofunctor.obj
          (pt hX (x i))),
      ∀ i j, Nonempty (arrFunctor hX (x i) (x j) ⋙
          (pinnedMarkMap (HigherCat.Bridge.cellsMap 1 φ)
            (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
            (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
            (fun a => hX'.1.1.isSegalSpace_cells_row (by omega) a)
            (fun b => hX'.1.1.isSegalSpace_cells_column one_pos (by omega) b)
            ).pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX (x i)) (pt hX (x j)) ⋙
          HomReading.conjFunctor (e i) (e j) ≅
        hoCat.map (homSpaceMapOfEq φ (hz i) (hz j)) ⋙ arrFunctor hX' (z i) (z j)) := by
  let G := pinnedMarkMap (HigherCat.Bridge.cellsMap 1 φ)
    (fun a => hX.1.1.isSegalSpace_cells_row (j := 1) (by omega) a)
    (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega : 1 < 2) b)
    (fun a => hX'.1.1.isSegalSpace_cells_row (j := 1) (by omega) a)
    (fun b => hX'.1.1.isSegalSpace_cells_column one_pos (by omega : 1 < 2) b)
  obtain ⟨e, he⟩ := exists_conj_iso_of_eq (a' := fun i => pt hX' (z i))
    (a := fun i => G.pseudofunctor.obj (pt hX (x i))) (funext fun i => congrArg MarkedBicat.mk
      ((congrArg (objMark X') (hz i)).symm.trans (Dualizable.mapPoint_objMark φ (x i)).symm))
  refine ⟨e, fun i j => ?_⟩
  obtain ⟨t⟩ := nonempty_edgeFunctor_map hX hX' φ (hz i) (hz j)
  obtain ⟨r⟩ := he i j
    (arrFunctor hX (x i) (x j) ⋙
      G.pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX (x i)) (pt hX (x j)))
    (hoCat.map (homSpaceMapOfEq φ (hz i) (hz j)) ⋙ arrFunctor hX' (z i) (z j))
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (arrFunctor hX (x i) (x j))
        (mapFunctorPointIso G (pt hX (x i)) (pt hX (x j))) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (arrFunctorPointIso hX (x i) (x j)) _ ≪≫ t ≪≫
      Functor.isoWhiskerLeft _ (arrFunctorPointIso hX' (z i) (z j)).symm ≪≫
      (Functor.associator _ _ _).symm)
  exact ⟨(Functor.associator _ _ _).symm ≪≫ r⟩

section Loops

variable {H : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
  {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ H.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : H.Obj}
  (hu : c ≫ l = H.objPoint u ≫ (curryMap (𝟙 H)).app (op ⦋0⦌))

/-- The 1-morphisms at an object on a leg as arrows between two copies of the leg. -/
def legsLoops : (pt hH u ⟶ pt hH u) ⥤ hoCat (legsHom l l) :=
  (arrFunctor hH u u).inv ⋙ hoCat.map (toLegsHom (𝟙 H) hu hu)

/-- A comparison of arrows on legs is one of arrows at an object on them. -/
theorem homSpaceMapOfEq_comp_toLegsHom (Φ : X ⟶ H) (x : X.Obj) (hx : objMap Φ x = u)
    (hc : c ≫ l = X.objPoint x ≫ (curryMap Φ).app (op ⦋0⦌)) :
    homSpaceMapOfEq Φ hx hx ≫ toLegsHom (𝟙 H) hu hu = toLegsHom Φ hc hc := by
  dsimp only [homSpaceMapOfEq, toLegsHom]
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  apply hoPullbackFunctor.map_congr
  · simp [curryMap_id]
  · ext : 1 <;> simp
  · simp [curryMap_id]

/-- **Arrows at an object, read through a map on a leg.** -/
theorem exists_conj_legsLoops_iso (Φ : X ⟶ H) (x : X.Obj) (hx : objMap Φ x = u)
    (hc : c ≫ l = X.objPoint x ≫ (curryMap Φ).app (op ⦋0⦌)) :
    ∃ e : Equivalence (pt hH u)
      ((pinnedMarkMap (HigherCat.Bridge.cellsMap 1 Φ)
        (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
        (fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b)).pseudofunctor.obj
          (pt hX x)),
      Nonempty (arrFunctor hX x x ⋙
          (pinnedMarkMap (HigherCat.Bridge.cellsMap 1 Φ)
            (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
            (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
            (fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
            (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b)
            ).pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX x) (pt hX x) ⋙
          HomReading.conjFunctor e e ⋙ legsLoops hH hu ≅
        hoCat.map (toLegsHom Φ hc hc)) := by
  obtain ⟨e, he⟩ := exists_conj_arrFunctor_iso hX hH Φ (fun _ : Unit => x) fun _ => hx
  obtain ⟨j⟩ := he () ()
  refine ⟨e (), ⟨Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (arrFunctor hH u u).asEquivalence.unitIso.symm _ ≪≫
      Functor.leftUnitor _) ≪≫ eqToIso ?_⟩⟩
  rw [← hoCat.map_comp, homSpaceMapOfEq_comp_toLegsHom hu Φ x hx hc]

end Loops

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {e : (A.obj (0 : ℕ)).Obj}

/-- **Bimodule functors in a hub.** Read as 1-morphisms at the image of a bimodule category and
then as arrows on a leg, bimodule functors are their labels on that leg. -/
theorem exists_conj_hubMap_legsLoops (P : TCPresentation k A)
    {C D : FinTensorCat.{0, 0, 1} k} {H : NUpleSimplicialSpace.{0} 2}
    (hH : IsCompleteNFoldSegal H) (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ H)
    {M : FinBimodCat k C D} {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {l : F ⟶ H.curry _⦋0⦌} {c : (Functor.const _).obj Δ[0] ⟶ F}
    (hc : c ≫ l = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one M) ≫
      (curryMap Φ).app (op ⦋0⦌)) :
    ∃ (u : H.Obj) (hu : c ≫ l = H.objPoint u ≫ (curryMap (𝟙 H)).app (op ⦋0⦌))
      (e₀ : Equivalence (pt hH u) ((hubMap P hH Φ).pseudofunctor.obj (Dualizable.twoPt P M))),
      Nonempty (Dualizable.twoLabelFunctor P M M ⋙
          (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor
            (Dualizable.twoPt P M) (Dualizable.twoPt P M) ⋙
          HomReading.conjFunctor e₀ e₀ ⋙ legsLoops hH hu ≅
        legsLabel P Φ hc hc) := by
  have hu : c ≫ l = H.objPoint (objMap Φ (P.one M)) ≫ (curryMap (𝟙 H)).app (op ⦋0⦌) :=
    hc.trans ((objPoint_comp_curryMap Φ _).trans
      (by rw [curryMap_id, NatTrans.id_app, Category.comp_id]))
  have key := exists_conj_legsLoops_iso (X := oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D))
    (isCompleteNFoldSegal_oneHom P C D) hH (l := l) (c := c) (u := objMap Φ (P.one M)) hu Φ
    (P.one M) rfl hc
  obtain ⟨e₀, hi⟩ := key
  obtain ⟨i⟩ := hi
  unfold hubMap Dualizable.twoLabelFunctor legsLabel
  exact ⟨_, hu, e₀, ⟨Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (threeFunctor P M M) i⟩⟩

/-- **The looped target in the hub.** The closed cells of dimension one of the resolution are a
hub of the 1-morphisms of vector spaces, and its 1-morphisms at the empty slices, read as closed
cells of dimension two, turn bimodule functors into the looped target.  The empty slice is the
image of the identity arrow of the base object. -/
theorem exists_hubLoops (P : TCPresentation k A) (hP : P.IsStrictAtUnit e) :
    ∃ (hH : IsCompleteNFoldSegal (n := 2)
        (relHom ((symmMonoidalFun.resolution A).map (SegalGamma.unitHom (1 : ℕ)))))
      (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⟶
        relHom ((symmMonoidalFun.resolution A).map (SegalGamma.unitHom (1 : ℕ))))
      (c : (Functor.const _).obj Δ[0] ⟶
        (((symmMonoidalFun.resolution A).obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌)
      (u : (relHom ((symmMonoidalFun.resolution A).map (SegalGamma.unitHom (1 : ℕ)))).Obj)
      (hu : c ≫ (curryMap (relUnit ((symmMonoidalFun.resolution A).map
              (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌) =
          NUpleSimplicialSpace.objPoint _ u ≫ (curryMap (𝟙 _)).app (op ⦋0⦌))
      (p : closedCells 2 (n := 1) (symmMonoidalFun.resolution A) =
        legsHom ((curryMap (relUnit ((symmMonoidalFun.resolution A).map
            (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌))
          ((curryMap (relUnit ((symmMonoidalFun.resolution A).map
            (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌)))
      (e₀ : Equivalence (pt hH u) ((hubMap P hH Φ).pseudofunctor.obj
        (Dualizable.twoPt P (FinBimodCat.regular (FinTensorCat.vect k))))),
      (∀ K, IsWeakEquivalence (Φ.app K)) ∧
        Nonempty (Dualizable.twoLabelFunctor P _ _ ⋙
            (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor
              (Dualizable.twoPt P (FinBimodCat.regular (FinTensorCat.vect k)))
              (Dualizable.twoPt P (FinBimodCat.regular (FinTensorCat.vect k))) ⋙
            HomReading.conjFunctor e₀ e₀ ⋙ legsLoops hH hu ≅
          loopedTarget P hP ⋙ hoCat.map (eqToHom p)) ∧
        c = (((symmMonoidalFun.resolution A).obj (0 : ℕ)).curry _⦋1⦌).objPoint
          (objMap ((curryMap ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ))).app (op ⦋1⦌))
            ((A.obj (0 : ℕ)).idArrow e)) := by
  obtain ⟨Φ, c, hc, p, hΦ, -, hlabel, hce⟩ := exists_emptyLeg P hP
  have hone := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect k) (FinTensorCat.vect k)
  have kR := fun M => kanComplex_relHom_obj
    ((symmMonoidalFun.resolution A).map (SegalGamma.unitHom (1 : ℕ))) (fun _ => inferInstance)
    (fun _ => inferInstance) M
  have hH := (isCompleteNFoldSegal_iff_of_levelwise Φ (fun K => hone.2.1 K.unop) kR hΦ).1 hone
  obtain ⟨u, hu, e₀, ⟨i⟩⟩ := exists_conj_hubMap_legsLoops P hH Φ hc
  exact ⟨hH, Φ, c, u, hu, p, e₀, hΦ, ⟨i ≪≫ eqToIso hlabel⟩, hce⟩

end FusionFieldTheory.Handles
