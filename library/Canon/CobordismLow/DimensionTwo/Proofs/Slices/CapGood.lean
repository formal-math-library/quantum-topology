import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapEdges
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapLower
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapUnitEnd
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CircleBendings
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowPairing
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.GoodBend
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjoint
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RegularMembers

/-!
# The pairing on the right short edge of a cap is good

Let a theory on the lower half of the cut circle and one on the corner agree on the left sides,
the second with a universal cap, and let a theory of pairings agree with both.  The arrow of the
pairing is right adjoint to the value of the lower elbow, up to an invertible 1-morphism, so it is
the upper elbow bent out by an invertible endomorphism.  The pairing on the upper elbow is good,
hence so is this one.

## Main results

* `CobordismLow.Slices.exists_iso_bendOut_of_capClasses`: the arrow is a bent upper elbow.
* `CobordismLow.Slices.π₀_mk_mem_pairingClasses_of_cap`: the pairing is good.
-/

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory
open Canon (mapSpace)
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part part_mono pairCorner cornerLeft cornerSides cornerLeft_le
  cornerSides_le cornerBoundary_le capClasses)

noncomputable section

namespace CobordismLow.Slices

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The lower elbow of a theory on the lower half: its value at the left short edge. -/
abbrev lowerValue (x : (mapSpace (colouredFields lowerDirections) (Local.model C)) _⦋0⦌) :
    Bridge.levelPoint (diagramCells (Local.model C)) 1 :=
  cellValue ((mapSpace.precomp lowerSides (Local.model C)).app (op ⦋0⦌) x)
    (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
    pairFace_mem_cornerLeft

/-- **The arrow is a bent upper elbow.**  The value of a corner with a universal cap at the right
short edge, followed by an invertible 1-morphism, is a given 1-morphism along which bending out
is an equivalence, bent out by an invertible endomorphism of the first object. -/
theorem exists_iso_bendOut_of_capClasses (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (x : (mapSpace (colouredFields lowerDirections) (Local.model C)) _⦋0⦌)
    (b : (mapSpace (part pairCorner).toDiagram (Local.model C)) _⦋0⦌)
    (hb : SSet.π₀.mk b ∈ capClasses hC)
    (hx : (mapSpace.precomp (Local.Sub.homOfLE (part_mono
      (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) (Local.model C)).app
        (op ⦋0⦌) b = (mapSpace.precomp lowerSides (Local.model C)).app (op ⦋0⦌) x)
    {w : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) ((2 : ℕ) : SegalGamma)}
    {o : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (hs : startOf (lowerValue x) = o.mark)
    (ht : endOf (lowerValue x) =
      ((tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC) w).obj
        (Pseudofunctor.EndBicat.pt _)).mark)
    (ev₀ : (tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC) w).obj
      (Pseudofunctor.EndBicat.pt _) ⟶ o)
    [(Bicategory.bend (x := Pseudofunctor.EndBicat.pt _)
      (tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC) w)
        (edgeArr (S := o) (T := (tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC)
          w).obj (Pseudofunctor.EndBicat.pt _)) (lowerValue x) hs ht)).IsEquivalence]
    [(Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _)
      (tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC) w) ev₀).IsEquivalence]
    {r : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {q : Bridge.levelPoint (diagramCells (Local.model C)) 1}
    (hq : q = ((((mapSpace.precomp (cornerEdge ≫ Local.Sub.homOfLE (part_mono
        (cornerSides_le.trans cornerBoundary_le))) (Local.model C)).app (op ⦋0⦌) b).app
          (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app (op ⦋0⦌))
        (cellRead 1 1, mapSpace.idSimplex (op ⦋0⦌)))
    (hqs : startOf q = ((tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC) w).obj
        (Pseudofunctor.EndBicat.pt _)).mark) (hqt : endOf q = r.mark) :
    ∃ (e : r ⟶ o) (v : (Pseudofunctor.EndBicat.pt ((labelMap
      (Local.isSymmetricMonoidalComplete_curry_model hC) fstLabel).obj w)) ⟶
        Pseudofunctor.EndBicat.pt _),
      IsInvertible e ∧ IsInvertible v.hom ∧ Nonempty (edgeArr q hqs hqt ≫ e ≅
        (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _)
          (tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC) w) ev₀).obj v) := by
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  obtain ⟨b', hb', hu⟩ := hb
  have hz : SSet.π₀.mk (cornerTop b') = SSet.π₀.mk (cornerTop b) :=
    π₀_mk_cellValue_congr hb' _
  have h₀₁ : edgeOf (diagramCells (Local.model C)) (cornerTop b) 0 1 = lowerValue x :=
    (edgeOf_cornerTop_zero_one b).trans (by rw [hx])
  have h₁₂ : edgeOf (diagramCells (Local.model C)) (cornerTop b) 1 2 = q :=
    (edgeOf_cornerTop_one_two b).trans hq.symm
  obtain ⟨e, he, ⟨adj⟩⟩ := hu.exists_adjunction_valueArr hz
    ((congrArg startOf h₀₁).trans hs) ((congrArg endOf h₀₁).trans ht)
    ((congrArg startOf h₁₂).trans hqs) ((congrArg endOf h₁₂).trans hqt)
  subst h₁₂
  have transport : ∀ (p : Bridge.levelPoint (diagramCells (Local.model C)) 1)
      (_ : edgeOf (diagramCells (Local.model C)) (cornerTop b) 0 1 = p) (ps : startOf p = o.mark)
      (pt : endOf p = ((tensorWith hM w).obj (Pseudofunctor.EndBicat.pt _)).mark),
      Nonempty (edgeArr (hC := hM) (S := o) p ps pt ⊣
        edgeArr (hC := hM) (T := r) _ hqs hqt ≫ e) := by
    rintro _ rfl ps pt
    exact ⟨adj⟩
  obtain ⟨adj'⟩ := transport _ h₀₁ hs ht
  obtain ⟨v, hv, i⟩ := exists_isInvertible_iso_bendOut
    (fun f ↦ isAdjointable_model hC hd f) _ ev₀ adj'
  exact ⟨e, v, he, hv, i⟩

/-- Bending out before a 1-morphism followed by an invertible one stays an equivalence. -/
theorem isEquivalence_bendOut_comp {A B : Type*} [Bicategory A] [Bicategory B]
    (T : Pseudofunctor A B) {x : A} {c d : B} (k : T.obj x ⟶ c)
    [(Bicategory.bendOut T k).IsEquivalence] {j : c ⟶ d} (hj : IsInvertible j) :
    (Bicategory.bendOut T (k ≫ j)).IsEquivalence := by
  obtain ⟨j', ⟨m⟩, ⟨n⟩⟩ := hj
  have := (Bicategory.postcompEquivalenceOfIso m n (T.obj x)).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (F := Bicategory.bendOut T k ⋙
    (Bicategory.postcompEquivalenceOfIso m n (T.obj x)).functor)
    (NatIso.ofComponents (fun f ↦ α_ _ _ _) fun η ↦
      Bicategory.associator_naturality_left _ _ _)

/-- A cell at the element of a map out of a generator is the value at the generator. -/
theorem curveCell_app_generator {X : Local.Diagram 1} {Z : Local.Diagram 2}
    (u : forgetLast ⋙ X ⟶ Z) {m k : ℕ}
    (g : Local.corep (DimensionOne.Index.mk m k) ⟶ X) :
    curveCell u ((g.app _).app (op ⦋0⦌) (𝟙 _)) =
      (u.app (Local.Index.mk m (DimensionTwo.DualPart.cellIndex k 0))).app (op ⦋0⦌)
        ((g.app _).app (op ⦋0⦌) (cellRead m k)) := by
  refine congrArg ((u.app _).app (op ⦋0⦌)) ?_
  let one : ((Local.corep (DimensionOne.Index.mk m k)).obj (DimensionOne.Index.mk m k)) _⦋0⦌ :=
    𝟙 (DimensionOne.Index.mk m k)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality (cellRead m k)) (op ⦋0⦌))
    one).symm.trans ?_
  exact congrArg (fun t ↦ ((g.app (forgetLast.obj
    (Local.Index.mk m (DimensionTwo.DualPart.cellIndex k 0)))).app (op ⦋0⦌)) t)
    (Category.id_comp (cellRead m k))

/-- The arrow of a pairing starts at the fold of its two points. -/
theorem startOf_pairingArrowCell (u : forgetLast ⋙ DimensionOne.dualBase ⟶ Local.model C) :
    startOf (pairingArrowCell u) = Bridge.mapPoint
      (cellsMap 1 ((Functor.curry.obj (Local.model C)).map gammaFold))
      (curveCell u ((DimensionOne.dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌)
        (𝟙 _))) := by
  refine (levelMap_curveCell u _ _).trans ?_
  refine Eq.trans ?_ (mapPoint_curveCell u gammaFold _).symm
  have e : curveArrow gammaFold (𝟙 ⦋0⦌) = DimensionOne.foldTwo :=
    Prod.ext (SegalGamma.hom_ext (by decide +revert)) rfl
  rw [e]
  refine congrArg (curveCell u) ?_
  have hn : ∀ {d d' : DimensionOne.Index} (g : Local.corep d ⟶ DimensionOne.dualBase)
      (a : d ⟶ d'), (DimensionOne.dualBase.map a).app (op ⦋0⦌) ((g.app d).app (op ⦋0⦌) (𝟙 d)) =
        (g.app d').app (op ⦋0⦌) a := fun {d d'} g a ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality a) (op ⦋0⦌))
      (show ((Local.corep d).obj d) _⦋0⦌ from 𝟙 d)).symm.trans
        (congrArg (fun t ↦ ((g.app d').app (op ⦋0⦌)) t) (Category.id_comp a))
  let one : ((Local.corep (DimensionOne.Index.mk 1 0)).obj (DimensionOne.Index.mk 1 0)) _⦋0⦌ :=
    𝟙 (DimensionOne.Index.mk 1 0)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    DimensionOne.dualBase.source_arrow (DimensionOne.Index.mk 1 0)) (op ⦋0⦌)) one
  refine (hn _ _).trans (Eq.trans ?_ (hn _ _).symm)
  refine ((congrArg (fun t ↦ ((DimensionOne.dualBase.arrow.app
    (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌)) t)
      (Category.comp_id (DimensionOne.endArrow 1))).symm.trans h).trans ?_
  exact congrArg (fun t ↦ ((DimensionOne.dualBase.points.app
    (DimensionOne.Index.mk 1 0)).app (op ⦋0⦌)) t) (Category.comp_id DimensionOne.foldTwo)

/-- The upper elbow, read between pins equal to its ends, bends out by an equivalence. -/
theorem isEquivalence_bendOut_edgeArr_upperCell {Y : Type} [TopologicalSpace Y]
    {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (hF : Canon.IsInjectivelyFibrant Z)
    (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z)
    (f : C(ℝ, Y)) {w : LabelBicat hZ twoLabel} (hw : w = middleUpper hZ u f)
    {o : LabelBicat hZ oneLabel}
    (hs : startOf (upperCell u f) = ((labelMap hZ gammaFold).obj w).mark)
    (ht : endOf (upperCell u f) = o.mark) :
    (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _) (tensorWith hZ w)
      (edgeArr (S := (tensorWith hZ w).obj (Pseudofunctor.EndBicat.pt _)) (T := o)
        (upperCell u f) hs ht)).IsEquivalence := by
  subst hw
  exact isEquivalence_bendOut_upperCell hZ hF u f hs ht

/-- The points of the pairing of an upper elbow are its two ends. -/
theorem curveCell_linePairing_points {Y : Type} [TopologicalSpace Y] {Z : Local.Diagram 2}
    (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z) (f : C(ℝ, Y)) :
    curveCell (Functor.whiskerLeft forgetLast (linePairing ≫ recolour f) ≫ u)
        ((DimensionOne.dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _)) =
      curveCell u (((recolour f).app _).app (op ⦋0⦌) lineEndsVertex) := by
  refine (curveCell_comp _ u _).trans ?_
  have e : DimensionOne.dualBase.points ≫ linePairing = elementMap lineEndsVertex :=
    (Category.assoc _ _ _).trans ((congrArg (coprod.inl ≫ ·) (pushout.inr_desc _ _ _)).trans
      (coprod.inl_desc _ _))
  let one : ((Local.corep (DimensionOne.Index.mk 2 0)).obj (DimensionOne.Index.mk 2 0)) _⦋0⦌ :=
    𝟙 (DimensionOne.Index.mk 2 0)
  exact congrArg (fun t ↦ curveCell u (((recolour f).app _).app (op ⦋0⦌) t))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e _) (op ⦋0⦌))
      one).trans (elementMap_app_id _))

/-- The arrow of the pairing of an upper elbow is the value of the elbow. -/
theorem pairingArrowCell_linePairing {Y : Type} [TopologicalSpace Y]
    (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Local.model C) (f : C(ℝ, Y)) :
    pairingArrowCell (Functor.whiskerLeft forgetLast (linePairing ≫ recolour f) ≫ u) =
      upperCell u f := by
  refine (curveCell_comp _ u _).trans ?_
  have e : DimensionOne.dualBase.arrow ≫ linePairing = elementMap lineArrowVertex :=
    pushout.inl_desc _ _ _
  let one : ((Local.corep (DimensionOne.Index.mk 1 1)).obj (DimensionOne.Index.mk 1 1)) _⦋0⦌ :=
    𝟙 (DimensionOne.Index.mk 1 1)
  exact congrArg (fun t ↦ curveCell u (((recolour f).app _).app (op ⦋0⦌) t))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e _) (op ⦋0⦌))
      one).trans (elementMap_app_id _))

/-- The points of a pairing with the ends of a theory on the lower half are those of its lower
elbow. -/
theorem curveCell_points_eq_lower {u : forgetLast ⋙ DimensionOne.dualBase ⟶ Local.model C}
    {ux : colouredFields lowerDirections ⟶ Local.model C}
    (h : Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
        (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach) ≫ u =
      Functor.whiskerLeft forgetLast (capEnds ≫
        recolour (interLeft lowerDirections upperDirections)) ≫ ux) :
    curveCell ux (((recolour (lowerCircle.comp (circlePoint 0))).app _).app (op ⦋0⦌)
        openLowerEnds.1) =
      curveCell u ((DimensionOne.dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌)
        (𝟙 _)) := by
  refine Eq.trans ?_ (curveCell_app_generator u DimensionOne.dualBase.points).symm
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h
    (Local.Index.mk 2 (DimensionTwo.DualPart.cellIndex 0 0))) (op ⦋0⦌))
      (((coprod.inl : Local.corep (DimensionOne.Index.mk 2 0) ⟶
        Local.corep (DimensionOne.Index.mk 2 0) ⨿ Local.corep (DimensionOne.Index.mk 0 0)).app
          _).app (op ⦋0⦌) (cellRead 2 0))
  refine Eq.trans ?_ e.symm
  exact congrArg ((ux.app _).app (op ⦋0⦌)) (capEnds_lower (cellRead 2 0)).symm

/-- **A pairing whose arrow is a bent upper elbow is good**: it is bent from the pairing of the
upper elbow, which is good. -/
theorem mk_mem_pairingClasses_of_bendOut_upperCell (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) {Y : Type} [TopologicalSpace Y]
    (ux : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Local.model C) (f : C(ℝ, Y))
    {u : forgetLast ⋙ DimensionOne.dualBase ⟶ Local.model C}
    {w : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) twoLabel}
    (hmid : w = middleUpper (Local.isSymmetricMonoidalComplete_curry_model hC) ux f)
    (hw : w.mark = curveCell u
      ((DimensionOne.dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _)))
    {r o o₁ : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (hqs : startOf (pairingArrowCell u) =
      ((tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC) w).obj
        (Pseudofunctor.EndBicat.pt _)).mark) (hqt : endOf (pairingArrowCell u) = r.mark)
    (hup : startOf (upperCell ux f) =
      ((tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC) w).obj
        (Pseudofunctor.EndBicat.pt _)).mark) (hupt : endOf (upperCell ux f) = o₁.mark)
    {j : o₁ ⟶ o} (hj : IsInvertible j) {e : r ⟶ o} (he : IsInvertible e)
    {v : (Pseudofunctor.EndBicat.pt ((labelMap (Local.isSymmetricMonoidalComplete_curry_model hC)
      fstLabel).obj w)) ⟶ Pseudofunctor.EndBicat.pt _} (hv : IsInvertible v.hom)
    (h : Nonempty (edgeArr (pairingArrowCell u) hqs hqt ≫ e ≅
      (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _)
        (tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC) w)
          (edgeArr (upperCell ux f) hup hupt ≫ j)).obj v)) :
    SSet.π₀.mk (mapSpace.ofHom u) ∈ pairingClasses hC := by
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  obtain ⟨i⟩ := h
  obtain ⟨j', ⟨m⟩, ⟨n⟩⟩ := hj
  let u₀ : forgetLast ⋙ DimensionOne.dualBase ⟶ Local.model C :=
    Functor.whiskerLeft forgetLast (linePairing ≫ recolour f) ≫ ux
  have hgood : SSet.π₀.mk (mapSpace.ofHom u₀) ∈ pairingClasses hC := by
    have h := precomp_mem_pairingClasses hC (g := linePairing ≫ recolour f)
      (fun Z ↦ isGoodPairing_precomp_linePairing
        (isSymmetricMonoidalComplete_truncation hC) f Z) (mapSpace.ofHom ux)
    rwa [mapSpace.precomp_ofHom] at h
  have hq₀ : pairingArrowCell u₀ = upperCell ux f := pairingArrowCell_linePairing ux f
  refine isGoodPairing_of_iso_bendOut hC hd hw
    ((congrArg MarkedBicat.mark hmid).trans (curveCell_linePairing_points ux f).symm) hqs hqt
    ((congrArg startOf hq₀).trans hup) ((congrArg endOf hq₀).trans hupt) (e ≫ j')
    (he.comp ⟨j, ⟨n.symm⟩, ⟨m.symm⟩⟩) v hv ⟨?_⟩ hgood
  have k : ∀ (q : Bridge.levelPoint (diagramCells (Local.model C)) 1) (_ : q = upperCell ux f)
      (qs : startOf q = ((tensorWith hM w).obj (Pseudofunctor.EndBicat.pt _)).mark)
      (qt : endOf q = o₁.mark),
      Nonempty ((Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _) (tensorWith hM w)
          (edgeArr (upperCell ux f) hup hupt)).obj v ≅
        (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _) (tensorWith hM w)
          (edgeArr q qs qt)).obj v) := by
    rintro _ rfl qs qt
    exact ⟨Iso.refl _⟩
  refine Iso.trans ?_ (k _ hq₀ _ _).some
  exact (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso i j' ≪≫ α_ _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ m.symm ≪≫ ρ_ _)

/-- **The pairing on the right short edge of a cap is good**: for targets with duals, a pairing
with the arrow of a corner with a universal cap and the ends of a theory on the lower half, which
the corner extends on its left side, is good. -/
theorem π₀_mk_mem_pairingClasses_of_cap (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (x : (mapSpace (colouredFields lowerDirections) (Local.model C)) _⦋0⦌)
    (b : (mapSpace (part pairCorner).toDiagram (Local.model C)) _⦋0⦌)
    (y : (mapSpace (forgetLast ⋙ DimensionOne.dualBase) (Local.model C)) _⦋0⦌)
    (hb : SSet.π₀.mk b ∈ capClasses hC)
    (hx : (mapSpace.precomp (Local.Sub.homOfLE (part_mono
      (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) (Local.model C)).app
        (op ⦋0⦌) b = (mapSpace.precomp lowerSides (Local.model C)).app (op ⦋0⦌) x)
    (hy₁ : (mapSpace.precomp (Functor.whiskerLeft forgetLast DimensionOne.dualBase.arrow)
      (Local.model C)).app (op ⦋0⦌) y =
        (mapSpace.precomp (cornerEdge ≫ Local.Sub.homOfLE (part_mono
          (cornerSides_le.trans cornerBoundary_le))) (Local.model C)).app (op ⦋0⦌) b)
    (hy₂ : (mapSpace.precomp (Functor.whiskerLeft forgetLast (H := DimensionOne.dualBase)
      (pushout.inr DimensionOne.pairingEnds DimensionOne.pairingAttach)) (Local.model C)).app
        (op ⦋0⦌) y =
        (mapSpace.precomp (Functor.whiskerLeft forgetLast (capEnds ≫
          recolour (interLeft lowerDirections upperDirections))) (Local.model C)).app (op ⦋0⦌) x) :
    SSet.π₀.mk y ∈ pairingClasses hC := by
  obtain ⟨ux, rfl⟩ := mapSpace.ofHom_surjective x
  obtain ⟨u, rfl⟩ := mapSpace.ofHom_surjective y
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  let f₀ : C(ℝ, lowerDirections) := lowerCircle.comp (circlePoint 0)
  let f₁ : C(ℝ, lowerDirections) := lowerCircle.comp (circlePoint 1)
  let w : LabelBicat hM twoLabel := middleObj hM ux f₀
  have hmid : w = middleUpper hM ux f₁ :=
    congrArg MarkedBicat.mk (congrArg (curveCell ux) (recolour_lowerEnds lowerCircle))
  let o : LabelBicat hM oneLabel := ⟨startOf (lowerCell ux f₀)⟩
  let o₁ : LabelBicat hM oneLabel := ⟨endOf (upperCell ux f₁)⟩
  obtain ⟨j, hj⟩ := exists_invertible_endOf_upper hM ux f₀ f₁
  have hval : lowerValue (mapSpace.ofHom ux) = lowerCell ux f₀ := cellValue_lowerSides ux
  have hlo : endOf (lowerCell ux f₀) = ((labelMap hM gammaFold).obj w).mark :=
    endOf_curveCell_lower ux f₀
  have hup : startOf (upperCell ux f₁) = ((labelMap hM gammaFold).obj w).mark :=
    (startOf_curveCell_upper ux f₁).trans
      (congrArg (fun t : LabelBicat hM twoLabel ↦ ((labelMap hM gammaFold).obj t).mark) hmid.symm)
  have := isEquivalence_bend_lowerCell hM hF ux f₀ (o := o) rfl hlo
  let g₁ : (tensorWith hM w).obj (Pseudofunctor.EndBicat.pt _) ⟶ o₁ :=
    edgeArr (upperCell ux f₁) hup rfl
  have : (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _) (tensorWith hM w)
      g₁).IsEquivalence :=
    isEquivalence_bendOut_edgeArr_upperCell hM hF ux f₁ hmid hup rfl
  let ev₀ : (tensorWith hM w).obj (Pseudofunctor.EndBicat.pt _) ⟶ o := g₁ ≫ j
  have := isEquivalence_bendOut_comp (tensorWith hM w) g₁ hj
  rw [mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at hy₂
  have hw : w.mark = curveCell u
      ((DimensionOne.dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _)) :=
    curveCell_points_eq_lower (mapSpace.ofHom_injective hy₂)
  have hqs : startOf (pairingArrowCell u) =
      ((tensorWith hM w).obj (Pseudofunctor.EndBicat.pt _)).mark :=
    (startOf_pairingArrowCell u).trans (congrArg _ hw.symm)
  let r : LabelBicat hM oneLabel := ⟨endOf (pairingArrowCell u)⟩
  have hq : pairingArrowCell u = ((((mapSpace.precomp (cornerEdge ≫ Local.Sub.homOfLE (part_mono
      (cornerSides_le.trans cornerBoundary_le))) (Local.model C)).app (op ⦋0⦌) b).app
        (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app (op ⦋0⦌))
      (cellRead 1 1, mapSpace.idSimplex (op ⦋0⦌)) := by
    rw [mapSpace.precomp_ofHom] at hy₁
    refine (curveCell_app_generator u _).trans ?_
    exact congrArg (fun t ↦ (t.app (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))).app
      (op ⦋0⦌) (cellRead 1 1, mapSpace.idSimplex (op ⦋0⦌))) hy₁
  have key : ∀ (p : Bridge.levelPoint (diagramCells (Local.model C)) 1)
      (_ : p = lowerCell ux f₀) (ps : startOf p = o.mark)
      (pt : endOf p = ((tensorWith hM w).obj (Pseudofunctor.EndBicat.pt _)).mark),
      (Bicategory.bend (x := Pseudofunctor.EndBicat.pt _) (tensorWith hM w)
        (edgeArr (S := o) (T := (tensorWith hM w).obj (Pseudofunctor.EndBicat.pt _))
          p ps pt)).IsEquivalence := by
    rintro _ rfl ps pt
    assumption
  have := key _ hval ((congrArg startOf hval).trans rfl) ((congrArg endOf hval).trans hlo)
  obtain ⟨e, v, he, hv, h⟩ := exists_iso_bendOut_of_capClasses hC hd (mapSpace.ofHom ux) b hb hx
    (o := o) ((congrArg startOf hval).trans rfl) ((congrArg endOf hval).trans hlo) ev₀
    (r := r) hq hqs rfl
  exact mk_mem_pairingClasses_of_bendOut_upperCell hC hd ux f₁ hmid hw hqs rfl hup rfl hj he hv h

end CobordismLow.Slices
