/-
Two unions of discs in layers in the slit, attached along the two ways.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ElementMoves
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RoundSlitElements
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitPlanes

/-!
# Attaching two unions along the two ways

An element over a triple of a surface and two unions of discs, with its three picks and the pick
of a union of the two, gives morphisms to the attached objects. Moved along the two ways from the
slit, these are mapped to each other by the comparisons of the slit and of the product.

* `DiskFunctor.SlitPicks`: the element with its picks.
* `SlitPicks.turnRoute_move`: discs attached in turn.
* `SlitPicks.productRoute_move`: the union attached as a product.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  (X : MarkedPointSurface.{w + 1}) {A B K : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
  (join : markedPair (unmarked A.1) (unmarked B.1) ⟶ markedOne (unmarked K.1))
  (P : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩) (xA : (surfaceReading 𝔾).obj A)
  (xB : (surfaceReading 𝔾).obj B) (xK : (surfaceReading 𝔾).obj K)

/-- An element over a surface and two unions, with its picks and that of their union. -/
structure SlitPicks where
  /-- The element. -/
  pt : (markedReading 𝔾).Elements
  /-- It lies over the triple. -/
  over : pt.base.1 ⟶ markedTriple X (unmarked A.1) (unmarked B.1)
  /-- The pick of the surface. -/
  base : pt ⟶ ⟨⟨markedOne X, trivial⟩, P⟩
  /-- The pick of the first union. -/
  left : pt ⟶ ⟨⟨markedOne (unmarked A.1), trivial⟩, xA⟩
  /-- The pick of the second union. -/
  right : pt ⟶ ⟨⟨markedOne (unmarked B.1), trivial⟩, xB⟩
  /-- The pick of the union of the two. -/
  union : pt ⟶ ⟨⟨markedOne (unmarked K.1), trivial⟩, xK⟩
  base_eq : Hom.base base = over ≫ inertTo (markedTriple X (unmarked A.1) (unmarked B.1)) (0 : Fin
      3)
  left_eq : Hom.base left = over ≫ inertTo (markedTriple X (unmarked A.1) (unmarked B.1)) (1 : Fin
      3)
  right_eq : Hom.base right =
    over ≫ inertTo (markedTriple X (unmarked A.1) (unmarked B.1)) (2 : Fin 3)
  union_eq : Hom.base union = over ≫ keepLastTwo X (unmarked A.1) (unmarked B.1) ≫ join
  isIso_base : IsIso (Hom.fibre base)
  isIso_left : IsIso (Hom.fibre left)
  isIso_right : IsIso (Hom.fibre right)
  isIso_union : IsIso (Hom.fibre union)

namespace SlitPicks

variable {X join P xA xB xK} (w₀ : SlitPicks X join P xA xB xK) (L : SlitRoutes X)
  (a : A.1 ⟶ Surface.plane false) (b : B.1 ⟶ Surface.plane false)
  (f : K.1 ⟶ Surface.plane false)

instance isIsoFibreBase : IsIso (Hom.fibre w₀.base) := w₀.isIso_base

instance isIsoFibreLeft : IsIso (Hom.fibre w₀.left) := w₀.isIso_left

instance isIsoFibreRight : IsIso (Hom.fibre w₀.right) := w₀.isIso_right

instance isIsoFibreUnion : IsIso (Hom.fibre w₀.union) := w₀.isIso_union

/-- The surface and the union. -/
def unionPair : w₀.pt ⟶ (pairPairing h hG X (unmarked K.1)).pt P xK :=
  (pairPairing h hG X (unmarked K.1)).toPair P xK w₀.base w₀.union (w₀.over ≫ joinAfter X join)
    ((Category.assoc _ _ _).trans
      ((congrArg (w₀.over ≫ ·) (joinAfter_inertTo_zero X join)).trans w₀.base_eq.symm))
    ((Category.assoc _ _ _).trans
      ((congrArg (w₀.over ≫ ·) (joinAfter_inertTo_one X join)).trans w₀.union_eq.symm))

/-- The surface and the first union. -/
def firstPair : w₀.pt ⟶ (pairPairing h hG X (unmarked A.1)).pt P xA :=
  (pairPairing h hG X (unmarked A.1)).toPair P xA w₀.base w₀.left
    (w₀.over ≫ keepFirstTwo X (unmarked A.1) (unmarked B.1))
    ((Category.assoc _ _ _).trans
      ((congrArg (w₀.over ≫ ·) (keepFirstTwo_inertTo_zero _ _ _)).trans w₀.base_eq.symm))
    ((Category.assoc _ _ _).trans
      ((congrArg (w₀.over ≫ ·) (keepFirstTwo_inertTo_one _ _ _)).trans w₀.left_eq.symm))

instance isIso_unionPair : IsIso (Hom.fibre (w₀.unionPair h hG)) :=
  Pairing.isIso_toPair _ _ _ _ _ _ _ _

instance isIso_firstPair : IsIso (Hom.fibre (w₀.firstPair h hG)) :=
  Pairing.isIso_toPair _ _ _ _ _ _ _ _

variable (g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X) (u : A.1 ⟶ puncturedPlane)

/-- The first union glued, beside the second. -/
def laterPair : w₀.pt ⟶ (pairPairing h hG X (unmarked B.1)).pt
    ((((roundCocone X h hG g).cocone.leg A u).obj xA).obj P) xB :=
  (pairPairing h hG X (unmarked B.1)).toPair _ xB
    (w₀.firstPair h hG ≫ roundLegMor h hG X g u P xA) w₀.right
    (w₀.over ≫ joinBefore (unmarked B.1) (besideArrow X u ≫ g))
    ((Category.assoc _ _ _).trans
      ((congrArg (w₀.over ≫ ·) (joinBefore_inertTo_zero (unmarked B.1) _)).trans
        (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans
      ((congrArg (w₀.over ≫ ·) (joinBefore_inertTo_one (unmarked B.1) _)).trans w₀.right_eq.symm))

/-- The second union carried to the plane. -/
def rightCarried : w₀.pt ⟶ ⟨⟨markedOne MarkedPointSurface.plane, trivial⟩,
    (((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB⟩ :=
  w₀.right ≫ carry (F := markedReading 𝔾) (X := ⟨markedOne (unmarked B.1), trivial⟩)
    (Y := ⟨markedOne MarkedPointSurface.plane, trivial⟩) (unmarkedOne.map b) xB

instance isIso_rightCarried : IsIso (Hom.fibre (w₀.rightCarried b)) :=
  @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ w₀.isIso_right (IsIso.id _)

/-- The first union attached, beside the second plane. -/
def attachedPair : w₀.pt ⟶ (pairPairing h hG X MarkedPointSurface.plane).pt
    (((markedReading 𝔾).app (X := ⟨markedPair X MarkedPointSurface.plane, trivial⟩)
        (Y := ⟨markedOne X, trivial⟩) L.attach).obj
      ((pairPairing h hG X MarkedPointSurface.plane).value.obj
        (P, (((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)))
    ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB) :=
  (pairPairing h hG X MarkedPointSurface.plane).toPair _ _
    (w₀.firstPair h hG ≫ attachedDiscMor h hG a P xA L.attach)
    (w₀.rightCarried b)
    (w₀.over ≫ planesTriple X a b ≫ joinBefore MarkedPointSurface.plane L.attach)
    ((Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (joinBefore_inertTo_zero _ L.attach)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.attach)
          (planesTriple_keepFirst X a b)).trans (Category.assoc _ _ _)))))).trans
        (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (joinBefore_inertTo_one _ L.attach)).trans
        (planesTriple_inertTo X a b)))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ unmarkedOne.map b) w₀.right_eq.symm))))

instance isIso_laterPair : IsIso (Hom.fibre (w₀.laterPair h hG g u)) :=
  have : IsIso (Hom.fibre (w₀.firstPair h hG ≫ roundLegMor h hG X g u P xA)) :=
    @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (w₀.isIso_firstPair h hG)
      (isIso_roundLegMor h hG X g u P xA)
  Pairing.isIso_toPair _ _ _ _ _ _ _ _

instance isIso_attachedPair : IsIso (Hom.fibre (w₀.attachedPair h hG L a b)) :=
  have : IsIso (Hom.fibre (w₀.firstPair h hG ≫ attachedDiscMor h hG a P xA L.attach)) :=
    @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (w₀.isIso_firstPair h hG)
      (isIso_attachedDiscMor h hG a P xA L.attach)
  Pairing.isIso_toPair _ _ _ _ _ _ _ _

/-- The first union attached and the second attached to it. -/
def attachedMor : w₀.pt ⟶ ⟨⟨markedOne X, trivial⟩,
    (((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩)
      L.attach).obj (((markedReading 𝔾).app (X := ⟨markedPair X MarkedPointSurface.plane, trivial⟩)
        (Y := ⟨markedOne X, trivial⟩) L.attach).obj
          ((pairPairing h hG X MarkedPointSurface.plane).value.obj
            (P, (((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)))).obj
      ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB)⟩ :=
  w₀.attachedPair h hG L a b ≫
    (pairPairing h hG X MarkedPointSurface.plane).toAlong (V := ⟨markedOne X, trivial⟩) _ _ L.attach

/-- The first union glued and the second glued to it. -/
def laterMor (v : B.1 ⟶ puncturedPlane) : w₀.pt ⟶ ⟨⟨markedOne X, trivial⟩,
    (((roundCocone X h hG g).cocone.leg B v).obj xB).obj
      ((((roundCocone X h hG g).cocone.leg A u).obj xA).obj P)⟩ :=
  w₀.laterPair h hG g u ≫
    roundLegMor h hG X g v ((((roundCocone X h hG g).cocone.leg A u).obj xA).obj P) xB

/-- The two unions glued as one. -/
def unionMor (gl : K.1 ⟶ puncturedPlane) : w₀.pt ⟶
    ⟨⟨markedOne X, trivial⟩, (((roundCocone X h hG g).cocone.leg K gl).obj xK).obj P⟩ :=
  w₀.unionPair h hG ≫ roundLegMor h hG X g gl P xK

/-! ### The first glued, beside the second glued -/

section Glued

variable (v : B.1 ⟶ puncturedPlane)

/-- The first union glued as its image in the plane without its origin. -/
def gluedMor : w₀.pt ⟶ ⟨⟨markedOne X, trivial⟩,
    (((pairPairing h hG X (unmarked puncturedPlane)).along (V := ⟨markedOne X, trivial⟩) g).obj
      P).obj (((markedReading 𝔾).app (X := ⟨markedOne (unmarked A.1), trivial⟩)
        (Y := ⟨markedOne (unmarked puncturedPlane), trivial⟩) (unmarkedOne.map u)).obj xA)⟩ :=
  w₀.firstPair h hG ≫ besideMor h hG X u P xA ≫
    (pairPairing h hG X (unmarked puncturedPlane)).toAlong (V := ⟨markedOne X, trivial⟩) P _ g

/-- The second union in the plane without its origin, beside the first glued. -/
def gluedPair : w₀.pt ⟶ (pairPairing h hG X (unmarked puncturedPlane)).pt
    ((((pairPairing h hG X (unmarked puncturedPlane)).along (V := ⟨markedOne X, trivial⟩) g).obj
      P).obj (((markedReading 𝔾).app (X := ⟨markedOne (unmarked A.1), trivial⟩)
        (Y := ⟨markedOne (unmarked puncturedPlane), trivial⟩) (unmarkedOne.map u)).obj xA))
    (((markedReading 𝔾).app (X := ⟨markedOne (unmarked B.1), trivial⟩)
      (Y := ⟨markedOne (unmarked puncturedPlane), trivial⟩) (unmarkedOne.map v)).obj xB) :=
  (pairPairing h hG X (unmarked puncturedPlane)).toPair _ _ (w₀.gluedMor h hG g u)
    (w₀.right ≫ carry (F := markedReading 𝔾) (X := ⟨markedOne (unmarked B.1), trivial⟩)
      (Y := ⟨markedOne (unmarked puncturedPlane), trivial⟩) (unmarkedOne.map v) xB)
    (Hom.base (w₀.laterPair h hG g u ≫ besideMor h hG X v _ xB))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (besideArrow_inertTo X v).1).trans
      ((Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·)
        (joinBefore_inertTo_zero (unmarked B.1) _)).trans (Category.assoc _ _ _).symm))))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (besideArrow_inertTo X v).2).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ unmarkedOne.map v)
        ((Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·)
          (joinBefore_inertTo_one (unmarked B.1) _)).trans w₀.right_eq.symm))))))

/-- **The first attached and the second attached to it are their images glued in turn.** -/
theorem laterPair_glued :
    w₀.laterMor h hG g u v ≫
        lift ((((roundCocone X h hG g).cocone.leg B v).obj xB).map
            (((PathCocone.appIso (roundCoconeIso h hG X g) A u).app xA).app P).hom ≫
          (((PathCocone.appIso (roundCoconeIso h hG X g) B v).app xB).app _).hom) =
      w₀.gluedPair h hG g u v ≫ (pairPairing h hG X (unmarked puncturedPlane)).toAlong
        (V := ⟨markedOne X, trivial⟩) _ _ g := by
  let π := pairPairing h hG X (unmarked B.1)
  let oU := (((PathCocone.appIso (roundCoconeIso h hG X g) A u).app xA).app P).hom
  have hU : (w₀.firstPair h hG ≫ roundLegMor h hG X g u P xA) ≫ lift oU =
      w₀.gluedMor h hG g u :=
    (Category.assoc _ _ _).trans
      (congrArg (w₀.firstPair h hG ≫ ·) (roundLegMor_roundCoconeIso h hG X g P xA u))
  have h₁ : (w₀.over ≫ joinBefore (unmarked B.1) (besideArrow X u ≫ g)) ≫ π.fst =
      Hom.base (w₀.gluedMor h hG g u) :=
    (Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·)
      (joinBefore_inertTo_zero (unmarked B.1) _)).trans (Category.assoc _ _ _).symm)
  have h₂ : (w₀.over ≫ joinBefore (unmarked B.1) (besideArrow X u ≫ g)) ≫ π.snd =
      Hom.base w₀.right :=
    (Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·)
      (joinBefore_inertTo_one (unmarked B.1) _)).trans w₀.right_eq.symm)
  have h₁' : (w₀.over ≫ joinBefore (unmarked B.1) (besideArrow X u ≫ g)) ≫ π.fst =
      Hom.base (w₀.firstPair h hG ≫ roundLegMor h hG X g u P xA) :=
    (Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·)
      (joinBefore_inertTo_zero (unmarked B.1) _)).trans (Category.assoc _ _ _).symm)
  let n := π.toPair _ xB (w₀.gluedMor h hG g u) w₀.right _ h₁ h₂
  have step : w₀.laterMor h hG g u v ≫ lift ((((roundCocone X h hG g).cocone.leg B v).obj xB).map
      oU) = n ≫ roundLegMor h hG X g v _ xB := by
    refine Eq.trans ?_ ((π.toPair_toAlong_natural (V := ⟨markedOne X, trivial⟩)
      ((besideFunctor X).map v ≫ g) (𝟙 w₀.pt) (f := oU) (g := 𝟙 xB)
      (c₁ := w₀.firstPair h hG ≫ roundLegMor h hG X g u P xA) (c₂ := w₀.right) h₁' h₂ h₁ h₂
      (Category.id_comp _).symm (hU.trans (Category.id_comp _).symm)
      ((congrArg (w₀.right ≫ ·) (lift_id (F := markedReading 𝔾)
        (X := ⟨markedOne (unmarked B.1), trivial⟩) xB)).trans ((Category.comp_id _).trans
        (Category.id_comp _).symm))).trans (Category.id_comp _))
    refine congrArg (fun t => w₀.laterMor h hG g u v ≫ lift t) ?_
    exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm
  refine (congrArg (_ ≫ ·) (lift_comp_lift _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) step).trans ((Category.assoc _ _ _).trans
      ((congrArg (n ≫ ·) (roundLegMor_roundCoconeIso h hG X g _ xB v)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))))))
  refine ((pairPairing h hG X (unmarked puncturedPlane)).isPairing _ _).hom_ext ?_ ?_
  · exact ((Category.assoc _ _ _).trans ((congrArg (n ≫ ·) (Pairing.toPair_proj₁ _ _ _ _ _ _ _
      _)).trans
      (π.toPair_proj₁ _ _ _ _ _ h₁ h₂))).trans (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (n ≫ ·) (Pairing.toPair_proj₂ _ _ _ _ _ _ _
      _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (π.toPair_proj₂ _ _ _ _ _ h₁ h₂))))).trans (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm

end Glued

/-! ### Along the two ways -/

theorem slide₀ (g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X) (u : A.1 ⟶ puncturedPlane)
    (hu : a ≫ slitHom 0 = u) :
    Hom.base (w₀.laterPair h hG g u ≫ besideMor h hG X b
        ((((roundCocone X h hG g).cocone.leg A u).obj xA).obj P) xB) =
      (w₀.over ≫ planesTriple X a b) ≫
        joinBefore MarkedPointSurface.plane (besideArrow X (slitHom.{w + 1} 0) ≫ g) := by
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (w₀.over ≫ ·) ?_)
    (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (joinBefore_beside X a b _)
  exact congrArg (fun t => joinBefore (unmarked B.1) t ≫ besideArrow X b)
    (besideArrow_slit a hu)

theorem slide (g : markedPair X (unmarked puncturedPlane) ⟶ markedOne X) (u : A.1 ⟶ puncturedPlane)
    (hu : a ≫ slitHom 0 = u) (φ : markedPair X MarkedPointSurface.plane ⟶ markedOne X) :
    Hom.base (w₀.laterPair h hG g u) ≫ besideArrow X b ≫ φ =
      (w₀.over ≫ planesTriple X a b) ≫
        joinBefore MarkedPointSurface.plane (besideArrow X (slitHom.{w + 1} 0) ≫ g) ≫ φ :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ φ) (slide₀ h hG w₀ a b g u hu))).trans (Category.assoc _ _ _)


section Routes

variable {g u}

/-- The first union glued, the second attached to it. -/
def laterAttached (u : A.1 ⟶ puncturedPlane) : w₀.pt ⟶ ⟨⟨markedOne X, trivial⟩,
    ((markedReading 𝔾).app (X := ⟨markedPair X MarkedPointSurface.plane, trivial⟩)
        (Y := ⟨markedOne X, trivial⟩) L.attach).obj
      ((pairPairing h hG X MarkedPointSurface.plane).value.obj
        ((((roundCocone X h hG L.glue).cocone.leg A u).obj xA).obj P,
          (((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB))⟩ :=
  w₀.laterPair h hG L.glue u ≫ attachedDiscMor h hG b _ xB L.attach

variable (hu : a ≫ slitHom 0 = u) {v : B.1 ⟶ puncturedPlane} (hv : b ≫ slitHom 0 = v)

include hu in
/-- The second plane attached along the isotopy of the slit. -/
theorem second_move (δ : Path (w₀.laterMor h hG L.glue u v).base
      (w₀.laterAttached h hG L b u).base)
    (hδ : ∀ t, δ t = (w₀.over ≫ planesTriple X a b) ≫ L.laterPath t) :
    move (w₀.laterMor h hG L.glue u v) δ ≫
        lift (pathCompare (roundLegMor h hG X L.glue v
            ((((roundCocone X h hG L.glue).cocone.leg A u).obj xA).obj P) xB)
          (attachedDiscMor h hG b _ xB L.attach) (slitDiscPath L.slit b hv)).hom =
      w₀.laterAttached h hG L b u :=
  move_lift_precomp (w₀.laterPair h hG L.glue u) δ
    (move_comp_lift_pathCompare (n := roundLegMor h hG X L.glue v
        ((((roundCocone X h hG L.glue).cocone.leg A u).obj xA).obj P) xB)
      (n' := attachedDiscMor h hG b ((((roundCocone X h hG L.glue).cocone.leg A u).obj xA).obj P) xB
        L.attach) (slitDiscPath L.slit b hv)) fun t =>
    ((hδ t).trans (congrArg ((w₀.over ≫ planesTriple X a b) ≫ ·)
      (pathPrecomp_apply coveringClass.continuous_comp _ L.slit rfl rfl t))).trans
      ((slide h hG w₀ a b L.glue u hu (L.slit t)).symm.trans (congrArg (_ ≫ ·)
        (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t).symm))

/-- The first union glued, the second in a plane beside it. -/
def laterBeside (u : A.1 ⟶ puncturedPlane) : w₀.pt ⟶
    (pairPairing h hG X MarkedPointSurface.plane).pt
      ((((roundCocone X h hG L.glue).cocone.leg A u).obj xA).obj P)
      ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB) :=
  w₀.laterPair h hG L.glue u ≫ besideMor h hG X b _ xB

instance isIso_laterBeside : IsIso (Hom.fibre (w₀.laterBeside h hG L b u)) :=
  @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (w₀.isIso_laterPair h hG L.glue u)
    (isIso_besideMor h hG X b _ xB)

theorem laterAttached_eq : w₀.laterAttached h hG L b u = w₀.laterBeside h hG L b u ≫
    (pairPairing h hG X MarkedPointSurface.plane).toAlong (V := ⟨markedOne X, trivial⟩) _ _
      L.attach :=
  (Category.assoc _ _ _).symm

theorem slideFirst : w₀.laterBeside h hG L b u ≫
    (pairPairing h hG X MarkedPointSurface.plane).proj₁ _ _ =
      w₀.firstPair h hG ≫ roundLegMor h hG X L.glue u P xA :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans
    (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))

theorem slideSecond : w₀.laterBeside h hG L b u ≫
    (pairPairing h hG X MarkedPointSurface.plane).proj₂ _ _ = w₀.rightCarried b :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _))))

variable (Γ : Path (w₀.laterBeside h hG L b u).base (w₀.attachedPair h hG L a b).base)
  (hΓ : ∀ t, Γ t = (w₀.over ≫ planesTriple X a b) ≫
    joinBefore MarkedPointSurface.plane (L.slit t))

include hu hΓ in
theorem laterBeside_proj₁ :
    move (w₀.laterBeside h hG L b u) Γ ≫
        (pairPairing h hG X MarkedPointSurface.plane).proj₁ _ _ ≫
        lift (pathCompare (roundLegMor h hG X L.glue u P xA)
          (attachedDiscMor h hG a P xA L.attach) (slitDiscPath L.slit a hu)).hom =
      w₀.attachedPair h hG L a b ≫ (pairPairing h hG X MarkedPointSurface.plane).proj₁ _ _ := by
  refine Eq.trans ?_ (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm
  refine move_comp_lift_of_eq (n := w₀.firstPair h hG ≫ roundLegMor h hG X L.glue u P xA)
    (k' := w₀.firstPair h hG ≫ attachedDiscMor h hG a P xA L.attach) (w₀.laterBeside h hG L b u)
    ((pairPairing h hG X MarkedPointSurface.plane).proj₁ _ _) Γ ?_
    (move_lift_precomp (w₀.firstPair h hG)
      (pathPrecomp coveringClass.continuous_comp (Hom.base (w₀.firstPair h hG))
        (slitDiscPath L.slit a hu) rfl rfl)
      (move_comp_lift_pathCompare (n := roundLegMor h hG X L.glue u P xA)
        (n' := attachedDiscMor h hG a P xA L.attach) (slitDiscPath L.slit a hu))
      (fun t => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t)) fun t => ?_
  · exact slideFirst h hG w₀ L b
  · refine (congrArg (· ≫ _) (hΓ t)).trans ((Category.assoc _ _ _).trans
      ((congrArg ((w₀.over ≫ planesTriple X a b) ≫ ·)
        (joinBefore_inertTo_zero MarkedPointSurface.plane (L.slit t))).trans ?_))
    refine Eq.trans ?_ ((pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t).trans
      (congrArg (_ ≫ ·) (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t))).symm
    exact (Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ L.slit t) (planesTriple_keepFirst X a b)).trans
        (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm)

include hΓ in
theorem laterBeside_proj₂ :
    move (w₀.laterBeside h hG L b u) Γ ≫
        (pairPairing h hG X MarkedPointSurface.plane).proj₂ _ _ ≫
        lift (𝟙 ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB)) =
      w₀.attachedPair h hG L a b ≫ (pairPairing h hG X MarkedPointSurface.plane).proj₂ _ _ := by
  refine Eq.trans ?_ (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (lift_id (F := markedReading 𝔾)
    (X := ⟨markedOne MarkedPointSurface.plane, trivial⟩) _)).trans (Category.comp_id _))).trans ?_
  refine (move_comp_of_const _ _ Γ fun t => ?_).trans ?_
  · refine (congrArg (· ≫ _) (hΓ t)).trans ?_
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (joinBefore_inertTo_one MarkedPointSurface.plane (L.slit t))).trans
        (Category.assoc _ _ _))).trans ?_
    exact (congrArg (w₀.over ≫ ·) (planesTriple_inertTo X a b)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ unmarkedOne.map b) w₀.right_eq.symm).trans
        (congrArg Hom.base (slideSecond h hG w₀ L b)).symm))
  · exact slideSecond h hG w₀ L b

include hu hΓ in
/-- The first plane attached along the isotopy of the slit, beside the second. -/
theorem first_move (δ : Path (w₀.laterAttached h hG L b u).base (w₀.attachedMor h hG L a b).base)
    (hδ : ∀ t, δ t = (w₀.over ≫ planesTriple X a b) ≫ L.firstPath t) :
    move (w₀.laterAttached h hG L b u) δ ≫
        lift (((((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩)
            L.attach).map (pathCompare (roundLegMor h hG X L.glue u P xA)
              (attachedDiscMor h hG a P xA L.attach) (slitDiscPath L.slit a hu)).hom).app
            ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB))) =
      w₀.attachedMor h hG L a b := by
  have e := laterAttached_eq h hG w₀ L b (u := u)
  have key := (pairPairing h hG X MarkedPointSurface.plane).move_toAlong
    (V := ⟨markedOne X, trivial⟩) (w₀.isIso_laterBeside h hG L b) (w₀.isIso_attachedPair h hG L a b)
    Γ L.attach (δ.cast (congrArg Hom.base e).symm rfl)
    (fun t => (hδ t).trans ((congrArg (_ ≫ ·)
      (pathPostcomp_apply coveringClass.continuous_comp _ _ rfl rfl t)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ L.attach) (hΓ t).symm))))
    (laterBeside_proj₁ h hG w₀ L a b hu Γ hΓ) (laterBeside_proj₂ h hG w₀ L a b Γ hΓ)
  refine Eq.trans ?_ key
  refine congrArg₂ (fun x y => x ≫ y) (move_ext e δ _ fun t => rfl) (congrArg lift ?_)
  exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm

include hu hv in
theorem laterMor_base : Hom.base (w₀.laterMor h hG L.glue u v) =
    (w₀.over ≫ planesTriple X a b) ≫
      joinBefore MarkedPointSurface.plane (besideArrow X (slitHom.{w + 1} 0) ≫ L.glue) ≫
        besideArrow X (slitHom.{w + 1} 0) ≫ L.glue :=
  (congrArg (Hom.base (w₀.laterPair h hG L.glue u) ≫ ·) (besideArrow_slit b hv)).trans
    (slide h hG w₀ a b L.glue u hu _)

theorem turnRoute_move_along (gl : K.1 ⟶ puncturedPlane)
    (τ : Path (w₀.unionMor h hG L.glue gl).base (w₀.laterMor h hG L.glue u v).base)
    (hτ : ∀ t, τ t = w₀.over ≫ planesTriple X a b ≫ L.turn t)
    {S : (((roundCocone X h hG L.glue).cocone.leg K gl).obj xK).obj P ⟶
      (((roundCocone X h hG L.glue).cocone.leg B v).obj xB).obj
        ((((roundCocone X h hG L.glue).cocone.leg A u).obj xA).obj P)}
    (hS : move (w₀.unionMor h hG L.glue gl) τ ≫ lift S = w₀.laterMor h hG L.glue u v)
    (ρ : Path (w₀.unionMor h hG L.glue gl).base (w₀.attachedMor h hG L a b).base)
    (hρ : ∀ t, ρ t = w₀.over ≫ planesTriple X a b ≫ L.turnRoute t) 
    (δ₁ : Path (w₀.laterMor h hG L.glue u v).base (w₀.laterAttached h hG L b u).base)
    (e₁ : ∀ t, δ₁ t = (w₀.over ≫ planesTriple X a b) ≫ L.laterPath t)
    (δ₂ : Path (w₀.laterAttached h hG L b u).base (w₀.attachedMor h hG L a b).base)
    (e₂ : ∀ t, δ₂ t = (w₀.over ≫ planesTriple X a b) ≫ L.firstPath t)
    (Γ : Path (w₀.laterBeside h hG L b u).base (w₀.attachedPair h hG L a b).base)
    (hΓ : ∀ t, Γ t = (w₀.over ≫ planesTriple X a b) ≫
      joinBefore MarkedPointSurface.plane (L.slit t)) :
    move (w₀.unionMor h hG L.glue gl) ρ ≫
        lift (S ≫
          (pathCompare (roundLegMor h hG X L.glue v
              ((((roundCocone X h hG L.glue).cocone.leg A u).obj xA).obj P) xB)
            (attachedDiscMor h hG b _ xB L.attach) (slitDiscPath L.slit b hv)).hom ≫
          (((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩)
            L.attach).map (pathCompare (roundLegMor h hG X L.glue u P xA)
              (attachedDiscMor h hG a P xA L.attach) (slitDiscPath L.slit a hu)).hom).app
            ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB)) =
      w₀.attachedMor h hG L a b := by
  have h₂ := move_lift_trans τ δ₁ hS (second_move h hG w₀ L a b hu hv δ₁ e₁)
  have h₃ := first_move h hG w₀ L a b hu Γ hΓ δ₂ e₂
  refine Eq.trans ?_ (move_lift_trans (F := markedReading 𝔾) (X := ⟨markedOne X, trivial⟩)
    (n' := w₀.laterAttached h hG L b u) (n'' := w₀.attachedMor h hG L a b) (τ.trans δ₁) δ₂ h₂ h₃)
  refine congrArg₂ (fun x y => x ≫ y) (move_ext rfl ρ ((τ.trans δ₁).trans δ₂) fun t => ?_)
    (congrArg lift (Category.assoc _ _ _).symm)
  exact (hρ t).trans ((Category.assoc _ _ _).symm.trans
    (trans_apply_image (f := ((w₀.over ≫ planesTriple X a b) ≫ ·))
      (trans_apply_image (f := ((w₀.over ≫ planesTriple X a b) ≫ ·))
        (fun t => (hτ t).trans (Category.assoc _ _ _).symm) e₁) e₂ t).symm)

theorem turnRoute_move (gl : K.1 ⟶ puncturedPlane)
    (τ : Path (w₀.unionMor h hG L.glue gl).base (w₀.laterMor h hG L.glue u v).base)
    (hτ : ∀ t, τ t = w₀.over ≫ planesTriple X a b ≫ L.turn t)
    {S : (((roundCocone X h hG L.glue).cocone.leg K gl).obj xK).obj P ⟶
      (((roundCocone X h hG L.glue).cocone.leg B v).obj xB).obj
        ((((roundCocone X h hG L.glue).cocone.leg A u).obj xA).obj P)}
    (hS : move (w₀.unionMor h hG L.glue gl) τ ≫ lift S = w₀.laterMor h hG L.glue u v)
    (ρ : Path (w₀.unionMor h hG L.glue gl).base (w₀.attachedMor h hG L a b).base)
    (hρ : ∀ t, ρ t = w₀.over ≫ planesTriple X a b ≫ L.turnRoute t) :
    move (w₀.unionMor h hG L.glue gl) ρ ≫
        lift (S ≫
          (pathCompare (roundLegMor h hG X L.glue v
              ((((roundCocone X h hG L.glue).cocone.leg A u).obj xA).obj P) xB)
            (attachedDiscMor h hG b _ xB L.attach) (slitDiscPath L.slit b hv)).hom ≫
          (((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩)
            L.attach).map (pathCompare (roundLegMor h hG X L.glue u P xA)
              (attachedDiscMor h hG a P xA L.attach) (slitDiscPath L.slit a hu)).hom).app
            ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB)) =
      w₀.attachedMor h hG L a b :=
  turnRoute_move_along h hG w₀ L a b hu hv gl τ hτ hS ρ hρ
    (pathPrecomp coveringClass.continuous_comp (w₀.over ≫ planesTriple X a b) L.laterPath
      (laterMor_base h hG w₀ L a b hu hv).symm (slide h hG w₀ a b L.glue u hu L.attach).symm)
    (fun _ => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ _)
    (pathPrecomp coveringClass.continuous_comp (w₀.over ≫ planesTriple X a b) L.firstPath
      (slide h hG w₀ a b L.glue u hu L.attach).symm
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ L.attach) (Category.assoc _ _ _))))
    (fun _ => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ _)
    (pathPrecomp coveringClass.continuous_comp (w₀.over ≫ planesTriple X a b)
      (L.slit.map (continuous_joinBefore MarkedPointSurface.plane))
      (slide₀ h hG w₀ a b L.glue u hu).symm (Category.assoc _ _ _))
    fun _ => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ _

end Routes

end SlitPicks

end FactorizationHomology.Bridge

end
