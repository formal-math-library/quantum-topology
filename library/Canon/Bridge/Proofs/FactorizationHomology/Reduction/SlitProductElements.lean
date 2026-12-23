/-
A union of two unions of discs in layers in the slit, attached as a product.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitSplitElements

/-!
# The union attached as a product

The union of two unions in layers in the slit is attached along the isotopy of the slit, is mapped
to the product of the two and is split along associativity. Each step is a comparison of morphisms
out of the element of the three picks.

* `FactorizationHomology.Bridge.SlitPicks.unionAttached`, `mulPick`, `mulAttached`: the morphisms.
* `SlitPicks.productRoute_move`: the composite, along the product way.
* `DiskFunctor.AttachSite.move_assoc`: associativity at an element over an object and two discs.
-/

universe v u w vC uC

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskFunctor.AttachSite

open DiskFunctor.Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}
  (O : AttachSite D) {x : F.obj O.base} {a b : F.obj D.disc} {W : F.Elements}
  (l : W ⟶ O.twicePt x a b)

/-- Associativity carries the discs attached in turn to their product attached. -/
theorem move_assoc {n : W ⟶ ⟨O.base, (O.act.obj b).obj ((O.act.obj a).obj x)⟩}
    {n' : W ⟶ ⟨O.base, (O.act.obj ((D.mul.obj a).obj b)).obj x⟩}
    (hn : l ≫ O.firstMor x a b ≫ O.toAct _ b = n)
    (hn' : l ≫ O.productMor x a b ≫ O.toAct x _ = n') (δ : Path n'.base n.base)
    (hδ : ∀ t, δ t = l.base ≫ O.assocPath.symm t) :
    move n' δ ≫ lift (O.assoc x a b).inv = n := by
  subst hn hn'
  have e := move_comp_lift_pathCompare (n := O.firstMor x a b ≫ O.toAct _ b)
    (n' := O.productMor x a b ≫ O.toAct x _) O.assocPath
  have e' := move_lift_inv (n := O.firstMor x a b ≫ O.toAct _ b)
    (n' := O.productMor x a b ≫ O.toAct x _) (φ := O.assoc x a b) O.assocPath e
  exact move_lift_precomp (n := O.productMor x a b ≫ O.toAct x _)
    (n' := O.firstMor x a b ≫ O.toAct _ b) l δ e' hδ

end DiskFunctor.AttachSite

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  {X : MarkedPointSurface.{w + 1}} {A B K : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
  {join : markedPair (unmarked A.1) (unmarked B.1) ⟶ markedOne (unmarked K.1)}
  {P : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩} {xA : (surfaceReading 𝔾).obj A}
  {xB : (surfaceReading 𝔾).obj B} {xK : (surfaceReading 𝔾).obj K}
  (w₀ : SlitPicks X join P xA xB xK) (L : SlitRoutes X)
  (a : A.1 ⟶ Surface.plane false) (b : B.1 ⟶ Surface.plane false)
  (f : K.1 ⟶ Surface.plane false)

namespace SlitPicks

/-- The union carried to the plane. -/
def unionCarried : w₀.pt ⟶ ⟨⟨markedOne MarkedPointSurface.plane, trivial⟩,
    (((surfaceReading 𝔾).map K planeDisks).obj ⟨f⟩).obj xK⟩ :=
  w₀.union ≫ carry (F := markedReading 𝔾) (X := ⟨markedOne (unmarked K.1), trivial⟩)
    (Y := ⟨markedOne MarkedPointSurface.plane, trivial⟩) (unmarkedOne.map f) xK

instance isIso_unionCarried : IsIso (Hom.fibre (w₀.unionCarried f)) :=
  @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ w₀.isIso_union (IsIso.id _)

/-- The first union carried to the plane. -/
def leftCarried : w₀.pt ⟶ ⟨⟨markedOne MarkedPointSurface.plane, trivial⟩,
    (((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA⟩ :=
  w₀.left ≫ carry (F := markedReading 𝔾) (X := ⟨markedOne (unmarked A.1), trivial⟩)
    (Y := ⟨markedOne MarkedPointSurface.plane, trivial⟩) (unmarkedOne.map a) xA

instance isIso_leftCarried : IsIso (Hom.fibre (w₀.leftCarried a)) :=
  @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ w₀.isIso_left (IsIso.id _)

theorem leftCarried_base : (w₀.over ≫ keepLastTwo X (unmarked A.1) (unmarked B.1) ≫
      planesPairMap a b) ≫
        inertTo (markedPair MarkedPointSurface.plane MarkedPointSurface.plane) (0 : Fin 2) =
      Hom.base (w₀.leftCarried a) := by
  refine ((Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (comp_inertTo_pairMap (unmarkedFunctor.map a) (unmarkedFunctor.map b)
      (hits_unmarked _) (hits_unmarked _)).1).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ unmarkedOne.map a) (keepLastTwo_inertTo_zero _ _ _)))))).trans ?_))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ unmarkedOne.map a) w₀.left_eq.symm)

theorem rightCarried_base : (w₀.over ≫ keepLastTwo X (unmarked A.1) (unmarked B.1) ≫
      planesPairMap a b) ≫
        inertTo (markedPair MarkedPointSurface.plane MarkedPointSurface.plane) (1 : Fin 2) =
      Hom.base (w₀.rightCarried b) := by
  refine ((Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (comp_inertTo_pairMap (unmarkedFunctor.map a) (unmarkedFunctor.map b)
      (hits_unmarked _) (hits_unmarked _)).2).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ unmarkedOne.map b) (keepLastTwo_inertTo_one _ _ _)))))).trans ?_))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ unmarkedOne.map b) w₀.right_eq.symm)

/-- The two unions in two planes. -/
def discsPair : w₀.pt ⟶ (pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).pt
    ((((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)
    ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB) :=
  (pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).toPair _ _
    (w₀.leftCarried a) (w₀.rightCarried b)
    (w₀.over ≫ keepLastTwo X (unmarked A.1) (unmarked B.1) ≫ planesPairMap a b)
    (w₀.leftCarried_base a b) (w₀.rightCarried_base a b)

instance isIso_discsPair : IsIso (Hom.fibre (w₀.discsPair h hG a b)) :=
  Pairing.isIso_toPair _ _ _ _ _ _ _ _

/-- Their product. -/
def mulPick : w₀.pt ⟶ ⟨⟨markedOne MarkedPointSurface.plane, trivial⟩,
    (((pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).along
      (V := ⟨markedOne MarkedPointSurface.plane, trivial⟩) planesMulHom).obj
      ((((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)).obj
      ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB)⟩ :=
  w₀.discsPair h hG a b ≫
    (pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).toAlong
      (V := ⟨markedOne MarkedPointSurface.plane, trivial⟩) _ _ planesMulHom

instance isIso_mulPick : IsIso (Hom.fibre (w₀.mulPick h hG a b)) :=
  @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (w₀.isIso_discsPair h hG a b)
    (Pairing.isIso_toAlong _ _)

/-- The surface and the union in the plane. -/
def unionBeside : w₀.pt ⟶ (pairPairing h hG X MarkedPointSurface.plane).pt P
    ((((surfaceReading 𝔾).map K planeDisks).obj ⟨f⟩).obj xK) :=
  w₀.unionPair h hG ≫ besideMor h hG X f P xK

instance isIso_unionBeside : IsIso (Hom.fibre (w₀.unionBeside h hG f)) :=
  @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (w₀.isIso_unionPair h hG)
    (isIso_besideMor h hG X f P xK)

/-- The union attached. -/
def unionAttached : w₀.pt ⟶ ⟨⟨markedOne X, trivial⟩,
    ((markedReading 𝔾).app (X := ⟨markedPair X MarkedPointSurface.plane, trivial⟩)
        (Y := ⟨markedOne X, trivial⟩) L.attach).obj
      ((pairPairing h hG X MarkedPointSurface.plane).value.obj
        (P, (((surfaceReading 𝔾).map K planeDisks).obj ⟨f⟩).obj xK))⟩ :=
  w₀.unionPair h hG ≫ attachedDiscMor h hG f P xK L.attach

theorem mulPair_base : (w₀.over ≫ planesTriple X a b ≫ joinAfter X planesMulHom) ≫
      inertTo (markedPair X MarkedPointSurface.plane) (1 : Fin 2) =
      Hom.base (w₀.mulPick h hG a b) := by
  refine ((Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (joinAfter_inertTo_one X planesMulHom)).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ planesMulHom)
        (planesTriple_keepLast X a b))).trans (Category.assoc _ _ _))))).trans ?_))
  exact (congrArg (w₀.over ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- The surface and the product. -/
def mulPair : w₀.pt ⟶ (pairPairing h hG X MarkedPointSurface.plane).pt P
    ((((pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).along
      (V := ⟨markedOne MarkedPointSurface.plane, trivial⟩) planesMulHom).obj
      ((((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)).obj
      ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB)) :=
  (pairPairing h hG X MarkedPointSurface.plane).toPair _ _ w₀.base (w₀.mulPick h hG a b)
    (w₀.over ≫ planesTriple X a b ≫ joinAfter X planesMulHom)
    ((Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (joinAfter_inertTo_zero X planesMulHom)).trans
        (planesTriple_inertTo_zero X a b)))).trans w₀.base_eq.symm))
    (w₀.mulPair_base h hG a b)

instance isIso_mulPair : IsIso (Hom.fibre (w₀.mulPair h hG a b)) :=
  Pairing.isIso_toPair _ _ _ _ _ _ _ _

/-- The product attached. -/
def mulAttached : w₀.pt ⟶ ⟨⟨markedOne X, trivial⟩,
    (((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩)
      L.attach).obj P).obj
      ((((pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).along
        (V := ⟨markedOne MarkedPointSurface.plane, trivial⟩) planesMulHom).obj
        ((((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)).obj
        ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB))⟩ :=
  w₀.mulPair h hG a b ≫
    (pairPairing h hG X MarkedPointSurface.plane).toAlong (V := ⟨markedOne X, trivial⟩) _ _ L.attach

variable {gl : K.1 ⟶ puncturedPlane} (hgl : f ≫ slitHom 0 = gl)
  (hw : join ≫ unmarkedOne.map f = planesPairMap a b ≫ L.layer)

include hw in
theorem unionBeside_base : Hom.base (w₀.unionBeside h hG f) =
    (w₀.over ≫ planesTriple X a b) ≫ joinAfter X L.layer :=
  (Category.assoc _ _ _).trans
    ((congrArg (w₀.over ≫ ·) (joinAfter_beside X a b hw)).trans (Category.assoc _ _ _).symm)

theorem unionAttached_eq : w₀.unionAttached h hG L f = w₀.unionBeside h hG f ≫
    (pairPairing h hG X MarkedPointSurface.plane).toAlong (V := ⟨markedOne X, trivial⟩) _ _
      L.attach :=
  (Category.assoc _ _ _).symm

include hw in
theorem union_slide (φ : markedPair X MarkedPointSurface.plane ⟶ markedOne X) :
    Hom.base (w₀.unionPair h hG) ≫ besideArrow X f ≫ φ =
      (w₀.over ≫ planesTriple X a b) ≫ joinAfter X L.layer ≫ φ :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ φ) (unionBeside_base h hG w₀ L a b f hw))).trans (Category.assoc _ _ _)

include hw in
/-- The union attached along the isotopy of the slit. -/
theorem layer_move (δ : Path (w₀.unionMor h hG L.glue gl).base (w₀.unionAttached h hG L f).base)
    (hδ : ∀ t, δ t = (w₀.over ≫ planesTriple X a b) ≫ L.layerPath t) :
    move (w₀.unionMor h hG L.glue gl) δ ≫
        lift (pathCompare (roundLegMor h hG X L.glue gl P xK)
          (attachedDiscMor h hG f P xK L.attach) (slitDiscPath L.slit f hgl)).hom =
      w₀.unionAttached h hG L f :=
  move_lift_precomp (w₀.unionPair h hG) δ
    (move_comp_lift_pathCompare (n := roundLegMor h hG X L.glue gl P xK)
      (n' := attachedDiscMor h hG f P xK L.attach) (slitDiscPath L.slit f hgl)) fun t =>
    ((hδ t).trans (congrArg ((w₀.over ≫ planesTriple X a b) ≫ ·)
      (pathPrecomp_apply coveringClass.continuous_comp _ L.slit rfl rfl t))).trans
      ((union_slide h hG w₀ L a b f hw (L.slit t)).symm.trans (congrArg (_ ≫ ·)
        (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t).symm))

theorem unionBeside_proj₁ : w₀.unionBeside h hG f ≫
    (pairPairing h hG X MarkedPointSurface.plane).proj₁ _ _ = w₀.base :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _)).trans
    (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _))

theorem unionBeside_proj₂ : w₀.unionBeside h hG f ≫
    (pairPairing h hG X MarkedPointSurface.plane).proj₂ _ _ = w₀.unionCarried f :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _))))

variable {ζ : (((surfaceReading 𝔾).map K planeDisks).obj ⟨f⟩).obj xK ⟶
    (((pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).along
      (V := ⟨markedOne MarkedPointSurface.plane, trivial⟩) planesMulHom).obj
      ((((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)).obj
      ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB)}
  (π : Path (w₀.unionCarried f).base (w₀.mulPick h hG a b).base)
  (hπ : ∀ t, π t =
    (w₀.over ≫ keepLastTwo X (unmarked A.1) (unmarked B.1) ≫ planesPairMap a b) ≫ L.product t)
  (hζ : move (w₀.unionCarried f) π ≫ lift ζ = w₀.mulPick h hG a b)

include hπ hζ in
/-- The layers made the product, attached. -/
theorem mul_move (Γ : Path (w₀.unionBeside h hG f).base (w₀.mulPair h hG a b).base)
    (hΓ : ∀ t, Γ t = (w₀.over ≫ planesTriple X a b) ≫ joinAfter X (L.product t))
    (δ : Path (w₀.unionAttached h hG L f).base (w₀.mulAttached h hG L a b).base)
    (hδ : ∀ t, δ t = (w₀.over ≫ planesTriple X a b) ≫ L.mulPath t) :
    move (w₀.unionAttached h hG L f) δ ≫
        lift (((((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩)
            L.attach).obj P).map ζ)) =
      w₀.mulAttached h hG L a b := by
  have e := unionAttached_eq h hG w₀ L f
  have h₁ : move (w₀.unionBeside h hG f) Γ ≫
      (pairPairing h hG X MarkedPointSurface.plane).proj₁ _ _ ≫ lift (𝟙 P) =
        w₀.mulPair h hG a b ≫ (pairPairing h hG X MarkedPointSurface.plane).proj₁ _ _ := by
    refine Eq.trans ?_ (Pairing.toPair_proj₁ _ _ _ _ _ _ _ _).symm
    refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (lift_id P)).trans (Category.comp_id _))).trans ?_
    refine (move_comp_of_const _ _ Γ fun t => ?_).trans (unionBeside_proj₁ h hG w₀ f)
    refine (congrArg (· ≫ _) (hΓ t)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (joinAfter_inertTo_zero X (L.product t))).trans ?_))
    exact ((Category.assoc _ _ _).trans
      ((congrArg (w₀.over ≫ ·) (planesTriple_inertTo_zero X a b)).trans w₀.base_eq.symm)).trans
        (congrArg Hom.base (unionBeside_proj₁ h hG w₀ f)).symm
  have h₂ : move (w₀.unionBeside h hG f) Γ ≫
      (pairPairing h hG X MarkedPointSurface.plane).proj₂ _ _ ≫ lift ζ =
        w₀.mulPair h hG a b ≫ (pairPairing h hG X MarkedPointSurface.plane).proj₂ _ _ := by
    refine Eq.trans ?_ (Pairing.toPair_proj₂ _ _ _ _ _ _ _ _).symm
    refine move_comp_lift_of_eq (w₀.unionBeside h hG f) _ Γ (unionBeside_proj₂ h hG w₀ f) hζ
      fun t => ?_
    refine (congrArg (· ≫ _) (hΓ t)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (joinAfter_inertTo_one X (L.product t))).trans ?_))
    refine Eq.trans ?_ (hπ t).symm
    exact ((Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ L.product t)
        (planesTriple_keepLast X a b))).trans (Category.assoc _ _ _))).trans
          ((congrArg (w₀.over ≫ ·) (Category.assoc _ _ _).symm).trans
            (Category.assoc _ _ _).symm)))
  have key := (pairPairing h hG X MarkedPointSurface.plane).move_toAlong
    (V := ⟨markedOne X, trivial⟩) (w₀.isIso_unionBeside h hG f) (w₀.isIso_mulPair h hG a b)
    Γ L.attach (δ.cast (congrArg Hom.base e).symm rfl)
    (fun t => (hδ t).trans ((congrArg (_ ≫ ·)
      (pathPostcomp_apply coveringClass.continuous_comp _ _ rfl rfl t)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ L.attach) (hΓ t).symm))))
    h₁ h₂
  refine Eq.trans ?_ key
  refine congrArg₂ (fun x y => x ≫ y) (move_ext e δ _ fun t => rfl) (congrArg lift ?_)
  exact ((congrArg (· ≫ _) (NatTrans.congr_app (CategoryTheory.Functor.map_id _ P) _)).trans
    (Category.id_comp _)).symm

include hπ hζ hw in
/-- **The union attached, made the product and split, goes along the product way.** -/
theorem productRoute_move
    {αs : (((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩)
      L.attach).obj P).obj
        ((((pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).along
          (V := ⟨markedOne MarkedPointSurface.plane, trivial⟩) planesMulHom).obj
          ((((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)).obj
          ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB)) ⟶
      (((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩)
        L.attach).obj (((markedReading 𝔾).app
          (X := ⟨markedPair X MarkedPointSurface.plane, trivial⟩)
          (Y := ⟨markedOne X, trivial⟩) L.attach).obj
          ((pairPairing h hG X MarkedPointSurface.plane).value.obj
            (P, (((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)))).obj
        ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB)}
    (hα : ∀ δ : Path (w₀.mulAttached h hG L a b).base (w₀.attachedMor h hG L a b).base,
      (∀ t, δ t = (w₀.over ≫ planesTriple X a b) ≫ L.assoc.symm t) →
        move (w₀.mulAttached h hG L a b) δ ≫ lift αs = w₀.attachedMor h hG L a b)
    (δ₁ : Path (w₀.unionMor h hG L.glue gl).base (w₀.unionAttached h hG L f).base)
    (e₁ : ∀ t, δ₁ t = (w₀.over ≫ planesTriple X a b) ≫ L.layerPath t)
    (Γ : Path (w₀.unionBeside h hG f).base (w₀.mulPair h hG a b).base)
    (hΓ : ∀ t, Γ t = (w₀.over ≫ planesTriple X a b) ≫ joinAfter X (L.product t))
    (δ₂ : Path (w₀.unionAttached h hG L f).base (w₀.mulAttached h hG L a b).base)
    (e₂ : ∀ t, δ₂ t = (w₀.over ≫ planesTriple X a b) ≫ L.mulPath t)
    (δ₃ : Path (w₀.mulAttached h hG L a b).base (w₀.attachedMor h hG L a b).base)
    (e₃ : ∀ t, δ₃ t = (w₀.over ≫ planesTriple X a b) ≫ L.assoc.symm t)
    (ρ : Path (w₀.unionMor h hG L.glue gl).base (w₀.attachedMor h hG L a b).base)
    (hρ : ∀ t, ρ t = w₀.over ≫ planesTriple X a b ≫ L.productRoute t) :
    move (w₀.unionMor h hG L.glue gl) ρ ≫
        lift ((pathCompare (roundLegMor h hG X L.glue gl P xK)
            (attachedDiscMor h hG f P xK L.attach) (slitDiscPath L.slit f hgl)).hom ≫
          ((((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩)
            L.attach).obj P).map ζ) ≫ αs) =
      w₀.attachedMor h hG L a b := by
  have h₁ := layer_move h hG w₀ L a b f hgl hw δ₁ e₁
  have h₂ := mul_move h hG w₀ L a b f π hπ hζ Γ hΓ δ₂ e₂
  have h₁₂ := move_lift_trans (F := markedReading 𝔾) (X := ⟨markedOne X, trivial⟩)
    (n' := w₀.unionAttached h hG L f) (n'' := w₀.mulAttached h hG L a b) δ₁ δ₂ h₁ h₂
  refine Eq.trans ?_ (move_lift_trans (F := markedReading 𝔾) (X := ⟨markedOne X, trivial⟩)
    (n' := w₀.mulAttached h hG L a b) (n'' := w₀.attachedMor h hG L a b) (δ₁.trans δ₂) δ₃
    h₁₂ (hα δ₃ e₃))
  refine congrArg₂ (fun x y => x ≫ y) (move_ext rfl ρ ((δ₁.trans δ₂).trans δ₃) fun t => ?_)
    (congrArg lift (Category.assoc _ _ _).symm)
  exact (hρ t).trans ((Category.assoc _ _ _).symm.trans
    (trans_apply_image (f := ((w₀.over ≫ planesTriple X a b) ≫ ·))
      (trans_apply_image (f := ((w₀.over ≫ planesTriple X a b) ≫ ·)) e₁ e₂) e₃ t).symm)

end SlitPicks

end FactorizationHomology.Bridge

end
