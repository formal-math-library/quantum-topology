/-
The two comparisons of two unions in layers in the slit along homotopic ways.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitProductElements

/-!
# The split of two layers in the slit is that of their product

Where the two ways are homotopic, the union glued and split along the turn, each part attached,
is the union attached, made the product and split by associativity: both are the comparison of
the union glued with the parts attached in turn.

* `FactorizationHomology.Bridge.SlitPicks.twicePick`: the element of a surface and two planes.
* `SlitPicks.routes_eq`: the equation.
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
  {X : MarkedPointSurface.{w + 1}} {A B K : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
  {join : markedPair (unmarked A.1) (unmarked B.1) ⟶ markedOne (unmarked K.1)}
  {P : (markedReading 𝔾).obj ⟨markedOne X, trivial⟩} {xA : (surfaceReading 𝔾).obj A}
  {xB : (surfaceReading 𝔾).obj B} {xK : (surfaceReading 𝔾).obj K}
  (w₀ : SlitPicks X join P xA xB xK) (L : SlitRoutes X)
  (a : A.1 ⟶ Surface.plane false) (b : B.1 ⟶ Surface.plane false)
  (f : K.1 ⟶ Surface.plane false)

namespace SlitPicks

/-- The surface with the first plane, beside the second. -/
def twicePick : w₀.pt ⟶ (triplePairing h hG X MarkedPointSurface.plane MarkedPointSurface.plane).pt
    ((pairPairing h hG X MarkedPointSurface.plane).value.obj
      (P, (((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA))
    ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB) :=
  (triplePairing h hG X MarkedPointSurface.plane MarkedPointSurface.plane).toPair _ _
    (w₀.firstPair h hG ≫ besideMor h hG X a P xA) (w₀.rightCarried b)
    (w₀.over ≫ planesTriple X a b)
    ((Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·) (planesTriple_keepFirst X a b)).trans
      (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans ((congrArg (w₀.over ≫ ·) (planesTriple_inertTo X a b)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ unmarkedOne.map b) w₀.right_eq.symm))))

variable {u : A.1 ⟶ puncturedPlane} (hu : a ≫ slitHom 0 = u) {v : B.1 ⟶ puncturedPlane}
  (hv : b ≫ slitHom 0 = v) {gl : K.1 ⟶ puncturedPlane} (hgl : f ≫ slitHom 0 = gl)
  (hw : join ≫ unmarkedOne.map f = planesPairMap a b ≫ L.layer)

include hw hgl in
theorem unionMor_base : Hom.base (w₀.unionMor h hG L.glue gl) =
    (w₀.over ≫ planesTriple X a b) ≫
      joinAfter X L.layer ≫ besideArrow X (slitHom.{w + 1} 0) ≫ L.glue :=
  (congrArg (Hom.base (w₀.unionPair h hG) ≫ ·) (besideArrow_slit f hgl)).trans
    (union_slide h hG w₀ L a b f hw _)

theorem attachedMor_base : Hom.base (w₀.attachedMor h hG L a b) =
    (w₀.over ≫ planesTriple X a b) ≫ joinBefore MarkedPointSurface.plane L.attach ≫ L.attach :=
  (congrArg (· ≫ L.attach) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _)

theorem mulAttached_base : Hom.base (w₀.mulAttached h hG L a b) =
    (w₀.over ≫ planesTriple X a b) ≫ joinAfter X planesMulHom ≫ L.attach :=
  (congrArg (· ≫ L.attach) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _)

variable {ζ : (((surfaceReading 𝔾).map K planeDisks).obj ⟨f⟩).obj xK ⟶
    (((pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).along
      (V := ⟨markedOne MarkedPointSurface.plane, trivial⟩) planesMulHom).obj
      ((((surfaceReading 𝔾).map A planeDisks).obj ⟨a⟩).obj xA)).obj
      ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB)}
  (π : Path (w₀.unionCarried f).base (w₀.mulPick h hG a b).base)
  (hπ : ∀ t, π t =
    (w₀.over ≫ keepLastTwo X (unmarked A.1) (unmarked B.1) ≫ planesPairMap a b) ≫ L.product t)
  (hζ : move (w₀.unionCarried f) π ≫ lift ζ = w₀.mulPick h hG a b)

include hπ hζ hw in
/-- **Along homotopic ways the two splittings agree.** -/
theorem routes_eq (hom : L.turnRoute.Homotopic L.productRoute)
    {S : (((roundCocone X h hG L.glue).cocone.leg K gl).obj xK).obj P ⟶
      (((roundCocone X h hG L.glue).cocone.leg B v).obj xB).obj
        ((((roundCocone X h hG L.glue).cocone.leg A u).obj xA).obj P)}
    (hS : ∀ τ : Path (w₀.unionMor h hG L.glue gl).base (w₀.laterMor h hG L.glue u v).base,
      (∀ t, τ t = w₀.over ≫ planesTriple X a b ≫ L.turn t) →
        move (w₀.unionMor h hG L.glue gl) τ ≫ lift S = w₀.laterMor h hG L.glue u v)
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
        move (w₀.mulAttached h hG L a b) δ ≫ lift αs = w₀.attachedMor h hG L a b) :
    S ≫
      (pathCompare (roundLegMor h hG X L.glue v
          ((((roundCocone X h hG L.glue).cocone.leg A u).obj xA).obj P) xB)
        (attachedDiscMor h hG b _ xB L.attach) (slitDiscPath L.slit b hv)).hom ≫
      (((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩)
        L.attach).map (pathCompare (roundLegMor h hG X L.glue u P xA)
          (attachedDiscMor h hG a P xA L.attach) (slitDiscPath L.slit a hu)).hom).app
        ((((surfaceReading 𝔾).map B planeDisks).obj ⟨b⟩).obj xB) =
      (pathCompare (roundLegMor h hG X L.glue gl P xK)
        (attachedDiscMor h hG f P xK L.attach) (slitDiscPath L.slit f hgl)).hom ≫
      ((((pairPairing h hG X MarkedPointSurface.plane).along (V := ⟨markedOne X, trivial⟩)
        L.attach).obj P).map ζ) ≫ αs := by
  let c := w₀.over ≫ planesTriple X a b
  let τ : Path (w₀.unionMor h hG L.glue gl).base (w₀.laterMor h hG L.glue u v).base :=
    pathPrecomp coveringClass.continuous_comp c L.turn
      (unionMor_base h hG w₀ L a b f hgl hw).symm (laterMor_base h hG w₀ L a b hu hv).symm
  let δ₁ : Path (w₀.unionMor h hG L.glue gl).base (w₀.unionAttached h hG L f).base :=
    pathPrecomp coveringClass.continuous_comp c L.layerPath
      (unionMor_base h hG w₀ L a b f hgl hw).symm (union_slide h hG w₀ L a b f hw L.attach).symm
  let Γ : Path (w₀.unionBeside h hG f).base (w₀.mulPair h hG a b).base :=
    pathPrecomp coveringClass.continuous_comp c (L.product.map (continuous_joinAfter X))
      (unionBeside_base h hG w₀ L a b f hw).symm (Category.assoc _ _ _)
  let δ₂ : Path (w₀.unionAttached h hG L f).base (w₀.mulAttached h hG L a b).base :=
    pathPrecomp coveringClass.continuous_comp c L.mulPath
      (union_slide h hG w₀ L a b f hw L.attach).symm (mulAttached_base h hG w₀ L a b).symm
  let δ₃ : Path (w₀.mulAttached h hG L a b).base (w₀.attachedMor h hG L a b).base :=
    pathPrecomp coveringClass.continuous_comp c L.assoc.symm
      (mulAttached_base h hG w₀ L a b).symm (attachedMor_base h hG w₀ L a b).symm
  let ρ : Path (w₀.unionMor h hG L.glue gl).base (w₀.attachedMor h hG L a b).base :=
    pathPrecomp coveringClass.continuous_comp c L.turnRoute
      (unionMor_base h hG w₀ L a b f hgl hw).symm (attachedMor_base h hG w₀ L a b).symm
  let ρ' : Path (w₀.unionMor h hG L.glue gl).base (w₀.attachedMor h hG L a b).base :=
    pathPrecomp coveringClass.continuous_comp c L.productRoute
      (unionMor_base h hG w₀ L a b f hgl hw).symm (attachedMor_base h hG w₀ L a b).symm
  have hρ : ρ.Homotopic ρ' :=
    homotopic_of_image (f := (c ≫ ·))
      ((coveringClass.continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id)) hom
      (fun _ => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ _)
      fun _ => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ _
  have := w₀.isIso_unionPair h hG
  have : IsIso (Hom.fibre (w₀.unionMor h hG L.glue gl)) :=
    @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (w₀.isIso_unionPair h hG)
      (isIso_roundLegMor h hG X L.glue gl P xK)
  refine eq_of_move_lift hρ
    (turnRoute_move h hG w₀ L a b hu hv gl τ
      (fun t => (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t).trans
        (Category.assoc _ _ _))
      (hS τ fun t => (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t).trans
        (Category.assoc _ _ _)) ρ
      fun t => (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t).trans
        (Category.assoc _ _ _))
    (productRoute_move h hG w₀ L a b f hgl hw π hπ hζ hα δ₁
      (fun _ => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ _) Γ
      (fun _ => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ _) δ₂
      (fun _ => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ _) δ₃
      (fun _ => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ _) ρ'
      fun t => (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t).trans
        (Category.assoc _ _ _))

end SlitPicks

end FactorizationHomology.Bridge

end
