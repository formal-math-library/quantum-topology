/-
The states of a decorated sphere in standard position.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.BentCoupons
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.DrawnCylinder
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.StandardPosition

/-!
# The states of a sphere in standard position

A morphism from the lower row of strands of a decorated sphere to the upper one is a coupon in the
ball, from which ribbons lead to the punctures.  A cylinder with coupons on the strands of the
negative punctures makes all punctures positive, and it carries the states of one sphere to those
of the other.

## Main definitions

* `DefectTQFT.RTDefect.bentCoupon V X Y f`: the coupon `f` with its lower ribbons bent up.
* `DefectTQFT.RTDefect.positiveCylinder d hθ`: the cylinder that makes all punctures positive.
* `DefectTQFT.RTDefect.negativeCylinder d hθ`: the cylinder that gives them their signs back.

## Main results

* `DefectTQFT.RTDefect.map_positiveCylinder`: the map of the first cylinder on the states.
* `DefectTQFT.RTDefect.map_positiveCylinder_comp`, `DefectTQFT.RTDefect.map_negativeCylinder_comp`:
  the maps of the two cylinders are inverse to each other.
-/

open BordismB BordismPresentation.ModularFunctor CategoryTheory DGGPR MonoidalCategory RibbonGraphB
  TensorCat

noncomputable section

universe w v u

namespace DefectTQFT.RTDefect

open DefectTQFT.RTDefect.MappingCylinder

section Graph

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B] {ι : Type w}
  (V : ι → B)

/-- A coupon from a lower to an upper row, with its lower ends bent up to the left. -/
def bentCoupon {n m : ℕ} (X : Fin n → ι) (Y : Fin m → ι)
    (f : (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => V (Y i)) :
    RibbonDiagramB B .unit (signedRow V (bentRow rfl X fun i => (true, Y i))) :=
  bendGraph V rfl X (fun i => (true, Y i)) (.coupon _ _ (eqToHom (obj_strandRow fun i => V (X i)) ≫
    f ≫ eqToHom (obj_strandRow fun i => V (Y i)).symm))

variable [LeftRigidCategory B] [BraidedCategory B] {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsRibbon θ)

/-- Strands with coupons that make all ends positive: the colour of a negative end is replaced by
its dual. -/
def positiveGraph {n : ℕ} (Y : Fin n → Bool × ι) :
    RibbonDiagramB B (signedRow V Y) (wordRow (List.ofFn fun i => endObj V (Y i))) :=
  (signedCoupons fun i => (turnEnd V hθ (Y i)).hom).comp (.struct (eqToHom (wordRow_ofFn _).symm))

/-- Strands with the inverse coupons. -/
def negativeGraph {n : ℕ} (Y : Fin n → Bool × ι) :
    RibbonDiagramB B (wordRow (List.ofFn fun i => endObj V (Y i))) (signedRow V Y) :=
  (RibbonDiagramB.struct (eqToHom (wordRow_ofFn _))).comp
    (signedCoupons fun i => (turnEnd V hθ (Y i)).inv)

/-- The values of the two drawings are inverse to each other. -/
theorem eval_positiveGraph_comp {n : ℕ} (Y : Fin n → Bool × ι) :
    RibbonDiagramB.eval θ (positiveGraph V hθ Y) ≫ RibbonDiagramB.eval θ (negativeGraph V hθ Y) =
      𝟙 _ := by
  have key {X Y Y' : FreeMonoidalCategory (B × Bool)} (e : Y' = Y) (D : RibbonDiagramB B X Y)
      (D' : RibbonDiagramB B Y X) (h : D.eval θ ≫ D'.eval θ = 𝟙 _) :
      (D.comp (.struct (eqToHom e.symm))).eval θ ≫
        ((RibbonDiagramB.struct (eqToHom e)).comp D').eval θ = 𝟙 _ := by
    subst e
    exact (congrArg₂ (fun f g => f ≫ g) (Category.comp_id _) (Category.id_comp _)).trans h
  exact key (wordRow_ofFn fun i => endObj V (Y i)) _ _ (eval_signedCoupons_comp_eq_id θ _ _
    fun i => (turnEnd V hθ (Y i)).hom_inv_id)

theorem eval_negativeGraph_comp {n : ℕ} (Y : Fin n → Bool × ι) :
    RibbonDiagramB.eval θ (negativeGraph V hθ Y) ≫ RibbonDiagramB.eval θ (positiveGraph V hθ Y) =
      𝟙 _ := by
  have key {X Y Y' : FreeMonoidalCategory (B × Bool)} (e : Y' = Y) (D : RibbonDiagramB B X Y)
      (D' : RibbonDiagramB B Y X) (h : D'.eval θ ≫ D.eval θ = 𝟙 _) :
      ((RibbonDiagramB.struct (eqToHom e)).comp D').eval θ ≫
        (D.comp (.struct (eqToHom e.symm))).eval θ = 𝟙 _ := by
    subst e
    exact (congrArg₂ (fun f g => f ≫ g) (Category.id_comp _) (Category.comp_id _)).trans h
  exact key (wordRow_ofFn fun i => endObj V (Y i)) _ _ (eval_signedCoupons_comp_eq_id θ _ _
    fun i => (turnEnd V hθ (Y i)).inv_hom_id)

theorem eval_positiveGraph {n : ℕ} (Y : Fin n → Bool × ι) :
    RibbonDiagramB.eval θ (positiveGraph V hθ Y) = (turnRow V hθ Y).hom ≫
      eqToHom ((orderedTensor_eq_chargeObj _).trans (obj_wordRow_ofFn _).symm) := by
  have h := eqToHom_map (FreeMonoidalCategory.project RibbonDiagramB.signedObj)
    (wordRow_ofFn fun i => endObj V (Y i)).symm
  refine (congrArg₂ (fun f g => f ≫ g) (eval_signedCoupons_turnEnd V hθ Y) h).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg ((turnRow V hθ Y).hom ≫ ·) (eqToHom_trans _ _))

/-- The value of a bent coupon whose ends are made positive. -/
theorem eval_bentCoupon_comp {n m : ℕ} (X : Fin n → ι) (Y : Fin m → ι)
    (f : (orderedTensor fun i => V (X i)) ⟶ orderedTensor fun i => V (Y i)) :
    RibbonDiagramB.eval θ (bentCoupon V X Y f) ≫ RibbonDiagramB.eval θ (positiveGraph V hθ _) =
      bendEquiv V rfl X (fun i => (true, Y i)) f ≫
        eqToHom ((orderedTensor_eq_chargeObj _).trans (obj_wordRow_ofFn _).symm) := by
  have key {A A' R R' : B} (i : A ≅ A') (j : R ≅ R') (p : A = A') (q : R = R')
      (hi : i.hom = eqToHom p) (hj : j.hom = eqToHom q) (f : A' ⟶ R') :
      i.inv ≫ (eqToHom p ≫ f ≫ eqToHom q.symm) ≫ j.hom = f := by
    subst p q
    obtain rfl : i = Iso.refl _ := Iso.ext hi
    simp [hj]
  rw [eval_positiveGraph, bentCoupon, ← Category.assoc, eval_bendGraph_comp]
  exact congrArg (fun u => bendEquiv V rfl X (fun i => (true, Y i)) u ≫ eqToHom _)
    (key _ _ _ _ (turnRow_positive V hθ X) (turnRow_positive V hθ Y) f)

end Graph

section Cylinder

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {r : k} (Z : RTTheory k θ r) (M : CGP.UnitBall.Model)
  {X Y : FreeMonoidalCategory (C × Bool)} (U : RibbonDiagramB C X Y) (U' : RibbonDiagramB C Y X)

include M in
/-- Cylinders with ribbon graphs whose values are inverse to each other. -/
theorem map_drawnCylinder_comp_eq_id (h : U.eval θ ≫ U'.eval θ = 𝟙 _) :
    Z.map (drawnCylinder U) ≫ Z.map (drawnCylinder U') = 𝟙 _ := by
  obtain ⟨e, he⟩ := exists_ballState_equiv Z X M
  ext x
  obtain ⟨u, rfl⟩ := e.surjective x
  refine (congrArg (fun x => (Z.map (drawnCylinder U')).hom ((Z.map (drawnCylinder U)).hom x))
    (he u)).trans ?_
  rw [map_drawnCylinder, map_drawnCylinder, Category.assoc, h, Category.comp_id]
  exact (he u).symm

end Cylinder

variable {k : Type v} [Field k] [IsAlgClosed k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} (d : SphereDrawing P E)
  [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- The cylinder that makes all punctures positive. -/
def positiveCylinder (hθ : IsRibbon (regionProduct E d.regions).twist) :
    DecoratedCobordism (punctureSphere d) (strandSphere d) :=
  drawnCylinder (positiveGraph StrandLabel.obj hθ (ends d))

/-- The cylinder that gives the punctures their signs back. -/
def negativeCylinder (hθ : IsRibbon (regionProduct E d.regions).twist) :
    DecoratedCobordism (strandSphere d) (punctureSphere d) :=
  drawnCylinder (negativeGraph StrandLabel.obj hθ (ends d))

variable {d} {D : k} (Z : RTTheory k (regionProduct E d.regions).twist D)
  (M : CGP.UnitBall.Model) (hθ : IsRibbon (regionProduct E d.regions).twist)

/-- **The cylinder takes balls with coupons to the states of the strands.** -/
theorem map_positiveCylinder (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj)
    {G : Diagram Boundary.empty (RibbonDiagramB.boundary (punctureRow d))}
    (hG : G.figure = (bentCoupon StrandLabel.obj (d.strand false) (d.strand true) f).figure) :
    (Z.map (positiveCylinder d hθ)).hom (fillingVector Z.map Z.unit (drawnBall M G)) =
      strandState Z M f := by
  let : RigidCategory (regionProduct E d.regions).carrier := {}
  refine (congrArg (Z.map (positiveCylinder d hθ)).hom (fillingVector_eq_coupon Z M _ hG)).trans
    ((map_drawnCylinder Z M (positiveGraph StrandLabel.obj hθ (ends d)) _).trans ?_)
  refine congrArg (fun u => fillingVector Z.map Z.unit (drawnBall M (couponDrawing (.id _) u)))
    ((eval_bentCoupon_comp StrandLabel.obj hθ (d.strand false) (d.strand true) f).trans ?_)
  have key {X Y Y' T : (regionProduct E d.regions).carrier} (g : X ⟶ Y) (p : Y = Y') (q : Y' = T) :
      g ≫ eqToHom (p.trans q) = (g ≫ eqToHom p) ≫ eqToHom q := by
    subst p q
    simp
  exact key _ (orderedTensor_eq_chargeObj _) _

include M in
/-- The two cylinders have inverse maps. -/
theorem map_positiveCylinder_comp :
    Z.map (positiveCylinder d hθ) ≫ Z.map (negativeCylinder d hθ) = 𝟙 _ :=
  let : RigidCategory (regionProduct E d.regions).carrier := {}
  map_drawnCylinder_comp_eq_id Z M _ _ (eval_positiveGraph_comp StrandLabel.obj hθ (ends d))

include M in
theorem map_negativeCylinder_comp :
    Z.map (negativeCylinder d hθ) ≫ Z.map (positiveCylinder d hθ) = 𝟙 _ :=
  let : RigidCategory (regionProduct E d.regions).carrier := {}
  map_drawnCylinder_comp_eq_id Z M _ _ (eval_negativeGraph_comp StrandLabel.obj hθ (ends d))

end DefectTQFT.RTDefect

end
