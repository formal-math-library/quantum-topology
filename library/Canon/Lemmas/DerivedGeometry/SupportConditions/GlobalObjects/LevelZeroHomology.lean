import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelPushouts
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelRigidity
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.PointRingsOverModels

/-!
# The levels of a fibre product have the homology of their models in degree zero

Let `LY` be levels over the levels `LU` along a map of prestacks and let `H` move `LY` to points
`y` whose rings are quotients of those of `LU`, by ideals generated at the one-point set.  If `H`
is bijective on rings at the one-point set it is so everywhere: the rings of `LY` are pushouts of
those of `LU`.  Read on dg algebras this is bijectivity on homology in degree zero.

## Main results

* `DerivedGeometry.SupportConditions.bijective_component_of_levels`.
* `DerivedGeometry.SupportConditions.bijective_zeroHomologyMap_component_of_levels`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex singleton onePoint IsLevelDiagram)

noncomputable section

namespace CategoryTheory

variable {D : Type*} [Category D]

/-- Arrows with one chain of length one are bijective together. -/
theorem bijective_iff_of_mk₁_eq {k : Type u} [CommRing k] {P Q P' Q' : CommAlgCat.{u} k}
    {f : P ⟶ Q} {f' : P' ⟶ Q'} (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f') :
    Function.Bijective f.hom ↔ Function.Bijective f'.hom := by
  obtain rfl : P = P' := congrArg (fun c => c.obj' 0) h
  obtain rfl : Q = Q' := congrArg (fun c => c.obj' 1) h
  rw [(Arrow.mk_inj _ _).mp (ComposableArrows.arrowEquiv.symm.injective h)]

/-- A pushout stays one when its sides are replaced by arrows with the same chains. -/
theorem IsPushout.of_mk₁_eq {O A B C O' A' B' C' : D} {f : O ⟶ A} {g : O ⟶ B} {i : A ⟶ C}
    {j : B ⟶ C} {f' : O' ⟶ A'} {g' : O' ⟶ B'} {i' : A' ⟶ C'} {j' : B' ⟶ C'}
    (sq : IsPushout f g i j) (hf : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f')
    (hg : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g')
    (hi : ComposableArrows.mk₁ i = ComposableArrows.mk₁ i')
    (hj : ComposableArrows.mk₁ j = ComposableArrows.mk₁ j') : IsPushout f' g' i' j' := by
  obtain rfl : O = O' := congrArg (fun c => c.obj' 0) hf
  obtain rfl : A = A' := congrArg (fun c => c.obj' 1) hf
  obtain rfl : B = B' := congrArg (fun c => c.obj' 1) hg
  obtain rfl : C = C' := congrArg (fun c => c.obj' 1) hi
  obtain rfl := (Arrow.mk_inj _ _).mp (ComposableArrows.arrowEquiv.symm.injective hf)
  obtain rfl := (Arrow.mk_inj _ _).mp (ComposableArrows.arrowEquiv.symm.injective hg)
  obtain rfl := (Arrow.mk_inj _ _).mp (ComposableArrows.arrowEquiv.symm.injective hi)
  obtain rfl := (Arrow.mk_inj _ _).mp (ComposableArrows.arrowEquiv.symm.injective hj)
  exact sq

end CategoryTheory

namespace InfinityCat

/-- The chain of the image of the class of an edge is the image of the edge. -/
theorem mk₁_indexFunctor_map {D : Type (u + 1)} [Category.{u} D] {X : SSet.{u + 1}}
    (p : X ⟶ nerve D) {a b : X _⦋0⦌} (e : Edge a b) :
    ComposableArrows.mk₁ ((indexFunctor p).map (homMk e.toTruncated)) = p.app _ e.edge :=
  (congrArg ComposableArrows.mk₁ (indexFunctor_map p e)).trans (mk₁_arrowBelow p e)

/-- The chain of the image of a class of a homotopy is the image of its component. -/
theorem mk₁_indexFunctor_map_app {D : Type (u + 1)} [Category.{u} D] {J : Type (u + 1)}
    [SmallCategory J] {X : SSet.{u + 1}} [Quasicategory X] (p : X ⟶ nerve D) {F G : nerve J ⟶ X}
    (h : nerve J ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (j : J) :
    ComposableArrows.mk₁ ((indexFunctor p).map ((componentClassTransformation h h₀ h₁).app j)) =
      p.app _ (component h h₀ h₁ (nerveEquiv.symm j)).edge :=
  mk₁_indexFunctor_map p _

/-- A pushout of arrows with the images of a homotopy and two diagrams is one of their classes. -/
theorem isPushout_classes {D : Type (u + 1)} [Category.{u} D] {J : Type (u + 1)} [SmallCategory J]
    {X : SSet.{u + 1}} [Quasicategory X] (p : X ⟶ nerve D) {F G : nerve J ⟶ X}
    (h : nerve J ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) {a b : J} (f : a ⟶ b)
    {O A B C : D} {i : O ⟶ A} {j : O ⟶ B} {i' : A ⟶ C} {j' : B ⟶ C} (sq : IsPushout i j i' j')
    (hi : p.app _ (component h h₀ h₁ (nerveEquiv.symm a)).edge = ComposableArrows.mk₁ i)
    (hj : p.app _ ((nerve.edgeMk f).map F).edge = ComposableArrows.mk₁ j)
    (hi' : p.app _ ((nerve.edgeMk f).map G).edge = ComposableArrows.mk₁ i')
    (hj' : p.app _ (component h h₀ h₁ (nerveEquiv.symm b)).edge = ComposableArrows.mk₁ j') :
    IsPushout ((indexFunctor p).map ((componentClassTransformation h h₀ h₁).app a))
      ((indexFunctor p).map ((nerveClasses F).map f))
      ((indexFunctor p).map ((nerveClasses G).map f))
      ((indexFunctor p).map ((componentClassTransformation h h₀ h₁).app b)) :=
  sq.of_mk₁_eq (hi.symm.trans (mk₁_indexFunctor_map p _).symm)
    (hj.symm.trans (mk₁_indexFunctor_map p _).symm)
    (hi'.symm.trans (mk₁_indexFunctor_map p _).symm)
    (hj'.symm.trans (mk₁_indexFunctor_map p _).symm)

end InfinityCat

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] {Y U : Prestack k} [Quasicategory Y.points]
  [Quasicategory U.points] (pr : Y ⟶ U)

omit [Quasicategory Y.points] [Quasicategory U.points] in
/-- An edge and its image under a map of prestacks have the same chain of rings. -/
theorem piZero_app_map_points {y z : Y.points _⦋0⦌} (a : Edge y z) :
    (U.proj ≫ animatedAlgebras.piZero k).app (op ⦋1⦌) (a.map (Prestack.Hom.points pr)).edge =
      (Y.proj ≫ animatedAlgebras.piZero k).app (op ⦋1⦌) a.edge :=
  congrArg ((animatedAlgebras.piZero k).app (op ⦋1⦌)) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (Prestack.Hom.points_proj pr) (op ⦋1⦌)) a.edge)

omit [Quasicategory Y.points] [Quasicategory U.points] in
/-- An edge is bijective on rings exactly when an arrow with the chain of its image is. -/
theorem bijective_indexFunctor_map_points_iff {y z : Y.points _⦋0⦌} {y' z' : U.points _⦋0⦌}
    (a : Edge y z) (b : Edge y' z') (h : (a.map (Prestack.Hom.points pr)).edge = b.edge)
    {P Q : CommAlgCat.{u} k} (f : P ⟶ Q) (hf : ComposableArrows.mk₁ f =
      (U.proj ≫ animatedAlgebras.piZero k).app (op ⦋1⦌) b.edge) :
    Function.Bijective ((indexFunctor (Y.proj ≫ animatedAlgebras.piZero k)).map
        (homMk a.toTruncated)).hom ↔ Function.Bijective f.hom :=
  bijective_iff_of_mk₁_eq ((mk₁_indexFunctor_map _ a).trans
    ((piZero_app_map_points pr a).symm.trans
      ((congrArg ((U.proj ≫ animatedAlgebras.piZero k).app (op ⦋1⦌)) h).trans hf.symm)))

variable {LY yY : nerve SmallIndex.{u} ⟶ Y.points} {LU : nerve SmallIndex.{u} ⟶ U.points}

/-- **The transformation of the levels is bijective on rings.** -/
theorem bijective_component_of_levels (hU : IsLevelDiagram LU) (hY : IsLevelDiagram LY)
    (e : Edge (LU.app (op ⦋0⦌) onePoint) ((LY ≫ Prestack.Hom.points pr).app (op ⦋0⦌) onePoint))
    (hex : ∀ (y : Y.points _⦋0⦌)
      (d : Edge (LU.app (op ⦋0⦌) onePoint) ((Prestack.Hom.points pr).app (op ⦋0⦌) y)),
      ∃ g : Edge (LY.app (op ⦋0⦌) onePoint) y,
        homMk e.toTruncated ≫ homMk (g.map (Prestack.Hom.points pr)).toTruncated =
          homMk d.toTruncated)
    (huniq : ∀ (y : Y.points _⦋0⦌) (g g' : Edge (LY.app (op ⦋0⦌) onePoint) y),
      homMk e.toTruncated ≫ homMk (g.map (Prestack.Hom.points pr)).toTruncated =
        homMk e.toTruncated ≫ homMk (g'.map (Prestack.Hom.points pr)).toTruncated →
      homMk g.toTruncated = homMk g'.toTruncated)
    (g : nerveClasses LU ⟶ nerveClasses (yY ≫ Prestack.Hom.points pr))
    (hg : ∀ T, Function.Surjective
      ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map (g.app T)).hom)
    (hker : ∀ {T : SmallIndex.{u}} (θ : singleton ⟶ T),
      RingHom.ker ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map (g.app T)).hom ≤
        (RingHom.ker
          ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map (g.app singleton)).hom).map
            ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map
              ((nerveClasses LU).map θ)).hom)
    (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ Y.points) (h₀ : ι₀ ≫ H = LY) (h₁ : ι₁ ≫ H = yY)
    (he : homMk e.toTruncated ≫
      homMk ((component H h₀ h₁ onePoint).map (Prestack.Hom.points pr)).toTruncated =
        g.app singleton)
    (hpt : Function.Bijective ((indexFunctor (Y.proj ≫ animatedAlgebras.piZero k)).map
      (homMk (component H h₀ h₁ onePoint).toTruncated)).hom)
    (T : SmallIndex.{u}) :
    Function.Bijective ((indexFunctor (Y.proj ≫ animatedAlgebras.piZero k)).map
      (homMk (component H h₀ h₁ (nerveEquiv.symm T)).toTruncated)).hom := by
  obtain ⟨a⟩ := (AsSmall.down.obj T).2
  let θ : singleton ⟶ T :=
    AsSmall.up.map (ObjectProperty.homMk (FintypeCat.homMk fun _ : PUnit.{1} => a))
  obtain ⟨Hc, u₀, u₁, hc⟩ := hU.exists_transformation (LY ≫ Prestack.Hom.points pr) e
  obtain ⟨ε, hε⟩ := exists_componentMap (Hc ≫ U.proj) (θ := LU ≫ U.proj) (θ' := LY ≫ Y.proj)
    (by rw [← Category.assoc, u₀])
    (by rw [← Category.assoc, u₁, Category.assoc, Prestack.Hom.points_proj])
  have hε' := hε.trans (Category.assoc _ _ _)
  have k₀ : ι₀ ≫ H ≫ Prestack.Hom.points pr = LY ≫ Prestack.Hom.points pr := by
    rw [← Category.assoc, h₀]
  have k₁ : ι₁ ≫ H ≫ Prestack.Hom.points pr = yY ≫ Prestack.Hom.points pr := by
    rw [← Category.assoc, h₁]
  have hcomp : ∀ j, component (H ≫ Prestack.Hom.points pr) k₀ k₁ j =
      (component H h₀ h₁ j).map (Prestack.Hom.points pr) := fun j => Edge.ext (by
    show SSet.yonedaEquiv _ = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl)
  have hb := fun j : SmallIndex.{u} => bijective_indexFunctor_map_points_iff pr
    (component H h₀ h₁ (nerveEquiv.symm j))
    (component (H ≫ Prestack.Hom.points pr) k₀ k₁ (nerveEquiv.symm j))
    (congrArg Edge.edge (hcomp _)).symm ((indexFunctor (U.proj ≫ animatedAlgebras.piZero k)).map
      ((componentClassTransformation (H ≫ Prestack.Hom.points pr) k₀ k₁).app j))
    (mk₁_indexFunctor_map_app _ _ k₀ k₁ j)
  have hs : ∀ j, Prestack.Sends (component Hc u₀ u₁ (nerveEquiv.symm j)) (ε.app j) := fun j =>
    sends_component u₀ u₁ hε' j
  have sq := isPushout_classes (U.proj ≫ animatedAlgebras.piZero k) Hc u₀ u₁ θ
    (isPushout_componentAlgebras pr hY hU e hex huniq θ u₀ u₁ hc hε') (hs singleton)
    (sends_componentAlgebras_map LU θ) ((sends_componentAlgebras_map LY θ).map pr) (hs T)
  refine (hb T).2 (bijective_map_app_of_isPushout (U.proj ≫ animatedAlgebras.piZero k) hU
    (componentClassTransformation Hc u₀ u₁)
    (componentClassTransformation (H ≫ Prestack.Hom.points pr) k₀ k₁) g ?_ θ sq
    ((hb singleton).1 hpt) (hg _) (hg _) (hker θ))
  exact ((congrArg (· ≫ _) hc).trans
    (congrArg (homMk e.toTruncated ≫ ·) (congrArg (fun c => homMk c.toTruncated) (hcomp _)))).trans
      he

omit [Quasicategory Y.points] in
/-- An edge of dg points is bijective on homology in degree zero exactly when it is so on rings. -/
theorem bijective_zeroHomologyMap_iff_of_dgPoints [CharZero k]
    {a b : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge a b)
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    (h : (Prestack.dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge) :
    Function.Bijective (CommDGAlgCat.zeroHomologyMap φ) ↔
      Function.Bijective ((indexFunctor (Y.proj ≫ animatedAlgebras.piZero k)).map
        (homMk (e.map ((Prestack.dgPoints Y).ι ≫ fst _ _)).toTruncated)).hom := by
  have ha : (Prestack.dgPoints.algebra Y).app _ a = algebraVertex R := by
    rw [← e.src_eq, δ_naturality_apply, h, (algebraEdge φ).src_eq]
  have hb : (Prestack.dgPoints.algebra Y).app _ b = algebraVertex S := by
    rw [← e.tgt_eq, δ_naturality_apply, h, (algebraEdge φ).tgt_eq]
  exact (bijective_indexFunctor_map_iff Y.proj (e.map ((Prestack.dgPoints Y).ι ≫ fst _ _)) φ
    (a.2.trans (congrArg ((toAnimated k).app _) ha))
    (b.2.trans (congrArg ((toAnimated k).app _) hb))
    (e.edge.2.trans (congrArg ((toAnimated k).app _) h))).symm

variable {L y : nerve SmallIndex.{u} ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}

omit [Quasicategory Y.points] in
/-- **Components bijective on rings are bijective on homology in degree zero.** -/
theorem bijective_zeroHomologyMap_component_of_levels [CharZero k]
    (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ (Prestack.dgPoints Y : SSet.{u + 1}))
    (h₀ : ι₀ ≫ H = L) (h₁ : ι₁ ≫ H = y)
    (hH : ∀ T : SmallIndex.{u}, Function.Bijective
      ((indexFunctor (Y.proj ≫ animatedAlgebras.piZero k)).map
        (homMk ((component H h₀ h₁ (nerveEquiv.symm T)).map
          ((Prestack.dgPoints Y).ι ≫ fst _ _)).toTruncated)).hom)
    (j : (nerve SmallIndex.{u}) _⦋0⦌) {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ S.1) (hφ : (algebraEdge φ).edge =
      SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ H ≫ Prestack.dgPoints.algebra Y)) :
    Function.Bijective (CommDGAlgCat.zeroHomologyMap φ) := by
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective j
  refine (bijective_zeroHomologyMap_iff_of_dgPoints (component H h₀ h₁ (nerveEquiv.symm T)) φ ?_).2
    (hH T)
  rw [hφ, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

end DerivedGeometry.SupportConditions
