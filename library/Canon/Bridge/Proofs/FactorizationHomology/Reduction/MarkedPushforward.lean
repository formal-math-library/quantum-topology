/-
The marked surface glued at the distinguished object is the pushforward from the marked plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMu
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSiteModel
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureLift
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GapMaps
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarMorphisms
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedIntoMap
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedCocone
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.LiftedTensor

/-!
# Gluing at the distinguished object

The distinguished object of a punctured surface is the image of no surface, so gluing it to an
object of the marked plane is the functor of the marked plane alone, shrunk towards its origin,
which is isotopic to the chart.

* `DiskFunctor.Pairing.nonempty_along_iso`: gluing the image of a point is composing.
* `glueMuPushPath`: the shrunk marked plane moves to the chart.
* `nonempty_emptyTo_iso`: the distinguished object as the image of no surface.
* `nonempty_glueMu_pushforward`: gluing it to the marked plane is the pushforward.
-/

universe w

open CategoryTheory Limits MonoidalCategory Topology InfinityCat InfinityCat.OperadicNerve
open PrTensor PrTensor.PrOp.Fam

open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskFunctor

universe v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}

/-- Gluing the image of a point is composing with the inclusion of the second member. -/
theorem Pairing.nonempty_along_iso {X Y Z V W : {D : C // P D}} (π : F.Pairing X Y Z)
    (u : W.1 ⟶ X.1) (t : Y.1 ⟶ W.1) (s : Y.1 ⟶ Z.1) (hs₁ : s ≫ π.fst = t ≫ u)
    (hs₂ : s ≫ π.snd = 𝟙 Y.1) (hW : ∀ p q : F.obj W, Nonempty (p ≅ q))
    (hW' : ∀ p q : F.obj W, Subsingleton (p ⟶ q)) (g : Z.1 ⟶ V.1) (p : F.obj W) :
    Nonempty ((π.along g).obj ((F.app u).obj p) ≅ F.app (s ≫ g)) := by
  let c : F.app t ≅ (Functor.const _).obj p :=
    NatIso.ofComponents (fun y => (hW _ p).some) fun _ => Subsingleton.elim _ _
  let e₁ : F.app s ⋙ F.app π.fst ≅ (Functor.const _).obj ((F.app u).obj p) :=
    (F.mapComp s π.fst _ hs₁).symm ≪≫ F.mapComp t u _ rfl ≪≫ Functor.isoWhiskerRight c _ ≪≫
      Functor.constComp _ _ _
  let e₂ : F.app s ⋙ F.app π.snd ≅ 𝟭 _ := (F.mapComp s π.snd _ hs₂).symm ≪≫ F.mapId Y
  let K := (F.app π.fst).prod' (F.app π.snd)
  let κ (z : F.obj Z) : π.value.obj (K.obj z) ≅ z := (K.asEquivalence.unitIso.app z).symm
  have hκ {z z' : F.obj Z} (f : z ⟶ z') : π.value.map (K.map f) ≫ (κ z').hom = (κ z).hom ≫ f :=
    K.asEquivalence.unitIso.inv.naturality f
  let l (y : F.obj Y) : K.obj ((F.app s).obj y) ≅ ((F.app u).obj p, y) :=
    Iso.prod (e₁.app y) (e₂.app y)
  let v (y : F.obj Y) : π.value.obj ((F.app u).obj p, y) ≅ (F.app s).obj y :=
    π.value.mapIso (l y).symm ≪≫ κ _
  have hv {y y' : F.obj Y} (f : y ⟶ y') :
      π.value.map (show ((F.app u).obj p, y) ⟶ ((F.app u).obj p, y') from (𝟙 _, f)) ≫ (v y').hom =
        (v y).hom ≫ (F.app s).map f := by
    have h : (show ((F.app u).obj p, y) ⟶ ((F.app u).obj p, y') from (𝟙 _, f)) ≫ (l y').inv =
        (l y).inv ≫ K.map ((F.app s).map f) :=
      Prod.ext (e₁.inv.naturality f) (e₂.inv.naturality f)
    change _ ≫ π.value.map (l y').inv ≫ (κ _).hom = (π.value.map (l y).inv ≫ (κ _).hom) ≫ _
    rw [Category.assoc, ← hκ, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h]
  let b : (π.along g).obj ((F.app u).obj p) ≅ F.app s ⋙ F.app g :=
    NatIso.ofComponents (fun y => (F.app g).mapIso (v y)) fun f =>
      ((F.app g).map_comp _ _).symm.trans ((congrArg (F.app g).map (hv f)).trans
        ((F.app g).map_comp _ _))
  exact ⟨b ≪≫ (F.mapComp s g _ rfl).symm⟩

/-- The functors of isotopic morphisms agree. -/
theorem nonempty_iso_of_path {X Y : {D : C // P D}} {f g : X.1 ⟶ Y.1} (γ : Path f g) :
    Nonempty (F.app f ≅ F.app g) :=
  ⟨(F.map X Y).mapIso (asIso (X := (⟨f⟩ : FundamentalGroupoid (X.1 ⟶ Y.1))) (Y := ⟨g⟩)
    (Path.Homotopic.Quotient.mk γ))⟩

end DiskFunctor

open MarkedPointSurface DiskFunctor FactorizationHomology.Surface Set IncreasingMap

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The marked plane beside a punctured surface without points. -/
abbrev beforeMarkedPlane (S' : Surface.{w + 1} false) :
    markedOne markedPlane ⟶ markedPair (unmarked S') markedPlane :=
  addEmpty markedPlane S' ≫ crossHom markedPlane (unmarked S')

theorem hits_muInner (g : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false)
    (hg0 : Hom.toContinuousMap g (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0) :
    ∀ q ∈ (ofChart e).marks, q ∈ range (MarkedPointSurface.forget.map (muInner e g hg0)) :=
  fun _ hq => ⟨ModelDisk.ofPlane 0, ((forget_map_comp_apply g e (ModelDisk.ofPlane 0)).trans
    (congrArg ((Surface.forget false).map e) hg0)).trans (Finset.mem_singleton.1 hq).symm⟩

/-- A marked plane embedded in the surface by an embedding fixing the origin. -/
abbrev muPush (e : Surface.plane.{w + 1} false ⟶ S)
    (g : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false)
    (hg0 : Hom.toContinuousMap g (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0) :
    markedOne markedPlane ⟶ markedOne (ofChart e) :=
  coveredSingle.map (X := ⟨markedPlane⟩) (Y := ⟨ofChart e⟩)
    ⟨muInner e g hg0, hits_muInner g hg0⟩

theorem beforeMarkedPlane_glueMu :
    beforeMarkedPlane S' ≫ glueMu hr =
      muPush e (planeRadial innerRadial extendsToOrigin_innerRadial)
        (toContinuousMap_planeRadial_zero _) :=
  markedHom_ext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact comp_apply_inr _ _ (comp_apply_inr _ _ rfl rfl (Category.id_comp _)) rfl
      (Category.id_comp _)

/-- The shrunk marked plane moves to the chart. -/
def glueMuPushPath : Path (beforeMarkedPlane S' ≫ glueMu hr) (chartMorphism e) where
  toFun t := muPush e (planeRadial (IncreasingMap.mix t innerRadial IncreasingMap.id)
    (extendsToOrigin_innerRadial.mix extendsToOrigin_id t)) (toContinuousMap_planeRadial_zero _)
  continuous_toFun := (continuous_coveredSingle_map _ _).comp (continuous_induced_rng.2
    (((Surface.continuous_comp false _ _ _).comp ((continuous_planeRadial_mix _ continuous_id _ _
      extendsToOrigin_innerRadial extendsToOrigin_id).prodMk continuous_const)).subtype_mk _))
  source' := by
    rw [beforeMarkedPlane_glueMu]
    simp only [IncreasingMap.mix_zero]
  target' := by
    refine markedHom_ext fun i => ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact singleInr_congr ((congrArg (· ≫ e) (by
      simp only [IncreasingMap.mix_one]
      exact planeRadial_id)).trans (Category.id_comp e))

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)

include h in
/-- Objects at a family of no surface are isomorphic. -/
theorem nonempty_iso_noMembers {X : {_X : coveringClass.{w + 1}.Wide // True}}
    (hX : X.1.fam.1 = 0) (p q : (markedReading 𝔾).obj X) : Nonempty (p ≅ q) :=
  ⟨Pi.isoMk fun i => (Fin.cast ((card_markedData h X).trans hX) i).elim0⟩

include h in
/-- Morphisms between objects at a family of no surface are equal. -/
theorem subsingleton_hom_noMembers {X : {_X : coveringClass.{w + 1}.Wide // True}}
    (hX : X.1.fam.1 = 0) (p q : (markedReading 𝔾).obj X) : Subsingleton (p ⟶ q) :=
  ⟨fun _ _ => funext fun i => (Fin.cast ((card_markedData h X).trans hX) i).elim0⟩

variable [BoundarylessManifold S.corners S] [BoundarylessManifold S'.corners S'] {M₀ : Type}
  [TopologicalSpace M₀] [T2Space M₀] {hS₀ : S ≃ₜ M₀} {c : Surface.plane.{w + 1} false ⟶ S'}
  {hc : Surface.IsPlaneBesidePuncture e j c}
  {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [Canon.BalancedBraided A.carrier] {D : Pr.{w, w, w + 1} k}
  {eD : readObj (markedData 𝔾) ⟨markedOne (unmarked S'), trivial⟩ = single D}
  {K : PlaneCoordinates (unmarkedPart 𝔾) A.carrier} {O : PlaneMultiplication K}
  {ν : Canon.DiscCocone k A.carrier (asPresentable D).carrier
    (Puncture.punctured (chartDisc hS₀ e))}

include h in
/-- The distinguished object is the image of no surface. -/
theorem nonempty_emptyTo_iso
    (κ : DiscSystem.Comparison
      (O.surfaceOps (singleEquiv eD : D.carrier ≌
          (unmarkedPart 𝔾).obj ⟨Mfld2Op.single S', trivial⟩)
        (smoothModel S' K.mem))
      (⟨ν.relabel, ν.fuse, ν.unit⟩ : DiscSystem.Ops (S := DiscSystem.disc
        (Puncture.punctured (chartDisc hS₀ e))) ν.value)
      (Puncture.copyMap hS₀ hc) (𝟭 _))
    {P : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩}
    (iP : (oneEval eD).obj P ≅ ν.distinguished) :
    Nonempty (P ≅ ((markedReading 𝔾).app (X := ⟨noMembers, trivial⟩)
      (Y := ⟨markedOne (unmarked S'), trivial⟩) (emptyTo S')).obj (noMembersPoint h)) := by
  let y₀ : TamePlanes S' 0 := ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  let W : {_X : coveringClass.{w + 1}.Wide // True} :=
    ⟨unmarkedFamilies.obj (Disk2Op.planes 0), trivial⟩
  let u : W.1 ⟶ markedOne (unmarked S') :=
    unmarkedFamilies.map ((smoothModel S' K.mem).map 0 y₀)
  have hu : dropMembers W.1 ≫ emptyTo S' = u := markedHom_ext fun i => i.elim0
  have := isEquivalence_oneEval eD
  let i₁ : (oneEval eD).obj P ≅ (O.surfaceValue (singleEquiv eD : D.carrier ≌
      (unmarkedPart 𝔾).obj ⟨Mfld2Op.single S', trivial⟩) (smoothModel S' K.mem)).obj y₀
        Fin.elim0 :=
    iP ≪≫ (DiscSystem.JoinLift.LiftedIso.valueIso ν κ y₀ Fin.elim0
      (Canon.DiscEmbeddings.ext fun i => i.elim0)).symm
  let i₂ : P ≅ ((markedReading 𝔾).app u).obj ((K.mult 0).obj Fin.elim0) :=
    (oneEval eD).preimageIso (i₁ ≪≫ eqToIso
      (congrArg (·.obj (((markedReading 𝔾).app u).obj ((K.mult 0).obj Fin.elim0)))
        (singleEquiv_inverse eD)))
  obtain ⟨r⟩ := nonempty_iso_noMembers h (X := ⟨noMembers, trivial⟩) rfl
    (((markedReading 𝔾).app (X := W) (Y := ⟨noMembers, trivial⟩) (dropMembers W.1)).obj
      ((K.mult 0).obj Fin.elim0)) (noMembersPoint h)
  let x₀ : (markedReading 𝔾).obj W := (K.mult 0).obj Fin.elim0
  let i₃ := ((markedReading 𝔾).mapComp (D := W) (D' := ⟨noMembers, trivial⟩)
      (D'' := ⟨markedOne (unmarked S'), trivial⟩) (dropMembers W.1) (emptyTo S') u hu).app x₀
  let i₄ := ((markedReading 𝔾).app (X := ⟨noMembers, trivial⟩)
    (Y := ⟨markedOne (unmarked S'), trivial⟩) (emptyTo S')).mapIso r
  exact ⟨(i₂.trans i₃).trans i₄⟩

variable {M DS : Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier M.carrier]
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}

omit [BoundarylessManifold S.corners S] [BoundarylessManifold S'.corners S']
  [Canon.BalancedBraided A.carrier] in
/-- Gluing the distinguished object to the marked plane is the pushforward. -/
theorem nonempty_glueMu_pushforward (hM : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E)
    {i : M.carrier ⥤ DS.carrier} (hi : IsPointPushforward 𝔾 e M DS i)
    (eT : readObj (markedData 𝔾) ⟨markedOne (ofChart e), trivial⟩ = single DS) :
    Nonempty (pointIn hM ⋙ ((pairPairing h hG (unmarked S') markedPlane).along
      (V := ⟨markedOne (ofChart e), trivial⟩) (glueMu hr)).obj
        (((markedReading 𝔾).app (X := ⟨noMembers, trivial⟩)
          (Y := ⟨markedOne (unmarked S'), trivial⟩) (emptyTo S')).obj (noMembersPoint h)) ⋙
        oneEval eT ≅ i) := by
  obtain ⟨a⟩ := (pairPairing h hG (unmarked S') markedPlane).nonempty_along_iso
    (V := ⟨markedOne (ofChart e), trivial⟩) (W := ⟨noMembers, trivial⟩) (emptyTo S')
    (dropMembers (markedOne markedPlane)) (beforeMarkedPlane S')
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (crossHom_inertTo_zero _ _)).trans
      (addEmpty_inertTo_one _ _)))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (crossHom_inertTo_one _ _)).trans
      (addEmpty_inertTo_zero _ _)))
    (nonempty_iso_noMembers h rfl) (subsingleton_hom_noMembers h rfl) (glueMu hr)
    (noMembersPoint h)
  obtain ⟨b⟩ := nonempty_iso_of_path (F := markedReading 𝔾)
    (X := ⟨markedOne markedPlane, trivial⟩) (Y := ⟨markedOne (ofChart e), trivial⟩)
    (glueMuPushPath hr)
  obtain ⟨hi', he⟩ := arr_markedData_chart hi
  have hr' : pointIn hM = oneIncl (readObj_markedPlane hM) :=
    eq_of_heq (singleIn_totalCast_heq_oneIncl (readObj_markedPlane hM) (readObj_markedPlane hM))
  refine ⟨Functor.isoWhiskerLeft (pointIn hM) (Functor.isoWhiskerRight (a ≪≫ b) (oneEval eT)) ≪≫
    eqToIso ?_⟩
  rw [hr']
  exact memb_of_heq (readObj_markedPlane hM) eT
    (by simp only [Arr.mk.injEq] at he; exact he.2.2)

end FactorizationHomology.Bridge

end
