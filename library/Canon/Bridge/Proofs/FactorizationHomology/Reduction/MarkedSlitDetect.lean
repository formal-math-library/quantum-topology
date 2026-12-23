/-
Transformations on the standard overlap are determined at the discs in the slit.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Postcompose
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSlitShift

/-!
# Detection at the discs in the slit

Where the cocone at the punctured plane determines the ring glued to either argument of a
bifunctor, two transformations between the composites on an overlap with that bifunctor are equal
once they agree at the elements whose middle pick is a disc in one slit.

* `FactorizationHomology.Bridge.RingGood.natTrans_ext`: the detection on an overlap whose three
  picks stand for triples.
* `natTrans_ext_slitElement`: at the standard overlap.
-/

universe uT w' w vC uC

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

/-- Transformations equal at an object are equal at an isomorphic one. -/
theorem app_eq_of_obj_iso {J : Type*} [Category J] {T : Type*} [Category T] {L R : J ⥤ T}
    {a b : L ⟶ R} {x y : J} (i : x ≅ y) (e : a.app y = b.app y) : a.app x = b.app x := by
  rw [← cancel_mono (R.map i.hom), ← a.naturality, ← b.naturality, e]

section Generic

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P} {G : RingOverlap F}
  (π : F.Pairing G.besideOut G.right₀ G.three)

/-- The triples with given outer picks. -/
abbrev ringSection (P₀ : F.obj G.left₀) (m : F.obj G.right₀) : F.obj G.ring ⥤ F.obj G.three :=
  ((Functor.const _).obj P₀).prod' (𝟭 _) ⋙ G.pairOut.value ⋙
    (𝟭 _).prod' ((Functor.const _).obj m) ⋙ π.value

variable {π} (h₁ : π.fst = G.toOut) (h₂ : π.snd = G.pickRight)

include h₁ h₂ in
/-- An element with picks is the triple of them. -/
theorem nonempty_iso_ringSection {o : F.obj G.three} {P₀ : F.obj G.left₀} {z : F.obj G.ring}
    {m : F.obj G.right₀} (n₀ : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.left₀, P₀⟩)
    (nR : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.ring, z⟩)
    (nM : (⟨G.three, o⟩ : F.Elements) ⟶ ⟨G.right₀, m⟩) [IsIso (Hom.fibre n₀)]
    [IsIso (Hom.fibre nR)] [IsIso (Hom.fibre nM)] (h₀ : Hom.base n₀ = G.pickLeft)
    (hR : Hom.base nR = G.pickRing) (hM : Hom.base nM = G.pickRight) :
    Nonempty (o ≅ (ringSection π P₀ m).obj z) := by
  let c := G.pairOut.toPair P₀ z n₀ nR G.toOut (G.toOut_fst.trans h₀.symm)
    (G.toOut_snd.trans hR.symm)
  let j := π.toPair (G.pairOut.value.obj (P₀, z)) m c nM (𝟙 G.three.1)
    ((Category.id_comp _).trans h₁) ((Category.id_comp _).trans (h₂.trans hM.symm))
  have : IsIso (Hom.fibre c) := G.pairOut.isIso_toPair _ _ _ _ _ _ _
  have hj : IsIso (Hom.fibre j) := π.isIso_toPair _ _ _ _ _ _ _
  exact ⟨((F.mapId G.three).app o).symm ≪≫ @asIso _ _ _ _ (Hom.fibre j) hj⟩

variable {T : Type uT} [Category.{w} T] {B : F.obj G.left₀ ⥤ F.obj G.right₀ ⥤ T}

include h₁ h₂ in
/-- On triples with given outer picks the first composite is the ring glued to the second
argument, and the second composite the ring glued to the first. -/
theorem nonempty_ringSection_iso (P₀ : F.obj G.left₀) (m : F.obj G.right₀) :
    Nonempty (ringSection π P₀ m ⋙ F.app G.left ⋙ G.bothValue B ≅
        (G.intoRing B).obj (P₀, m)) ∧
      Nonempty (ringSection π P₀ m ⋙ F.app G.right ⋙ G.bothValue B ≅
        (G.outRing B).obj (P₀, m)) := by
  let n₀ (z : F.obj G.ring) : (⟨G.three, (ringSection π P₀ m).obj z⟩ : F.Elements) ⟶
      ⟨G.left₀, P₀⟩ := π.proj₁ (G.pairOut.value.obj (P₀, z)) m ≫ G.pairOut.proj₁ P₀ z
  let nR (z : F.obj G.ring) : (⟨G.three, (ringSection π P₀ m).obj z⟩ : F.Elements) ⟶
      ⟨G.ring, z⟩ := π.proj₁ (G.pairOut.value.obj (P₀, z)) m ≫ G.pairOut.proj₂ P₀ z
  let nM (z : F.obj G.ring) : (⟨G.three, (ringSection π P₀ m).obj z⟩ : F.Elements) ⟶
      ⟨G.right₀, m⟩ := π.proj₂ (G.pairOut.value.obj (P₀, z)) m
  have h₀ : ∀ z, Hom.base (n₀ z) = G.pickLeft := fun z =>
    (congrArg (· ≫ G.pairOut.fst) h₁).trans G.toOut_fst
  have hR : ∀ z, Hom.base (nR z) = G.pickRing := fun z =>
    (congrArg (· ≫ G.pairOut.snd) h₁).trans G.toOut_snd
  have hM : ∀ z, Hom.base (nM z) = G.pickRight := fun _ => h₂
  have (z : F.obj G.ring) : IsIso (Hom.fibre (n₀ z)) :=
    isIso_comp_of _ _ (π.isIso_proj₁ _ _) (G.pairOut.isIso_proj₁ _ _)
  have (z : F.obj G.ring) : IsIso (Hom.fibre (nR z)) :=
    isIso_comp_of _ _ (π.isIso_proj₁ _ _) (G.pairOut.isIso_proj₂ _ _)
  have (z : F.obj G.ring) : IsIso (Hom.fibre (nM z)) := π.isIso_proj₂ _ _
  have hl : ∀ {z z' : F.obj G.ring} (g : z ⟶ z'),
      n₀ z ≫ lift (𝟙 P₀) = lift ((ringSection π P₀ m).map g) ≫ n₀ z' ∧
        nR z ≫ lift g = lift ((ringSection π P₀ m).map g) ≫ nR z' ∧
          nM z ≫ lift (𝟙 m) = lift ((ringSection π P₀ m).map g) ≫ nM z' := fun {z z'} g => by
    let t : G.pairOut.value.obj (P₀, z) ⟶ G.pairOut.value.obj (P₀, z') :=
      G.pairOut.value.map (show (P₀, z) ⟶ (P₀, z') from (𝟙 P₀, g))
    refine ⟨?_, ?_, (π.liftMap_proj₂ t (𝟙 m)).symm⟩
    · exact ((π.liftMap_proj₁_assoc t (𝟙 m) _).trans (((congrArg (_ ≫ ·)
        (G.pairOut.liftMap_proj₁ (𝟙 P₀) g))).trans (Category.assoc _ _ _).symm)).symm
    · exact ((π.liftMap_proj₁_assoc t (𝟙 m) _).trans (((congrArg (_ ≫ ·)
        (G.pairOut.liftMap_proj₂ (𝟙 P₀) g))).trans (Category.assoc _ _ _).symm)).symm
  refine ⟨⟨NatIso.ofComponents (fun z => (Functor.uncurry.obj B).mapIso
      (G.leftPicks _ (n₀ z) (nR z) (nM z) (h₀ z) (hR z) (hM z))) fun {z z'} g => ?_⟩,
    ⟨NatIso.ofComponents (fun z => (Functor.uncurry.obj B).mapIso
      (G.rightPicks _ (n₀ z) (nR z) (nM z) (h₀ z) (hR z) (hM z))) fun {z z'} g => ?_⟩⟩
  · have e := congrArg (Functor.uncurry.obj B).map
      (G.leftPicks_natural ((ringSection π P₀ m).map g) (h₀ z) (hR z) (hM z) (h₀ z') (hR z')
        (hM z') (hl g).1 (hl g).2.1 (hl g).2.2)
    rw [Functor.map_comp, Functor.map_comp] at e
    refine e.trans (congrArg (_ ≫ ·) ?_)
    simp [RingOverlap.intoRing]
  · have e := congrArg (Functor.uncurry.obj B).map
      (G.rightPicks_natural ((ringSection π P₀ m).map g) (h₀ z) (hR z) (hM z) (h₀ z') (hR z')
        (hM z') (hl g).1 (hl g).2.1 (hl g).2.2)
    rw [Functor.map_comp, Functor.map_comp] at e
    refine e.trans (congrArg (_ ≫ ·) ?_)
    simp [RingOverlap.outRing]

variable {F' : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false)
    (Surface.continuous_comp false) (Surface.IsDiskUnion false)}
  {c : F'.PathCocone puncturedPlane.{w + 1} (F.obj G.ring)}

include h₁ h₂ in
/-- **Detection on an overlap**: transformations equal where the middle pick is a disc in one
slit are equal. -/
theorem RingGood.natTrans_ext (hgood : RingGood B c)
    {a b : F.app G.left ⋙ G.bothValue B ⟶ F.app G.right ⋙ G.bothValue B}
    (hab : ∀ P₀ x m, a.app ((ringSection π P₀ m).obj
        ((c.cocone.leg planeDisks (slitHom 0)).obj x)) =
      b.app ((ringSection π P₀ m).obj ((c.cocone.leg planeDisks (slitHom 0)).obj x))) :
    a = b := by
  refine NatTrans.ext (funext fun o => ?_)
  let P₀ := (F.app G.pickLeft).obj o
  let m := (F.app G.pickRight).obj o
  obtain ⟨i⟩ := nonempty_iso_ringSection h₁ h₂ (carry G.pickLeft o) (carry G.pickRing o)
    (carry G.pickRight o) rfl rfl rfl
  refine app_eq_of_obj_iso i ?_
  obtain ⟨⟨iL⟩, ⟨iR⟩⟩ := nonempty_ringSection_iso (B := B) h₁ h₂ P₀ m
  let ta := iL.inv ≫ Functor.whiskerLeft (ringSection π P₀ m) a ≫ iR.hom
  let tb := iL.inv ≫ Functor.whiskerLeft (ringSection π P₀ m) b ≫ iR.hom
  have hm : c.postcompNat ta = c.postcompNat tb :=
    hom_ext_of_slit (NatTrans.ext (funext fun x =>
      congrArg (fun t => iL.inv.app _ ≫ t ≫ iR.hom.app _) (hab P₀ x m)))
  have ht : ta = tb := (hgood.determines _ _ (hgood.into (P₀, m)) (hgood.out (P₀, m))
    (c.postcompNat ta).hom).unique (fun _ _ _ => rfl) fun D f x => by
      rw [hm]
      rfl
  exact (cancel_mono _).1 ((cancel_epi _).1
    (NatTrans.congr_app ht ((F.app G.pickRing).obj o)))

end Generic

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {T : Type uT} [Category.{w} T]
  {B : (markedReading 𝔾).obj (markedOverlap h hG hr).left₀ ⥤
    (markedReading 𝔾).obj (markedOverlap h hG hr).right₀ ⥤ T}

/-- **At the standard overlap**: transformations equal at every disc in the slit between the
members are equal. -/
theorem natTrans_ext_slitElement
    (hgood : RingGood (G := markedOverlap h hG hr) B (ringCocone 𝔾))
    {a b : (markedReading 𝔾).app (markedOverlap h hG hr).left ⋙
        (markedOverlap h hG hr).bothValue B ⟶
      (markedReading 𝔾).app (markedOverlap h hG hr).right ⋙ (markedOverlap h hG hr).bothValue B}
    (hab : ∀ P₀ x m,
      a.app (slitElement h hG hr P₀ x m) = b.app (slitElement h hG hr P₀ x m)) : a = b := by
  let π := triplePairing h hG (unmarked S') (unmarked puncturedPlane) markedPlane
  refine RingGood.natTrans_ext (π := π) rfl rfl hgood fun P₀ x m => ?_
  let G := markedOverlap h hG hr
  let M := markedMuSite hr h hG planesBraidPath
  let l := slitCarry h hG hr P₀ x m
  let n₀ : (⟨G.three, slitElement h hG hr P₀ x m⟩ : (markedReading 𝔾).Elements) ⟶
      ⟨G.left₀, P₀⟩ :=
    fac l (M.outPart P₀ x m ≫ (punctureSite h hG hr).pair.proj₁ P₀ x) G.pickLeft
      (slit_pickLeft h hG hr P₀ x m)
  let nR : (⟨G.three, slitElement h hG hr P₀ x m⟩ : (markedReading 𝔾).Elements) ⟶
      ⟨G.ring, ((ringCocone 𝔾).cocone.leg planeDisks (slitHom.{w + 1} 0)).obj x⟩ :=
    fac l (M.outPart P₀ x m ≫ (punctureSite h hG hr).pair.proj₂ P₀ x ≫
    carry (F := markedReading 𝔾) (X := ⟨markedOne MarkedPointSurface.plane, trivial⟩)
      (Y := ⟨markedOne (unmarked puncturedPlane), trivial⟩)
      (unmarkedOne.map (slitHom.{w + 1} 0)) x) G.pickRing (slit_pickRing h hG hr P₀ x m)
  let nM : (⟨G.three, slitElement h hG hr P₀ x m⟩ : (markedReading 𝔾).Elements) ⟶
      ⟨G.right₀, m⟩ := fac l (M.split.proj₂ _ m) G.pickRight (slit_pickRight h hG hr P₀ x m)
  have : IsIso (Hom.fibre l) := isIso_carry _ _
  have h₁ : IsIso (Hom.fibre (M.outPart P₀ x m)) := M.split.isIso_proj₁ _ _
  have : IsIso (Hom.fibre n₀) := isIso_fac_of _ _ _ _
    (isIso_comp_of _ _ h₁ ((punctureSite h hG hr).pair.isIso_proj₁ _ _))
  have : IsIso (Hom.fibre nR) := isIso_fac_of _ _ _ _
    (isIso_comp_of _ _ h₁ (isIso_comp_of _ _ ((punctureSite h hG hr).pair.isIso_proj₂ _ _)
      (isIso_carry _ _)))
  have : IsIso (Hom.fibre nM) := isIso_fac_of _ _ _ _ (M.split.isIso_proj₂ _ _)
  obtain ⟨i⟩ := nonempty_iso_ringSection (π := π) rfl rfl n₀ nR nM rfl rfl rfl
  exact app_eq_of_obj_iso i.symm (hab P₀ x m)

end FactorizationHomology.Bridge

end
