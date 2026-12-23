/-
At a disc in the slit, an identification on the overlap is the conjugated interchange exactly where
the shift of the glued sites is the given shift.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSlitCompare
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSlitPaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTheta
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MovedShift
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.OverlapShift

/-!
# The identification at a disc in the slit

A functor on the marked surface glued agrees with the bifunctor of a shift at the two glued
members. At a disc in the slit between them the identification of the shift is the interchange of
the two sides, conjugated, exactly where the agreement carries the shift of the two sites to the
shift.

* `FactorizationHomology.Bridge.slitElement`: the disc in the slit between the members.
* `theta_slit_eq_throughHom_iff`: the criterion.
-/

universe uT w vC uC v u vE uE

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

section Abstract

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}
  {X Y Z V : {D : C // P D}} (π : F.Pairing X Y Z)

/-- Pairs glued after morphisms with the same parts agree. -/
theorem comp_toPair_toAlong {W W₁ W₂ : F.Elements} (l : W ⟶ W₁) (q : W ⟶ W₂) {x : F.obj X}
    {y : F.obj Y} (c₁ : W₁ ⟶ ⟨X, x⟩) (c₂ : W₁ ⟶ ⟨Y, y⟩) (f : W₁.base.1 ⟶ Z.1) (h₁ h₂)
    (d₁ : W₂ ⟶ ⟨X, x⟩) (d₂ : W₂ ⟶ ⟨Y, y⟩) (f' : W₂.base.1 ⟶ Z.1) (h₁' h₂') (a : Z.1 ⟶ V.1)
    (e₁ : l ≫ c₁ = q ≫ d₁) (e₂ : l ≫ c₂ = q ≫ d₂) :
    l ≫ π.toPair x y c₁ c₂ f h₁ h₂ ≫ π.toAlong x y a =
      q ≫ π.toPair x y d₁ d₂ f' h₁' h₂' ≫ π.toAlong x y a := by
  rw [← Category.assoc, ← Category.assoc q]
  refine congrArg (· ≫ _) ((π.isPairing x y).hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, π.toPair_proj₁, π.toPair_proj₁, e₁]
  · rw [Category.assoc, Category.assoc, π.toPair_proj₂, π.toPair_proj₂, e₂]

/-- A morphism to an image has an invertible fibre. -/
theorem isIso_carry (a : X.1 ⟶ Y.1) (x : F.obj X) :
    IsIso (Hom.fibre (carry (X := X) (Y := Y) a x)) :=
  inferInstanceAs (IsIso (𝟙 _))

/-- Composites of morphisms with invertible fibres. -/
theorem isIso_comp_of {U U' U'' : F.Elements} (f : U ⟶ U') (g : U' ⟶ U'')
    (hf : IsIso (Hom.fibre f)) (hg : IsIso (Hom.fibre g)) : IsIso (Hom.fibre (f ≫ g)) :=
  isIso_fibre_comp' f g

/-- Factors of morphisms with invertible fibres. -/
theorem isIso_fac_of {W W' U : F.Elements} (m : W ⟶ W') [IsIso (Hom.fibre m)] (n : W ⟶ U)
    (g : W'.base.1 ⟶ U.base.1) (h : Hom.base m ≫ g = Hom.base n)
    (hn : IsIso (Hom.fibre n)) : IsIso (Hom.fibre (fac m n g h)) :=
  IsIso.comp_isIso' (Functor.map_isIso (F.app g) (inv (Hom.fibre m))) (IsIso.comp_isIso'
    ((F.mapComp (Hom.base m) g _ h).app W.fibre).isIso_inv hn)

/-- Pairs of isomorphisms as morphisms of elements. -/
theorem isIso_liftMap {x x' : F.obj X} {y y' : F.obj Y} (f : x ≅ x') (g : y ≅ y') :
    IsIso (Hom.fibre (π.liftMap f.hom g.hom)) :=
  IsIso.comp_isIso' ((F.mapId Z).app _).isIso_hom (π.value.mapIso (Iso.prod f g)).isIso_hom

variable {E : Type uE} [Category.{vE} E]

/-- Both sides of the criterion, changed along maps of the parts. -/
theorem slit_chain {A : Type u} [Category.{v} A] (Ψ : A ⥤ E) {a a₀ b b₀ : A} {i : a₀ ≅ a}
    {o : b₀ ≅ b} {p : a ⟶ b} {s : a₀ ⟶ b₀} (hp : i.hom ≫ p = s ≫ o.hom) {A' A₀ B' B₀ : E}
    {eA : Ψ.obj a ≅ A'} {eA₀ : Ψ.obj a₀ ≅ A₀} {eB : Ψ.obj b ≅ B'} {eB₀ : Ψ.obj b₀ ≅ B₀}
    {iE : A₀ ≅ A'} {oE : B₀ ≅ B'} (hA : Ψ.map i.hom ≫ eA.hom = eA₀.hom ≫ iE.hom)
    (hB : Ψ.map o.hom ≫ eB.hom = eB₀.hom ≫ oE.hom) {t : A' ⟶ B'} {t₀ : A₀ ⟶ B₀}
    (ht : t = iE.inv ≫ t₀ ≫ oE.hom) :
    Ψ.map p ≫ eB.hom = eA.hom ≫ t ↔ Ψ.map s ≫ eB₀.hom = eA₀.hom ≫ t₀ := by
  subst ht
  rw [← cancel_epi (Ψ.map i.hom), ← Functor.map_comp_assoc, hp, Functor.map_comp_assoc, hB,
    reassoc_of% hA, Iso.hom_inv_id_assoc]
  simp only [← Category.assoc]
  exact cancel_mono oE.hom

/-- A shift between two isomorphisms of the parts, regrouped. -/
theorem regroup_shift {X' Y' : Type u} [Category.{v} X'] [Category.{v} Y'] (B : X' ⥤ Y' ⥤ E)
    {P₁ q q' q'' : X'} {r m' m'' M' : Y'} {rI i : m' ≅ r} (hi : i = rI) {la : m' ≅ m''}
    {dI : m'' ≅ M'} {rO o : q' ≅ q''} (ho : o = rO) {lo : q' ≅ q} {p₂ : X'} {dO : q ≅ p₂} {n : Y'}
    {s : (B.obj P₁).obj M' ⟶ (B.obj p₂).obj n} :
    (B.obj P₁).map i.inv ≫ ((B.obj P₁).map (la ≪≫ dI).hom ≫ s ≫
        (B.map (lo ≪≫ dO).inv).app n) ≫ (B.map o.hom).app n =
      ((B.obj P₁).mapIso (la.symm ≪≫ rI)).inv ≫
        ((B.obj P₁).map dI.hom ≫ s ≫ (B.map dO.inv).app n) ≫
          ((B.mapIso (lo.symm ≪≫ rO)).app n).hom := by
  subst hi ho
  simp

end Abstract

section Agreement

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}
  {E : Type uE} [Category.{vE} E] {X Y Z M : {D : C // P D}} {fst : Z.1 ⟶ X.1} {snd : Z.1 ⟶ Y.1}
  (π : F.Pairing X Y Z) (hfst : π.fst = fst) (hsnd : π.snd = snd) {μ : Z.1 ⟶ M.1}
  {B : F.obj X ⥤ F.obj Y ⥤ E} {Ψ : F.obj M ⥤ E}
  (ξ : (F.map Z M).obj ⟨μ⟩ ⋙ Ψ ≅
    (F.app fst).prod' (F.app snd) ⋙ Functor.uncurry.obj B)

/-- The agreement is natural in the first object. -/
theorem pairAgreement_natural_left {x x' : F.obj X} (f : x ⟶ x') (y : F.obj Y) :
    Ψ.map (((π.along μ).map f).app y) ≫ (pairAgreement π hfst hsnd ξ x' y).hom =
      (pairAgreement π hfst hsnd ξ x y).hom ≫ (B.map f).app y := by
  simpa using pairAgreement_natural π hfst hsnd ξ f (𝟙 y)

/-- The agreement is natural in the second object. -/
theorem pairAgreement_natural_right (x : F.obj X) {y y' : F.obj Y} (g : y ⟶ y') :
    Ψ.map (((π.along μ).obj x).map g) ≫ (pairAgreement π hfst hsnd ξ x y').hom =
      (pairAgreement π hfst hsnd ξ x y).hom ≫ (B.obj x).map g := by
  simpa using pairAgreement_natural π hfst hsnd ξ (𝟙 x) g

end Agreement

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

section Element

variable (P₀ : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)
  (x : (markedReading 𝔾).obj ⟨markedOne MarkedPointSurface.plane, trivial⟩)
  (m : (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩)

/-- The two members and a disc, as a point. -/
abbrev slitSource : (markedReading 𝔾).Elements :=
  (markedMuSite hr h hG planesBraidPath).sourcePt P₀ x m

/-- The two members and a disc in the slit. -/
abbrev slitElement : (markedReading 𝔾).obj (markedOverlap h hG hr).three :=
  ((markedReading 𝔾).app (X := (markedMuSite hr h hG planesBraidPath).source)
    (Y := (markedOverlap h hG hr).three)
    (discBeside (unmarked S') markedPlane (slitHom.{w + 1} 0))).obj
      (slitSource h hG hr P₀ x m).fibre

/-- The inclusion of the disc into the slit. -/
abbrev slitCarry : slitSource h hG hr P₀ x m ⟶
    ⟨(markedOverlap h hG hr).three, slitElement h hG hr P₀ x m⟩ :=
  carry _ _

theorem slit_pickLeft :
    discBeside (unmarked S') markedPlane (slitHom.{w + 1} 0) ≫
        (markedOverlap h hG hr).pickLeft =
      Hom.base ((markedMuSite hr h hG planesBraidPath).outPart P₀ x m ≫
        (punctureSite h hG hr).pair.proj₁ P₀ x) :=
  (discBeside_inertTo (unmarked S') markedPlane (slitHom.{w + 1} 0)).1.trans
    (keepFirstTwo_inertTo_zero (unmarked S') MarkedPointSurface.plane markedPlane).symm

theorem slit_pickRing :
    discBeside (unmarked S') markedPlane (slitHom.{w + 1} 0) ≫
        (markedOverlap h hG hr).pickRing =
      Hom.base ((markedMuSite hr h hG planesBraidPath).outPart P₀ x m ≫
        (punctureSite h hG hr).pair.proj₂ P₀ x ≫
          carry (F := markedReading 𝔾) (X := ⟨markedOne MarkedPointSurface.plane, trivial⟩)
            (Y := ⟨markedOne (unmarked puncturedPlane), trivial⟩)
            (unmarkedOne.map (slitHom.{w + 1} 0)) x) :=
  ((discBeside_inertTo (unmarked S') markedPlane (slitHom.{w + 1} 0)).2.1.trans
    (congrArg (· ≫ _)
      (keepFirstTwo_inertTo_one (unmarked S') MarkedPointSurface.plane markedPlane).symm)).trans
        (Category.assoc _ _ _)

theorem slit_pickRight :
    discBeside (unmarked S') markedPlane (slitHom.{w + 1} 0) ≫
        (markedOverlap h hG hr).pickRight =
      Hom.base ((markedMuSite hr h hG planesBraidPath).split.proj₂
        ((punctureSite h hG hr).pair.value.obj (P₀, x)) m) :=
  (discBeside_inertTo _ _ _).2.2

end Element

variable {A : Pr.{w, w, w + 1} k}
  {hA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A}
  [Preadditive ((markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)]
  [Linear k ((markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)]
  [Preadditive ((markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩)]
  [Linear k ((markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩)]
  {T : Type uT} [Category.{w} T] [Preadditive T] [Linear k T]
  {Q : MarkedShift (punctureAttachments h hG hr hA) k T}

local instance leftPreadditive : Preadditive ((markedReading 𝔾).obj
    (markedOverlap h hG hr).left₀) :=
  inferInstanceAs (Preadditive ((markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩))

local instance leftLinear :
    Linear k ((markedReading 𝔾).obj (markedOverlap h hG hr).left₀) :=
  inferInstanceAs (Linear k ((markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩))

local instance rightPreadditive : Preadditive ((markedReading 𝔾).obj
    (markedOverlap h hG hr).right₀) :=
  inferInstanceAs (Preadditive ((markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩))

local instance rightLinear :
    Linear k ((markedReading 𝔾).obj (markedOverlap h hG hr).right₀) :=
  inferInstanceAs (Linear k ((markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩))

variable (P₀ : (markedReading 𝔾).obj ⟨markedOne (unmarked S'), trivial⟩)
  (x : (markedReading 𝔾).obj ⟨markedOne MarkedPointSurface.plane, trivial⟩)
  (m : (markedReading 𝔾).obj ⟨markedOne markedPlane, trivial⟩)

/-- The ring glued to either argument at a disc in the slit is the shift between the attachments. -/
theorem isShift_slit
    {κ : Q.intoCocone (roundAttachments h hG hr hA) ≅ Q.outCocone (roundAttachments h hG hr hA)}
    (hκ : Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) =
      Q.slitShift (roundAttachments h hG hr hA))
    {Θ : (markedOverlap h hG hr).intoRing Q.functor ≅ (markedOverlap h hG hr).outRing Q.functor}
    (hΘ : RingOverlap.RoundFilling.IsShift Q
      (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) κ Θ) :
    (Θ.app (P₀, m)).hom.app (((ringCocone 𝔾).cocone.leg planeDisks (slitHom.{w + 1} 0)).obj x) =
      ((Q.functor.obj P₀).mapIso (attachGlueIso h hG inSlitPath x m)).inv ≫
        ((Q.functor.obj P₀).map (((pointSite h hG).act.map ((discValueIso hA).hom.app x)).app m) ≫
          (Q.shift P₀ ((oneEval hA).obj x) m).hom ≫
            (Q.functor.map
              (((punctureSite h hG hr).act.map ((discValueIso hA).inv.app x)).app P₀)).app m) ≫
          ((Q.functor.mapIso (attachGlueIso h hG (outSlitPath hr) x P₀)).app m).hom := by
  have hs : MarkedShift.kappaHom κ (U := planeDisks) (slitHom 0) x P₀ m =
      (Q.slitShiftApp (roundAttachments h hG hr hA) (P₀, m) x).hom :=
    congr_app (congr_app (congrArg Iso.hom hκ) (P₀, m)) x
  refine (hΘ P₀ m planeDisks (slitHom 0) x).trans ((congrArg (fun t => _ ≫ t ≫ _) hs).trans ?_)
  exact regroup_shift Q.functor (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _))
    (la := ((legAttachIso h hG inSlitPath).app x).app m)
    (dI := (((pointSite h hG).act.mapIso ((discValueIso hA).app x))).app m)
    (lo := ((legAttachIso h hG (outSlitPath hr)).app x).app P₀)
    (dO := (((punctureSite h hG hr).act.mapIso ((discValueIso hA).app x))).app P₀)

-- The terms of the concrete overlap are large.
set_option maxHeartbeats 800000 in
/-- **The criterion at a disc in the slit.** -/
theorem theta_slit_eq_throughHom_iff
    {κ : Q.intoCocone (roundAttachments h hG hr hA) ≅ Q.outCocone (roundAttachments h hG hr hA)}
    (hκ : Functor.isoWhiskerRight κ (PathCocone.legFunctor planeDisks (slitHom 0)) =
      Q.slitShift (roundAttachments h hG hr hA))
    {Θ : (markedOverlap h hG hr).intoRing Q.functor ≅ (markedOverlap h hG hr).outRing Q.functor}
    (hΘ : RingOverlap.RoundFilling.IsShift Q
      (ringFilling h hG hr (R := roundAttachments h hG hr hA) (Iso.refl _) (Iso.refl _)) κ Θ)
    {Ψ : (markedReading 𝔾).obj ⟨markedOne (ofChart e), trivial⟩ ⥤ T}
    (ξ : ((markedReading 𝔾).map ⟨markedPair (unmarked S') markedPlane, trivial⟩
        ⟨markedOne (ofChart e), trivial⟩).obj ⟨glueMu hr⟩ ⋙ Ψ ≅
      (markedOverlap h hG hr).bothValue Q.functor) :
    ((markedOverlap h hG hr).theta Q.functor Θ).hom.app (slitElement h hG hr P₀ x m) =
        throughHom ξ ξ (Path.Homotopic.Quotient.mk (interchangePath hr).symm)
          (slitElement h hG hr P₀ x m) ↔
      Ψ.map ((markedMuSite hr h hG planesBraidPath).shift P₀ x m).hom ≫
          (pairAgreement (pairPairing h hG (unmarked S') markedPlane) rfl rfl ξ
            (((punctureSite h hG hr).act.obj x).obj P₀) m).hom =
        (pairAgreement (pairPairing h hG (unmarked S') markedPlane) rfl rfl ξ P₀
            (((pointSite h hG).act.obj x).obj m)).hom ≫
          (Q.functor.obj P₀).map (((pointSite h hG).act.map ((discValueIso hA).hom.app x)).app m) ≫
            (Q.shift P₀ ((oneEval hA).obj x) m).hom ≫
              (Q.functor.map
                (((punctureSite h hG hr).act.map ((discValueIso hA).inv.app x)).app P₀)).app m := by
  let G := markedOverlap h hG hr
  let M := markedMuSite hr h hG planesBraidPath
  let π : (markedReading 𝔾).Pairing G.left₀ G.right₀ G.both :=
    pairPairing h hG (unmarked S') markedPlane
  let W := slitSource h hG hr P₀ x m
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
  let φI := attachGlueIso h hG inSlitPath x m
  let φO := attachGlueIso h hG (outSlitPath hr) x P₀
  let z := ((ringCocone 𝔾).cocone.leg planeDisks (slitHom.{w + 1} 0)).obj x
  let nI : W ⟶ π.pt P₀ ((G.actIn.obj m).obj z) :=
    move (M.inMor P₀ x m) (slitInBeside S') ≫ π.liftMap (𝟙 P₀) φI.hom
  let nO : W ⟶ π.pt ((G.actOut.obj P₀).obj z) m :=
    move (M.outMor P₀ x m) (slitOutBeside hr) ≫ π.liftMap φO.hom (𝟙 m)
  have : IsIso (Hom.fibre (M.inMor P₀ x m)) := M.isIso_inMor _ _ _
  have : IsIso (Hom.fibre (M.outMor P₀ x m)) := M.isIso_outMor _ _ _
  have := isIso_move (M.inMor P₀ x m) (slitInBeside S')
  have := isIso_move (M.outMor P₀ x m) (slitOutBeside hr)
  have iI : IsIso (Hom.fibre nI) := isIso_comp_of _ _ (isIso_move _ _)
    (isIso_liftMap π (Iso.refl P₀) φI)
  have iO : IsIso (Hom.fibre nO) := isIso_comp_of _ _ (isIso_move _ _)
    (isIso_liftMap π φO (Iso.refl m))
  have eI₁ : nI ≫ π.proj₁ _ _ = l ≫ n₀ := by
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((π.liftMap_proj₁ _ _).trans
      ((congrArg (_ ≫ ·) (lift_id P₀)).trans (Category.comp_id _)))).trans
        (M.move_inMor_proj₁ (slitInBeside S') slitInBeside_inertTo_zero))).trans
          (comp_fac l _ _ _).symm
  have eI₂ : nI ≫ π.proj₂ _ _ = l ≫ G.gluedIn (slitElement h hG hr P₀ x m) nR nM rfl rfl := by
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (π.liftMap_proj₂ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (M.move_inMor_proj₂ (slitInBeside S') inSlitPath.symm slitInBeside_inertTo_one)).trans
          (Category.assoc _ _ _))))).trans ?_
    refine (congrArg (_ ≫ ·) (move_toAlong_attachGlueIso h hG inSlitPath x m
      ((besideFst markedPlane).naturality _ |>.trans (Category.comp_id _))
      ((besideSnd markedPlane).naturality _))).trans ?_
    exact (comp_toPair_toAlong (pairPairing h hG markedPlane (unmarked puncturedPlane)) l
      (M.inDiscMor P₀ x m) nM nR _ _ _ _ _ _ _ _ G.attachIn
      ((comp_fac l _ _ _).trans (M.inDiscMor_proj₁ P₀ x m).symm)
      ((comp_fac l _ _ _).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (M.inDiscMor_proj₂ P₀ x m).symm).trans (Category.assoc _ _ _))))).symm
  have eO₁ : nO ≫ π.proj₁ _ _ = l ≫ G.gluedOut (slitElement h hG hr P₀ x m) n₀ nR rfl rfl := by
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (π.liftMap_proj₁ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (M.move_outMor_proj₁ (slitOutBeside hr) (outSlitPath hr).symm
          (slitOutBeside_inertTo_zero hr))).trans (Category.assoc _ _ _))))).trans ?_
    refine (congrArg (_ ≫ ·) (move_toAlong_attachGlueIso h hG (outSlitPath hr) x P₀
      ((besideFst (unmarked S')).naturality _ |>.trans (Category.comp_id _))
      ((besideSnd (unmarked S')).naturality _))).trans ?_
    exact (comp_toPair_toAlong (pairPairing h hG (unmarked S') (unmarked puncturedPlane)) l
      (M.outPart P₀ x m) n₀ nR _ _ _ _ _ _ _ _ G.attachOut
      (comp_fac l _ _ _) (comp_fac l _ _ _)).symm
  have eO₂ : nO ≫ π.proj₂ _ _ = l ≫ nM := by
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((π.liftMap_proj₂ _ _).trans
      ((congrArg (_ ≫ ·) (lift_id m)).trans (Category.comp_id _)))).trans
        (M.move_outMor_proj₂ (slitOutBeside hr) (slitOutBeside_inertTo_one hr)))).trans
          (comp_fac l _ _ _).symm
  let γ : Path (Hom.base nI ≫ glueMu hr) (Hom.base nO ≫ glueMu hr) :=
    (interchangeAt hr (slitHom.{w + 1} 0)).cast (congrArg (· ≫ glueMu hr) (Category.comp_id _))
      (congrArg (· ≫ glueMu hr) (Category.comp_id _))
  refine (G.theta_eq_throughHom_iff π rfl rfl Θ ξ (interchangePath hr).symm rfl rfl rfl l nI nO
    (Category.comp_id _) (Category.comp_id _) eI₁ eI₂ eO₁ eO₂ γ fun _ => rfl).trans ?_
  have hp := M.pathCompare_moved (slitInBeside S') (slitOutBeside hr) φI.hom φO.hom iI iO rfl rfl γ
    (interchangeAt hr (slitHom.{w + 1} 0)) (fun _ => rfl) (slitInBeside_trans_interchange hr)
  have hnI := pairAgreement_natural_right π rfl rfl ξ P₀ φI.hom
  have hnO := pairAgreement_natural_left π rfl rfl ξ φO.hom m
  refine slit_chain Ψ (i :=
      ((π.along (V := ⟨markedOne (ofChart e), trivial⟩) (glueMu hr)).obj P₀).mapIso φI)
    (o := ((π.along (V := ⟨markedOne (ofChart e), trivial⟩) (glueMu hr)).mapIso φO).app m) hp
    (iE := (Q.functor.obj P₀).mapIso φI) (oE := (Q.functor.mapIso φO).app m) hnI hnO ?_
  exact isShift_slit h hG hr P₀ x m hκ hΘ

end FactorizationHomology.Bridge

end
