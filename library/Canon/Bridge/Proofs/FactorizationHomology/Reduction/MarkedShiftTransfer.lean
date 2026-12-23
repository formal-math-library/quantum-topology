/-
Universal shifts along maps of pairs of attachments by equivalences.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftInverse
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftUniversal
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeFactor
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear

/-!
# Universal shifts along equivalences of pairs

A universal shift pulled back along a map of pairs of attachments by equivalences is universal.

* `FactorizationHomology.Bridge.MarkedShift.IsUniversal.comap`
-/

universe w uA uE uM uE' uM' uT

open CategoryTheory Limits
open Canon (IsCocontinuousBilinear IsCocontinuousLinear)

noncomputable section

namespace FactorizationHomology.Bridge

variable {A : Type uA} [Category.{w} A] {E : Type uE} [Category.{w} E] {M : Type uM}
  [Category.{w} M] {E' : Type uE'} [Category.{w} E'] {M' : Type uM'} [Category.{w} M']

/-- The unit of the inverse, at one object. -/
def invUnit {X : Type uE} [Category.{w} X] {Y : Type uE'} [Category.{w} Y] (F : X ⥤ Y)
    [F.IsEquivalence] (P : X) : P ≅ F.inv.obj (F.obj P) :=
  F.asEquivalence.unitIso.app P

theorem map_invUnit {X : Type uE} [Category.{w} X] {Y : Type uE'} [Category.{w} Y] (F : X ⥤ Y)
    [F.IsEquivalence] (P : X) : F.map (invUnit F P).hom ≫ (invCounit F (F.obj P)).hom = 𝟙 _ :=
  F.asEquivalence.functor_unitIso_comp P

theorem invUnit_inv_natural {X : Type uE} [Category.{w} X] {Y : Type uE'} [Category.{w} Y]
    (F : X ⥤ Y) [F.IsEquivalence] {P P' : X} (g : P ⟶ P') :
    F.inv.map (F.map g) ≫ (invUnit F P').inv = (invUnit F P).inv ≫ g :=
  F.asEquivalence.unitIso.inv.naturality g

/-- Attaching after the inverse of an equivalence, at an object of the image. -/
theorem attachInvIso_obj {X : Type uE} [Category.{w} X] {Y : Type uE'} [Category.{w} Y]
    {T : A ⥤ X ⥤ X} {T' : A ⥤ Y ⥤ Y} (F : X ⥤ Y) [F.IsEquivalence]
    (i : ∀ (P : X) (a : A), F.obj ((T.obj a).obj P) ≅ (T'.obj a).obj (F.obj P))
    (hi : ∀ {P P' : X} (g : P ⟶ P') (a : A),
      F.map ((T.obj a).map g) ≫ (i P' a).hom = (i P a).hom ≫ (T'.obj a).map (F.map g))
    (P : X) (a : A) :
    (invUnit F ((T.obj a).obj P)).hom ≫ F.inv.map (i P a).hom ≫
      (attachInvIso F i (F.obj P) a).hom = (T.obj a).map (invUnit F P).hom := by
  apply F.map_injective
  rw [← cancel_mono (i _ a).hom, hi]
  simp only [Functor.map_comp, Category.assoc]
  rw [map_attachInvIso, reassoc_of% (map_inv_map F (i P a).hom), reassoc_of% map_invUnit]
  refine congrArg (_ ≫ ·) ?_
  rw [← cancel_mono ((T'.obj a).map (invCounit F (F.obj P)).hom), ← Functor.map_comp,
    ← Functor.map_comp, map_invUnit, Iso.inv_hom_id]

/-- Isomorphisms of bifunctors read through two equivalences. -/
theorem exists_iso_of_whiskered {T : Type uT} [Category.{w} T] {B₁ B₂ : E' ⥤ M' ⥤ T}
    (F : E ⥤ E') [F.IsEquivalence] (G : M ⥤ M') [G.IsEquivalence]
    (ζ : F ⋙ B₁ ⋙ (Functor.whiskeringLeft M M' T).obj G ≅
      F ⋙ B₂ ⋙ (Functor.whiskeringLeft M M' T).obj G) :
    ∃ η : B₁ ≅ B₂, ∀ (P : E) (m : M),
      (η.hom.app (F.obj P)).app (G.obj m) = (ζ.hom.app P).app m := by
  let K := (Functor.whiskeringLeft E E' (M' ⥤ T)).obj F ⋙
    (Functor.whiskeringRight E _ _).obj ((Functor.whiskeringLeft M M' T).obj G)
  have hK : K.FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful _).comp
      ((Functor.FullyFaithful.ofFullyFaithful
        ((Functor.whiskeringLeft M M' T).obj G)).whiskeringRight E)
  exact ⟨hK.preimageIso ζ, fun P m =>
    congrArg (fun t : (F ⋙ B₁ ⋙ (Functor.whiskeringLeft M M' T).obj G) ⟶ _ => (t.app P).app m)
      (hK.map_preimage ζ.hom)⟩

variable {k : Type w} [CommRing k] [Preadditive E] [Linear k E] [Preadditive M] [Linear k M]
  [Preadditive E'] [Linear k E'] [Preadditive M'] [Linear k M']
  {T : Type uT} [Category.{w} T] [Preadditive T] [Linear k T]

/-- A bifunctor cocontinuous in each variable stays so before cocontinuous linear functors. -/
theorem isCocontinuousBilinear_whiskered {B : E' ⥤ M' ⥤ T} (hB : IsCocontinuousBilinear k B)
    {F : E ⥤ E'} (hF : IsCocontinuousLinear k F) {G : M ⥤ M'} (hG : IsCocontinuousLinear k G) :
    IsCocontinuousBilinear k (F ⋙ B ⋙ (Functor.whiskeringLeft M M' T).obj G) :=
  ⟨fun P => hG.comp (hB.cocontinuousLinear_left (F.obj P)),
    fun m => hF.comp (hB.cocontinuousLinear_right (G.obj m))⟩

namespace MarkedShift

variable {d : AttachmentPair A E M} {d' : AttachmentPair A E' M'}

/-- A universal shift pulled back along a map by equivalences is universal, when the target's
isomorphisms are natural in the attached-to objects. -/
theorem IsUniversal.comap {Q : MarkedShift d' k T} (hQ : Q.IsUniversal) (φ : d.Map d')
    [φ.left.IsEquivalence] [φ.right.IsEquivalence] (hl : IsCocontinuousLinear k φ.left)
    (hr : IsCocontinuousLinear k φ.right)
    (hOut : ∀ {P P' : E'} (g : P ⟶ P') (a b : A), (d'.out.obj b).map ((d'.out.obj a).map g) ≫
      (d'.assocOut P' a b).hom = (d'.assocOut P a b).hom ≫ (d'.out.obj _).map g)
    (hIn : ∀ {m m' : M'} (g : m ⟶ m') (a b : A), (d'.into.obj b).map ((d'.into.obj a).map g) ≫
      (d'.assocIn m' a b).hom = (d'.assocIn m a b).hom ≫ (d'.into.obj _).map g)
    (uOut : ∀ {P P' : E'} (g : P ⟶ P'),
      (d'.out.obj d'.one).map g ≫ (d'.unitOut P').hom = (d'.unitOut P).hom ≫ g)
    (uIn : ∀ {m m' : M'} (g : m ⟶ m'),
      (d'.into.obj d'.one).map g ≫ (d'.unitIn m').hom = (d'.unitIn m).hom ≫ g)
    (lOut : ∀ {P P' : E'} (g : P ⟶ P') (a : A),
      (d'.out.obj a).map g ≫ (d'.loopOut P' a).hom = (d'.loopOut P a).hom ≫ (d'.out.obj a).map g)
    (lIn : ∀ {m m' : M'} (g : m ⟶ m') (a : A),
      (d'.into.obj a).map g ≫ (d'.loopIn m' a).hom =
        (d'.loopIn m a).hom ≫ (d'.into.obj a).map g) :
    (Q.comap φ (isCocontinuousBilinear_whiskered Q.bilinear hl hr)).IsUniversal := by
  let ψ := φ.inverse hOut hIn uOut uIn lOut lIn
  refine ⟨fun T' Q'' => ?_, fun Θ hΘ ζ hζ => ?_⟩
  · obtain ⟨Φ, hΦ, e, he⟩ := hQ.1 T'
      (Q''.comap ψ (isCocontinuousBilinear_whiskered Q''.bilinear hl.inv hr.inv))
    let e' : Q.functor ⋙ (Functor.whiskeringRight M' T T'.carrier).obj Φ ≅ φ.left.inv ⋙
        Q''.functor ⋙ (Functor.whiskeringLeft M' M T'.carrier).obj φ.right.inv := e
    have he' (P : E') (a : A) (m : M') :
        Φ.map (Q.shift P a m).hom ≫ (e'.hom.app ((d'.out.obj a).obj P)).app m =
          (e'.hom.app P).app ((d'.into.obj a).obj m) ≫
            (Q''.functor.obj (φ.left.inv.obj P)).map (attachInvIso φ.right φ.intoIso m a).hom ≫
              (Q''.shift (φ.left.inv.obj P) a (φ.right.inv.obj m)).hom ≫
                (Q''.functor.map (attachInvIso φ.left φ.outIso P a).inv).app
                  (φ.right.inv.obj m) :=
      he P a m
    let c (P : E) (m : M) : Φ.obj ((Q.functor.obj (φ.left.obj P)).obj (φ.right.obj m)) ≅
        (Q''.functor.obj P).obj m :=
      (e'.app (φ.left.obj P)).app (φ.right.obj m) ≪≫
        (Q''.functor.obj _).mapIso (invUnit φ.right m).symm ≪≫
          (Q''.functor.mapIso (invUnit φ.left P).symm).app m
    refine ⟨Φ, hΦ, NatIso.ofComponents (fun P => NatIso.ofComponents (c P) fun {m m'} g => ?_)
      fun {P P'} g => NatTrans.ext (funext fun m => ?_), fun P a m => ?_⟩
    · change Φ.map ((Q.functor.obj (φ.left.obj P)).map (φ.right.map g)) ≫
          (e'.hom.app (φ.left.obj P)).app (φ.right.obj m') ≫
            (Q''.functor.obj _).map (invUnit φ.right m').inv ≫
              (Q''.functor.map (invUnit φ.left P).inv).app m' =
        ((e'.hom.app (φ.left.obj P)).app (φ.right.obj m) ≫
            (Q''.functor.obj _).map (invUnit φ.right m).inv ≫
              (Q''.functor.map (invUnit φ.left P).inv).app m) ≫ (Q''.functor.obj P).map g
      have h : Φ.map ((Q.functor.obj (φ.left.obj P)).map (φ.right.map g)) ≫
          (e'.hom.app (φ.left.obj P)).app (φ.right.obj m') =
        (e'.hom.app (φ.left.obj P)).app (φ.right.obj m) ≫
          (Q''.functor.obj (φ.left.inv.obj (φ.left.obj P))).map
            (φ.right.inv.map (φ.right.map g)) :=
        (e'.hom.app (φ.left.obj P)).naturality (φ.right.map g)
      rw [reassoc_of% h, ← Functor.map_comp_assoc, invUnit_inv_natural, Functor.map_comp_assoc,
        Category.assoc, Category.assoc, NatTrans.naturality]
    · change Φ.map ((Q.functor.map (φ.left.map g)).app (φ.right.obj m)) ≫
          (e'.hom.app (φ.left.obj P')).app (φ.right.obj m) ≫
            (Q''.functor.obj _).map (invUnit φ.right m).inv ≫
              (Q''.functor.map (invUnit φ.left P').inv).app m =
        ((e'.hom.app (φ.left.obj P)).app (φ.right.obj m) ≫
            (Q''.functor.obj _).map (invUnit φ.right m).inv ≫
              (Q''.functor.map (invUnit φ.left P).inv).app m) ≫ (Q''.functor.map g).app m
      have h : Φ.map ((Q.functor.map (φ.left.map g)).app (φ.right.obj m)) ≫
          (e'.hom.app (φ.left.obj P')).app (φ.right.obj m) =
        (e'.hom.app (φ.left.obj P)).app (φ.right.obj m) ≫
          (Q''.functor.map (φ.left.inv.map (φ.left.map g))).app
            (φ.right.inv.obj (φ.right.obj m)) :=
        congr_app (e'.hom.naturality (φ.left.map g)) (φ.right.obj m)
      rw [reassoc_of% h, ← NatTrans.naturality_assoc, ← NatTrans.comp_app, ← Functor.map_comp,
        invUnit_inv_natural, Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc]
    · change Φ.map ((Q.functor.obj (φ.left.obj P)).map (φ.intoIso m a).hom ≫
            (Q.shift (φ.left.obj P) a (φ.right.obj m)).hom ≫
              (Q.functor.map (φ.outIso P a).inv).app (φ.right.obj m)) ≫
          (e'.hom.app (φ.left.obj _)).app (φ.right.obj m) ≫
            (Q''.functor.obj _).map (invUnit φ.right m).inv ≫
              (Q''.functor.map (invUnit φ.left _).inv).app m =
        ((e'.hom.app (φ.left.obj P)).app (φ.right.obj _) ≫
            (Q''.functor.obj _).map (invUnit φ.right _).inv ≫
              (Q''.functor.map (invUnit φ.left P).inv).app _) ≫ (Q''.shift P a m).hom
      have h₁ : Φ.map ((Q.functor.obj (φ.left.obj P)).map (φ.intoIso m a).hom) ≫
          (e'.hom.app (φ.left.obj P)).app _ = (e'.hom.app (φ.left.obj P)).app _ ≫
            (Q''.functor.obj _).map (φ.right.inv.map (φ.intoIso m a).hom) :=
        (e'.hom.app (φ.left.obj P)).naturality (φ.intoIso m a).hom
      have h₂ := he' (φ.left.obj P) a (φ.right.obj m)
      have h₃ : Φ.map ((Q.functor.map (φ.outIso P a).inv).app (φ.right.obj m)) ≫
          (e'.hom.app _).app (φ.right.obj m) = (e'.hom.app _).app (φ.right.obj m) ≫
            (Q''.functor.map (φ.left.inv.map (φ.outIso P a).inv)).app _ :=
        congr_app (e'.hom.naturality (φ.outIso P a).inv) (φ.right.obj m)
      have hI : φ.right.inv.map (φ.intoIso m a).hom ≫
          (attachInvIso φ.right φ.intoIso (φ.right.obj m) a).hom =
          (invUnit φ.right _).inv ≫ (d.into.obj a).map (invUnit φ.right m).hom :=
        (Iso.eq_inv_comp _).2 (attachInvIso_obj φ.right φ.intoIso φ.intoIso_natural m a)
      have hO : (attachInvIso φ.left φ.outIso (φ.left.obj P) a).inv ≫
          φ.left.inv.map (φ.outIso P a).inv ≫ (invUnit φ.left _).inv =
          (d.out.obj a).map (invUnit φ.left P).inv := by
        rw [← cancel_epi ((d.out.obj a).map (invUnit φ.left P).hom), ← Functor.map_comp,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id,
          ← attachInvIso_obj φ.left φ.outIso φ.outIso_natural P a]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% h₃, reassoc_of% h₂, reassoc_of% h₁, ← Functor.map_comp_assoc, hI,
        Functor.map_comp_assoc, ← NatTrans.naturality_assoc]
      simp only [← NatTrans.naturality_assoc, ← NatTrans.comp_app, ← Functor.map_comp]
      rw [hO, ← reassoc_of% (Q''.shift_natural_right _ a (invUnit φ.right m).inv),
        ← Q''.shift_natural_left (invUnit φ.left P).inv a m]
      simp [← Functor.map_comp_assoc]
  · obtain ⟨η, hη⟩ := exists_iso_of_whiskered φ.left φ.right (B₁ := Q.functor ⋙
      (Functor.whiskeringRight M' _ _).obj Θ) (B₂ := Q.functor) ζ
    refine hQ.2 Θ hΘ η fun P' a m' => ?_
    let cP := invCounit φ.left P'
    let cm := invCounit φ.right m'
    let P := φ.left.inv.obj P'
    let m := φ.right.inv.obj m'
    have h := hζ P a m
    rw [← cancel_epi (Θ.map ((Q.functor.map cP.hom).app ((d'.into.obj a).obj (φ.right.obj m)) ≫
      (Q.functor.obj P').map ((d'.into.obj a).map cm.hom)))]
    have hP : Θ.map ((Q.functor.map cP.hom).app ((d'.into.obj a).obj (φ.right.obj m))) ≫
        Θ.map ((Q.functor.obj P').map ((d'.into.obj a).map cm.hom)) ≫
          Θ.map (Q.shift P' a m').hom =
        Θ.map (Q.shift (φ.left.obj P) a (φ.right.obj m)).hom ≫
          Θ.map ((Q.functor.map ((d'.out.obj a).map cP.hom)).app (φ.right.obj m) ≫
            (Q.functor.obj ((d'.out.obj a).obj P')).map cm.hom) := by
      simp only [← Functor.map_comp]
      rw [Q.shift_natural_right P' a cm.hom, ← Category.assoc,
        Q.shift_natural_left cP.hom a (φ.right.obj m), Category.assoc]
    have hat : Θ.map (Q.shift (φ.left.obj P) a (φ.right.obj m)).hom ≫
        (η.hom.app _).app (φ.right.obj m) = (η.hom.app (φ.left.obj P)).app _ ≫
          (Q.shift (φ.left.obj P) a (φ.right.obj m)).hom := by
      have h₁ := (η.hom.app (φ.left.obj P)).naturality (φ.intoIso m a).hom
      have h₃ := congr_app (η.hom.naturality (φ.outIso P a).inv) (φ.right.obj m)
      simp [← hη, MarkedShift.comap] at h h₁ h₃
      rw [← cancel_epi (Θ.map ((Q.functor.obj (φ.left.obj P)).map (φ.intoIso m a).hom)),
        ← cancel_mono ((Q.functor.map (φ.outIso P a).inv).app (φ.right.obj m))]
      simp only [Category.assoc]
      rw [← h₃, h, reassoc_of% h₁]
    have n₁ := congr_app (η.hom.naturality ((d'.out.obj a).map cP.hom)) (φ.right.obj m)
    have n₂ := (η.hom.app ((d'.out.obj a).obj P')).naturality cm.hom
    have n₃ := congr_app (η.hom.naturality cP.hom) ((d'.into.obj a).obj (φ.right.obj m))
    have n₄ := (η.hom.app P').naturality ((d'.into.obj a).map cm.hom)
    simp at n₁ n₂ n₃ n₄
    simp only [Functor.map_comp, Category.assoc] at hP ⊢
    rw [reassoc_of% hP, n₂, reassoc_of% n₁, reassoc_of% hat, reassoc_of% n₄, reassoc_of% n₃,
      Q.shift_natural_right, ← Q.shift_natural_left_assoc]

end MarkedShift

end FactorizationHomology.Bridge

end
