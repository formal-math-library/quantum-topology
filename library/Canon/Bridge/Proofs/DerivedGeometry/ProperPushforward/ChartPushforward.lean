import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.OpenPoints

/-!
# Sheaves pushed forward from an affine open, at intersections

Let `j` be the inclusion of an affine open `P` of `X` and `f : X ⟶ Y`.  For the pushforward along
`j` of a sheaf, homology at the initial point `z` of a set over `Y` of its pushforward along `f` is
homology at the point `d` initial in `P` over that set, by the counit; and restriction of homology
from the initial point of a set in `X` to that of its intersection with `P` is bijective.

## Main results

* `DerivedGeometry.Prestack.bijective_counitHomologyIn_openPushforward`: pushforwards;
* `DerivedGeometry.Prestack.bijective_restriction_openPushforward`: restrictions.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  {X Y : Prestack k} {P : Set (X.points _⦋0⦌)} (hP : ∀ a b, Edge a b → a ∈ P → b ∈ P)
  (haff : IsAffineSubprestack P)
  {Gj : ((SSet.truncation 2).obj (QCoh (subprestack X hP) : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory}
  (adjj : mapHomotopyCategory ((SSet.truncation 2).map
    (underlyingPullback (subprestackMap X hP))) ⊣ Gj)
  [Gj.Full] [Gj.Faithful]

include hT haff adjj in
/-- **The pushforward of a sheaf pushed forward from an affine open**, at an initial point. -/
theorem bijective_counitHomologyIn_openPushforward (hdiag : HasAffineDiagonal Y.proj) (f : X ⟶ Y)
    {R : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌)} (hR : ∀ a b, Edge a b → a ∈ R → b ∈ R)
    {z : (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) R : SSet.{u + 1}) _⦋0⦌}
    (hz : IsStronglyInitial z) {S : Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌)}
    (hS : ∀ v, v ∈ S ↔ v.1.1 ∈ P ∧ (dgPointsMap f).app _ v ∈ R)
    {d : (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) S : SSet.{u + 1}) _⦋0⦌}
    (hd : IsStronglyInitial d)
    {G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory}
    (adj : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⊣ G)
    (c : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1})) z.1 ⟶
      HomotopyCategory.mk ((dgPointsMap f).app _ d.1))
    (n : ℤ)
    (M : ((SSet.truncation 2).obj (QCoh (subprestack X hP) : SSet.{u + 1})).HomotopyCategory) :
    Function.Bijective ((counitHomologyIn f G adj.counit n c).app (Gj.obj M)).map := by
  obtain ⟨d, hdm⟩ := d
  obtain ⟨hdP, hdR⟩ := (hS d).1 ((vertex_mem_fullSubcomplex_iff _).1 hdm)
  let j := subprestackMap X hP
  let x : (dgPoints (subprestack X hP) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(⟨d.1.1, (vertex_mem_fullSubcomplex_iff _).2 hdP⟩, d.1.2), d.2⟩
  have e : {v | (dgPointsMap j).app _ v ∈ S} = {v | (dgPointsMap (j ≫ f)).app _ v ∈ R} :=
    Set.ext fun v => by
      show (dgPointsMap j).app _ v ∈ S ↔ (dgPointsMap (j ≫ f)).app _ v ∈ R
      rw [dgPointsMap_comp, NatTrans.comp_app_apply, hS]
      exact ⟨fun h => h.2, fun h => ⟨dgPointsMap_subprestackMap_mem hP v, h⟩⟩
  have hxS : x ∈ {v | (dgPointsMap j).app _ v ∈ S} := (hS _).2 ⟨hdP, hdR⟩
  have hxi := (isStronglyInitial_subprestack_iff hP (fun v hv => ((hS v).1 hv).1)
    (h := (vertex_mem_fullSubcomplex_iff _).2 hxS) (h' := hdm)).1 hd
  have hcj : (dgPointsMap (j ≫ f)).app _ x = (dgPointsMap f).app _ d := by
    rw [dgPointsMap_comp, NatTrans.comp_app_apply]
    rfl
  refine (bijective_counitHomologyIn_comp_iff j f rfl (adj.comp adjj |>.ofNatIsoLeft
    (eqToIso ?_)) adjj adj n (c ≫ eqToHom (congrArg HomotopyCategory.mk hcj.symm)) c rfl M).1 ?_
  · rw [underlyingPullback_comp]
    exact (congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)).symm
  have key : ∀ (S' : Set ((dgPoints (subprestack X hP) : SSet.{u + 1}) _⦋0⦌))
      (_ : {v | (dgPointsMap j).app _ v ∈ S} = S')
      (h : x ∈ (InfinityCat.fullSubcomplex _ S').obj (op ⦋0⦌)),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex _ S' : SSet.{u + 1})) ⟨x, h⟩ := by
    rintro _ rfl h
    exact hxi
  exact bijective_counitHomologyIn_of_initial (j ≫ f) hT hdiag haff hR (hz := z.2) hz
    (hx := (vertex_mem_fullSubcomplex_iff _).2 (e ▸ hxS)) (key _ e _) _ _ n M

include hT haff adjj in
/-- **Restriction of a sheaf pushed forward from an affine open**, from the initial point of a set
to that of its part in the open. -/
theorem bijective_restriction_openPushforward (hdiag : HasAffineDiagonal X.proj)
    {R : Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌)} (hR : ∀ a b, Edge a b → a ∈ R → b ∈ R)
    {z : (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) R : SSet.{u + 1}) _⦋0⦌}
    (hz : IsStronglyInitial z) {S : Set ((dgPoints X : SSet.{u + 1}) _⦋0⦌)}
    (hS : ∀ v, v ∈ S ↔ v.1.1 ∈ P ∧ v ∈ R)
    {d : (InfinityCat.fullSubcomplex (dgPoints X : SSet.{u + 1}) S : SSet.{u + 1}) _⦋0⦌}
    (hd : IsStronglyInitial d)
    (a : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints X : SSet.{u + 1})) z.1 ⟶
      HomotopyCategory.mk d.1)
    (n : ℤ)
    (M : ((SSet.truncation 2).obj (QCoh (subprestack X hP) : SSet.{u + 1})).HomotopyCategory) :
    Function.Bijective ((sheafHomologyIn n X).map (Prod.mkHom a (𝟙 (Gj.obj M)))).map := by
  obtain ⟨d, hdm⟩ := d
  obtain ⟨hdP, hdR⟩ := (hS d).1 ((vertex_mem_fullSubcomplex_iff _).1 hdm)
  let j := subprestackMap X hP
  let x : (dgPoints (subprestack X hP) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(⟨d.1.1, (vertex_mem_fullSubcomplex_iff _).2 hdP⟩, d.1.2), d.2⟩
  have e : {v | (dgPointsMap j).app _ v ∈ S} = {v | (dgPointsMap j).app _ v ∈ R} :=
    Set.ext fun v => (hS _).trans
      ⟨fun h => h.2, fun h => ⟨dgPointsMap_subprestackMap_mem hP v, h⟩⟩
  have hxi := (isStronglyInitial_subprestack_iff hP (fun v hv => ((hS v).1 hv).1) (x := x)
    (h := (vertex_mem_fullSubcomplex_iff _).2 ((hS _).2 ⟨hdP, hdR⟩)) (h' := hdm)).1 hd
  have key : ∀ (S' : Set ((dgPoints (subprestack X hP) : SSet.{u + 1}) _⦋0⦌))
      (_ : {v | (dgPointsMap j).app _ v ∈ S} = S')
      (h : x ∈ (InfinityCat.fullSubcomplex _ S').obj (op ⦋0⦌)),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex _ S' : SSet.{u + 1})) ⟨x, h⟩ := by
    rintro _ rfl h
    exact hxi
  let a' : HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints X : SSet.{u + 1})) z.1 ⟶
      HomotopyCategory.mk ((dgPointsMap j).app _ x) := a
  have hbij := bijective_counitHomologyIn_of_initial j hT hdiag haff hR (hz := z.2) hz
    (hx := (vertex_mem_fullSubcomplex_iff _).2 hdR) (key _ e _) adjj a' n M
  have h := counitHomologyIn_comm j Gj adjj.counit n a' (𝟙 _) a' (𝟙 _)
    ((Category.comp_id _).trans ((congrArg (a' ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.comp_id _)).symm) M
  have hid : (sheafHomologyIn n (subprestack X hP)).map (Prod.mkHom (𝟙 (HomotopyCategory.mk
      (V := (SSet.truncation 2).obj (dgPoints (subprestack X hP) : SSet.{u + 1})) x)) (𝟙 M)) =
      𝟙 _ := (sheafHomologyIn n _).map_id _
  have h' := congrArg (fun t => RingModule.Hom.map t) (h.trans ((congrArg (_ ≫ ·) hid).trans
    (Category.comp_id _)))
  have : IsIso ((counitHomologyIn j Gj adjj.counit n
      (𝟙 (HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints X : SSet.{u + 1}))
        ((dgPointsMap j).app _ x)))).app M) :=
    @Functor.isIso_pairTransfer_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ (prod_sheafHomology_pullback j n)
      _ adjj.counit _ _ _ (IsIso.id _) M inferInstance
  refine (Function.Bijective.of_comp_iff' (RingModule.bijective_map_of_isIso
    ((counitHomologyIn j Gj adjj.counit n (𝟙 (HomotopyCategory.mk
      (V := (SSet.truncation 2).obj (dgPoints X : SSet.{u + 1}))
        ((dgPointsMap j).app _ x)))).app M)) _).1 ?_
  exact (congrArg Function.Bijective (congrArg DFunLike.coe h')).mpr hbij

end DerivedGeometry.Prestack

end
