import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FamilyOperations
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite

/-!
# Universal families from the twisted arrows

Exchanging the ends identifies the twisted arrows of a simplicial set with those of its opposite.
Over a map to the base with constant source the arrows from `f` to `g` are the arrows out of that
source, so the initial ones are the universal arrows.  So a map over the base from the twisted
arrows out of the values of `W` that is a weak equivalence on the fibres makes `W` a functor with
a universal family: the identities are initial.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.11.

## Main results

* `SSet.TwistedArrow.isPullback_flipIso_inv`: exchanging the ends.
* `InfinityCat.arrowsBetween.exists_isStronglyInitial_fibre`: universal arrows are initial.
* `InfinityCat.arrowsBetween.isUniversalArrow_of_isStronglyInitial_fibre`: the converse.
* `InfinityCat.exists_isUniversalFamily_of_twisted`: universal families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.edgewiseSubdivision (toOp toSelf)

noncomputable section

namespace SSet.TwistedArrow

/-- The exchange of ends is a pullback square over the exchange of the two factors. -/
theorem isPullback_flipIso_inv (X : SSet.{u}) :
    IsPullback (flipIso X).inv X.twistedDiagonal X.op.twistedDiagonal
      (lift (snd X.op X ≫ toOpOp X) (fst X.op X)) := by
  have hc : toOpOp X ≫ opFunctorCompOpFunctorIso.hom.app X = 𝟙 X :=
    Iso.inv_hom_id_app opFunctorCompOpFunctorIso X
  have hc' : opFunctorCompOpFunctorIso.hom.app X ≫ toOpOp X = 𝟙 _ :=
    Iso.hom_inv_id_app opFunctorCompOpFunctorIso X
  have : IsIso (lift (snd X.op X ≫ toOpOp X) (fst X.op X)) :=
    ⟨lift (snd _ _) (fst _ _ ≫ opFunctorCompOpFunctorIso.hom.app X),
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [hc]),
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, lift_snd_assoc, Category.assoc]
            exact ((congrArg (fst _ _ ≫ ·) hc').trans (Category.comp_id _)).trans
              (Category.id_comp _).symm)
        (by simp)⟩
  refine IsPullback.of_horiz_isIso ⟨CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, twistedDiagonal_fst, flipIso_inv_toOp, Category.assoc, lift_fst,
      ← twistedDiagonal_snd, Category.assoc]
  · rw [Category.assoc, twistedDiagonal_snd, flipIso_inv_toSelf, Category.assoc, lift_snd,
      twistedDiagonal_fst]

end SSet.TwistedArrow

namespace InfinityCat

open SSet.TwistedArrow

variable {A X Y Z : SSet.{u}} {f : Y ⟶ X} {g : A ⊗ Y.op ⟶ X} {x : X _⦋0⦌}

/-- Over a map with constant source the arrows from `f` to `g` are the arrows out of it. -/
theorem arrowsBetween.exists_fibreIso (a : Z ⟶ A ⊗ Y.op)
    (ha : a ≫ snd _ _ ≫ opFunctor.map f = SSet.const (opObjEquiv.symm x)) :
    ∃ k : pullback (arrowsBetween.proj f g) a ≅ pullback (source.target x) (a ≫ g),
      k.hom ≫ pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ ∧
        k.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  have h₁ := (IsPullback.of_hasPullback (arrowsBetween.proj f g) a).paste_horiz
    (IsPullback.of_hasPullback X.twistedDiagonal (lift (snd A Y.op ≫ opFunctor.map f) g))
  have h₂ := (IsPullback.of_hasPullback (source.target x) (a ≫ g)).paste_horiz
    (IsPullback.of_hasPullback X.twistedDiagonal (lift (SSet.const (opObjEquiv.symm x)) (𝟙 X)))
  have e : a ≫ lift (snd A Y.op ≫ opFunctor.map f) g =
      (a ≫ g) ≫ lift (SSet.const (opObjEquiv.symm x)) (𝟙 X) := by
    rw [comp_lift, comp_lift, comp_const, Category.comp_id, ha]
  rw [e] at h₁
  exact ⟨h₁.isoIsPullback _ _ h₂, h₁.isoIsPullback_hom_fst _ _ h₂,
    h₁.isoIsPullback_hom_snd _ _ h₂⟩

variable [Quasicategory X] [Quasicategory Z]

/-- A universal arrow gives an initial vertex of the arrows over a map with constant source. -/
theorem arrowsBetween.exists_isStronglyInitial_fibre (a : Z ⟶ A ⊗ Y.op)
    (ha : a ≫ snd _ _ ≫ opFunctor.map f = SSet.const (opObjEquiv.symm x)) {z : Z _⦋0⦌}
    {e : Edge x ((a ≫ g).app _ z)} (he : IsUniversalArrow (a ≫ g) e) :
    ∃ v : (pullback (arrowsBetween.proj f g) a) _⦋0⦌, IsStronglyInitial v := by
  obtain ⟨k, -, -⟩ := arrowsBetween.exists_fibreIso (g := g) a ha
  let t : source x ⟶ X := source.target x
  let ω : (Δ[0] : SSet.{u}) ⟶ source x := source.mk x (SSet.const (ofEdge e))
    ((const_comp _ _).trans (congrArg SSet.const (toOp_ofEdge e)))
  let ι : (Δ[0] : SSet.{u}) ⟶ source x := source.mk x (SSet.const (idArrow x))
    ((const_comp _ _).trans (congrArg SSet.const (toOp_idArrow x)))
  let s := SSet.yonedaEquiv ι
  have hs : (pullback.fst _ _ : source x ⟶ _).app _ s = idArrow x := by
    rw [← SSet.yonedaEquiv_comp, source.mk_fst, yonedaEquiv_const]
  let v : (pullback t (a ≫ g)) _⦋0⦌ := SSet.yonedaEquiv (pullback.lift ω (SSet.const z) (by
    rw [source.mk_target, const_comp, const_comp]
    exact congrArg SSet.const (toSelf_ofEdge e)))
  have hv₁ : (pullback.fst t (a ≫ g)).app _ v = SSet.yonedaEquiv ω := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
  have hv₂ : (pullback.snd t (a ≫ g)).app _ v = z := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, yonedaEquiv_const]
  obtain ⟨φ, hφ⟩ := exists_edge_out_of_idArrow s ((pullback.fst t (a ≫ g)).app _ v) hs
  obtain ⟨e', he', hu⟩ : ∃ e' : Edge (t.app _ s)
      ((a ≫ g).app _ ((pullback.snd t (a ≫ g)).app _ v)),
      e'.edge = e.edge ∧ IsUniversalArrow (a ≫ g) e' := by
    rw [hv₂, show t.app _ s = x by
      rw [← SSet.yonedaEquiv_comp, source.mk_target, const_comp, yonedaEquiv_const]
      exact TwistedArrow.target_idArrow' x]
    exact ⟨e, rfl, he⟩
  have hlf : leftFibrations t := MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
    (IsPullback.of_hasPullback _ _) (leftFibrations_twistedDiagonal X)
  have hi := isStronglyInitial_pullback_of_edge hlf (isStronglyInitial_source hs) v φ e'
    (by rw [he', hφ, hv₁, ← SSet.yonedaEquiv_comp, source.mk_fst, yonedaEquiv_const]; rfl) hu
  exact ⟨k.inv.app _ v, (leftFibrations.isStronglyInitial_app_iff_of_rlp
    (MorphismProperty.of_isIso _ k.inv) v).2 hi⟩

/-- An initial vertex of the arrows over a map with constant source is a universal arrow. -/
theorem arrowsBetween.isUniversalArrow_of_isStronglyInitial_fibre (a : Z ⟶ A ⊗ Y.op)
    (ha : a ≫ snd _ _ ≫ opFunctor.map f = SSet.const (opObjEquiv.symm x))
    {v : (pullback (arrowsBetween.proj f g) a) _⦋0⦌} (hv : IsStronglyInitial v) {z : Z _⦋0⦌}
    (hz : (pullback.snd (arrowsBetween.proj f g) a).app _ v = z)
    {e : Edge x ((a ≫ g).app _ z)} (he : e.edge = (pullback.fst _ _ : arrowsBetween f g ⟶ _).app _
      ((pullback.fst (arrowsBetween.proj f g) a).app _ v)) :
    IsUniversalArrow (a ≫ g) e := by
  obtain ⟨k, hk₁, hk₂⟩ := arrowsBetween.exists_fibreIso (g := g) a ha
  let t : source x ⟶ X := source.target x
  let ι : (Δ[0] : SSet.{u}) ⟶ source x := source.mk x (SSet.const (idArrow x))
    ((const_comp _ _).trans (congrArg SSet.const (toOp_idArrow x)))
  let s := SSet.yonedaEquiv ι
  have hs : (pullback.fst _ _ : source x ⟶ _).app _ s = idArrow x := by
    rw [← SSet.yonedaEquiv_comp, source.mk_fst, yonedaEquiv_const]
  let v' := k.hom.app _ v
  have hv' : IsStronglyInitial v' := (leftFibrations.isStronglyInitial_app_iff_of_rlp
    (MorphismProperty.of_isIso _ k.hom) v).2 hv
  have hv₁ : (pullback.fst _ _ : source x ⟶ _).app _ ((pullback.fst t (a ≫ g)).app _ v') =
      e.edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hk₁ _) v).trans he.symm
  have hv₂ : (pullback.snd t (a ≫ g)).app _ v' = z :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hk₂ _) v).trans hz
  obtain ⟨φ, hφ⟩ := exists_edge_out_of_idArrow s ((pullback.fst t (a ≫ g)).app _ v') hs
  obtain ⟨e', he'⟩ : ∃ e' : Edge (t.app _ s)
      ((a ≫ g).app _ ((pullback.snd t (a ≫ g)).app _ v')), e'.edge = e.edge := by
    rw [hv₂, show t.app _ s = x by
      rw [← SSet.yonedaEquiv_comp, source.mk_target, const_comp, yonedaEquiv_const]
      exact TwistedArrow.target_idArrow' x]
    exact ⟨e, rfl⟩
  have hlf : leftFibrations t := MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
    (IsPullback.of_hasPullback _ _) (leftFibrations_twistedDiagonal X)
  exact (isUniversalArrow_of_isStronglyInitial_pullback hlf (isStronglyInitial_source hs) v' φ e'
    (he'.trans (hv₁.symm.trans hφ.symm)) hv').of_eq rfl hv₂.symm he'.symm

variable [Quasicategory A]

omit [Quasicategory Z] in
/-- **Universal families from the twisted arrows.** -/
theorem exists_isUniversalFamily_of_twisted {W : Y ⟶ A}
    (i : pullback A.twistedDiagonal (opFunctor.map W ▷ A) ⟶ arrowsBetween f g)
    (hi : i ≫ arrowsBetween.proj f g = pullback.snd _ _ ≫ (β_ Y.op A).hom)
    (hw : ∀ s, HigherCat.IsWeakEquivalence (leftFibrations.onFibre i hi s)) :
    ∃ φ, IsArrowFamily f g W φ ∧ IsUniversalFamily f g W φ := by
  let P := pullback A.twistedDiagonal (opFunctor.map W ▷ A)
  let p : P ⟶ Y.op ⊗ A := pullback.snd _ _
  let q := p ≫ (β_ Y.op A).hom
  let e₀ : edgewiseSubdivision.obj Y ⟶ P :=
    pullback.lift (edgewiseSubdivision.map W) (lift (toOp Y) (toSelf Y ≫ W)) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, twistedDiagonal_fst, map_comp_toOp, Category.assoc, whiskerRight_fst,
          lift_fst_assoc]
      · rw [Category.assoc, twistedDiagonal_snd, map_comp_toSelf, Category.assoc,
          whiskerRight_snd, lift_snd])
  have he₀ : e₀ ≫ i ≫ arrowsBetween.proj f g = lift (toSelf Y ≫ W) (toOp Y) := by
    rw [hi, pullback.lift_snd_assoc]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hφ : IsArrowFamily f g W (e₀ ≫ i ≫ pullback.fst _ _) := by
    refine ⟨?_, ?_⟩
    · simp only [Category.assoc]
      rw [(arrowsBetween.ends i).1, reassoc_of% he₀, lift_snd_assoc]
    · simp only [Category.assoc]
      rw [(arrowsBetween.ends i).2, reassoc_of% he₀]
  refine ⟨_, hφ, fun y e he => ?_⟩
  let a : A ⟶ A ⊗ Y.op := lift (𝟙 A) (SSet.const (opObjEquiv.symm y))
  have hq : leftFibrations q :=
    (MorphismProperty.cancel_right_of_respectsIso leftHornInclusions.{u}.rlp _ _).2
      (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
        (IsPullback.of_hasPullback _ _) (leftFibrations_twistedDiagonal A))
  -- the fibre of the twisted arrows over `y` is the arrows out of `W y`
  have hX : IsPullback (pullback.fst q a ≫ pullback.fst _ _) (pullback.snd q a)
      A.twistedDiagonal (lift (SSet.const (opObjEquiv.symm (W.app _ y))) (𝟙 A)) := by
    have hP : IsPullback (pullback.fst _ _ : P ⟶ _) q A.twistedDiagonal
        ((β_ Y.op A).inv ≫ opFunctor.map W ▷ A) := by
      have h := (IsPullback.of_horiz_isIso (fst := 𝟙 P) (snd := q) (f := p)
        (g := (β_ Y.op A).inv) ⟨by simp [q]⟩).paste_horiz
          (IsPullback.of_hasPullback A.twistedDiagonal (opFunctor.map W ▷ A))
      rwa [Category.id_comp] at h
    have e : a ≫ (β_ Y.op A).inv ≫ opFunctor.map W ▷ A =
        lift (SSet.const (opObjEquiv.symm (W.app _ y))) (𝟙 A) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [a, Category.assoc, whiskerRight_fst, braiding_inv_fst_assoc, lift_snd_assoc,
          lift_fst, const_comp]
        rfl
      · simp [a]
    exact e ▸ (IsPullback.of_hasPullback q a).paste_horiz hP
  let k := hX.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)
  let v₀ : (pullback q a) _⦋0⦌ := SSet.yonedaEquiv
    (pullback.lift (SSet.const (e₀.app _ (idArrow y))) (SSet.const (W.app _ y)) (by
      rw [← const_comp (idArrow y) e₀, Category.assoc, show e₀ ≫ q = lift (toSelf Y ≫ W) (toOp Y)
        from (congrArg (e₀ ≫ ·) hi.symm).trans he₀]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [a, const_comp]
        exact congrArg SSet.const (congrArg (W.app _) (TwistedArrow.target_idArrow' y))
      · simp only [a, const_comp]
        exact congrArg SSet.const
          ((toOp_idArrow y).trans (const_app_vertex (X := A) _ (W.app _ y)).symm)))
  have hv₀ : IsStronglyInitial v₀ := by
    refine (leftFibrations.isStronglyInitial_app_iff_of_rlp
      (MorphismProperty.of_isIso _ k.hom) v₀).1 (isStronglyInitial_source ?_)
    rw [← NatTrans.comp_app_apply, hX.isoIsPullback_hom_fst, ← SSet.yonedaEquiv_comp,
      pullback.lift_fst_assoc, const_comp, yonedaEquiv_const, ← NatTrans.comp_app_apply,
      pullback.lift_fst, map_idArrow]
  let Φ : pullback q a ⟶ pullback (arrowsBetween.proj f g) a :=
    pullback.map _ _ _ _ i (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hi.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hΦ : Φ ≫ pullback.snd _ _ = pullback.snd q a :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hv : IsStronglyInitial (Φ.app _ v₀) := (leftFibrations.isStronglyInitial_app_iff
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (IsPullback.of_hasPullback q a) hq)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (IsPullback.of_hasPullback _ a) leftFibrations_arrowsBetween) Φ hΦ
    (isWeakEquivalence_onFibre_of_isPullback hi hw (IsPullback.of_hasPullback q a)
      (IsPullback.of_hasPullback _ a) hΦ (pullback.lift_fst _ _ _)) v₀).2 hv₀
  refine arrowsBetween.isUniversalArrow_of_isStronglyInitial_fibre a ?_ hv ?_ (he.trans ?_)
  · simp only [a, lift_snd_assoc, const_comp]
    rfl
  · rw [← NatTrans.comp_app_apply, hΦ, ← SSet.yonedaEquiv_comp, pullback.lift_snd,
      yonedaEquiv_const]
  · simp only [← NatTrans.comp_app_apply, Category.assoc, Φ, pullback.map]
    rw [pullback.lift_fst_assoc, Category.assoc, NatTrans.comp_app_apply, ← SSet.yonedaEquiv_comp,
      pullback.lift_fst_assoc, const_comp, yonedaEquiv_const]

end InfinityCat
