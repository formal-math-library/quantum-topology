import Canon.HigherFusion.Condensation.Proofs.Fibration.Slice
import Canon.HigherFusion.Condensation.Proofs.Presheaves.EnrichmentSegal
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# The Yoneda lemma at every level

In the enriched category of a family over a base the morphisms from a slice into a right
fibration are, level by level, the fibre of the level `(0, k)` of the fibration over the object
of the slice: evaluation at the point of the slice makes a homotopy pullback square.

## Main definitions

* `HigherFusion.Condensation.pointEval B y E`: evaluation at the point of the slice.

## Main results

* `HigherFusion.Condensation.IsRightFibration.restrictsTrivially_slicePoint_whiskerRight`
* `HigherFusion.Condensation.isHomotopyPullback_pointEval`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ}

/-- Inclusion of the point of a slice of any diagram, times any diagram, restricts trivially over
a right fibration. -/
theorem IsRightFibration.restrictsTrivially_slicePoint_whiskerRight
    {B E W : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B} (hp : IsRightFibration p)
    (hB : IsInjectivelyFibrant B) (y : (W.obj (op fun _ => ⦋0⦌)) _⦋0⦌)
    (R : MultiSimplicialSpace.{u} (n + 1)) : RestrictsTrivially p (slicePoint W y ▷ R) := by
  have he : ∀ v, cylinderEnd (slice W y ⊗ R) v ≫ (α_ _ _ _).inv =
      cylinderEnd (slice W y) v ▷ R := fun v => by
    refine NatTrans.ext (funext fun k => SSet.hom_ext fun m => ?_)
    ext ⟨σ, r⟩
    rfl
  have : Mono (slicePoint W y ▷ R) := by
    have : ∀ k, Mono ((slicePoint W y ▷ R).app k) := fun k => by
      have : ∀ m, Mono (((slicePoint W y ▷ R).app k).app m) := fun m =>
        (mono_iff_injective _).2 fun a b h => Prod.ext
          (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)))
          (congrArg (fun t : ((slice W y ⊗ R).obj k).obj m => t.2) h)
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  refine hp.restrictsTrivially_of_deformation hB _ (sliceRetraction W y ▷ R) ?_
    ((α_ _ _ _).inv ≫ sliceDeformation W y ▷ R) ?_ ?_ ?_
  · rw [← comp_whiskerRight, basePoint_hom_ext (slicePoint W y ≫ sliceRetraction W y) (𝟙 _),
      id_whiskerRight]
  · rw [← Category.assoc, he, ← comp_whiskerRight, cylinderEnd_zero_sliceDeformation,
      id_whiskerRight]
  · rw [← Category.assoc, he, ← comp_whiskerRight, cylinderEnd_one_sliceDeformation,
      comp_whiskerRight]
  · rw [← Category.assoc, cylinderMap, associator_inv_naturality_middle, Category.assoc,
      ← comp_whiskerRight, ← cylinderMap, cylinderMap_sliceDeformation, comp_whiskerRight,
      ← Category.assoc]
    congr 1

variable (B : MultiSimplicialSpace.{u} (n + 1)) (y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌)

/-- The slice over `y`, over the base. -/
abbrev sliceOver : Over B := Over.mk (sliceProj B y)

/-- A diagram mapped to the slice at its point, paired with itself. -/
def atSlicePoint (R : MultiSimplicialSpace.{u} (n + 1)) : R ⟶ slice B y ⊗ R :=
  lift ({ app := fun k =>
            { app := fun m => ↾fun _ => ⟨degenerateAt B y _ m,
                fun c g _ => degenerateAt_map B y g.op m⟩
              naturality := fun m m' θ => by
                ext x
                exact Subtype.ext (degenerateAt_simplexMap B y _ θ).symm }
          naturality := fun k k' f => by
            ext m x
            exact Subtype.ext (degenerateAt_map B y _ m).symm } : R ⟶ slice B y) (𝟙 R)

/-- Pairing is natural. -/
theorem atSlicePoint_naturality {R R' : MultiSimplicialSpace.{u} (n + 1)} (f : R ⟶ R') :
    atSlicePoint B y R ≫ slice B y ◁ f = f ≫ atSlicePoint B y R' := by
  refine NatTrans.ext (funext fun k => SSet.hom_ext fun m => ?_)
  ext r
  rfl

/-- The forgetful maps of the morphisms are natural in the index. -/
theorem mapsAlongForget_naturality {B : MultiSimplicialSpace.{u} (n + 1)} (x z : Over B)
    {k k' : (MultiSimplex n)ᵒᵖ} (φ : k ⟶ k') :
    (mapsAlongLevels x z).map φ ≫ mapsAlongForget x z k' = mapsAlongForget x z k ≫
      mapSpace.precomp (x.left ◁ mapSpace.uliftCorepMap ((zeroFirst n).map φ.unop).op) z.left := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_
  refine (congrArg (fun g => (levelShapeAssoc x.left k'.unop l.unop).hom ≫ (x.left ◁ g) ≫ f.1)
    (levelShape_map_left φ.unop l.unop)).trans ?_
  refine NatTrans.ext (funext fun j => SSet.hom_ext fun m => ?_)
  ext z
  rfl

/-- Evaluation of the morphisms out of a slice at its point. -/
noncomputable def pointEval (E : Over B) :
    mapsAlongLevels (sliceOver B y) E ⟶
      (NUpleSimplicialSpace.curry (n := n) E.left).obj (op ⦋0⦌) where
  app k := mapsAlongForget (sliceOver B y) E k ≫
    mapSpace.precomp (atSlicePoint B y _) E.left ≫
      (mapSpace.evalUliftCorep (op ((zeroFirst n).obj k.unop)) E.left).hom
  naturality k k' φ := by
    have h := mapsAlongForget_naturality (sliceOver B y) E φ
    have e := mapSpace.precomp_uliftCorepMap ((zeroFirst n).map φ.unop).op E.left
    have h' : mapSpace.precomp
          (slice B y ◁ mapSpace.uliftCorepMap ((zeroFirst n).map φ.unop).op) E.left ≫
        mapSpace.precomp (atSlicePoint B y _) E.left =
      mapSpace.precomp (atSlicePoint B y _) E.left ≫
        mapSpace.precomp (mapSpace.uliftCorepMap ((zeroFirst n).map φ.unop).op) E.left := by
      rw [← mapSpace.precomp_comp, atSlicePoint_naturality, mapSpace.precomp_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      ((Category.assoc _ _ _).trans ?_))
    refine Eq.trans (congrArg (mapsAlongForget _ E k ≫ ·) ?_) (Category.assoc _ _ _).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans
      ((Category.assoc _ _ _).trans ((congrArg (mapSpace.precomp _ E.left ≫ ·) e).trans
        (Category.assoc _ _ _).symm)))

variable {B y}

/-- The square of evaluation at the point commutes. -/
theorem pointEval_w (E : Over B) :
    pointEval B y E ≫ (NUpleSimplicialSpace.curryMap (n := n) E.hom).app (op ⦋0⦌) =
      mapsAlongUnit (sliceOver B y) E ≫ NUpleSimplicialSpace.objPoint (n := n) B y := by
  ext k l f
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app f.2 _) l) _).trans ?_
  exact degenerateAt_map B y _ l

/-- **The Yoneda lemma at every level**: the morphisms from a slice to a right fibration are the
homotopy fibre of its level `(0, k)` over the object of the slice. -/
theorem isHomotopyPullback_pointEval {E : Over B} (hp : IsRightFibration E.hom)
    (hB : IsInjectivelyFibrant B) (k : (MultiSimplex n)ᵒᵖ) :
    IsHomotopyPullback ((pointEval B y E).app k) ((mapsAlongUnit (sliceOver B y) E).app k)
      (((NUpleSimplicialSpace.curryMap (n := n) E.hom).app (op ⦋0⦌)).app k)
      ((NUpleSimplicialSpace.objPoint (n := n) B y).app k) := by
  let z : (MultiSimplex (n + 1))ᵒᵖ := op ((zeroFirst n).obj k.unop)
  let R : MultiSimplicialSpace.{u} (n + 1) := mapSpace.uliftCorep z
  let j : R ⟶ slice B y ⊗ R := atSlicePoint B y R
  let b : R ⟶ B := j ≫ alongBase (sliceOver B y) k
  have hw := NatTrans.congr_app (pointEval_w (y := y) E) k
  have hE := hp.isInjectiveFibration.isInjectivelyFibrant hB
  have := hE.kanComplex_obj z
  have := hB.kanComplex_obj z
  have := kanComplex_stdSimplex_zero.{u}
  have hT : RestrictsTrivially E.hom j := by
    let e : R ≅ basePoint ⊗ R :=
      { hom := lift ({ app := fun c =>
                          { app := fun m => ↾fun _ => ⟨(Quiver.Hom.op
                              (fun _ => SimplexCategory.const _ _ 0) :
                              op (fun _ : Fin (n + 1) => ⦋0⦌) ⟶ op c.unop)⟩
                            naturality := fun _ _ _ => rfl }
                       naturality := fun _ _ _ => by
                        ext m x
                        exact ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun _ =>
                          Subsingleton.elim _ _)) } : R ⟶ basePoint) (𝟙 R)
        inv := snd _ _
        hom_inv_id := CartesianMonoidalCategory.lift_snd _ _
        inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (basePoint_hom_ext _ _)
          (by simp) }
    have he : j = e.hom ≫ slicePoint B y ▷ R := by
      refine NatTrans.ext (funext fun c => SSet.hom_ext fun m => ?_)
      ext r
      rfl
    have : ∀ c, IsIso (e.hom.app c) := fun c => (e.app c).isIso_hom
    rw [he]
    exact (RestrictsTrivially.of_levelwise hp.isInjectiveFibration
      fun c => IsWeakEquivalence.of_isIso (e.hom.app c)).comp
      (hp.restrictsTrivially_slicePoint_whiskerRight hB y R)
  let r := restrictOver E.hom j (b := b) (b' := alongBase (sliceOver B y) k) rfl
  let i := (isPullback_mapsAlongForget (sliceOver B y) E k).isoIsPullback _ _
    (mapsOver.isPullback E.hom (alongBase (sliceOver B y) k))
  have hi : i.hom ≫ mapsOver.forget _ _ = mapsAlongForget (sliceOver B y) E k :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  have := kanComplex_mapsOver hp.isInjectiveFibration b
  have := kanComplex_mapsOver hp.isInjectiveFibration (alongBase (sliceOver B y) k)
  let v : mapsOver E.hom b ⟶ E.left.obj z :=
    mapsOver.forget E.hom b ≫ (mapSpace.evalUliftCorep z E.left).hom
  have hg : mapPoint b ≫ (mapSpace.evalUliftCorep z B).hom =
      (NUpleSimplicialSpace.objPoint (n := n) B y).app k := by
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    rw [mapPoint, Equiv.apply_symm_apply]
    exact degenerateAt_map B y _ (op ⦋0⦌)
  have sq : IsPullback v (mapsOver.toPoint E.hom b)
      (((NUpleSimplicialSpace.curryMap (n := n) E.hom).app (op ⦋0⦌)).app k)
      ((NUpleSimplicialSpace.objPoint (n := n) B y).app k) :=
    (mapsOver.isPullback E.hom b).of_iso (Iso.refl _) (mapSpace.evalUliftCorep z E.left)
      (Iso.refl _) (mapSpace.evalUliftCorep z B) (Category.id_comp _).symm (by simp)
      (mapSpace.postcomp_evalUliftCorep z E.hom) (hg.trans (Category.id_comp _).symm)
  have : Fibration (E.hom.app z) := hp.isInjectiveFibration.fibration_app z
  have : SSet.KanComplex (((NUpleSimplicialSpace.curry (n := n) E.left).obj (op ⦋0⦌)).obj k) :=
    hE.kanComplex_obj z
  have : SSet.KanComplex (((NUpleSimplicialSpace.curry (n := n) B).obj (op ⦋0⦌)).obj k) :=
    hB.kanComplex_obj z
  have : SSet.KanComplex
      (((Functor.const (MultiSimplex n)ᵒᵖ).obj (Δ[0] : SSet.{u})).obj k) :=
    kanComplex_stdSimplex_zero
  have h₁ : HigherCat.IsWeakEquivalence (hoPullback.lift sq.w) :=
    isWeakEquivalence_hoPullback_lift_of_fibration_fst (f := E.hom.app z) sq
  have h₂ : HigherCat.IsWeakEquivalence (i.hom ≫ r) :=
    (isWeakEquivalence_of_isIso i.hom).comp
      (isWeakEquivalence_of_rlp_monomorphisms (hT.rlp_restrictOver rfl))
  have e₁ : (i.hom ≫ r) ≫ v = (pointEval B y E).app k := by
    simp only [v, Category.assoc, r, restrictOver_forget_assoc]
    rw [← Category.assoc, hi]
    rfl
  refine .of_isWeakEquivalence_lift hw ?_
  have h₃ := h₂.comp h₁
  exact Eq.mp (congrArg HigherCat.IsWeakEquivalence ((hoPullback.comp_lift sq.w (i.hom ≫ r)).trans
    (hoPullback.lift_congr _ e₁ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))) h₃

end HigherFusion.Condensation
