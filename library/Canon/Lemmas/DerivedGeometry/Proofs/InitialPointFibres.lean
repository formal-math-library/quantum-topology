import Canon.DerivedGeometry.ClassicalPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Points over ordinary algebras of a corepresented prestack

Animated algebras contain the ordinary ones fully.  So when a prestack in groupoids has an initial
point and a map from its points to a left fibration over animated algebras sends that point to a
strongly initial one, the fibre of the left fibration over an ordinary algebra is the groupoid of
points over it.

## Main results

* `DerivedGeometry.ClassicalPrestack.isWeakEquivalence_fibre_of_isInitial`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open SSet InfinityCat

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (X : ClassicalPrestack k)

/-- **The fibres of a corepresented left fibration over ordinary algebras.** -/
theorem isWeakEquivalence_fibre_of_isInitial {Y : Over (animatedAlgebras k : SSet.{u + 1})}
    (hY : leftFibrations Y.hom) (η : X.animatedPoints ⟶ Y) {a : X.obj} (ha : Limits.IsInitial a)
    (hη : IsStronglyInitial (η.left.app (op ⦋0⦌) (ComposableArrows.mk₀ a))) (A : CommAlgCat.{u} k) :
    HigherCat.IsWeakEquivalence
      (pullback.map X.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) Y.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        η.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w η).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)) := by
  have := animatedAlgebras.quasicategory k
  have := hY.innerFibration
  have : Quasicategory Y.left := quasicategory_of_innerFibration Y.hom
  let G := animatedAlgebras.ofAlgebraFunctor k
  let f : X.points ⟶ pullback Y.hom G := pullback.lift η.left X.pointsProjection (Over.w η)
  have hf : f ≫ pullback.snd Y.hom G = X.pointsProjection := pullback.lift_snd _ _ _
  have hq : leftFibrations (pullback.snd Y.hom G) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) Y.hom G hY
  have : Quasicategory (pullback Y.hom G : SSet.{u + 1}) := by
    have := hq.innerFibration
    exact quasicategory_of_innerFibration (pullback.snd Y.hom G)
  let x : (pullback X.pointsProjection (𝟙 (nerve (CommAlgCat.{u} k)))) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const (X := Δ[0]) (ComposableArrows.mk₀ a))
      (SSet.const (X := Δ[0]) (X.pointsProjection.app _ (ComposableArrows.mk₀ a)))
      ((SSet.const_comp _ _).trans (Category.comp_id _).symm))
  have hx : IsStronglyInitial x := by
    refine (isStronglyInitial_app_iff_of_isIso
      (pullback.fst X.pointsProjection (𝟙 (nerve (CommAlgCat.{u} k)))) x).1 ?_
    refine Eq.mpr (congrArg IsStronglyInitial ?_) (?_ : IsStronglyInitial
      (ComposableArrows.mk₀ a : (nerve X.obj : SSet.{u + 1}) _⦋0⦌))
    · refine (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (SSet.yonedaEquiv_const _))
    · have : Quasicategory X.points := inferInstanceAs (Quasicategory (nerve X.obj))
      exact isStronglyInitial_of_isHomInitial ((isHomInitial_nerve_iff_isInitial a).2 ⟨ha⟩)
  let v := f.app (op ⦋0⦌) (ComposableArrows.mk₀ a)
  have hv₁ : (pullback.fst Y.hom G).app _ v = η.left.app (op ⦋0⦌) (ComposableArrows.mk₀ a) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ (Over.w η)) _) _
  have hv₂ : (pullback.snd Y.hom G).app _ v = X.pointsProjection.app (op ⦋0⦌) (ComposableArrows.mk₀ a) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hf _) _
  have hv : IsStronglyInitial v := by
    let d := (pullback.snd Y.hom G).app _ v
    have hd : Y.hom.app _ (η.left.app (op ⦋0⦌) (ComposableArrows.mk₀ a)) = G.app _ d :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) _) _).trans
        (congrArg (G.app _) hv₂.symm)
    let e₀ : Edge (η.left.app (op ⦋0⦌) (ComposableArrows.mk₀ a)) ((pullback.fst Y.hom G).app _ v) :=
      (Edge.id _).ofEq rfl hv₁.symm
    refine isStronglyInitial_pullback_of_edge hY hη v e₀
      ((e₀.map Y.hom).ofEq rfl ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := Y.hom) (g := G)) _) v))) rfl ?_
    have hu : ∀ {c} (e : Edge c (G.app _ d)), c = G.app _ d →
        e.edge = (Edge.id (G.app _ d)).edge → IsUniversalArrow G e := by
      intro c e hc he
      subst hc
      rw [Edge.ext he]
      exact isUniversalArrow_id_of_isHomotopyEquivalence G
        fun y => isFullyFaithful_iff.1 (isFullyFaithful_ofAlgebraFunctor k) d y
    refine hu _ hd ?_
    change Y.hom.app _ (Edge.id _).edge = _
    rw [Edge.id_edge, Edge.id_edge]
    exact (σ_naturality_apply Y.hom 0 _).trans
      (congrArg (ConcreteCategory.hom (SimplicialObject.σ (animatedAlgebras k) 0)) hd)
  have key := leftFibrations.isWeakEquivalence_fibre_of_isStronglyInitial
    X.leftFibrations_pointsProjection hq f hf (𝟙 _) hx ?_ (SSet.const (nerveEquiv.symm A))
  · let e : pullback (pullback.snd Y.hom G) (SSet.const (X := Δ[0]) (nerveEquiv.symm A) ≫ 𝟙 _) ≅
        pullback Y.hom (SSet.const (X := Δ[0]) (G.app _ (nerveEquiv.symm A))) :=
      pullback.congrHom rfl (Category.comp_id _) ≪≫ pullbackLeftPullbackSndIso Y.hom G _ ≪≫
        pullback.congrHom rfl (SSet.const_comp _ _)
    let e' : pullback X.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) ≅
        pullback X.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm A) ≫ 𝟙 _) :=
      pullback.congrHom rfl (Category.comp_id _).symm
    refine (congrArg HigherCat.IsWeakEquivalence ?_).mp
      (((HigherCat.isWeakEquivalence_of_isIso e'.hom).comp key).comp
        (HigherCat.isWeakEquivalence_of_isIso e.hom))
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    have he : e.hom ≫ pullback.fst _ _ =
        pullback.fst (pullback.snd Y.hom G) _ ≫ pullback.fst Y.hom G := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (((pullback.lift_fst _ _ _)).trans (Category.comp_id _))))).trans ?_)
      refine (congrArg (_ ≫ ·) (pullbackLeftPullbackSndIso_hom_fst _ _ _)).trans ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst Y.hom G)
        ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))
    have he' : e'.hom ≫ pullback.fst _ _ = pullback.fst X.pointsProjection _ := by
      exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (e'.hom ≫ ·) ((congrArg (_ ≫ ·) he).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst Y.hom G) (pullback.lift_fst _ _ _)).trans
          ((Category.assoc _ _ _).trans
            (congrArg (pullback.fst X.pointsProjection _ ≫ ·) (pullback.lift_fst _ _ _))))))).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.left) he')).trans
      (pullback.lift_fst _ _ _).symm
  · let F : pullback X.pointsProjection (𝟙 (nerve (CommAlgCat.{u} k))) ⟶
        pullback (pullback.snd Y.hom G) (𝟙 (nerve (CommAlgCat.{u} k))) :=
      pullback.map _ _ _ _ f (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hf.symm) rfl
    have : Quasicategory (pullback (pullback.snd Y.hom G) (𝟙 (nerve (CommAlgCat.{u} k))) :
        SSet.{u + 1}) := by
      have : InnerFibration (pullback.snd (pullback.snd Y.hom G)
          (𝟙 (nerve (CommAlgCat.{u} k)))) :=
        leftFibrations.innerFibration
          (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hq)
      exact quasicategory_of_innerFibration (pullback.snd _ _)
    refine (isStronglyInitial_app_iff_of_isIso
      (pullback.fst (pullback.snd Y.hom G) (𝟙 (nerve (CommAlgCat.{u} k)))) _).1 ?_
    refine Eq.mpr (congrArg IsStronglyInitial ?_) hv
    have h : SSet.yonedaEquiv.symm x ≫ F ≫ pullback.fst _ _ =
        SSet.const (X := Δ[0]) (ComposableArrows.mk₀ a) ≫ f := by
      rw [Equiv.symm_apply_apply]
      refine (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (pullback.lift_fst _ _ _))
    have h' : (F ≫ pullback.fst _ _).app (op ⦋0⦌) x = v :=
      SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp x _).symm.trans
        (h.trans ((SSet.const_comp _ _).trans ?_)))
    · exact h'
    · exact (SSet.yonedaEquiv.symm_apply_apply _).symm.trans
        (congrArg SSet.yonedaEquiv.symm (SSet.yonedaEquiv_const _))

end DerivedGeometry.ClassicalPrestack

end
