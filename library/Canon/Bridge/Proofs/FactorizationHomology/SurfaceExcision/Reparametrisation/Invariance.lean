/-
Algebras on the line are invariant under increasing reparametrisations.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Descent
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Reparametrisation.Motion
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionEdges
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionMap
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceTrans

/-!
# Algebras on the line do not depend on the parametrisation

An algebra on the line is equivalent, over pointed finite sets, to its restriction along the
images under any increasing continuous map `g` of the line: the common parts of the images
during short intervals of times give a section over the families with such intervals, which
descends to the families, and its restrictions to the times `0` and `1` are the two algebras.

## Main results

* `FactorizationHomology.Bridge.areNaturallyEquivalentOver_imageFunctor`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat
open FactorizationHomology.IntervalOp (Fam IsDiscLike)
open InfinityCat.Rectification (elements elementsBase elementsToTotal segalNerve sectionOfLift
  straighten)

noncomputable section

namespace FactorizationHomology.Bridge

/-- Morphisms of families with equal sources, equal targets and the same map of indices are
heterogeneously equal. -/
theorem fam_hom_heq {X X' Y Y' : Fam.{u} (univ : Set ℝ)} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y)
    (f' : X' ⟶ Y') (h : HEq f.down.1 f'.down.1) : HEq f f' := by
  subst hX hY
  exact heq_of_eq (Fam.hom_ext (eq_of_heq h))

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- An algebra on the line is equivalent to its restriction along the images under an increasing
continuous map of the line. -/
theorem areNaturallyEquivalentOver_imageFunctor
    {T : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶ V} (hT : IsE1Algebra q T) (g : ℝ → ℝ)
    (hg : Continuous g) (hm : StrictMono g) :
    AreNaturallyEquivalentOver q T (nerveMap (IntervalOp.imageFunctor.{u} g hg hm) ≫ T) := by
  have hq : IsSymmetricMonoidal q := hT.1
  have hc := hq.isCoCartesianFibration
  have : SSet.InnerFibration q := hc.1
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  let F := FinPtd.ofSegal.{u + 1} ⋙ straighten q
  have hF : ∀ i, SSet.Quasicategory (F.obj i) := fun _ =>
    Rectification.quasicategory_straightenObj hc _
  obtain ⟨l, hl⟩ := Rectification.exists_liftTotal hq (LineFamily.fromSmall.{u} ≫ T)
  have hlb : l ≫ elementsBase q =
      SSet.uliftFunctor.map (nerveMap LineFamily.gamma) ≫ segalNerve :=
    (Rectification.lift_elementsBase hl).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hT.2.1.1).trans LineFamily.fromSmall_proj))
  let s : Canon.NerveSection (nerveMap (Motion.toFamily g ⋙ LineFamily.gamma)) F :=
    (sectionOfLift (nerveMap LineFamily.gamma) l hlb).pullback (nerveMap (Motion.cores hg hm))
  have hs : ∀ e : ComposableArrows (Motion g) 1, Motion.isVertical g e.hom →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e)) := fun e he => by
    refine (Rectification.isEquivalenceEdge_sectionOfLift_iff hq hlb
      ((nerveMap (Motion.cores hg hm)).app (op ⦋1⦌) e)).2 ?_
    rw [hl]
    obtain ⟨⟨⟨X, J⟩, hJ⟩, ⟨⟨X', J'⟩, hJ'⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨h, he⟩ := he
    obtain rfl : X = X' := h
    have hf : f.hom.1 = 𝟙 X := he
    let A := ((Motion.cores hg hm).obj ⟨(X, J), hJ⟩).2
    let B := ((Motion.cores hg hm).obj ⟨(X, J'), hJ'⟩).2
    have hAB : ∀ i, IntervalOp.IsIsotopyEquivalence univ (A i).1 (B i).1 := fun i =>
      IntervalOp.isIsotopyEquivalence_motionCore hg hm J.nonneg J.le_one (leOfHom f.hom.2).1
        J'.le (leOfHom f.hom.2).2 (X.2 i).2 (hJ i)
    have hadm : Fam.IsAdmissible (Fam.of.{u} A) (Fam.of B) some :=
      ⟨fun _ _ _ hi hi' hne => absurd ((Option.some.inj hi).trans (Option.some.inj hi').symm) hne,
        fun i _ hi => (Option.some.inj hi) ▸ (hAB i).subset⟩
    refine isCoCartesianEdge_of_isEquivalenceEdge hc.1 ((isInvertibleEdge_iff_isEquivalenceEdge
      (Edge.mk' _)).1 (isInvertibleEdge_of_edge_eq ?_
        (LineFamily.isInvertibleEdge_app_homMk_some hT A B hAB hadm)))
    refine congrArg (T.app (op ⦋1⦌)) ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Fam.hom_ext (congrArg Subtype.val hf).symm
  obtain ⟨a, ha, -⟩ := Canon.NerveSection.exists_descent hF (Motion.isVerticalData hg hm) hs
  let Φ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (LineFamily ⥤ LineFamily) := fun t h₀ h₁ =>
    Motion.atTime g t h₀ h₁ ⋙ Motion.cores hg hm
  have hat : ∀ (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1),
      ∃ hb : (SSet.uliftFunctor.map (nerveMap (Φ t h₀ h₁)) ≫ l) ≫ elementsBase q =
          SSet.uliftFunctor.map (nerveMap LineFamily.gamma) ≫ segalNerve,
        (sectionOfLift (nerveMap LineFamily.gamma) _ hb).IsEquivalentTo a.app := fun t h₀ h₁ =>
    ⟨(Category.assoc _ _ _).trans ((congrArg (SSet.uliftFunctor.map _ ≫ ·) hlb).trans rfl),
      ha.pullback (nerveMap (Motion.atTime g t h₀ h₁))⟩
  obtain ⟨hb₀, e₀⟩ := hat 0 le_rfl zero_le_one
  obtain ⟨hb₁, e₁⟩ := hat 1 zero_le_one le_rfl
  have e := ((Rectification.isEquivalentTo_sectionOfLift_iff hq hb₀ hb₁).1
    (Canon.NerveSection.IsEquivalentTo.trans hF (t := a) e₀
      (Canon.NerveSection.IsEquivalentTo.symm hF e₁))).precomp_of_quasicategory
        LineFamily.toSmall.{u}
  have key : ∀ (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (H : Fam.{u} (univ : Set ℝ) ⥤ Fam.{u} univ),
      LineFamily.down ⋙ Φ t h₀ h₁ ⋙ LineFamily.up = H →
      LineFamily.toSmall ≫ (SSet.uliftFunctor.map (nerveMap (Φ t h₀ h₁)) ≫ l) ≫ elementsToTotal q =
        nerveMap H ≫ T := fun t h₀ h₁ H hH => by
    subst hH
    rw [Category.assoc, hl]
    rfl
  rw [key 0 le_rfl zero_le_one (𝟭 _) ?_, key 1 zero_le_one le_rfl
    (IntervalOp.imageFunctor.{u} g hg hm) ?_] at e
  · exact e
  all_goals
    refine CategoryTheory.Functor.hext (fun X => ?_) fun X Y f => fam_hom_heq ?_ ?_ _ _ HEq.rfl
  all_goals
    refine congrArg ULift.up (Sigma.ext rfl (heq_of_eq (funext fun i => Subtype.ext ?_)))
    first
      | exact (IntervalOp.motionCore_self g 1 _).trans (by rw [IntervalOp.linearPath_one]; rfl)
      | exact (IntervalOp.motionCore_self g 0 _).trans
          (by rw [IntervalOp.linearPath_zero]; exact image_id _)

end FactorizationHomology.Bridge
