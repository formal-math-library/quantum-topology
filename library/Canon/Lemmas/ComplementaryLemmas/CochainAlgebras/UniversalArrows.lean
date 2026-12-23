import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.ColimitOfPoints
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration

/-!
# Universal arrows out of colimits of constant diagrams

Let `x` be the colimit of a constant diagram of shape `K` at an object `c`, and let `G` be a functor
from an infinity-category with colimits of shape `K`. If there is a universal arrow from `c` to `G`,
there is one from `x`.

## Main results

* `ComplementaryLemmas.CochainAlgebras.exists_isStronglyInitial_underObjects`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat FoundationalLemmas.SigmaInfinity

noncomputable section

namespace ComplementaryLemmas.CochainAlgebras

variable {C D K T : SSet.{u}}

/-- Let a left fibration be corepresented over `c`. The diagrams of shape `K` in it are
corepresented if the base has colimits of shape `K`. -/
theorem exists_isStronglyInitial_powers [Quasicategory C] {q : T ⟶ C} (hq : SSet.leftFibrations q)
    {t : T _⦋0⦌} (ht : IsStronglyInitial t) (hC : HasColimitsOfShape K C) :
    ∃ z : (powers K q).left _⦋0⦌, IsStronglyInitial z := by
  let c := q.app _ t
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c
  let a : (altSlice p) _⦋0⦌ :=
    altSlice.coconeVertexOf (SSet.const c) c (comp_const _ _) (comp_const _ _)
  have ha : (altSlice.forget p).app _ a = c := SSet.yonedaEquiv_const c
  have hA := altSlice.leftFibrations_forget p
  have hai : IsStronglyInitial a := HomInitial.isStronglyInitial_identity c
  obtain ⟨g, hg, hgt⟩ := hA.exists_map_of_isStronglyInitial q ht a ha
  obtain ⟨f, hf, hfa⟩ := hq.exists_map_of_isStronglyInitial (altSlice.forget p) hai t ha.symm
  obtain ⟨H, h₀, h₁, hH⟩ := hq.exists_homotopy_of_isStronglyInitial ht (𝟙 T) (g ≫ f)
    (by rw [Category.id_comp, Category.assoc, hf, hg])
    ((congrArg (f.app _) hgt).trans hfa).symm
  obtain ⟨H', h₀', h₁', hH'⟩ :=
    hA.exists_homotopy_of_isStronglyInitial hai (𝟙 _) (f ≫ g)
    (by rw [Category.id_comp, Category.assoc, hg, hf])
    ((congrArg (g.app _) hfa).trans hgt).symm
  rw [Category.id_comp] at hH hH'
  have hE := isEquivalence_powersMap (K := K) hA hq hf hg hH' h₀' h₁' hH h₀ h₁
  obtain ⟨h, x, hh₀, hh⟩ := hC (SSet.const c)
  have := isIso_powersToSlice K c
  have hv := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hh₀ hh.1).1 hh
  have hv' := (isStronglyInitial_app_iff_of_isIso (inv (powersToSlice K c)) _).2 hv
  exact ⟨_, hE.isStronglyInitial_app hv'⟩

/-- The diagrams of shape `K` in the objects under `c` are the cocones on the constant diagram at
`c` whose apex is a value. -/
theorem exists_isPullback_powers (G : D ⟶ C) (c : C _⦋0⦌) : ∃ Θ,
    IsPullback Θ (powers K (underObjects.base G c)).hom
      (altSlice.forget (SSet.const c : K ⟶ C)) G := by
  let P := powers K (underObjects.base G c)
  let ev : K ⊗ P.left ⟶ underObjects G c := diagramPointsEval (𝟙 P.left)
  have hev : ev ≫ underObjects.base G c = snd _ _ ≫ P.hom := diagramPointsEval_id_comp K _
  let Θ : P.left ⟶ altSlice (SSet.const c : K ⟶ C) :=
    altSlice.lift (underObjects.homotopy ev) (P.hom ≫ G)
      ((underObjects.homotopy_ends ev).1.trans (comp_const _ _).symm)
      ((underObjects.homotopy_ends ev).2.trans (by rw [hev, Category.assoc]))
  have hΘ : Θ ≫ altSlice.forget _ = P.hom ≫ G := altSlice.lift_forget' _ _ _ _
  have key : ∀ s : Limits.PullbackCone (altSlice.forget (SSet.const c : K ⟶ C)) G,
      ∃ l : s.pt ⟶ P.left, l ≫ Θ = s.fst ∧ l ≫ P.hom = s.snd ∧
        ∀ m : s.pt ⟶ P.left, m ≫ Θ = s.fst → m ≫ P.hom = s.snd → m = l := fun s => by
    obtain ⟨H, v, h₀, h₁, hs⟩ := altSlice.exists_lift_eq s.fst
    have hv : v = s.snd ≫ G := by
      rw [← s.condition, ← hs, altSlice.lift_forget']
    have hU : underObjects.mk (c := c) (snd K s.pt ≫ s.snd) H (h₀.trans (comp_const _ _))
        (h₁.trans (by rw [hv, Category.assoc])) ≫ underObjects.base G c = K ◁ s.snd ≫ snd K D := by
      rw [underObjects.mk_base, whiskerLeft_snd]
    refine ⟨diagramPointsLift _ s.snd hU, ?_, diagramPointsLift_hom _ _ _, fun m hm hm' => ?_⟩
    · rw [← hs, altSlice.comp_lift]
      congr 1
      · rw [← underObjects.homotopy_comp, diagramPointsEval_naturality, Category.comp_id,
          diagramPointsEval_lift, underObjects.homotopy_mk]
      · rw [diagramPointsLift_hom_assoc, hv]
    · refine diagramPoints_hom_ext ?_ (hm'.trans (diagramPointsLift_hom _ _ _).symm)
      rw [diagramPointsEval_lift]
      rw [← hs, altSlice.comp_lift] at hm
      refine underObjects.hom_ext ?_ ?_
      · rw [underObjects.mk_base]
        refine (diagramPointsEval_comp m).trans ?_
        rw [hm', whiskerLeft_snd]
      · rw [underObjects.homotopy_mk, ← (altSlice.eq_of_lift_eq hm).1, ← underObjects.homotopy_comp,
          diagramPointsEval_naturality, Category.comp_id]
  exact ⟨Θ, ⟨hΘ⟩, ⟨Limits.PullbackCone.isLimitAux' _ fun s => ⟨(key s).choose,
    (key s).choose_spec.1, (key s).choose_spec.2.1, (key s).choose_spec.2.2 _⟩⟩⟩

/-- **Universal arrows out of colimits.** Let `x` be the colimit of a constant diagram of shape `K`
at `c`. If there is a universal arrow from `c` to `G`, and the source of `G` has colimits of shape
`K`, then there is one from `x` to `G`. -/
theorem exists_isStronglyInitial_underObjects [Quasicategory C] [Quasicategory D] {G : D ⟶ C}
    {c x : C _⦋0⦌} {h : K ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ h = SSet.const c) (hh : IsColimitCocone h x)
    (hD : HasColimitsOfShape K D) {t : (underObjects G c) _⦋0⦌} (ht : IsStronglyInitial t) :
    ∃ v : (underObjects G x) _⦋0⦌, IsStronglyInitial v := by
  obtain ⟨i, hi, hix⟩ := underObjects.isStronglyInitial_id x
  have hA := altSlice.leftFibrations_forget (SSet.const c : K ⟶ C)
  have hB := underObjects.leftFibrations_base (𝟙 C) x
  have hv := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x h₀ hh.1).1 hh
  obtain ⟨e, he⟩ := (SatakeTheory.ClassifiedFibration.exists_isEquivalenceOver_iff hA hB hv).2
    ⟨i, hix.trans (SSet.yonedaEquiv_const x).symm, hi⟩
  obtain ⟨Θ, hΘ⟩ := exists_isPullback_powers (K := K) G c
  obtain ⟨e', -, he'⟩ := he.exists_baseChange (leftFibrations.isCoCartesianFibration hA)
    (leftFibrations.isCoCartesianFibration hB) hΘ (underObjects.isPullback_toArrowsUnder G x)
  obtain ⟨z, hz⟩ := exists_isStronglyInitial_powers (underObjects.leftFibrations_base G c) ht hD
  have := (leftFibrations_diagramPoints (ψ := snd K D) (W := Over.mk (underObjects.base G c))
    (underObjects.leftFibrations_base G c)).innerFibration
  have : Quasicategory (powers K (underObjects.base G c)).left :=
    quasicategory_of_innerFibration (powers K (underObjects.base G c)).hom
  have := underObjects.quasicategory G x
  exact ⟨_, he'.isEquivalence.isStronglyInitial_app hz⟩

end ComplementaryLemmas.CochainAlgebras
