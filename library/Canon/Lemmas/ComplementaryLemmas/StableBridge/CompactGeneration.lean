import Canon.CategoryTheory.Presentable.DGCategory.Compact
import Canon.Lemmas.ComplementaryLemmas.StableBridge.Cubes
import Canon.Lemmas.InfinityCat.RightOrthogonalEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.InfinityCat.Stable.SuspensionCocones
import Canon.Lemmas.FurtherNotions.InfinityCat.Generation
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts

/-!
# Compact generation by loops and by colimits

A small set of compact objects of a stable infinity-category generates it when an object with
contractible spaces of maps from all their iterated loop objects is zero.  For a presentable stable
infinity-category this says that all objects are obtained from the set by colimits and fibres.

## Main results

* `ComplementaryLemmas.isLoop_iff_isSuspension`: loop objects are desuspensions.
* `ComplementaryLemmas.isCompactlyGenerated_iff`: the two notions of compact generation agree.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat FurtherNotions.Generation

namespace ComplementaryLemmas

variable {C : SSet.{u}}

/-- Suspensions are loops in the opposite. -/
theorem isSuspension_op (hC : IsStableCategory C) {x y : C _⦋0⦌}
    (h : InfinityCat.IsSuspension C x y) :
    InfinityCat.IsSuspension C.op (opObjEquiv.symm y) (opObjEquiv.symm x) := by
  have := hC.quasicategory
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hF
  have hpb := (isPullbackSquare_iff_isPushoutSquare_of_stable hC (homOfVertex F)).2 hpo
  have key := isSuspension_of_square (opSquare (homOfVertex F)) (isZeroVertex_opSquare.2 h₀₁)
    ?_ ((isPullbackSquare_iff_opSquare _).1 hpb)
  · rwa [opSquare_app_vertex, opSquare_app_vertex] at key
  · rw [opSquare_app_vertex]
    exact (isZeroVertex_op_iff _).2 h₁₀

/-- **The loop objects of an object are the objects of which it is a suspension.** -/
theorem isLoop_iff_isSuspension (hC : IsStableCategory C) {x y : C _⦋0⦌} :
    SSet.IsLoop C x y ↔ InfinityCat.IsSuspension C y x := by
  have := hC.quasicategory
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory C.op.op := JoyalHorn.quasicategory_op
  let i : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
  exact isSuspension_iff_sset.symm.trans ⟨fun h ↦ (isEquivalence_of_isIso i.hom).isSuspension_app
    (isSuspension_op (isStableCategory_op hC) h), isSuspension_op hC⟩

/-- The iterated loop objects are the negative shifts, up to isomorphism. -/
theorem exists_isShift_of_isLoop (hC : IsStableCategory C) {x y : C _⦋0⦌}
    (h : Relation.ReflTransGen (SSet.IsLoop C) x y) : ∃ i : ℕ, IsShift C (-i) x y := by
  induction h with
  | refl => exact ⟨0, ⟨Iso.refl _⟩⟩
  | tail _ h ih =>
    obtain ⟨i, hi⟩ := ih
    have h₁ : IsShift C 1 _ _ := ⟨_, (isLoop_iff_isSuspension hC).1 h, ⟨Iso.refl _⟩⟩
    refine ⟨i + 1, ?_⟩
    rw [Nat.cast_succ, neg_add]
    exact SatakeTheory.DerivedFoundations.isShift_add hC hi (h₁.neg hC)

/-- Every negative shift is an iterated loop object, up to isomorphism. -/
theorem exists_isLoop_isShift (hC : IsStableCategory C) (x : C _⦋0⦌) (i : ℕ) :
    ∃ y, Relation.ReflTransGen (SSet.IsLoop C) x y ∧ IsShift C (-i) x y := by
  induction i with
  | zero => exact ⟨x, .refl, ⟨Iso.refl _⟩⟩
  | succ i ih =>
    obtain ⟨y, hy, hi⟩ := ih
    obtain ⟨z, hz⟩ := exists_isSuspension_to hC y
    have h₁ : IsShift C 1 _ _ := ⟨_, hz, ⟨Iso.refl _⟩⟩
    refine ⟨z, hy.tail ((isLoop_iff_isSuspension hC).2 hz), ?_⟩
    rw [Nat.cast_succ, neg_add]
    exact SatakeTheory.DerivedFoundations.isShift_add hC hi (h₁.neg hC)

/-- Generation by loops is generation by negative shifts. -/
theorem generates_iff (hC : IsStableCategory C) (G : Set (C _⦋0⦌)) :
    Generates G ↔ ∀ c : C _⦋0⦌, (∀ x ∈ G, ∀ y : C _⦋0⦌, Relation.ReflTransGen (SSet.IsLoop C) x y →
      trivialFibrations (toUnit (homSpace C y c))) → SSet.IsZeroObject C c := by
  have := hC.quasicategory
  refine ⟨fun hG c hc ↦ hG.isZeroVertex hC fun x hx n y h ↦ ?_,
    fun h c hc ↦ h c fun x hx y hy ↦ ?_⟩
  · obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact subsingleton_hom_of_isIteratedSuspension hC h (hc x hx x .refl)
    · obtain ⟨z, hz, hm⟩ := exists_isLoop_isShift hC x m
      have := subsingleton_hom_of_contractible (hc x hx z hz)
      obtain ⟨e⟩ := hm.nonempty_iso hC (Iso.refl _) h
      exact (e.homCongr (Iso.refl (hoObj c))).symm.subsingleton
  · obtain ⟨i, hi⟩ := exists_isShift_of_isLoop hC hy
    exact hc x hx i y hi

/-- **The two notions of compact generation agree** for a presentable infinity-category. -/
theorem isCompactlyGenerated_iff [Quasicategory C] (hpr : InfinityCat.IsPresentable.{w} C) :
    SSet.IsCompactlyGenerated.{w} C ↔ ∃ G, IsCompactlyGeneratedBy.{w} C G := by
  refine ⟨fun ⟨h, _, G, hG, hc, hd⟩ ↦ ?_, fun ⟨G, h⟩ ↦ ?_⟩
  · have hC := isStableCategory_of_isStable h
    exact ⟨G, (isCompactlyGeneratedBy_iff hC hpr G).2 ⟨hG, hc, (generates_iff hC G).2 hd⟩⟩
  · obtain ⟨hG, hc, hd⟩ := (isCompactlyGeneratedBy_iff h.1 hpr G).1 h
    exact ⟨isStable_of_isStableCategory h.1, hpr.1, G, hG, hc, (generates_iff h.1 G).1 hd⟩

end ComplementaryLemmas
