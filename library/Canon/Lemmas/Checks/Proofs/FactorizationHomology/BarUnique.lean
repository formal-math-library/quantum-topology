/-
The simplicial object of a relative tensor product is unique up to equivalence.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.RelativeTensor
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.Lemmas.InfinityCat.ColimitUnique

/-!
# The bar construction is determined by the modules

A simplicial object in an ∞-category is determined up to equivalence by its pull-back along the
count of gaps of the disc-like open subsets of `[-1, 1]` that contain both end points.  So the
simplicial object in the definition of a relative tensor product is unique up to equivalence, and
so is its vertex.

## Main results

* `Checks.BarUnique.areNaturallyEquivalent_of_gapsMap`
* `Checks.BarUnique.exists_isInvertibleEdge`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Set InfinityCat
open FactorizationHomology FactorizationHomology.Bridge Canon
open scoped Simplicial

universe u

noncomputable section

namespace Checks.BarUnique

/-- Every number of gaps is that of a configuration whose gaps are not points. -/
theorem surjective_thickGaps : Function.Surjective GapData.thickGaps.obj := fun b ↦ by
  obtain ⟨⟨n⟩, rfl⟩ : ∃ n : SimplexCategory, op n = b := ⟨b.unop, rfl⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hi : ∀ i : Fin (n + 1), ((i : ℕ) : ℝ) ≤ n := fun i ↦ by
    exact_mod_cast Nat.lt_succ_iff.1 i.2
  exact ⟨⟨{
    deg := n
    start := fun i ↦ (i : ℕ) / (n + 1)
    stop := fun i ↦ ((i : ℕ) + 1 / 2) / (n + 1)
    start_le_stop := fun i ↦ (div_le_div_iff_of_pos_right hn).2 (by linarith)
    neg_one_lt := fun i ↦ neg_one_lt_zero.trans_le (by positivity)
    stop_lt_one := fun i ↦ (div_lt_one hn).2 (by linarith [hi i])
    separated := fun {i j} h ↦ (div_lt_div_iff_of_pos_right hn).2 (by
      have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      linarith) },
    fun i ↦ (div_lt_div_iff_of_pos_right hn).2 (by linarith)⟩, rfl⟩

variable {X : SSet.{u}} [SSet.Quasicategory X]

/-- Two diagrams on the opposite simplex category are equivalent when they are so on the
configurations of gaps. -/
theorem areNaturallyEquivalent_of_gaps
    {f f' : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⟶ X}
    (h : AreNaturallyEquivalent (SSet.uliftFunctor.{u, 0}.map (nerveMap GapData.gaps) ≫ f)
      (SSet.uliftFunctor.{u, 0}.map (nerveMap GapData.gaps) ≫ f')) :
    AreNaturallyEquivalent f f' := by
  obtain ⟨H, hH⟩ := areNaturallyEquivalent_iff.1 h
  have key := NerveSection.isEquivalentTo_of_pullback GapData.thickGaps
    (G := pointBase SimplexCategoryᵒᵖ)
    (F := (Functor.const (Discrete PUnit.{1})).obj X) (fun _ ↦ ‹SSet.Quasicategory X›)
    surjective_thickGaps GapData.isWeakEquivalence_structuredArrow_toOver
    (s := NerveSection.ofMap f) (t := NerveSection.ofMap f') ?_
  · obtain ⟨K, h₀, h₁, hK⟩ := key
    refine areNaturallyEquivalent_iff.2 ⟨SSet.Homotopy.ofCylinder (GapData.toUlift _ ≫ K.toMap)
      ?_ ?_, ?_⟩
    · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Eq.trans (congrArg (K.toMap.app m) (ULift.ext _ _ (Prod.ext rfl ?_))) (h₀ x.down)
      exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
    · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Eq.trans (congrArg (K.toMap.app m) (ULift.ext _ _ (Prod.ext rfl ?_))) (h₁ x.down)
      exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
    · intro x
      refine SSet.isEquivalenceEdge_of_edge_eq ?_ (hK x.down)
      rw [SSet.Edge.mk'_edge]
      refine congrArg (K.toMap.app (op ⦋1⦌)) (ULift.ext _ _ (Prod.ext ?_ ?_))
      · exact congrArg (fun r ↦ (nerve _).map (Quiver.Hom.op r) x.down) (Subsingleton.elim _ _)
      · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun i ↦ by fin_cases i <;> rfl)))
  · refine ⟨NerveSection.ofMap (SSet.uliftFunctor.{u, 0}.map (nerveMap GapData.thickIncl ▷ Δ[1]) ≫
      GapData.ofUlift _ ≫ H.h), fun {m} x ↦ ?_, fun {m} x ↦ ?_, fun x ↦ ?_⟩
    · have e := ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ m)
        (⟨(nerveMap GapData.thickIncl).app m x⟩ :
          (SSet.uliftFunctor.{u, 0}.obj (nerve GapData)).obj m)
      refine Eq.trans (congrArg (H.h.app m) (Prod.ext rfl ?_)) e
      exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
    · have e := ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ m)
        (⟨(nerveMap GapData.thickIncl).app m x⟩ :
          (SSet.uliftFunctor.{u, 0}.obj (nerve GapData)).obj m)
      refine Eq.trans (congrArg (H.h.app m) (Prod.ext rfl ?_)) e
      exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
    · refine SSet.isEquivalenceEdge_of_edge_eq ?_ (hH
        (⟨(nerveMap GapData.thickIncl).app (op ⦋0⦌) x⟩ :
          (SSet.uliftFunctor.{u, 0}.obj (nerve GapData)).obj (op ⦋0⦌)))
      refine congrArg (H.h.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
      · refine congrArg ULift.up (Eq.trans ?_
          (NatTrans.naturality_apply (nerveMap GapData.thickIncl)
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x).symm)
        exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ ↦ (nerve _).map (Quiver.Hom.op r) _)
          (Subsingleton.elim _ _)
      · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun i ↦ by fin_cases i <;> rfl)))

/-- **A simplicial object is determined by its pull-back along the count of gaps.** -/
theorem areNaturallyEquivalent_of_gapsMap {W : SSet.{u + 1}} [SSet.Quasicategory W]
    {S S' : NDelta.{u + 1} 1 ⟶ W}
    (h : AreNaturallyEquivalent (IntervalOp.Disc.gapsMap.{u} ≫ S)
      (IntervalOp.Disc.gapsMap.{u} ≫ S')) : AreNaturallyEquivalent S S' := by
  let e := GapData.discsIso.{u}
  let s := GapData.simplicesIso.{u}
  have h₁ := h.comp_left e.hom
  rw [← Category.assoc, ← Category.assoc, GapData.discsIso_gaps, Category.assoc, Category.assoc]
    at h₁
  have h₂ := (areNaturallyEquivalent_of_gaps h₁).comp_left s.inv
  rwa [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at h₂

/-- The simplicial object whose pull-back along the count of gaps is a given diagram on the
disc-like subsets with both end points is unique up to equivalence, whatever the cocones. -/
theorem areNaturallyEquivalent_of_cocones {W : SSet.{u + 1}} [SSet.Quasicategory W]
    {h h' : nerve EndsDisc.{u} ⊗ Δ[1] ⟶ W} (h₀ : SSet.ι₀ ≫ h = SSet.ι₀ ≫ h')
    {bar bar' : NDelta.{u + 1} 1 ⊗ Δ[1] ⟶ W}
    (e : AreNaturallyEquivalent h (IntervalOp.Disc.gapsMap.{u} ▷ Δ[1] ≫ bar))
    (e' : AreNaturallyEquivalent h' (IntervalOp.Disc.gapsMap.{u} ▷ Δ[1] ≫ bar')) :
    AreNaturallyEquivalent (SSet.ι₀ ≫ bar) (SSet.ι₀ ≫ bar') := by
  refine areNaturallyEquivalent_of_gapsMap ?_
  have e₁ := e.comp_left SSet.ι₀
  have e₂ := e'.comp_left SSet.ι₀
  rw [SSet.ι₀_comp_assoc] at e₁ e₂
  exact e₁.symm_of_quasicategory.trans_of_quasicategory (h₀ ▸ e₂)

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {B B' : (IntervalOp.{u} univ).1 ⟶ V}
  {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}
  {c c' : nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ V}

/-- **The relative tensor product of a pair of modules is unique up to equivalence.** -/
theorem exists_isInvertibleEdge (hc : IsRelativeTensorProduct q B T c)
    (hc' : IsRelativeTensorProduct q B' T c') :
    ∃ (h h' : nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
      (x x' : (underlying q : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying q).ι = c ∧ h' ≫ (underlying q).ι = c' ∧ SSet.ι₁ ≫ h = SSet.const x ∧
        SSet.ι₁ ≫ h' = SSet.const x' ∧ ∃ e : SSet.Edge x x', IsInvertibleEdge e := by
  obtain ⟨h, x, hh, hx, hcol⟩ := isColimitCocone_containsEnds_of_isRelativeTensorProduct hc
  obtain ⟨h', x', hh', hx', hcol'⟩ := isColimitCocone_containsEnds_of_isRelativeTensorProduct hc'
  have h₀ : SSet.ι₀ ≫ h = SSet.ι₀ ≫ h' := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, Category.assoc, hh, hh', hc.2.1, hc'.2.1]
  exact ⟨h, h', x, x', hh, hh', hx, hx', hcol.exists_isInvertibleEdge hcol'
    (by rw [SSet.ι₀_comp_assoc, SSet.ι₀_comp_assoc, h₀])⟩

end Checks.BarUnique
