import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalDetection
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.BarConstruction
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.Proofs.ColimitObjects
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.FurtherNotions.GluedExcision.Ends
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.BarConstruction

/-!
# Colimits over the disc-like subsets of `[-1, 1]` as geometric realisations

The functor that counts the gaps of the disc-like open subsets of `[-1, 1]` with both end points is
cofinal.  Let a diagram on all disc-like open subsets invert isotopy equivalences and be, on the
subsets with both end points, a simplicial object composed with the count of gaps.  Then the diagram
and the simplicial object have the same colimits, and a cocone under the diagram is a colimit cocone
exactly when the cocone that it induces under the simplicial object is one.

## Main results

* `ComparisonTheorems.RelativeTensor.isCofinal_gaps`
* `ComparisonTheorems.RelativeTensor.hasColimitAt_iff_of_gaps`
* `ComparisonTheorems.RelativeTensor.exists_induced_cocone`
* `ComparisonTheorems.RelativeTensor.isColimitCocone_iff_of_induced`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat Set FactorizationHomology IntervalOp FurtherNotions.GluedExcision
  CobordismGeneral.Localisation FactorizationHomology.Bridge FurtherTheory
  ComparisonTheorems.IntervalModules

namespace ComparisonTheorems.RelativeTensor

/-- The count of gaps is a localization at the inclusions that keep the gaps. -/
theorem isLocalizationAt_gaps : IsLocalizationAt
    (fun e : (nerve EndsDisc.{u}) _⦋1⦌ => IsVertical gapCount
      (endsData.obj (ComposableArrows.left e)) (endsData.obj (ComposableArrows.right e)))
    gaps.{u} :=
  have : Quasicategory (NDelta.{u + 1} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u + 1} 1)ᵒᵖ))
  isLocalizationAt_comp_of_isEquivalence isLocalizationAt_gapsMap
    (isEquivalence_of_isIso simplexMap)

/-- **The count of gaps is cofinal.** -/
theorem isCofinal_gaps : InfinityCat.IsCofinal gaps.{u} := by
  refine (Export.isCofinal_iff_o _).2 (KanExtensions.isCofinal_of_isContractible_underSlices _
    (KanExtensions.isContractible_underSlices_of_isCofinalForColimits fun E _ d =>
      ⟨⟨fun ⟨h, x, h₀, hh⟩ => ⟨gaps ▷ Δ[1] ≫ h, x, by rw [ι₀_comp_assoc, h₀],
          (isColimitCocone_whiskerRight_iff_of_isLocalizationAt isLocalizationAt_gaps hh.1).2
            hh⟩, fun ⟨h, x, h₀, hh⟩ => ?_⟩,
        fun h x _ hh => (isColimitCocone_whiskerRight_iff_of_isLocalizationAt
          isLocalizationAt_gaps hh.1).2 hh⟩))
  obtain ⟨b, hb, hb'⟩ := exists_isColimitCocone_of_isLocalizationAt isLocalizationAt_gaps
    isColimitCocone_const_endsDisc hh fun e he => by
      rw [h₀]
      exact LocalizationExistence.isInvertibleEdge_app d (isLocalizationAt_gaps.1 e he)
  obtain ⟨b', h₀', hb''⟩ := hb.exists_of_areNaturallyEquivalent_of_apex (p' := d)
    (areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp isLocalizationAt_gaps ‹_›
      (natEquiv_symm (natEquiv_of_areNaturallyEquivalent (by
        rw [← h₀, ← ι₀_comp_assoc]
        exact hb'.comp_left ι₀)))))
  exact ⟨b', x, h₀', hb''⟩

variable {W : SSet.{u + 1}} [Quasicategory W] {x : W _⦋0⦌}

/-- A diagram on the disc-like subsets that inverts isotopy equivalences has the same colimits as
its restriction to the subsets that contain both ends. -/
theorem hasColimitAt_containsEnds_iff {d : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⟶ W}
    (hinv : ∀ {U U' : Disc.{u} (Icc (-1 : ℝ) 1)} (a : U ⟶ U'),
      IsIsotopyEquivalence (Icc (-1) 1) U.down.1 U'.down.1 →
        IsInvertibleEdge (Edge.mk' (d.app (op ⦋1⦌) (ComposableArrows.mk₁ a)))) :
    HasColimitAt (nerveMap Disc.containsEnds.ι ≫ d) x ↔ HasColimitAt d x := by
  have hA : Monotone (Subtype.val : ApartSet.{u} → DiscLikeSet.{u}) := fun _ _ h => h
  let j : nerve ApartSet.{u} ⟶ nerve (Disc.{u} (Icc (-1 : ℝ) 1)) :=
    nerveMap hA.functor ≫ discChains.inv
  let α : WideSet.monotone_toApart.{u}.functor ⋙ hA.functor ⟶ WideSet.monotone_snd.{u}.functor :=
    { app := fun p => homOfLE (core_subset : core p.1.1.ofDual p.1.2.down.1 ⊆ p.1.2.down.1)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  have h₁ : HasColimitAt (nerveMap Disc.containsEnds.ι ≫ d) x ↔ HasColimitAt (j ≫ d) x :=
    hasColimitAt_comp_iff ((isCofinal_iso_comp_iff endsChains _).2 EndsSet.isLeftCofinal_toApart)
      (j ≫ d)
  have h₂ := hasColimitAt_comp_iff WideSet.isLeftCofinal_toApart (x := x) (j ≫ d)
  have h₃ := hasColimitAt_comp_iff (WideSet.isLeftCofinal_snd.comp_iso discChains.symm) (x := x) d
  rw [h₁, ← h₂, ← h₃]
  refine hasColimitAt_congr ⟨nerveHomotopy α ≫ discChains.inv ≫ d, ?_, ?_, fun p => ?_⟩
  · rw [← Category.assoc, ι₀_nerveHomotopy]
    rfl
  · rw [← Category.assoc, ι₁_nerveHomotopy, Category.assoc]
    rfl
  · obtain ⟨p, rfl⟩ := nerveEquiv.symm.surjective p
    refine isInvertibleEdge_of_edge_eq ?_ (hinv (U := p.toApart.1) (U' := p.1.2)
      ⟨⟨core_subset⟩⟩ (isIsotopyEquivalence_core p.1.2.down.2 p.2.2.1 p.2.2.2))
    refine Eq.trans ?_ ((component_comp _ _ _).trans
      (congrArg _ (component_nerveHomotopy α p))).symm
    rfl

variable {d : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⟶ W}
  (hinv : ∀ {U U' : Disc.{u} (Icc (-1 : ℝ) 1)} (a : U ⟶ U'),
    IsIsotopyEquivalence (Icc (-1) 1) U.down.1 U'.down.1 →
      IsInvertibleEdge (Edge.mk' (d.app (op ⦋1⦌) (ComposableArrows.mk₁ a))))
  {S : nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ) ⟶ W}

include hinv in
/-- **Colimits over the disc-like subsets as geometric realisations.**  If a diagram on the
disc-like subsets inverts isotopy equivalences and depends, on the subsets that contain both ends,
only on the gaps, then its colimits are those of the simplicial object. -/
theorem hasColimitAt_iff_of_gaps
    (hS : AreNaturallyEquivalent (nerveMap Disc.containsEnds.ι ≫ d) (gaps ≫ S)) :
    HasColimitAt d x ↔ HasColimitAt S x :=
  (hasColimitAt_containsEnds_iff hinv).symm.trans
    ((hasColimitAt_congr hS).trans (hasColimitAt_comp_iff isCofinal_gaps S))

/-- A cocone under a diagram that depends, on the subsets that contain both ends, only on the gaps
induces a cocone under the simplicial object. -/
theorem exists_induced_cocone
    (hS : AreNaturallyEquivalent (nerveMap Disc.containsEnds.ι ≫ d) (gaps ≫ S))
    {c : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ W} (h₀ : ι₀ ≫ c = d)
    (h₁ : ι₁ ≫ c = SSet.const x) :
    ∃ h : nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ) ⊗ Δ[1] ⟶ W, ι₀ ≫ h = S ∧ ι₁ ≫ h = SSet.const x ∧
      AreNaturallyEquivalent (nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ c)
        (gaps ▷ Δ[1] ≫ h) := by
  obtain ⟨b, hb, hb'⟩ := exists_cocone_of_isLocalizationAt isLocalizationAt_gaps
    (c := nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ c) (x := x)
    (by rw [ι₁_comp_assoc, h₁, comp_const]) fun e he => by
      rw [ι₀_comp_assoc, h₀]
      refine (isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent
        hS (Edge.mk' e)).2 ((isInvertibleEdge_iff_edge _).2 ?_))
      exact LocalizationExistence.isInvertibleEdge_app S (isLocalizationAt_gaps.1 e he)
  have hb₀ := hb'.comp_left ι₀
  rw [ι₀_comp_assoc, h₀, ι₀_comp_assoc] at hb₀
  obtain ⟨h, hh₀, hh₁, hh⟩ := exists_cocone_of_areNaturallyEquivalent hb
    (areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp isLocalizationAt_gaps ‹_›
      (natEquiv_of_areNaturallyEquivalent (hb₀.symm.trans hS))))
  exact ⟨h, hh₀, hh₁, hb'.trans (hh.comp_left _)⟩

include hinv in
/-- A cocone under a diagram that inverts isotopy equivalences is a colimit cocone exactly when a
cocone that it induces under a simplicial object is one. -/
theorem isColimitCocone_iff_of_induced
    {c : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ W} (h₀ : ι₀ ≫ c = d)
    (h₁ : ι₁ ≫ c = SSet.const x)
    {h : nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ) ⊗ Δ[1] ⟶ W} {y : W _⦋0⦌}
    (hy : ι₁ ≫ h = SSet.const y)
    (hh : AreNaturallyEquivalent (nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ c)
      (gaps ▷ Δ[1] ≫ h)) : IsColimitCocone c x ↔ IsColimitCocone h y := by
  subst h₀
  rw [← isColimitCocone_containsEnds_iff h₁ hinv,
    ← isColimitCocone_whiskerRight_iff_of_isLocalizationAt isLocalizationAt_gaps hy]
  exact ⟨fun hc => isColimitCocone_of_areNaturallyEquivalent isColimitCocone_const_endsDisc
      (by rw [ι₁_comp_assoc, hy, comp_const]) hc hh.symm,
    fun hc => isColimitCocone_of_areNaturallyEquivalent isColimitCocone_const_endsDisc
      (by rw [ι₁_comp_assoc, h₁, comp_const]) hc hh⟩

end ComparisonTheorems.RelativeTensor
