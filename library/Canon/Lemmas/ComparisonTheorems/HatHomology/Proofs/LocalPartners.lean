/-
Lemmas only: along a deformation of the complex structure nearby marked diagrams have partners.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.LocalCounts
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.MatchedClasses
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Based.CONT.ComplexStructurePath

/-!
# Partners near a parameter

Along a deformation of the complex structure the basepoints, the marks, the generators and the
classes of disks stay the same.  At nearby parameters systems of orientations are carried both ways
with their signed counts.  So for an admissible diagram the marked diagrams at nearby parameters
have partners for each other.

## Main results

* `ComparisonTheorems.HatHomology.matchesClasses_pushforward`: the image of a marked diagram.
* `ComparisonTheorems.HatHomology.eventually_hasPartners`: nearby parameters.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily FloerAnalysis.Beltrami
  FarFloer.Based
open FarFloer.Based.Beltrami.Deformation (diagramAt dataAt pointsAt isAdmissible_diagramAt)

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- A diffeomorphism matches the classes of a marked diagram and of its image. -/
theorem matchesClasses_pushforward (D : BasedDiagram) {T : Type} [TopologicalSpace T]
    [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
    (hh : IsOrientationPreservingOn h univ) (z : Finset D.Surface) :
    MatchesClasses ⟨D, z⟩ ⟨D.pushforward h hh, z.map h.toEquiv.toEmbedding⟩
      (D.pushGenerator h hh) := fun x y φ μ f hμ hf => by
  refine ⟨D.pushClass h hh x.1 y.1 φ, μ, f ∘ h.symm,
    (D.isMaslovIndex_pushClass_iff h hh x y φ μ).2 hμ, fun q hq n => ?_, by simp,
    by simp [Finset.sum_map]⟩
  obtain ⟨p, rfl⟩ := h.surjective q
  have hc : ∀ c : Fin D.d → Circle → D.Surface, p ∈ curveUnion (range ∘ c) →
      h p ∈ curveUnion (range ∘ fun i => h ∘ c i) := fun c hp => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨i, s, congrArg h hs⟩
  have hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun hp => hq (hp.imp (hc _) (hc _))
  exact (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ p n).trans
    ((hf p hp n).trans (by simp))

variable {D₀ : BasedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation D₀.Surface S') (z : Finset D₀.Surface)

/-- The marked diagram at a parameter of a deformation. -/
abbrev markedAt (t : ℝ) : MarkedDiagram :=
  ⟨diagramAt F t, pointsAt F z t⟩

/-- The classes at two parameters correspond. -/
theorem matchesClasses_identify (s t : ℝ) :
    MatchesClasses (markedAt F z s) (markedAt F z t) (identifyGenerator F s t) := by
  have h := matchesClasses_pushforward (diagramAt F s) (F.identify s t)
    (FarFloer.Based.Beltrami.Deformation.isOrientationPreservingOn_identify F s t) (pointsAt F z s)
  rwa [← FarFloer.Based.Beltrami.Deformation.pointsAt_eq_map F z s t] at h

/-- Going to a parameter and back keeps the generators. -/
theorem identifyGenerator_identifyGenerator (s t : ℝ) (x : (diagramAt F s).Generator) :
    identifyGenerator F t s (identifyGenerator F s t x) = x :=
  Subtype.ext ((SymmetricProductSpace.map_map _ _ x.1).trans
    ((SymmetricProductSpace.map_congr fun _ _ => rfl).trans (SymmetricProductSpace.map_id' x.1)))

/-- The marks of a diagram along a deformation lie off its circles. -/
theorem notMem_of_mem_pointsAt
    (hz : ∀ p ∈ z, p ∉ (⋃ i, range (D₀.lower i)) ∪ ⋃ j, range (D₀.upper j)) (t : ℝ) :
    ∀ p ∈ pointsAt F z t, p ∉ (⋃ i, range ((diagramAt F t).lower i)) ∪
      ⋃ j, range ((diagramAt F t).upper j) := fun p hp h => by
  have key := FarFloer.Based.Beltrami.Deformation.notMem_range_of_mem_pointsAt F (z := z)
    (fun q hq i => ⟨fun hi => hz q hq (.inl (mem_iUnion.2 ⟨i, hi⟩)),
      fun hi => hz q hq (.inr (mem_iUnion.2 ⟨i, hi⟩))⟩) t hp
  rcases h with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exacts [(key i).1 hi, (key i).2 hi]

/-- **Partners near a parameter** of a deformation of an admissible diagram. -/
theorem eventually_hasPartners (hD : D₀.IsAdmissible)
    (hz : ∀ p ∈ z, p ∉ (⋃ i, range (D₀.lower i)) ∪ ⋃ j, range (D₀.upper j)) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, HasPartners (markedAt F z t₀) (markedAt F z t) ∧
      HasPartners (markedAt F z t) (markedAt F z t₀) := by
  obtain ⟨A₀⟩ := nonempty_analyticData D₀
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  have hpath := fun t => isPathIndependent (P := markedAt F z t) (isAdmissible_diagramAt F hD t)
    (notMem_of_mem_pointsAt F z hz t)
  set A := dataAt F A₀ t₀
  obtain ⟨J₀, -, hJ₀, hr₀⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
    (A.holdsForGenericPath_isHatRegular hp hp') univ_mem
  filter_upwards [eventually_forall_generic_counts_eq F A₀ t₀ hD hJ₀ hr₀] with t ht
  set A' := dataAt F A₀ t
  -- matched systems have the same groups at paths in any two generic sets
  have key : ∀ o o', SystemsMatch F A₀ t₀ J₀ t o o' →
      ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
        ∃ J K, Good J ∧ Good' K ∧ (∀ N' : GradedPart (diagramAt F t) (pointsAt F z t),
          N'.HaveSameGroups o' K (N'.comap (matchesClasses_identify F z t₀ t)) o J) ∧
          ∀ N : GradedPart (diagramAt F t₀) (pointsAt F z t₀),
            N.HaveSameGroups o J (N.comap (matchesClasses_identify F z t t₀)) o' K := by
    intro o o' hm Good Good' hG hG'
    obtain ⟨J, -, hJ, hJG, hJr⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
      (NearlySymmetricData.HoldsForGenericPath.and hG
        (A.holdsForGenericPath_isHatRegular hp hp')) univ_mem
    obtain ⟨K, hK, hcount⟩ := hm Good' hG'
    refine ⟨J, K, hJG, hK, fun N' U hU m => ?_, fun N U hU m => ?_⟩
    · have e := N'.haveSameGroups_comap (matchesClasses_identify F z t₀ t) (o := o) (o' := o')
        (J := J₀) (J' := K) 1 (fun x y => by simpa using hcount x y) U hU m
      exact ⟨e.some.trans (GradedPart.haveSameGroups_of_isHatRegular _
        (notMem_of_mem_pointsAt F z hz t₀) (isAdmissible_diagramAt F hD t₀) hp hp' o hJ₀ hJ hr₀ hJr
        U hU m).some⟩
    · have e := N.haveSameGroups_comap (matchesClasses_identify F z t t₀) (o := o') (o' := o)
        (J := K) (J' := J₀) 1 (fun x y => by
          have h := hcount (identifyGenerator F t t₀ x) (identifyGenerator F t t₀ y)
          rw [identifyGenerator_identifyGenerator, identifyGenerator_identifyGenerator] at h
          simpa using h.symm) U hU m
      exact ⟨(N.haveSameGroups_of_isHatRegular (notMem_of_mem_pointsAt F z hz t₀)
        (isAdmissible_diagramAt F hD t₀) hp hp' o hJ hJ₀ hJr hr₀ U hU m).some.trans e.some⟩
  refine ⟨hasPartners_of_pairs (hpath t₀) (hpath t) A A' fun o' => ?_,
    hasPartners_of_pairs (hpath t) (hpath t₀) A' A fun o => ?_⟩
  · obtain ⟨o, ho⟩ := ht.2 o'
    refine ⟨o, fun N' => ⟨N'.comap (matchesClasses_identify F z t₀ t), fun Good Good' hG hG' => ?_⟩⟩
    obtain ⟨J, K, hJ, hK, h, -⟩ := key o o' ho Good Good' hG hG'
    exact ⟨J, K, hJ, hK, h N'⟩
  · obtain ⟨o', ho⟩ := ht.1 o
    refine ⟨o', fun N => ⟨N.comap (matchesClasses_identify F z t t₀), fun Good' Good hG' hG => ?_⟩⟩
    obtain ⟨J, K, hJ, hK, -, h⟩ := key o o' ho Good Good' hG hG'
    exact ⟨K, J, hK, hJ, h N⟩

end ComparisonTheorems.HatHomology

end
