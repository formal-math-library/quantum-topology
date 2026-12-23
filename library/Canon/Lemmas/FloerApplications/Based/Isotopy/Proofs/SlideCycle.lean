/-
Lemmas only: the middle pairs of thin slides have zero differential over the integers.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SlideCycle.Basic
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.ThinSlideMaps

/-!
# The cycles of the middle pairs of thin slides

The circles before a slide and a thin family have zero differential over the integers for some of
finitely many systems, when isotopies keep the hat groups.  So the middle pairs of thin slides have
cycles near the complex structure (Ozsváth and Szabó, Proposition 9.4 and Section 9.2, with signs).

## Main result

* `FarFloer.Based.hasThinMiddleCycles_of_invariance`: the middle pairs of thin slides.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FarFloer.Based.Isotopy (withCircles OneBasepoint IsMoveRelation IsTranslateInvariant
  IsFingerInvariant)
open FarFloer.Signs (exists_thinZone)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Based

/-- **The middle pairs of thin slides** have near cycles, when isotopies keep the hat groups. -/
theorem hasThinMiddleCycles_of_invariance [Fact ((1 : ℝ≥0∞) ≤ 4)]
    (hR : IsMoveRelation HasSameHatGroups)
    (htr : IsTranslateInvariant (OneBasepoint HasSameHatGroups))
    (hfi : IsFingerInvariant (OneBasepoint HasSameHatGroups)) : HasThinMiddleCycles := by
  classical
  intro D K B hcore hk hw
  obtain ⟨ν₀, hν₀, hparam⟩ := exists_thinZone (B := B) isOpen_univ (subset_univ _)
  refine ⟨ν₀, hν₀, fun ν hν => ?_⟩
  filter_upwards [hparam ν hν] with η ⟨P, _⟩ a ha hc hab hbc hac h3 hadm Δ
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hconst : IsSmoothCircleIsotopy (range D.w) B.coreCurve B.coreCurve :=
    ⟨fun i p => B.coreCurve i p.2, fun i => (hcore.isSmoothEmbedding i).contMDiff.comp
      contMDiff_snd, rfl, rfl, fun _ _ => ⟨fun i => ⟨hcore.isSmoothEmbedding i, disjoint_left.2
        fun p hp ⟨m, hm⟩ => hcore.w_notMem m (hm ▸ mem_iUnion.2 ⟨i, hp⟩)⟩, hcore.disjoint⟩⟩
  obtain ⟨W, hW, hzero⟩ := exists_systems_hatSigned_eq_zero_thin P hw hcore hc hbc
    (fun c' hc' hxc hadm' hiso => ((IsMoveRelation.of_isotopic (D := withCircles hcore hc hbc)
      hR.oneBasepoint htr hfi (hadm.pair h12)
      ⟨hcore.isSmoothEmbedding, hcore.disjoint, hcore.w_notMem, hcore.component⟩
      ⟨hc'.isSmoothEmbedding, hc'.disjoint, hc'.w_notMem, hc'.component⟩ hxc
      hadm' hconst hiso).2 hk).1) (Δ.pairData 1 2 h12)
  by_contra! hno
  choose O hO hbad using hno
  obtain ⟨U, hU, hd, h⟩ := (Δ.pairData 1 2 h12).toNearlySymmetricData.holdsForGenericPath_forall
    (ι := Bool) (P := fun b J => match b with
      | false => Δ.IsGoodPath 4 1 2 h12 J
      | true => ∃ o ∈ W, hatSigned o J = 0) fun b => by
    cases b
    · exact Δ.holdsForGenericPath_isGoodPath (by norm_num) (by norm_num) h12 (hadm.pair h12)
    · exact hzero
  obtain ⟨J, hJ, -, hJP⟩ :=
    (Δ.pairData 1 2 h12).toNearlySymmetricData.exists_generic_near_complexStructure
      (P := fun J => Δ.IsGoodPath 4 1 2 h12 J ∧ ∃ o ∈ W, hatSigned o J = 0)
      ⟨U, hU, hd, fun J hJ => ⟨h J hJ false, h J hJ true⟩⟩
      ((biInter_mem hW).2 fun o _ => hO o)
  obtain ⟨hgood, o, ho, h0⟩ := hJP
  exact hbad o J (mem_iInter₂.1 hJ o ho) hgood h0

end FarFloer.Based

end
