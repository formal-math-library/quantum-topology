/-
Lemmas only: small translates of the upper circles of a marked diagram have partners.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.TranslateStep
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses

/-!
# Small translates of marked diagrams

Two waves in common bands off the basepoints and marks have loops with all jumps at each common
point, so graded parts pass from the cores of a band model to a small translate and back.  The
triangle from a generator to its translate vanishes at the marks, hence the signed triangle map is
filtered and triangular, and the diagrams of the cores and of the translate have partners for each
other.

## Main results

* `ComparisonTheorems.HatHomology.hasAllJumps_bandCurve`: the loops between two waves.
* `ComparisonTheorems.HatHomology.eventually_hasPartners_bandModel`: the translates of a band model.
-/

open Set Function Filter Finsupp HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.Based FarFloer.Based.Isotopy
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- **Two waves in common bands** have loops with all jumps at each common point. -/
theorem hasAllJumps_bandCurve {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {G : Fin d → ℝ × ℝ → S} {K : Set S}
    (hG : IsBandFamily K G) {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
    (hne : v ≠ v') {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ bandCurve G v))
    (hx' : x ∈ torus (range ∘ bandCurve G v')) : HasAllJumps (bandCurve G v) (bandCurve G v') K x :=
  have h0 : ∀ f : S → ℤ, (∀ p, (∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ≠ p) → f p = 0) →
      ∀ p ∈ K, f p = 0 := fun _ hf p hp => hf p fun i q hq he => hG.notMem i q hq (he ▸ hp)
  { first := fun n => by
      obtain ⟨c, f, hf, hμ, hout, hj, -⟩ := hG.exists_periodicClass hv hv' hne hx hx' n
      exact ⟨c, f, hf, hμ, h0 f hout, hj⟩
    second := fun n => by
      obtain ⟨c, f, hf, hμ, hout, -, hj⟩ := hG.exists_periodicClass hv hv' hne hx hx' (-n)
      exact ⟨c, f, hf, hμ, h0 f hout, fun k t ht => by simpa using hj k t ht⟩ }

variable {D : BasedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface}

/-- **The small translates of a band model** and the cores have partners for each other. -/
theorem eventually_hasPartners_bandModel {r φ η₀ : ℝ} (hmaps : HasHatTranslateMaps D) (hη₀ : 0 < η₀)
    (hz : ∀ p ∈ z, p ∉ circleSet D.lower)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀,
      HasPartners ⟨(bandQuadruple (h η hη)).pair 0 1 (by decide), z⟩
          ⟨(bandQuadruple (h η hη)).pair 0 3 (by decide), z⟩ ∧
        HasPartners ⟨(bandQuadruple (h η hη)).pair 0 3 (by decide), z⟩
          ⟨(bandQuadruple (h η hη)).pair 0 1 (by decide), z⟩ := by
  filter_upwards [eventually_translateCounts hη₀ hz h] with η hη' hη
  set M := h η hη
  set N := bandQuadruple M
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData N
  obtain ⟨O, hO, e, htr, hcount⟩ := hη' hη Δ
  have hoff : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (N.curve i c) := by
    intro p hp hm
    obtain ⟨i, hm⟩ := mem_iUnion.1 hm
    cases i using Fin.cases with
    | zero => exact hz p hp hm
    | succ l =>
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      obtain ⟨t, rfl⟩ := (M.bands.range_bandCurve _ k).le hk
      exact M.bands.notMem k (t, _) ((FloerAnalysis.Isotopy.abs_wave_le _ t).trans_lt (M.small l))
        (show _ ∈ range D.w ∪ (z : Set D.Surface) ∪ Q from Or.inl (Or.inr hp))
  have hoff₁ : ∀ p ∈ z, p ∉ (⋃ k, range (N.curve 0 k)) ∪ ⋃ k, range (N.curve 1 k) :=
    fun p hp h => hoff p hp (h.elim (fun h => mem_iUnion.2 ⟨0, h⟩) fun h => mem_iUnion.2 ⟨1, h⟩)
  have hoff₃ : ∀ p ∈ z, p ∉ (⋃ k, range (N.curve 0 k)) ∪ ⋃ k, range (N.curve 3 k) :=
    fun p hp h => hoff p hp (h.elim (fun h => mem_iUnion.2 ⟨0, h⟩) fun h => mem_iUnion.2 ⟨3, h⟩)
  have hθ : HasAllJumps (N.curve 1) (N.curve 3) (range N.w ∪ z) (bandTop M 0 2).1 :=
    hasAllJumps_bandCurve ⟨M.bands.isBand, M.bands.eq_of_apply_eq,
      fun i p hp hm => M.bands.notMem i p hp (Or.inl hm)⟩ (M.small 0) (M.small 2)
      (M.wave_ne (by decide)) (bandTop M 0 2).2.1 (bandTop M 0 2).2.2
  obtain ⟨hmap, hmap'⟩ := hmaps z Q G _ _ M Δ
  have key : ∀ (o₁ : Systems (Δ.pairData 0 1 (by decide)))
      (o₃ : Systems (Δ.pairData 0 3 (by decide))), HasHatTranslateMap M Δ o₁ o₃ →
      ∀ (P : GradedPart (N.pair 0 1 (by decide)) z) (P' : GradedPart (N.pair 0 3 (by decide)) z),
      AgreeAlongTriangles (bandTop M 0 2) P P' →
      ∀ Good Good' :
        EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop,
      (Δ.pairData 0 3 (by decide)).HoldsForGenericPath Good →
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath Good' →
      ∃ J J', Good J ∧ Good' J' ∧ P.HaveSameGroups o₁ J' P' o₃ J := by
    intro o₁ o₃ hm P P' hPP Good Good' hG hG'
    obtain ⟨J₁, hJ₁, J₂, hJ₂, J₃, hJ₃, p₁, p₂, p₃, ⟨hg₁, -, hd₁⟩, ⟨hg₃, -, hd₃⟩, Pr, hPr, hF⟩ :=
      hm _ _ (holdsForGenericPath_orbitSigns_square (hasHatSquareZero (M.isAdmissible_pair 2)) _ hG)
        (holdsForGenericPath_orbitSigns_square (hasHatSquareZero (M.isAdmissible_pair 0)) _ hG')
        O hO
    obtain ⟨K, ⟨hK, W, hW⟩, hone⟩ := hcount J₁ hJ₁ J₂ hJ₂ J₃ hJ₃ p₁ p₂ p₃
      (fun K => Pr K ∧ ∃ W, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1)
        (range ∘ N.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ W K) fun W hW => by
      obtain ⟨hne, V, hV, hd, hVP⟩ := hPr W hW
      exact ⟨hne, V, hV, hd, fun K hK => ⟨hVP K hK, W, K.2⟩⟩
    obtain ⟨F, hFne, hFunit, hcomm⟩ := hF K hK
    have : Finite (N.Generator 0 1) := (N.pair 0 1 (by decide)).finite_generator
    have : Finite ↥(univ : Set (N.Generator 0 1)) := inferInstance
    refine ⟨J₃, J₁, hg₃, hg₁, fun U hU m => ?_⟩
    refine nonempty_levels_equiv_of_triangular (hd₁ o₁) (hd₃ o₃) hcomm
      ((Equiv.Set.univ _).trans (e.trans (Equiv.Set.univ _).symm))
      (fun x => hFunit x _ (hone x.1)) (fun x hx => ?_) (P.isFilteredMap_hatSigned hoff₁ o₁ p₁)
      (P'.isFilteredMap_hatSigned hoff₃ o₃ p₃) (hPP.isFilteredMap hoff Δ hW hFne) (fun x hx => ?_)
      hU m
    · refine htr.acyclic x.1 (Relation.TransGen.lift Subtype.val (fun a b hab => ?_) _ _ hx)
      obtain ⟨hne, hab⟩ := hab
      obtain ⟨f, hf, hfw, hnn, -⟩ := hPP.exists_domain Δ hW (hFne a _ hab)
      exact ⟨fun hh => hne (Subtype.ext hh), f, hf, hfw, hnn⟩
    · obtain ⟨f, hf, hfw, hnn, -, hA⟩ := hPP.exists_domain (x := x.1) (v := e x.1) Δ hW
        (nonempty_of_ncard_ne_zero ((hone x.1).trans_ne one_ne_zero))
      rw [Finset.sum_eq_zero fun p hp => htr.vanish x.1 f hf hfw hnn p hp, sub_zero] at hA
      exact (hA hx).2.ge
  have hI₁ : IsPathIndependent ⟨N.pair 0 1 (by decide), z⟩ :=
    isPathIndependent (M.isAdmissible_pair 0) hoff₁
  have hI₃ : IsPathIndependent ⟨N.pair 0 3 (by decide), z⟩ :=
    isPathIndependent (M.isAdmissible_pair 2) hoff₃
  refine ⟨hasPartners_of_pairs hI₁ hI₃ (Δ.pairData 0 1 (by decide)) (Δ.pairData 0 3 (by decide))
      fun o₃ => ?_,
    hasPartners_of_pairs hI₃ hI₁ (Δ.pairData 0 3 (by decide)) (Δ.pairData 0 1 (by decide))
      fun o₁ => ?_⟩
  · obtain ⟨o₁, ho⟩ := hmap' o₃
    refine ⟨o₁, fun P' => ?_⟩
    obtain ⟨P, hP⟩ := exists_gradedPart_first (by decide) hoff hθ P'
    refine ⟨P, fun Good Good' hG hG' => ?_⟩
    obtain ⟨J, J', hJ, hJ', f⟩ := key o₁ o₃ ho P P' hP Good' Good hG' hG
    exact ⟨J', J, hJ', hJ, fun U hU m => ⟨(f U hU m).some.symm⟩⟩
  · obtain ⟨o₃, ho⟩ := hmap o₁
    refine ⟨o₃, fun P => ?_⟩
    obtain ⟨P', hP⟩ := exists_gradedPart_second (by decide) hoff hθ P
    exact ⟨P', key o₁ o₃ ho P P' hP⟩

end ComparisonTheorems.HatHomology

end
