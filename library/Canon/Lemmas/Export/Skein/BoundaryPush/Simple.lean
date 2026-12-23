/-
Simple multicurves pushed off the boundary.
-/
import Canon.Lemmas.Export.Skein.BoundaryPush.Push
import Canon.Skein.SimpleMulticurveClass

/-!
# Simple multicurves off the boundary

Every simple multicurve of a compact surface with finitely many marked points on the boundary is
homotopic to a simple multicurve which meets the boundary only in the ends of its arcs and leaves
it there transversely.

## Main results

* `Export.BoundaryPush.IsPush.isSimpleMulticurve`: a pushed simple multicurve is simple.
* `Export.BoundaryPush.IsPush.homotopic`: a pushed curve is homotopic to the curve.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.BoundaryPush

open Skein Skein.HomotopicMulticurves

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {M T : Set S} {P : ℝ → S → S}

namespace IsPush

variable (h : IsPush M T P)

include h

/-- The points that do not become marked are those that are not marked. -/
theorem mem_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : S} : P s x ∈ M ↔ x ∈ M := by
  refine ⟨fun hx => ?_, fun hx => by rwa [h.eq_self s x hx]⟩
  rwa [h.injective s hs (h.eq_self s _ hx)] at hx

/-- A pushed curve is homotopic to the curve. -/
theorem homotopic {c c' : MarkedCurve (𝓡∂ 2) S M} (hl : c'.loop = c.loop)
    (he : ∀ t, c'.toFun t = P 1 (c.toFun t)) : c.Homotopic c' := by
  have hG := h.family (isCurveFamily_const c) (τ := id) contDiff_id fun _ => id
  exact homotopic_of_family hl _ hG.contMDiffOn hG.periodic hG.immersed hG.notMem
    (fun hl => (hG.ends hl).2.2) (fun t _ => h.zero _) fun t _ => (he t).symm

/-- An embedded disc bounded by a pushed curve is a pushed disc. -/
theorem exists_disc [T2Space S] [CompactSpace S] {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {g : ℝ → S}
    {e : closedBall (0 : ℂ) 1 → S} (he : Topology.IsEmbedding e)
    (hc : e '' {z | ‖(z : ℂ)‖ = 1} = range fun t => P s (g t)) :
    ∃ f : closedBall (0 : ℂ) 1 → S, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = range g ∧ ∀ z, P s (f z) = e z := by
  have hr := h.range_subset s hs e he.continuous he.injective
    (hc.subset.trans (range_subset_iff.2 fun t => ⟨g t, rfl⟩))
  choose f hf using fun z => hr ⟨z, rfl⟩
  have hemb : Topology.IsClosedEmbedding (P s) :=
    (h.continuous s hs).isClosedEmbedding (h.injective s hs)
  refine ⟨f, hemb.isEmbedding.of_comp_iff.1 (by rwa [show P s ∘ f = e from funext hf]), ?_, hf⟩
  refine (h.injective s hs).image_injective ?_
  rw [← image_comp, show P s ∘ f = e from funext hf, hc, ← range_comp]
  rfl

/-- **A pushed simple multicurve is simple.** -/
theorem isSimpleMulticurve [T2Space S] [CompactSpace S] {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {X : Multiset (MarkedCurve (𝓡∂ 2) S M)} (hX : IsSimpleMulticurve X)
    {f : MarkedCurve (𝓡∂ 2) S M → MarkedCurve (𝓡∂ 2) S M}
    (hl : ∀ c, (f c).loop = c.loop) (hf : ∀ c t, (f c).toFun t = P s (c.toFun t)) :
    IsSimpleMulticurve (X.map f) := by
  classical
  obtain ⟨ht, hc, hu⟩ := hX
  let g : (X.map f).ToType × ℝ → X.ToType × ℝ := fun y => ((X.mapEquiv f).symm y.1, y.2)
  have hgi : Function.Injective g := fun y y' e => Prod.ext
    ((X.mapEquiv f).symm.injective (congrArg Prod.fst e :))
    (congrArg Prod.snd e : (g y).2 = (g y').2)
  have hfst : ∀ y : (X.map f).ToType × ℝ, y.1.1 = f (g y).1.1 := fun y =>
    (congrArg Sigma.fst ((X.mapEquiv f).apply_symm_apply y.1)).symm.trans
      (Multiset.mapEquiv_apply X f _)
  have hstr : ∀ q, ∀ y ∈ multicurveStrands (X.map f) q,
      ∃ p, P s p = q ∧ g y ∈ multicurveStrands X p := by
    rintro q y ⟨h1, h2⟩
    rw [hfst y, hl] at h1
    rw [hfst y, hf] at h2
    exact ⟨_, h2, h1, rfl⟩
  have hend : ∀ p ∈ M, ∀ x ∈ multicurveStrands X p, x.1.1.loop = false ∧ (x.2 = 0 ∨ x.2 = 1) := by
    rintro p hp x ⟨h1, h2⟩
    have h3 : ¬(x.1.1.loop = true ∨ x.2 ∈ Ioo (0 : ℝ) 1) := fun h3 =>
      x.1.1.2.2.2.2.2.2 x.2 h3 (by rwa [← h2] at hp)
    push Not at h3
    have h4 : x.1.1.loop = false := by simpa using h3.1
    rw [h4] at h1
    refine ⟨h4, by_contra fun h5 => h3.2 ?_⟩
    push Not at h5
    exact ⟨lt_of_le_of_ne h1.1 (Ne.symm h5.1), lt_of_le_of_ne h1.2 h5.2⟩
  have hsub : ∀ q ∉ M, (multicurveStrands (X.map f) q).Subsingleton := by
    intro q hq y hy y' hy'
    obtain ⟨p, hp, h1⟩ := hstr q y hy
    obtain ⟨p', hp', h2⟩ := hstr q y' hy'
    obtain rfl := h.injective s hs (hp.trans hp'.symm)
    exact hgi (hc p (fun hpM => hq (by rw [← hp]; exact (h.mem_iff hs).2 hpM)) h1 h2)
  refine ⟨fun q => ⟨fun y hy y' hy' hne => ⟨fun hq => ?_, fun hq => absurd (hsub q hq hy hy') hne⟩,
    fun hq => (encard_le_one_iff_subsingleton.2 (hsub q hq)).trans one_le_two⟩, hsub, ?_⟩
  · obtain ⟨p, hp, h1⟩ := hstr q y hy
    obtain ⟨p', hp', h2⟩ := hstr q y' hy'
    obtain rfl := h.injective s hs (hp.trans hp'.symm)
    have hpM : p ∈ M := (h.mem_iff hs).1 (by rwa [hp])
    obtain ⟨N, hN, -, -, hout⟩ := h.outward s hs p hpM
    obtain ⟨l1, e1⟩ := hend p hpM _ h1
    obtain ⟨l2, e2⟩ := hend p hpM _ h2
    rw [hfst y, hfst y', hout _ _ l1 ((hl _).trans l1) (hf _) _ e1 h1.2,
      hout _ _ l2 ((hl _).trans l2) (hf _) _ e2 h2.2]
    exact hN _ _ (((ht p).1 _ h1 _ h2 fun e => hne (hgi e)).1 hpM)
  · intro c' hc'
    obtain ⟨c, hcX, rfl⟩ := Multiset.mem_map.1 hc'
    have hfun : (f c).toFun = fun t => P s (c.toFun t) := funext (hf c)
    refine ⟨fun ⟨h1, h2, e, he, hr, hM⟩ => (hu c hcX).1 ?_,
      fun ⟨h1, h2, h3, e, he, hr, hM⟩ => (hu c hcX).2 ?_⟩
    · rw [hfun] at hr
      obtain ⟨e', he', hr', hee⟩ := h.exists_disc hs he hr
      refine ⟨(hl c).symm.trans h1, fun t ht t' ht' e => h2 ht ht' (by rw [hf, hf, e]), e', he',
        hr', fun z hz => hM z ?_⟩
      rwa [← hee, h.mem_iff hs]
    · rw [hfun] at hr
      obtain ⟨e', he', hr', hee⟩ := h.exists_disc hs he hr
      refine ⟨(hl c).symm.trans h1, fun t ht t' ht' e => h2 ht ht' (by rw [hf, hf, e]),
        h.injective s hs (by rw [← hf, ← hf, h3]), e', he', hr', fun z hz => ?_⟩
      refine h.injective s hs ?_
      rw [hee, ← hf]
      exact hM z (by rwa [← hee, h.mem_iff hs])

end IsPush

end Export.BoundaryPush
