/-
Translations carry belts and carried circles along.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.BornPoints
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HomotopicClass
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Translation

/-!
# Translations carry belts along

Translations carry belts, carried circles and circles which are apart along.

## Main results

* `BordismPresentation.Surgery.IsBelt.of_comm`, `Carried.congr`: transport.
* `BordismPresentation.Surgery.Carried.linked`: carried circles are linked.
* `BordismPresentation.Surgery.Carried.nullhomotopic`: a circle carried to a null-homotopic one.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

section Circles

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A circle which is the same as a null-homotopic one is null-homotopic. -/
theorem SameCircle.nullhomotopic {γ δ : C(Circle, X)} (h : SameCircle γ δ)
    (hγ : γ.Nullhomotopic) : δ.Nullhomotopic := by
  obtain ⟨c, hc⟩ := hγ
  rcases h with h | h
  · exact ⟨c, h.symm.trans hc⟩
  · refine ⟨c, ?_⟩
    rw [← comp_inv_comp_inv δ]
    exact (h.symm.trans hc).comp
      (ContinuousMap.Homotopic.refl (Homeomorph.inv Circle : C(Circle, Circle)))

/-- Being apart depends only on the circles up to being the same. -/
theorem Apart.congr {a a' b b' : C(Circle, X)} (h : Apart (some a) (some b))
    (ha : SameCircle a a') (hb : SameCircle b b') : Apart (some a') (some b') := by
  rintro _ ⟨rfl⟩ _ ⟨rfl⟩
  obtain ⟨c, d, hc, hd, hce, hde, hcd⟩ := h a rfl b rfl
  exact ⟨c, d, ha.symm.trans hc, hb.symm.trans hd, hce, hde, hcd⟩

end Circles

variable {L M L' M' : ClosedOrientedManifold 2}

/-- **Transport of belts.**  A class which translations conjugate to a handle of index one is one,
with the belt carried back. -/
theorem IsBelt.of_comm {x : L ⟶ M} {x' : L' ⟶ M'} {γ : C(Circle, M'.carrier)}
    (hx' : IsBelt x' γ) {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier}
    {hf : L.orientation.Preserves L'.orientation f} {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier}
    {hg : M.orientation.Preserves M'.orientation g}
    (h : x ≫ (Hom.ofDiffeo g hg : M ⟶ M') = (Hom.ofDiffeo f hf : L ⟶ L') ≫ x') :
    IsBelt x ((g.symm.toHomeomorph : C(M'.carrier, M.carrier)).comp γ) := by
  obtain ⟨W, d, hW, hWd⟩ := exists_isBeltAt hx'
  obtain ⟨hd, c, k, hc, hk, hki, hu, h0, h1, hm, hγ⟩ := hWd.relabelIn f hf
  refine ⟨(W.relabelIn f hf).relabelOut g.symm (preserves_symm g hg), _, c, k, ?_, hd,
    ⟨hc.continuous, hc.injective, hc.apply_zero⟩, hk, hki, hu, h0, h1, hm, fun u => ?_⟩
  · rw [← Hom.mk_comp_ofDiffeo, ← Hom.ofDiffeo_comp_mk]
    refine ((ClosedOrientedManifold.isoOfDiffeo g hg).eq_comp_inv.2 ?_)
    exact h.trans (congrArg (fun z => (Hom.ofDiffeo f hf : L ⟶ L') ≫ z) hW)
  · refine Eq.trans ?_ (hγ u)
    show (W.relabelIn f hf).outCollar (_, g.symm.symm (g.symm (γ u))) = _
    rw [g.symm.symm_apply_apply]
    rfl

/-- Carried circles depend only on the circles up to being the same. -/
theorem Carried.congr {x : L ⟶ M} {a a' : C(Circle, L.carrier)} {b b' : C(Circle, M.carrier)}
    (h : Carried x (some a) (some b)) (ha : SameCircle a a') (hb : SameCircle b b') :
    Carried x (some a') (some b') := by
  obtain ⟨h⟩ := h
  obtain ⟨W, hW, hab⟩ := h
  exact .some ⟨W, hW, ((ha.symm.map W.inEnd).trans hab).trans (hb.map W.outEnd)⟩

/-- Carried circles are linked. -/
theorem Carried.linked {x : L ⟶ M} {a : C(Circle, L.carrier)} {b : C(Circle, M.carrier)}
    (h : Carried x (some a) (some b)) : Linked x (a 1) (b 1) := by
  obtain ⟨W, hW⟩ := Hom.exists_rep x
  exact ⟨W, hW.symm, mem_connectedComponent_of_sameCircle (h.sameCircle hW.symm).symm⟩

/-- A circle which an ascending class carries to a null-homotopic one is null-homotopic. -/
theorem Carried.nullhomotopic {x : L ⟶ M} (hx : ∀ W, x = Hom.mk W → Handle.IsAscending W)
    {a : C(Circle, L.carrier)} {b : C(Circle, M.carrier)} (h : Carried x (some a) (some b))
    (hb : b.Nullhomotopic) : a.Nullhomotopic := by
  obtain ⟨W, e⟩ := Hom.exists_rep x
  have : LocallyPathConnectedSpace L.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  obtain ⟨r, hr, -⟩ := (hx W e.symm).exists_retraction (a 1)
  have h' := (h.sameCircle e.symm).map r
  rw [show r.comp (W.inEnd.comp a) = a from ContinuousMap.ext fun u => hr _ (by
    rw [pathComponent_eq_connectedComponent]
    exact (isPreconnected_range a.continuous).subset_connectedComponent ⟨1, rfl⟩ ⟨u, rfl⟩)] at h'
  exact h'.symm.nullhomotopic ((hb.comp_right W.outEnd).comp_right r)

end BordismPresentation.Surgery
