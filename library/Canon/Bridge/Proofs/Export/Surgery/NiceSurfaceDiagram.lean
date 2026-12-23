import Canon.Bridge.Proofs.Heegaard.CurveSystem
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Existence

/-!
# Nice systems of curves on a closed surface

The existence of a nice system in a class closed under fingers and slides, from the other
part of the library, stated for unbundled surfaces and read with `Manifold3.IsNiceDiagram`.

## Main results

* `Export.isPositiveChart_iff`: positive charts of the other part of the library.
* `Export.exists_isNiceDiagram_of_closed`: a nice system in a closed class.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Export

open Canon.Floer.Heegaard

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A chart is positive in the other part of the library when it is a smooth chart whose differential carries
the orientation to the standard one of the plane. -/
theorem isPositiveChart_iff (o : Manifold.Orientation (𝓡 2) S)
    (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) :
    IsPositiveChart o.toOther c ↔ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S ∧
      ∀ x ∈ c.source, o.PreservesAt (Manifold.Orientation.euclidean 2) c x := by
  refine and_congr Iff.rfl (forall₂_congr fun x _ => ?_)
  rw [Manifold.Orientation.preservesAt_iff_other]
  have he := congrArg (fun q : Canon.ManifoldOrientation _ _ => q.orient (c x))
    (Manifold.Orientation.toOther_euclidean 2)
  simp only [Manifold.Orientation.toOther_orient] at he
  rw [he]
  rfl

/-- Among the systems of curves of a class closed under fingers in charts and slides at sites,
each of which is a diagram of genus `g` with `k` fixed basepoints, one is nice with respect to the
basepoints and further points. -/
theorem exists_isNiceDiagram_of_closed [T2Space S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡 2) S) {g k l : ℕ} (hS : Surface.IsOfType S g 0 0) (hk : 0 < k)
    (w : Fin k → S) (z : Fin l → S)
    (P : CurveSystem S (g + k - 1) k → Prop)
    (hbase : ∀ c, P c → c.base = w)
    (hz : ∀ c, P c → ∀ i, z i ∈ c.complement)
    (hcircα : ∀ c, P c → ∀ i, ∃ f : Circle → S,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = c.alpha i)
    (hcircβ : ∀ c, P c → ∀ i, ∃ f : Circle → S,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = c.beta i)
    (hdisjα : ∀ c, P c → Pairwise (Disjoint on c.alpha))
    (hdisjβ : ∀ c, P c → Pairwise (Disjoint on c.beta))
    (htrans : ∀ c, P c → c.IsTransverse o.toOther)
    (hmem : ∀ c, P c → ∀ i, c.base i ∈ c.complement)
    (huα : ∀ c, P c → ∀ x ∈ (c.alphaUnion)ᶜ,
      ∃! i, c.base i ∈ connectedComponentIn (c.alphaUnion)ᶜ x)
    (huβ : ∀ c, P c → ∀ x ∈ (c.betaUnion)ᶜ,
      ∃! i, c.base i ∈ connectedComponentIn (c.betaUnion)ᶜ x)
    (hmove : ∀ c, P c → ∀ χ : (c.addBases z).FingerChart o.toOther,
      ∃ d, P d ∧ χ.IsFingered (d.addBases z))
    (hsite : ∀ c, P c → ∀ site : (c.addBases z).SlideSite o.toOther,
      ∃ d, P d ∧ d.addBases z = site.slidSystem)
    {c₀ : CurveSystem S (g + k - 1) k} (h₀ : P c₀) :
    ∃ c, P c ∧ ∀ {n : ℕ} (α β : Fin n → Circle → S), Manifold3.circleSet α = c.alphaUnion →
      Manifold3.circleSet β = c.betaUnion →
        Manifold3.IsNiceDiagram (univ : Set S) α β (range w ∪ range z) := by
  let H : PointedHeegaardDiagram :=
    { surface := S
      orientation := o.toOther
      genus := g
      numBasepoints := k
      isSurfaceOfGenus := hS.isSurfaceOfType
      numBasepoints_pos := hk
      curves := c₀
      alpha_circle := hcircα _ h₀
      beta_circle := hcircβ _ h₀
      alpha_disjoint := hdisjα _ h₀
      beta_disjoint := hdisjβ _ h₀
      isTransverse := htrans _ h₀
      base_mem_complement := hmem _ h₀
      existsUnique_base_alpha := huα _ h₀
      existsUnique_base_beta := huβ _ h₀ }
  obtain ⟨c, hc, hn⟩ := H.exists_isNice_of_closed z P
    (fun c hc => ⟨hz c hc, _, hcircα c hc, hcircβ c hc, hdisjα c hc, hdisjβ c hc, htrans c hc,
      hmem c hc, huα c hc, huβ c hc, rfl⟩)
    hmove hsite h₀
  refine ⟨c, hc, fun α β hα hβ => ?_⟩
  have hfin : c.crossings.Finite :=
    CurveSystem.finite_crossings
      (fun i => by
        obtain ⟨f, hf, hr⟩ := hcircα c hc i
        exact hr ▸ isCompact_range hf.isEmbedding.continuous)
      (fun i => by
        obtain ⟨f, hf, hr⟩ := hcircβ c hc i
        exact hr ▸ isCompact_range hf.isEmbedding.continuous)
      (htrans c hc)
  have h := CurveSystem.isNiceDiagram_of_isNice (H := c.addBases z) (ι := id)
    (b := range w ∪ range z) Topology.IsEmbedding.id (htrans c hc) hfin hn
    (α := α) (β := β) (by rw [hα, image_id]; rfl) (by rw [hβ, image_id]; rfl) (by
      rw [image_id, ← hbase c hc]
      rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun i => Or.inl ⟨i, ?_⟩) (fun i => Or.inr ⟨i, ?_⟩) i
      · exact (Fin.append_left _ _ _).symm
      · exact (Fin.append_right _ _ _).symm)
  rwa [range_id] at h

end Export
