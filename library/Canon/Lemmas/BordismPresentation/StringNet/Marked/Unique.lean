import Canon.Lemmas.BordismPresentation.StringNet.Marked.Centred
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SameSupport

/-!
# Graphs with marked points and one vertex at the centre of every face are determined

Two graphs with straight strands across the edges, straight edges from the marked points and the
same colours agree.

## Main results

* `BordismPresentation.StringNets.IsMarkedCentred.agreeOutside`: they agree.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {D V E F : Type t} [Finite D] {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {o : _root_.StringNet.Orientation M} {Φ : Set F} {η : ℝ} {A : E → C} {Y : Φ → C}
  {ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f)} {U U' : Set S}

/-- The vertices are the centres and the marked points. -/
theorem IsMarkedCentred.range_vertex {G : GraphData C S} (H : IsMarkedCentred Δ o η A Y ψ G) :
    range G.vertex = range (fun f => Δ.cell f squareCentre) ∪
      range fun f : Φ => markedArc Δ f 0 := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨w, rfl⟩
    exact (H.vertex w).imp (fun ⟨f, h⟩ => ⟨f, h.symm⟩) fun ⟨f, h⟩ => ⟨f, h.symm⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨v, hs, -⟩ := H.star f
    exact ⟨v, hs.2.2.2.1.trans (by simp [faceDisc])⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨p, -, h, -⟩ := H.leg f
    exact ⟨p, h⟩

/-- **Straight graphs with the same colours agree.** -/
theorem IsMarkedCentred.agreeOutside [T2Space S] {G : ColouredGraph C σ U}
    {G' : ColouredGraph C σ U'} (hη : η ∈ Ioo (0 : ℝ) (1 / 4))
    (H : IsMarkedCentred Δ o η A Y ψ G.toGraphData)
    (H' : IsMarkedCentred Δ o η A Y ψ G'.toGraphData) : G.AgreeOutside G'.toGraphData ∅ := by
  refine agreeOutside_of_support_eq G G' (H.support_eq.trans H'.support_eq.symm)
    (H.range_vertex.trans H'.range_vertex.symm) fun v v' hv => ?_
  rcases H.vertex v with ⟨f, hf⟩ | ⟨f, hf⟩
  · -- at the centre of a face
    have hc : faceDisc Δ η f squareCentre = Δ.cell f squareCentre := by simp [faceDisc]
    obtain ⟨w, hs, he, hcol⟩ := H.star f
    obtain ⟨w', hs', he', hcol'⟩ := H'.star f
    obtain rfl : w = v := G.vertex_injective (hs.2.2.2.1.trans (hc.trans hf.symm))
    obtain rfl : w' = v' := G'.vertex_injective
      (hs'.2.2.2.1.trans (hc.trans (hf.symm.trans hv)))
    refine ⟨he.trans he'.symm, ?_, fun i a a' ha ha' => ?_⟩
    · rw [← cancel_mono (castLine he'), hcol', ← hcol, castLine, castLine, Category.assoc,
        eqToHom_trans]
    · have hi : i < ((faceLegs base o η A Y f).map Leg.point).length :=
        hs.2.2.1 ▸ (List.getElem?_eq_some_iff.1 ha).1
      obtain ⟨χ, h0, hm, hc, hI, hχ⟩ := hs.2.2.2.2.1 i a _ ha (List.getElem?_eq_getElem hi)
      obtain ⟨χ', h0', hm', hc', hI', hχ'⟩ := hs'.2.2.2.2.1 i a' _ ha' (List.getElem?_eq_getElem hi)
      exact ⟨1, ⟨one_pos, le_rfl⟩, χ, χ', ⟨h0, hm, hc, hI⟩, ⟨h0', hm', hc', hI'⟩, fun t ht =>
        (hχ t ht).trans (hχ' t ht).symm⟩
  · -- at a marked point
    obtain ⟨p, e, hp, hpe, hpc, hX, χ, h0, hm, hc, hI, hχ⟩ := H.leg f
    obtain ⟨p', e', hp', hpe', hpc', hX', χ', h0', hm', hc', hI', hχ'⟩ := H'.leg f
    obtain rfl : p = v := G.vertex_injective (hp.trans hf.symm)
    obtain rfl : p' = v' := G'.vertex_injective (hp'.trans (hf.symm.trans hv))
    refine ⟨by simp [GraphData.ends, hpe, hpe', hX, hX'], by rw [hpc, hpc', Limits.zero_comp],
      fun i a a' ha ha' => ?_⟩
    obtain ⟨hi, hae⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨hi', hae'⟩ := List.getElem?_eq_some_iff.1 ha'
    simp only [hpe, hpe', List.getElem_singleton] at hae hae'
    subst hae hae'
    exact ⟨η, ⟨hη.1, by linarith [hη.2]⟩, χ, χ', ⟨h0, hm, hc, hI⟩, ⟨h0', hm', hc', hI'⟩, fun t ht =>
      (hχ t ht).trans (hχ' t ht).symm⟩

end BordismPresentation.StringNets
