import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Concentrate
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Locality
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Transition

/-!
# Locality of values

The value of a graph in a disc depends on the part in a smaller disc only through its value there.

## Main results

* `BordismPresentation.StringNets.hasValue_of_agreeOutside_disc`: locality of values.
* `BordismPresentation.StringNets.hasValue_eq_of_agreeOutside`: equal values.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U₀ : Set S} {h g : ℂ → S}

variable [PivotalCategoryB C] [T2Space S]

/-- **Locality of values**: if two graphs agree outside a smaller disc and have one value in it,
the values of the first in the disc are values of the second. -/
theorem hasValue_of_agreeOutside_disc (hC : IsUnitCentral C) (G : ColouredGraph C σ U)
    (G' : ColouredGraph C σ U₀) (hd : IsEmbeddedDisc σ univ h) (hg : IsEmbeddedDisc σ univ g)
    (hsub : g '' unitSquare ⊆ h '' unitSquare)
    (hopen : g '' openUnitSquare ⊆ h '' openUnitSquare)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData (g '' unitSquare)) {L : List (Leg C)}
    {y : 𝟙_ C ⟶ legsObj L} (hy : HasValue G.toGraphData g unitSquare L y)
    (hy' : HasValue G'.toGraphData g unitSquare L y) {L₁ : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L₁} (hc : HasValue G.toGraphData h unitSquare L₁ c) :
    HasValue G'.toGraphData h unitSquare L₁ c := by
  have huniv : ∀ V : Set S, V ⊆ (∅ : Set S)ᶜ := fun V => by simp
  let H : Bool → ColouredGraph C σ (∅ : Set S)ᶜ := fun b =>
    bif b then G.ofSubset (huniv _) else G'.ofSubset (huniv _)
  have hself : ∀ K : ColouredGraph C σ (∅ : Set S)ᶜ,
      K.AgreeOutside K.toGraphData (g '' unitSquare) := fun K =>
    agreeOutside_mapData K (φ := id) (isCompact_unitSquare.image_of_continuousOn
      (continuousOn_disc hg)).isClosed (fun _ _ => rfl) fun _ => Iff.rfl
  have hinv := isMoveInvariant_hasValue_sub (C := C) hC hd finite_empty hsub hopen
  -- where the two discs differ by an affine map
  obtain ⟨m', hm', hm⟩ := hopen (mem_image_of_mem g
    (interior_unitSquare ▸ squareCentre_mem_interior : squareCentre ∈ openUnitSquare))
  obtain ⟨T, hT, W, hW, hWo, hne, hWeq⟩ := exists_affine_transition hg hd
    (interior_unitSquare ▸ squareCentre_mem_interior) hm' hm.symm Filter.univ_mem
  obtain ⟨Δ, A, L', e, hA, hAW, hf, hagree, hval⟩ := exists_concentrated hC hg finite_empty
    (fun _ _ h => h.elim) hinv H (y := fun _ => y)
    (fun i j => by
      cases i <;> cases j
      exacts [hself _, ⟨ha.2, ha.1⟩, ha, hself _])
    (fun i => by cases i <;> assumption) hWo hne fun w hw => (hW hw).2
  have heq : EqOn (g ∘ A) (h ∘ T.comp A) unitSquare := fun x hx =>
    (hWeq _ (hAW (mem_image_of_mem A hx))).2
  have himage : g '' (A '' unitSquare) = h '' (T.comp A '' unitSquare) := by
    rw [← image_comp, heq.image_eq, image_comp]
  have hsets := fun i => Set.ext_iff.1 (hf i) ⟨L₁, c⟩
  refine (hsets false).2 ?_
  refine hasValue_of_agreeOutside_parallelogram hC (Δ true) (Δ false) hd (A := T.comp A)
    (by rw [AffineMap.comp_linear, LinearMap.det_comp]; exact mul_pos hT hA)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hWeq _ (hAW (mem_image_of_mem A hx))).1)
    (himage ▸ hagree true false) (hasValue_congr_map (hval true) isPiece_unitSquare heq)
    (hasValue_congr_map (hval false) isPiece_unitSquare heq) L₁ c ((hsets true).1 hc)

/-- Graphs that agree outside a smaller disc and have one value in it have equal values. -/
theorem hasValue_eq_of_agreeOutside (hC : IsUnitCentral C) (G : ColouredGraph C σ U)
    (G' : ColouredGraph C σ U₀) (hd : IsEmbeddedDisc σ univ h) (hg : IsEmbeddedDisc σ univ g)
    (hsub : g '' unitSquare ⊆ h '' unitSquare)
    (hopen : g '' openUnitSquare ⊆ h '' openUnitSquare)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData (g '' unitSquare)) {L : List (Leg C)}
    {y : 𝟙_ C ⟶ legsObj L} (hy : HasValue G.toGraphData g unitSquare L y)
    (hy' : HasValue G'.toGraphData g unitSquare L y) {L₁ : List (Leg C)}
    {c c' : 𝟙_ C ⟶ legsObj L₁} (hc : HasValue G.toGraphData h unitSquare L₁ c)
    (hc' : HasValue G'.toGraphData h unitSquare L₁ c') : c = c' :=
  HasValue.eq hC G' hd isPiece_unitSquare
    (hasValue_of_agreeOutside_disc hC G G' hd hg hsub hopen ha hy hy' hc) hc'

end BordismPresentation.StringNets
