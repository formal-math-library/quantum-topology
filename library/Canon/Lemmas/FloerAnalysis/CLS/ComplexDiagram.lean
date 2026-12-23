/-
Pointed diagrams on abstract surfaces from Heegaard diagrams with a complex structure.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.CLS.PulledBackCircles
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.DiscType

/-!
# Pointed diagrams from Heegaard diagrams with a complex structure

A pointed Heegaard diagram in a three-manifold with a complex structure `ι : S → M` on its
surface becomes, pulled back along `ι`, a pointed diagram on the Riemann surface `S`, provided
it has at least one circle of each kind.  The pulled back diagram is admissible exactly when the
diagram in the manifold is.

## Main results

* `Manifold3.isAdmissibleDiagram_image_iff`: admissibility does not change along an embedding.
* `FloerAnalysis.PointedDiagram.ofComplex`: the pointed diagram on `S`.
* `FloerAnalysis.PointedDiagram.isAdmissible_ofComplex_iff`: its admissibility.
-/

open scoped Manifold ContDiff
open Set Topology

namespace Manifold3

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {f : X → M}

/-- A diagram is admissible exactly when its image under an embedding is. -/
theorem isAdmissibleDiagram_image_iff (hf : IsEmbedding f) {n : ℕ} {S b : Set X}
    {α β : Fin n → Circle → X} :
    IsAdmissibleDiagram (f '' S) (fun i => f ∘ α i) (fun i => f ∘ β i) (f '' b) ↔
      IsAdmissibleDiagram S α β b := by
  refine ⟨fun h φ hφ h0 y hy => ?_, fun h => h.image hf⟩
  have hext : ∀ x, Function.extend f φ 0 (f x) = φ x :=
    fun x => hf.injective.extend_apply φ 0 x
  have hmem : f y ∈ f '' S \ (f '' circleSet α ∪ f '' circleSet β) := by
    rw [← image_sdiff_union hf.injective]
    exact mem_image_of_mem f hy
  have hper : IsPeriodicDomain (f '' S) (f '' circleSet α) (f '' circleSet β) (f '' b)
      (Function.extend f φ 0) := by
    refine ⟨fun x' hx' y' hy' => ?_, fun y' hy' => ?_, fun p' hp' c hc q hq => ?_⟩
    · rw [← image_sdiff_union hf.injective] at hx' hy'
      obtain ⟨x, hx, rfl⟩ := hx'
      rw [← BordismB.image_connectedComponentIn_of_isEmbedding hf rfl] at hy'
      obtain ⟨z, hz, rfl⟩ := hy'
      rw [hext, hext]
      exact hφ.1 x hx z hz
    · obtain ⟨z, hz, rfl⟩ := hy'
      rw [hext]
      exact hφ.2.1 z hz
    · rw [← image_inter hf.injective] at hp'
      obtain ⟨p, hp, rfl⟩ := hp'
      set c' := (hf.homeomorphImage S).transOpenPartialHomeomorph c with hc'
      have hsymm : ∀ z : ℂ, f (c'.symm z : X) = (c.symm z : M) := fun z =>
        congrArg Subtype.val ((hf.homeomorphImage S).apply_symm_apply (c.symm z))
      have hchart : IsCrossingChart S (circleSet α) (circleSet β) p c' := by
        refine ⟨hc.1, hf.injective ((hsymm 0).trans hc.2.1), fun z hz => ?_⟩
        rw [← hf.injective.mem_set_image (s := circleSet α),
          ← hf.injective.mem_set_image (s := circleSet β), hsymm]
        exact hc.2.2 z hz
      have hcorner : ∀ j, HeegaardFloer.cornerSet c j =
          f '' HeegaardFloer.cornerSet c' j := by
        intro j
        unfold HeegaardFloer.cornerSet
        simp only [image_image, hsymm]
      choose q' hq' hqq using fun j => (hcorner j ▸ hq j : q j ∈ f '' _)
      have hq0 := hφ.2.2 p hp c' hchart q' hq'
      simpa only [← hqq, hext] using hq0
  have h1 := h (Function.extend f φ 0) (by rwa [circleSet_comp, circleSet_comp])
    (fun y' hy' => ?_) (f y) (by rwa [circleSet_comp, circleSet_comp])
  · rwa [hext] at h1
  · rw [circleSet_comp, circleSet_comp, ← image_sdiff_union hf.injective] at hy'
    obtain ⟨z, hz, rfl⟩ := hy'
    rw [hext]
    exact h0 z hz

end Manifold3

namespace FloerAnalysis.PointedDiagram

open HeegaardFloer

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  {a b : Fin (g + k - 1) → Circle → S} {w' : Fin k → S}

omit [FiniteDimensional ℝ E] in
/-- The circles and basepoints of a diagram with a complex structure lift to its surface. -/
theorem exists_lifts_of_isComplex (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) :
    ∃ (a b : Fin (g + k - 1) → Circle → S) (w' : Fin k → S),
      (∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) ∧ ∀ i, ι (w' i) = w i := by
  have hr := h.complexStructure.range_eq
  choose a ha using fun i u => (hr.symm ▸ h.isPointed.lower_subset i (mem_range_self u) :
    α i u ∈ range ι)
  choose b hb using fun i u => (hr.symm ▸ h.isPointed.upper_subset i (mem_range_self u) :
    β i u ∈ range ι)
  choose w' hw using fun i => (hr.symm ▸ (h.isPointed.basepoint_mem i).1 : w i ∈ range ι)
  exact ⟨a, b, w', fun i u => ⟨ha i u, hb i u⟩, hw⟩

/-- The pointed diagram on the Riemann surface `S` of a Heegaard diagram with the complex
structure `ι : S → M` and at least one circle of each kind: the circles and basepoints pulled
back along `ι`. -/
abbrev ofComplex (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) (hd : 0 < g + k - 1)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) (hw : ∀ i, ι (w' i) = w i) :
    PointedDiagram where
  genus := g
  k := k
  d := g + k - 1
  d_add_one := by omega
  d_pos := hd
  Surface := S
  topology := inferInstance
  chartedSpace := inferInstance
  riemannSurface := inferInstance
  nonemptySurface := ⟨w' ⟨0, h.isPointed.basepoint_pos⟩⟩
  isOfType := h.complexStructure.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((h.complexStructure.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr h.complexStructure.range_eq)).symm)
  lower := a
  upper := b
  w := w'
  lower_isSmoothEmbedding i :=
    isSmoothEmbedding_lift h.complexStructure (fun u => (hab i u).1) (h.lower_isSmoothEmbedding i)
  upper_isSmoothEmbedding i :=
    isSmoothEmbedding_lift h.complexStructure (fun u => (hab i u).2) (h.upper_isSmoothEmbedding i)
  lower_disjoint :=
    haveI : Nonempty S := ⟨w' ⟨0, h.isPointed.basepoint_pos⟩⟩
    (DiagramClasses.isCurveFamily_and_crosses h hab).1.disjoint
  upper_disjoint :=
    haveI : Nonempty S := ⟨w' ⟨0, h.isPointed.basepoint_pos⟩⟩
    (DiagramClasses.isCurveFamily_and_crosses h hab).2.1.disjoint
  transverse := (DiagramClasses.isCurveFamily_and_crosses h hab).2.2
  w_injective i j hij := h.isPointed.basepoint_injective (by rw [← hw i, ← hw j, hij])
  w_notMem m := by
    simp only [mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨fun i => (DiagramClasses.basepoint_notMem h hab hw m i).1,
      fun i => (DiagramClasses.basepoint_notMem h hab hw m i).2⟩
  lower_component p hp := by
    have hS := image_compl_lifts h.complexStructure fun i u => (hab i u).1
    obtain ⟨m, hm, huniq⟩ := h.isPointed.lower_component (ι p)
      (hS ▸ mem_image_of_mem ι hp)
    have hiff : ∀ m', w' m' ∈ connectedComponentIn (⋃ i, range (a i))ᶜ p ↔
        w m' ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet α) (ι p) := fun m' => by
      rw [← BordismB.image_connectedComponentIn_of_isEmbedding h.complexStructure.isEmbedding hS,
        ← hw m', h.complexStructure.isEmbedding.injective.mem_set_image]
    exact ⟨m, (hiff m).2 hm, fun m' hm' => huniq m' ((hiff m').1 hm')⟩
  upper_component p hp := by
    have hS := image_compl_lifts h.complexStructure fun i u => (hab i u).2
    obtain ⟨m, hm, huniq⟩ := h.isPointed.upper_component (ι p)
      (hS ▸ mem_image_of_mem ι hp)
    have hiff : ∀ m', w' m' ∈ connectedComponentIn (⋃ i, range (b i))ᶜ p ↔
        w m' ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet β) (ι p) := fun m' => by
      rw [← BordismB.image_connectedComponentIn_of_isEmbedding h.complexStructure.isEmbedding hS,
        ← hw m', h.complexStructure.isEmbedding.injective.mem_set_image]
    exact ⟨m, (hiff m).2 hm, fun m' hm' => huniq m' ((hiff m').1 hm')⟩

/-- The pulled back diagram is admissible exactly when the diagram in the manifold is. -/
theorem isAdmissible_ofComplex_iff (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hd : 0 < g + k - 1) (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hw : ∀ i, ι (w' i) = w i) :
    (ofComplex h hd hab hw).IsAdmissible ↔
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) := by
  have hα : α = fun i => ι ∘ a i := funext fun i => funext fun u => ((hab i u).1).symm
  have hβ : β = fun i => ι ∘ b i := funext fun i => funext fun u => ((hab i u).2).symm
  have hr : range w = ι '' range w' := by
    rw [← range_comp, show ι ∘ w' = w from funext hw]
  have key := Manifold3.isAdmissibleDiagram_image_iff h.complexStructure.isEmbedding
    (S := univ) (b := range w') (α := a) (β := b)
  rw [image_univ, h.complexStructure.range_eq, ← hα, ← hβ, ← hr] at key
  exact key.symm

end Pullback

end FloerAnalysis.PointedDiagram
