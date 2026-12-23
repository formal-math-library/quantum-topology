/-
The link-splitting spectral sequence of Batson and Seed: proofs.
-/
import Canon.Khovanov.BatsonSeed.Statements
import Canon.Lemmas.Khovanov.BatsonSeedLimit
import Canon.Lemmas.Khovanov.DeformedFirstPage

/-!
# Proofs of the theorems of Batson and Seed

The deformed complex is an invariant of the numbered link up to filtered homotopy equivalence, a
change of a crossing between different components is an isomorphism of complexes that moves the
filtration by at most one step, and the deformed complex of a diagram of a split union without
crossings between different components is the Khovanov complex.
-/

open scoped Manifold DirectSum
open Metric

namespace KhovanovB

open Diagram FilteredComplex

-- the suprema of submodules as in the statements, whose imports lack complete partial orders
attribute [local instance 2000] ConditionallyCompletePartialOrderSup.toSupSet

/-- **The deformed Khovanov complex computes the Khovanov homology of the split link**, proved.

Route: `d + d'` squares to zero (`KhovanovB.batsonSeedDifferential_comp_self`, from the
cancellation of the variables of the two ends of each arc) and has the bidegrees of its two parts
(`KhovanovB.CubeCommutes.degree_of_edgeEntry_ne_zero`,
`KhovanovB.CubeCommutes.degree_of_reverseEntry_ne_zero`); Khovanov
homology does not depend on the diagram (`KhovanovB.nonempty_homologyEquiv_of_planarChain` with
`Diagram.PD.IsDiagramOfSphere.planarChain`); two choices of signs give equivalent complexes
(`Diagram.PD.filteredHomotopyEquiv_deformedMatrix_signs`); a change of a crossing between different
components gives an isomorphic complex (`KhovanovB.changeChains_vecMul`), and along Reidemeister
moves the complex is kept up to homotopy (`KhovanovB.filteredHomotopyEquiv_of_numbered_markings`,
by the cancellation `KhovanovB.CubeFace.filteredHomotopyEquiv_of_matching`); without crossings
between different components the differential is Khovanov's
(`KhovanovB.batsonSeedDifferential_eq_differential`).
Departures from the published proof: sign assignments exist by a planar argument on the arcs
(`Diagram.PD.IsPlanar.exists_signs`); changes of crossings reach a split union by layering a
diagram (`Diagram.PD.exists_mixed_crossingChange_sequence`), whose balls give a code with
separated curves (`Diagram.PD.exists_unmixed_code_of_balls`); the isomorphism with the Khovanov
homology of every diagram of every split union of the components is got from equal dimensions,
both being the product over the components
(`KhovanovB.finrank_homology_differential_of_unmixed`). -/
theorem batsonSeed_homology_iso_splitUnion_proved {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D : PD)
    (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) (F : Type) [Field F]
    (hF : (n : Cardinal) ≤ Cardinal.mk F) :
    let C : ℤ → ℤ → Submodule F (EnhancedState D → F) := fun i j => bracketPiece F D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (∀ i j, C i j ≤ (C (i + 1) j).comap (differential F D)) ∧
      (∀ (D₂ : PD) (o₂ : D₂.Orientation), D₂.IsDiagramOfSphere o₂ K →
        ∀ i j, Nonempty (homology F D o i j ≃ₗ[F] homology F D₂ o₂ i j)) ∧
      (∃ w : D.Component → F, Function.Injective w) ∧
      (∃ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s) ∧
      ∀ (w : D.Component → F) (s : Fin D.numCrossings → ℤˣ),
        Function.Injective w → D.IsSignAssignment s →
        batsonSeedPerturbation F D s w =
            (∑ c ∈ Finset.univ.filter fun c : Fin D.numCrossings => D.IsMixedCrossing c,
              batsonSeedWeight s w c • reverseEdgeMap F D c) ∧
          (∀ c : Fin D.numCrossings, D.IsMixedCrossing c → batsonSeedWeight s w c ≠ 0) ∧
          (∀ i j, C i j ≤ (C (i - 1) (j - 2)).comap (batsonSeedPerturbation F D s w)) ∧
          batsonSeedDifferential F D s w ∘ₗ batsonSeedDifferential F D s w = 0 ∧
          (∀ k : ℤ,
            (⨆ (i : ℤ) (j : ℤ) (_ : i - j = k), C i j) ≤
              (⨆ (i : ℤ) (j : ℤ) (_ : i - j = k + 1), C i j).comap
                (batsonSeedDifferential F D s w)) ∧
          (∀ p : ℤ, ∀ x ∈ ⨆ (j : ℤ) (_ : j ≤ p), quantumGrading F D o j,
            batsonSeedDifferential F D s w x ∈ (⨆ (j : ℤ) (_ : j ≤ p), quantumGrading F D o j) ∧
              batsonSeedDifferential F D s w x - differential F D x ∈
                ⨆ (j : ℤ) (_ : j ≤ p - 1), quantumGrading F D o j) ∧
          (∃ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
              (o' : D'.Orientation),
            K'.IsSplitUnionOfKnots (fun i => K.component i) ∧ D'.IsDiagramOfSphere o' K') ∧
          (∃ (Dc : Fin n → PD) (oc : ∀ i, (Dc i).Orientation),
            ∀ i, (Dc i).IsDiagramOfSphere (oc i) (K.component i)) ∧
          (∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
              (o' : D'.Orientation),
            K'.IsSplitUnionOfKnots (fun i => K.component i) → D'.IsDiagramOfSphere o' K' →
            Nonempty ((LinearMap.ker (batsonSeedDifferential F D s w) ⧸
                (LinearMap.range (batsonSeedDifferential F D s w)).submoduleOf
                  (LinearMap.ker (batsonSeedDifferential F D s w))) ≃ₗ[F]
              ⨁ p : ℤ × ℤ, homology F D' o' p.1 p.2)) ∧
          ∀ (Dc : Fin n → PD) (oc : ∀ i, (Dc i).Orientation),
            (∀ i, (Dc i).IsDiagramOfSphere (oc i) (K.component i)) →
            Module.finrank F (LinearMap.ker (batsonSeedDifferential F D s w) ⧸
                (LinearMap.range (batsonSeedDifferential F D s w)).submoduleOf
                  (LinearMap.ker (batsonSeedDifferential F D s w))) =
              ∏ i, Module.finrank F (⨁ p : ℤ × ℤ, homology F (Dc i) (oc i) p.1 p.2) := by
  intro C
  have hplanar := hD.isPlanar
  obtain ⟨e, hDe⟩ := hD.exists_numbering
  have hC : C = bigradedCochains F D o := funext fun i => funext fun j =>
    (bigradedCochains_eq_shiftedBracketPiece o i j).symm
  clear_value C
  subst hC
  refine ⟨differential_mem_bigradedCochains o hplanar,
    fun D₂ o₂ h₂ i j => nonempty_homologyEquiv_of_planarChain F
      (hD.planarChain h₂ (Knot.Link.Equivalent.refl K)) i j, ?_, hplanar.exists_signs,
    fun w s hw hs => ?_⟩
  · obtain ⟨f⟩ : Nonempty (D.Component ↪ F) := by
      rw [← Cardinal.le_def, Cardinal.mk_fintype, hD.card_component]
      exact hF
    exact ⟨f, f.injective⟩
  · have hwe : w = fun a => (fun i => w (e.symm i)) (e a) :=
      funext fun a => congrArg w (e.symm_apply_apply a).symm
    have hw' : Function.Injective fun i => w (e.symm i) := hw.comp e.symm.injective
    refine ⟨batsonSeedPerturbation_eq_sum_mixed s w,
      fun c hc => batsonSeedWeight_ne_zero s w hw hc,
      batsonSeedPerturbation_mem_bigradedCochains o s w hplanar,
      batsonSeedDifferential_comp_self s w hplanar hs,
      batsonSeedDifferential_mem_diagonal o s w hplanar,
      batsonSeedDifferential_mem_quantumStep o s w hplanar, exists_splitUnion_diagram K,
      ?_, fun K' D' o' hK' hD' => ?_, fun Dc oc hDc => ?_⟩
    · choose Dc oc hDc using fun i => PD.exists_isDiagramOfSphere_link (K.component i)
      exact ⟨Dc, oc, hDc⟩
    · rw [hwe]
      exact nonempty_homology_equiv_splitUnion hDe hw' hs hK' hD'
    · rw [hwe]
      exact finrank_homology_batsonSeedDifferential hDe hw' hs hDc

/-- **The link-splitting spectral sequence**, proved.

Route: sign assignments exist (`Diagram.PD.IsPlanar.exists_signs`), and the deformed differential
squares to zero (`KhovanovB.batsonSeedDifferential_comp_self`); the first page is the homology of
the part of the differential that keeps the quantum degree
(`KhovanovB.nonempty_page_one_equiv_homology`), the quantum degrees having the parity of the number
of components (`KhovanovB.even_quantumDegree_sub_card`); the filtration has finite length, so the
sequence converges (`KhovanovB.nonempty_directSum_pageInfty_equiv_homology`), and the homology is
that of the split union (`KhovanovB.nonempty_homology_equiv_splitUnion`).  The last step changes
crossings between different components, each change giving an isomorphic complex
(`KhovanovB.changeChains_vecMul`), and passes between the diagrams and the signs by the
Reidemeister moves (`KhovanovB.filteredHomotopyEquiv_batsonSeed`), which cancel pairs of generators
(`FilteredComplex.filteredHomotopyEquiv_matching`), until a diagram is reached on which the
perturbation is zero (`KhovanovB.batsonSeedDifferential_eq_differential`).
Departure from the published proof: the sequence degenerates because the boundary depth is
bounded by the length of a sequence of changes of crossings
(`KhovanovB.batsonSeed_of_splittingSequence`,
`FilteredComplex.HasBoundaryDepth.pageDifferential_eq_zero`), and the isomorphisms with the split
union are got from equal dimensions. -/
theorem batsonSeed_spectralSequence_proved {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (F : Type) [Field F]
    (w : Fin n → F) (hw : Function.Injective w) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e) ∧
      (∃ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
          (o' : D'.Orientation),
        K'.IsSplitUnionOfKnots (fun i => K.component i) ∧ D'.IsDiagramOfSphere o' K') ∧
      ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e →
        (∃ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s) ∧
        ∀ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s →
          FiniteDimensional F (EnhancedState D → F) ∧
          (let d := batsonSeedDifferential F D s (fun a => w (e a))
           let G := fun p => batsonSeedFiltration F D o (-p)
           ∃ hd : d ∘ₗ d = 0,
            (∀ p, G (p + 1) ≤ G p) ∧ (∀ p, G p ≤ (G p).comap d) ∧
            (∃ p₀ p₁ : ℤ, (∀ p ≤ p₀, G p = ⊤) ∧ ∀ p ≥ p₁, G p = ⊥) ∧
            (∀ p : ℤ, Nonempty (page d d G G G 1 p ≃ₗ[F]
              ⨁ i : ℤ, homology F D o i ((n : ℤ) - 2 * p))) ∧
            Nonempty ((⨁ p : ℤ, page d d G G G 1 p) ≃ₗ[F]
              ⨁ p : ℤ × ℤ, homology F D o p.1 p.2) ∧
            (∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ p : ℤ,
              pageDifferential d d d G G G G hd hd r p = 0) ∧
            ∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
                (o' : D'.Orientation),
              K'.IsSplitUnionOfKnots (fun i => K.component i) → D'.IsDiagramOfSphere o' K' →
              Nonempty ((⨁ p : ℤ, pageInfty d d G G G p) ≃ₗ[F]
                  ⨁ p : ℤ × ℤ, homology F D' o' p.1 p.2) ∧
                Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
                  ≃ₗ[F] ⨁ p : ℤ × ℤ, homology F D' o' p.1 p.2)) := by
  refine ⟨PD.exists_isNumberedDiagramOfSphere K, exists_splitUnion_diagram K,
    fun D o e hD => ?_⟩
  have hplanar := hD.isDiagramOfSphere.isPlanar
  refine ⟨hplanar.exists_signs, fun s hs => ⟨inferInstance, ?_⟩⟩
  intro d G
  have hd : d ∘ₗ d = 0 := batsonSeedDifferential_comp_self s _ hplanar hs
  have hanti : Antitone G := batsonSeedFiltration_antitone o
  have hcard : (Fintype.card D.Component : ℤ) = n := by
    exact_mod_cast hD.isDiagramOfSphere.card_component
  refine ⟨hd, fun p => hanti (le_add_of_nonneg_right zero_le_one),
    batsonSeedDifferential_mem_batsonSeedFiltration o s _ hplanar,
    exists_batsonSeedFiltration_bounds o, fun p => ?_, ?_, ?_, fun K' D' o' hK' hD' => ?_⟩
  · rw [← hcard]
    exact nonempty_page_one_equiv_homology hplanar o (fun _ _ => mem_batsonSeedFiltration_iff o)
      (fun q f hf => batsonSeedPerturbation_mem_batsonSeedFiltration o s _ hplanar q hf) p
  · exact nonempty_directSum_page_one_equiv_homology hplanar o
      (fun _ _ => mem_batsonSeedFiltration_iff o)
      fun q f hf => batsonSeedPerturbation_mem_batsonSeedFiltration o s _ hplanar q hf
  · obtain ⟨b, hb⟩ := exists_hasBoundaryDepth hD hw hs
    exact ⟨b + 1, fun r hr p => hb.pageDifferential_eq_zero hanti hd (by omega) p⟩
  · obtain ⟨E⟩ := nonempty_directSum_pageInfty_equiv_homology (o := o) hplanar hs
      fun a => w (e a)
    obtain ⟨E'⟩ := nonempty_homology_equiv_splitUnion hD hw hs hK' hD'
    exact ⟨⟨E.trans E'⟩, ⟨E'⟩⟩

/-- **The splitting-number bound**, proved.

Route: induction along a shortest sequence of changes of crossings
(`KhovanovB.batsonSeed_of_splittingSequence`).  It starts at a split union, which has a diagram on
which the perturbation is zero (`KhovanovB.batsonSeedDifferential_eq_differential`).  One change of
a crossing gives an isomorphic complex (`KhovanovB.changeChains_vecMul`), moves the filtration by
one step and so costs one page (`KhovanovB.hasBoundaryDepth_crossingChange`, from the change of
filtration `FilteredComplex.HasBoundaryDepth.of_shift`).  Between the changes the pages do not
depend on the diagram or the signs (`KhovanovB.filteredHomotopyEquiv_batsonSeed`, from the
Reidemeister moves and the change of signs
`Diagram.PD.filteredHomotopyEquiv_deformedMatrix_signs`, with
`FilteredComplex.FilteredHomotopyEquiv.exists_pageEquiv`).  As for the spectral sequence, the
perturbation lowers the quantum degree by two
(`KhovanovB.exists_of_batsonSeedPerturbation_ne_zero`), which gives the first page
(`KhovanovB.nonempty_directSum_page_one_equiv_homology`), and the limit is the homology of the
split union (`KhovanovB.nonempty_directSum_pageInfty_equiv_homology`,
`KhovanovB.nonempty_homology_equiv_splitUnion`).
Departures from the published proof: the count of pages is carried as the boundary depth, past
which every differential is zero (`FilteredComplex.HasBoundaryDepth.pageDifferential_eq_zero`) and
the pages are the limit (`FilteredComplex.nonempty_page_equiv_grHomology`), and finiteness of the
splitting number is proved by layering a diagram (`Knot.Link.splittingNumber_ne_top`). -/
theorem batsonSeed_splittingNumber_bound_proved {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (F : Type) [Field F]
    (w : Fin n → F) (hw : Function.Injective w) (D : PD) (o : D.Orientation)
    (e : D.Component ≃ Fin n) (hD : D.IsNumberedDiagramOfSphere o K e) :
    K.splittingNumber ≠ ⊤ ∧
      (∃ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
          (o' : D'.Orientation),
        K'.IsSplitUnionOfKnots (fun i => K.component i) ∧ D'.IsDiagramOfSphere o' K') ∧
      (∃ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s) ∧
      ∀ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s →
        let d := batsonSeedDifferential F D s (fun a => w (e a))
        let G := fun p => batsonSeedFiltration F D o (-p)
        ∃ hd : d ∘ₗ d = 0,
          (∀ p, G p ≤ (G p).comap (differential F D)) ∧
          (∀ p, G p ≤ (G (p + 1)).comap (batsonSeedPerturbation F D s (fun a => w (e a)))) ∧
          Nonempty ((⨁ p : ℤ, page d d G G G 1 p) ≃ₗ[F]
            ⨁ p : ℤ × ℤ, homology F D o p.1 p.2) ∧
          (Converges d d G G G ∧
            ∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
                (o' : D'.Orientation),
              K'.IsSplitUnionOfKnots (fun i => K.component i) → D'.IsDiagramOfSphere o' K' →
              Nonempty ((⨁ p : ℤ, pageInfty d d G G G p) ≃ₗ[F]
                  ⨁ p : ℤ × ℤ, homology F D' o' p.1 p.2) ∧
                Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
                  ≃ₗ[F] ⨁ p : ℤ × ℤ, homology F D' o' p.1 p.2)) ∧
          (∀ (D₂ : PD) (o₂ : D₂.Orientation) (e₂ : D₂.Component ≃ Fin n),
            D₂.IsNumberedDiagramOfSphere o₂ K e₂ →
            ∀ s₂ : Fin D₂.numCrossings → ℤˣ, D₂.IsSignAssignment s₂ →
              let d₂ := batsonSeedDifferential F D₂ s₂ (fun a => w (e₂ a))
              let G₂ := fun p => batsonSeedFiltration F D₂ o₂ (-p)
              ∀ (hd₂ : d₂ ∘ₗ d₂ = 0) (r : ℕ), 1 ≤ r →
                ∃ φ : ∀ p : ℤ, page d d G G G r p ≃ₗ[F] page d₂ d₂ G₂ G₂ G₂ r p,
                  ∀ (p : ℤ) (x : page d d G G G r p),
                    φ (p + r) (pageDifferential d d d G G G G hd hd r p x) =
                      pageDifferential d₂ d₂ d₂ G₂ G₂ G₂ G₂ hd₂ hd₂ r p (φ p x)) ∧
          (∀ r : ℕ, 1 ≤ r → (∃ p : ℤ, pageDifferential d d d G G G G hd hd r p ≠ 0) →
            (r : ℕ∞) ≤ K.splittingNumber) ∧
          ∀ r : ℕ, K.splittingNumber < r →
            ∀ p : ℤ, Nonempty (page d d G G G r p ≃ₗ[F] pageInfty d d G G G p) := by
  have hplanar := hD.isDiagramOfSphere.isPlanar
  refine ⟨K.splittingNumber_ne_top, exists_splitUnion_diagram K, hplanar.exists_signs,
    fun s hs => ?_⟩
  intro d G
  have hd : d ∘ₗ d = 0 := batsonSeedDifferential_comp_self s _ hplanar hs
  have hanti : Antitone G := batsonSeedFiltration_antitone o
  have hconv : Converges d d G G G := converges_batsonSeed hplanar hs _
  refine ⟨hd, differential_mem_batsonSeedFiltration o hplanar,
    batsonSeedPerturbation_mem_batsonSeedFiltration o s _ hplanar,
    nonempty_directSum_page_one_equiv_homology hplanar o
      (fun _ _ => mem_batsonSeedFiltration_iff o)
      (fun q f hf => batsonSeedPerturbation_mem_batsonSeedFiltration o s _ hplanar q hf),
    ⟨hconv, fun K' D' o' hK' hD' => ?_⟩, ?_,
    fun r _ ⟨p, hp⟩ => le_splittingNumber_of_pageDifferential_ne_zero hD hw hs hd hp,
    fun r hr p => ?_⟩
  · obtain ⟨E⟩ := nonempty_directSum_pageInfty_equiv_homology (o := o) hplanar hs
      fun a => w (e a)
    obtain ⟨E'⟩ := nonempty_homology_equiv_splitUnion hD hw hs hK' hD'
    exact ⟨⟨E.trans E'⟩, ⟨E'⟩⟩
  · intro D₂ o₂ e₂ hD₂ s₂ hs₂ d₂ G₂ hd₂ r hr
    exact (filteredHomotopyEquiv_batsonSeed hD hD₂ w hs hs₂).exists_pageEquiv hd hd₂ hanti
      (batsonSeedFiltration_antitone o₂) (by exact_mod_cast hr)
  · obtain ⟨b, hb, hdepth⟩ := hasBoundaryDepth_of_splittingNumber_lt hD hw hs hr
    obtain ⟨E⟩ := nonempty_page_equiv_grHomology hdepth hanti hd
      (by exact_mod_cast hb : (b : ℤ) < r) p
    obtain ⟨E', -⟩ := hconv.2 p
    exact ⟨E.trans E'.symm⟩

end KhovanovB
