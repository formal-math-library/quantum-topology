/-
An inadmissible pair of pants reduces the crossing numbers: proof.
-/
import Canon.Export.TQFT.PantsRegionLine.Statements
import Canon.Bridge.Proofs.Export.TQFT.FlatOverCrossingSpans

/-!
# Inadmissible pairs of pants: proof

* `Export.mem_crossingSpan_of_not_admissible_proved`
-/

open scoped Manifold ContDiff
open WRT

noncomputable section

namespace Export

/-- An inadmissible pair of pants reduces the crossing numbers.

Route: the crossings of the shadow off the curves are resolved, the link being held fixed over
the curves (`Export.collarVector_mk_mem_crossingSpan_of_injOn`), which leaves diagrams with the
same signs and crossing numbers; to these applies
`Canon.SimpleDiagram.IsPantsDecomposition.mem_crossingSpan_of_not_isAdmissibleTriple`, carried to
an arbitrary splitting (`Export.mem_span_of_not_admissible_of_bands`).  Departures: the sides of
the topological collars are matched with those of smooth bands; the vertical framing over the
collars is not needed, as a change of framing multiplies the class by a scalar. -/
theorem mem_crossingSpan_of_not_admissible_proved {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F]
    {g : ℕ} (S : Surface.ClosedOriented F g) (s : HeegaardSplitting S.orientation g)
    {K : Type*} [Field K] (A : Kˣ) {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : K) N)
    {k : ℕ} (hk : 1 < k) (P : Knot.Link (𝓡 2) F k)
    (hP : Surface.IsPantsDecomposition (Set.range fun e => Set.range (P e)))
    (D : Fin k → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hD : ∀ e, Manifold3.IsProperDisc
      (X := ((s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _))
      (Subtype.val ⁻¹' D e))
    (hDH : ∀ e, D e ⊆ (s.upper : Set _)ᶜ)
    (hDP : ∀ e, D e ∩ ((s.lower : Set _) ∪ s.upper)ᶜ =
      (fun x => s.bicollar (x, 0)) '' Set.range (P e))
    (β : Fin k → Circle × ℝ → F) (hβ : ∀ e, Topology.IsOpenEmbedding (β e))
    (hβP : ∀ e t, β e (Circle.exp t, 0) = P e t)
    (hβd : Pairwise fun e e' => Disjoint (Set.range (β e)) (Set.range (β e')))
    (L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    {n : ℕ} (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandParametrisation L b)
    (hvert : IsVerticallyFramedOver b (⋃ e, Set.range (β e)))
    (hflat : ∀ i j t t', (b i (t, 0)).1 ∈ ⋃ e, Set.range (β e) →
      (b i (t, 0)).1 = (b j (t', 0)).1 → i = j ∧ ∃ z : ℤ, t' = t + z)
    (htrans : ∀ i e a c, (b i (a, 0)).1 = P e c → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => (b i (t, 0)).1) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) c (1 : ℝ)])
    (m : Fin k → ℕ)
    (hmL : ∀ e, m e = ((⋃ i, Set.range fun t => (b i (t, 0)).1) ∩ Set.range (P e)).ncard)
    (hm : ∀ e, Even (m e) ∧ m e ≤ N - 2)
    (q : Fin 3 → Fin k × Bool) (hq : Function.Injective q)
    (hqs : ∀ l, connectedComponentIn P.carrierᶜ (β (q l).1 (1, bif (q l).2 then 1 else -1)) =
      connectedComponentIn P.carrierᶜ (β (q 0).1 (1, bif (q 0).2 then 1 else -1)))
    (hadm : ¬ TuraevViro.Admissible N (m (q 0).1) (m (q 1).1) (m (q 2).1)) :
    skeinOperator s K A (Skein.SkeinModule.mk (Skein.thickenedOrientation S.orientation) K A L)
        (BHMVSpace.ofLink s K A ∅) ∈
      Submodule.span K {v : BHMVSpace s K A |
        ∃ (n' : ℕ) (C' : Knot.Link (𝓡 2) F n'),
          (∀ i e a c, C' i a = P e c → LinearIndependent ℝ
            ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C' i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
              mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) c (1 : ℝ)]) ∧
          collarSign s C' = linkCollarSign s hb ∧
          (fun e => (C'.carrier ∩ Set.range (P e)).ncard) < m ∧
          skeinOperator s K A (Skein.curveClass S.orientation K A C'.carrier)
            (BHMVSpace.ofLink s K A ∅) = v} := by
  have := S.isOfType.compactSpace
  have := S.isOfType.connectedSpace
  refine mem_span_of_not_admissible_of_bands P S s hk hP D hD hDH hDP hN hN3 hA β hβ hβP hβd L hb.1
    hb.2 (fun i j t t' ht => hflat i j t t' ?_) htrans m hmL hm q hq hqs hadm
  obtain ⟨e, u, hu⟩ := Set.mem_iUnion.1 ht
  exact Set.mem_iUnion.2 ⟨e, (Circle.exp u, 0), (hβP e u).trans hu⟩

end Export

end
