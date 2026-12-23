/-
Lemmas only: one set of data on the knot's diagram for finitely many windings.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.SURG.WindingData

/-!
# Data common to finitely many windings

The hooks of a knot complex for different labels come from winding triples with different numbers
of turns.  Finitely many of these have data with one marked set, one open set about the diagonal
and one metric, both basepoints marked, so on the pair of the lower circles and the cores, the
knot's diagram, they all have the same data and one path serves all of them.

## Main results

* `FarFloer.LensSpace.exists_split_data`.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Surgery

noncomputable section

namespace FarFloer.LensSpace

/-- Countably many generic properties are shared near the complex structure. -/
private theorem exists_forall_generic {D : PointedDiagram} (A : AnalyticData D) {κ : Type*}
    [Countable κ] {P : κ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) → Prop}
    (hP : ∀ i, A.HoldsForGenericPath (P i))
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))) :
    ∃ J ∈ O, A.IsPath J ∧ ∀ i, P i J :=
  A.exists_generic_near_complexStructure (A.holdsForGenericPath_forall (P := P) hP) hO

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d)

/-- **One set of data on the knot's diagram.**  For finitely many windings there are data of the
triples at `w` with `z` marked such that any generic properties, one for each winding, of paths on
the knot's diagram are shared by a path in any neighbourhood of the complex structure. -/
theorem exists_split_data {κ : Type*} [Finite κ] (a b : κ → ℕ) :
    ∃ Δ : ∀ i, MultiAnalyticData (F.tripleW (a i) (b i)), (∀ i, F.zPoint ∈ (Δ i).marked) ∧
      (∃ (B : Set S) (V : Set (SymmetricProductSpace S d))
        (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
        ∀ i, (Δ i).marked = B ∧ (Δ i).nearDiagonal = V ∧ (Δ i).metric = g) ∧
      ∀ (P : κ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop),
        (∀ i, ((Δ i).pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).HoldsForGenericPath (P i)) →
        ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)), ∃ J ∈ O,
          ∀ i, ((Δ i).pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath J ∧ P i J := by
  have : CompactSpace S := F.isOfType.compactSpace
  have hw : ∀ i (p : S), p = F.wPoint ∨ p = F.zPoint →
      p ∉ ⋃ j, ⋃ k, range ((F.tripleW (a i) (b i)).curve j k) := fun i p hp h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases hp with rfl | rfl
    · exact (F.tripleW (a i) (b i)).w_notMem ⟨0, one_pos⟩ j hj
    · exact (F.tripleZ (a i) (b i)).w_notMem ⟨0, one_pos⟩ j hj
  obtain ⟨B, V, g, hWB, hmeet, hcl, J, hJ⟩ := MultiDiagram.exists_common_data
    (fun i => (F.tripleW (a i) (b i)).curve)
    (fun i => (F.tripleW (a i) (b i)).isCurveFamily_curve)
    (fun i => (F.tripleW (a i) (b i)).exists_preconnected_cover)
    (W := {F.wPoint, F.zPoint}) (toFinite _) (disjoint_left.2 fun p hp h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hw i p hp hi)
  refine ⟨fun i => ⟨B, V, g, ⟨J, fun j l => hJ i j i l⟩, hmeet i, fun _ => hWB (Or.inl rfl), hcl i⟩,
    fun i => hWB (Or.inr rfl), ⟨B, V, g, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun P hP O hO => ?_⟩
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i₀⟩⟩
  · exact ⟨_, mem_of_mem_nhds hO, isEmptyElim⟩
  let A₀ := MultiAnalyticData.pairData (D := F.tripleW (a i₀) (b i₀))
    ⟨B, V, g, ⟨J, fun j l => hJ i₀ j i₀ l⟩, hmeet i₀, fun _ => hWB (Or.inl rfl), hcl i₀⟩ 0 2
    (show (0 : Fin 3) ≠ 2 by decide)
  have hex : ∃ J, IsNearlySymmetric (range ∘ F.lower) (range ∘ F.core) B V g J :=
    ⟨J, hJ i₀ 0 i₀ 2⟩
  have hP' : ∀ i, HeegaardFloer.HoldsForGenericPath hex (P i) := fun i => hP i
  obtain ⟨K, hKO, hK, hKP⟩ : ∃ K ∈ O,
      IsNearlySymmetricPathFor (SymmetricProductSpace.mk (S := S) (d := d)) V g
      (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) ∧ ∀ i, P i K :=
    exists_forall_generic A₀ (P := P) hP' hO
  exact ⟨K, hKO, fun i => ⟨hK, hKP i⟩⟩

end FarFloer.LensSpace

end
