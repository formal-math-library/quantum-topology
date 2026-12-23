/-
The diagrams and the count of dimensions behind the large surgery isomorphism.
-/
import Canon.DehnSurgery.Knot
import Canon.FloerAnalysis.HatSurgeryComplex
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AdmissibleDiagramExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AdmissibleKnotExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticKnotDiagram
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.RankInputs
import Canon.Lemmas.FloerAnalysis.SURG.WindingAssembly

/-!
# The inputs of large surgeries

A surgery on a knot in the three-sphere has an admissible singly pointed diagram with analytic
data.  If the hat rank of every large surgery is the sum over the window of the dimensions of the
hooks of one knot complex, and the complex of every diagram of the knot has hooks of the same
dimensions, then the hat homology of every large surgery is the sum of the hooks of the complex of
any diagram.

## Main results

* `FloerAnalysis.Surgery.exists_isDiagramOf_surgery`: the diagram of a surgery.
* `FloerAnalysis.Surgery.isHatRank_of_diagram`: one diagram computes the hat rank.
* `FloerAnalysis.Surgery.exists_linearEquiv_hatSurgeryHomology_of_ranks`: the reduction.
-/

open Set Function Module HeegaardFloer KnotFloer
open scoped Manifold ContDiff DirectSum

open Metric (sphere)

noncomputable section

namespace FloerAnalysis.Surgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

section Surgery

variable {T : Knot.Tube K} {p : ℤ} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [T2Space Y] in
/-- An oriented integral surgery on a knot in the three-sphere is compact and connected. -/
theorem compactSpace_and_connectedSpace_of_surgery
    (h : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => 1) o) : CompactSpace Y ∧ ConnectedSpace Y := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨N, _, _, _, _, _, oN, hN⟩ := exists_isOrientedDehnSurgery_int h.2.1 p
  obtain ⟨e, -⟩ := hN.exists_diffeomorph h
  have : PathConnectedSpace Y := h.pathConnectedSpace
  exact ⟨e.toHomeomorph.compactSpace, inferInstance⟩

/-- **Diagrams of surgeries.**  An oriented integral surgery on a knot in the three-sphere has an
admissible singly pointed diagram with analytic data. -/
theorem exists_isDiagramOf_surgery
    (h : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => 1) o) :
    ∃ D' : PointedDiagram,
      D'.k = 1 ∧ D'.IsAdmissible ∧ D'.IsDiagramOf o ∧ Nonempty (AnalyticData D') := by
  obtain ⟨_, _⟩ := compactSpace_and_connectedSpace_of_surgery h
  exact Diag.exists_isDiagramOf_isAdmissible o

end Surgery

/-- **One diagram computes the hat rank**, given invariance along moves and moves connecting
diagrams. -/
theorem isHatRank_of_diagram {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} (I : BP.MoveInputs)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf oM → D'.IsDiagramOf oM →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    {D : PointedDiagram} (hk : D.k = 1) (hD : D.IsDiagramOf oM) (hA : D.IsAdmissible)
    (A : AnalyticData D) {r : ℕ}
    (hr : A.HoldsForGenericPath fun J =>
      finrank (ZMod 2) (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J) = r) :
    IsHatRank oM r := by
  obtain ⟨r', hr'⟩ := exists_isHatRank I hjoin
  obtain ⟨J, hJ, hJ'⟩ := INV.exists_and A.toNearlySymmetricData hr (hr' D hk hD hA A)
  exact hJ.symm.trans hJ' ▸ hr'

/-- **The reduction of large surgeries to dimensions.**  Let the hat rank of the surgeries with
slope `p ≥ N₀` be the sum over the window of `p` of the numbers `R`, and let for every diagram of
the knot a generic path give a knot complex, any one with hooks of dimensions `R`.  Then the hat
homology of every large surgery is the direct sum of the hooks. -/
theorem exists_linearEquiv_hatSurgeryHomology_of_ranks {R : ℤ → ℕ} {N₀ : ℤ}
    (hrank : ∀ p : ℤ, N₀ ≤ p → ∀ T : Knot.Tube K, T.IsZeroFramed →
      ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
        (o : Manifold.Orientation (𝓡 3) Y),
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
          (fun _ => 1) o → IsHatRank o (∑ s ∈ slopeWindow p, R s))
    (hhook : ∀ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      0 < D.genus →
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K →
      D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        (∃ C : KnotFloer.KnotComplex
            ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
          C.differential = minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J ∧
            IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
              (fun _ => z) J id C.maslov (fun x _ => (C.alexander x : ℚ))) ∧
        ∀ C : KnotFloer.KnotComplex
            ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
          C.differential = minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J →
          IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
              (fun _ => z) J id C.maslov (fun x _ => (C.alexander x : ℚ)) →
          ∀ s, finrank (ZMod 2) (hatSurgeryHomology C s) = R s) :
    (∃ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      0 < D.genus ∧
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) ∧
    ∃ N : ℤ, ∀ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3))
        (z : D.Surface),
      0 < D.genus →
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K →
      D.HoldsForGenericPath fun
          (J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x) =>
        (∃ C : KnotFloer.KnotComplex
            ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
          C.differential = minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J ∧
            IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
              (fun _ => z) J id C.maslov (fun x _ => (C.alexander x : ℚ))) ∧
        ∀ C : KnotFloer.KnotComplex
            ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)),
          C.differential = minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J →
          IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint)
              (fun _ => z) J id C.maslov (fun x _ => (C.alexander x : ℚ)) →
          ∀ p : ℤ, N ≤ p → ∀ T : Knot.Tube K, T.IsZeroFramed →
          ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
            (o : Manifold.Orientation (𝓡 3) Y),
            Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
              (fun _ => 1) o →
            (∃ D' : PointedDiagram,
              D'.k = 1 ∧ D'.IsAdmissible ∧ D'.IsDiagramOf o ∧ Nonempty (AnalyticData D')) ∧
              ∀ D' : PointedDiagram, D'.k = 1 → D'.IsAdmissible → D'.IsDiagramOf o →
                ∀ A : AnalyticData D', A.HoldsForGenericPath fun J' =>
                  Nonempty (hatFloerHomology (Set.range ∘ D'.lower) (Set.range ∘ D'.upper) D'.w J'
                    ≃ₗ[ZMod 2]
                      ⨁ s : {s : ℤ // -p < 2 * s ∧ 2 * s ≤ p}, hatSurgeryHomology C (s : ℤ)) := by
  refine ⟨exists_analyticKnotDiagram K, N₀, fun D z hg hD => ?_⟩
  obtain ⟨U, hU, hJ, G, hG, hd, h⟩ := hhook D z hg hD
  refine ⟨U, hU, hJ, G, hG, hd, fun J hJG => ⟨(h J hJG).1, fun C hC hgr p hp T hT Y _ _ _ _ o ho =>
    ⟨exists_isDiagramOf_surgery ho, fun D' hk hA' hD' A => ?_⟩⟩⟩
  obtain ⟨G', hG', hd', h'⟩ := hrank p hp T hT Y o ho D' hk hD' hA' A
  refine ⟨G', hG', hd', fun J' hJ' => ?_⟩
  have := finite_hatFloerHomology_diagram D' (J' : EndomorphismPath _ _)
  have := finite_hatSurgeryHomology C
  refine nonempty_linearEquiv_directSum_window _ _ ((h' J' hJ').trans ?_)
  exact Finset.sum_congr rfl fun s _ => ((h J hJG).2 C hC hgr s).symm

end FloerAnalysis.Surgery

end
