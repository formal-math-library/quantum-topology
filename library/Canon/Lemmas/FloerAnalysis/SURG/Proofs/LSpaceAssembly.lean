/-
A staircase of a knot with an L-space surgery, and its consequences, from the steps before them.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.FloerAnalysis.HatSurgeryComplex
import Canon.FloerAnalysis.MovesConnectDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.ALG.KnotComplexStaircase
import Canon.Lemmas.FloerAnalysis.BP.Proofs.StatementOfMoves
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.RealisationOne
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.FloerAnalysis.SURG.LSpaceCount
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.ColumnModel
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.HatBridge
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LargeSurgeryInputs
import Canon.Lemmas.LinkPoly.SymmetrizedAlexanderKnot

/-!
# The staircase of a knot with an L-space surgery

Let `S³_p(K)`, `p ≥ 1`, be an L-space.  By invariance, the counts in nice diagrams and the exact
triangle the hat rank of the surgery of each slope `n ≥ p` is at most `n`.  For large `n` it is
the sum over the window of the ranks of the hooks of a knot complex whose line `i = 0` models the
hat grid complexes, and each of these is odd.  So every hook has rank one and the complex is a
staircase: the hat grid homology of `K` has rank at most one in each Alexander grading and the
Alexander polynomial has coefficients `0` and `±1`, alternating, the top one being `1` (Ozsváth
and Szabó).

The connection of diagrams by moves, the counts in nice diagrams and, from isotopies and
handleslides, the effect of the other moves and of extra basepoints are proved.  So the inputs are
invariance under these two moves, the exact triangle and the large surgery isomorphism.

## Main results

* `FloerAnalysis.Surgery.exists_isStaircaseOf_of_isLSpace`: the staircase.
* `FloerAnalysis.Surgery.lSpace_conclusions_of_inputs`: the rank and the shape of the polynomial.
-/

open Set Function Module HeegaardFloer KnotFloer
open scoped Manifold ContDiff DirectSum LaurentPolynomial

open Metric (sphere)

noncomputable section

namespace FloerAnalysis.Surgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

omit [T2Space Y] in
/-- A filling of integral slope of a knot of the three-sphere is compact and connected. -/
theorem compactSpace_and_connectedSpace_of_isKnotFilling {T : Knot.Tube K} {a : ℤ}
    (h : DehnSurgery.IsKnotFilling T a 1 Y) : CompactSpace Y ∧ ConnectedSpace Y := by
  obtain ⟨N, _, _, _, _, _, oN, oY, e, hN, -, -⟩ := exists_diffeomorph_of_isKnotFilling h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace N := hN.pathConnectedSpace
  exact ⟨e.toHomeomorph.compactSpace, e.toHomeomorph.surjective.connectedSpace
    e.toHomeomorph.continuous⟩

variable
  (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
    (∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∪ Set.range (D.upper i)) → D.IsAdmissible →
    D'.IsAdmissible → D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
    ∀ (data : AnalyticData D) (data' : AnalyticData D'),
      AreHatEquivalentForGenericPaths data z data' z')
  (hslide : Stab.HasHandleslideInvariance)
  (htri : ∀ (U : Knot.Tube K) (M₀ : Type) [TopologicalSpace M₀] [T2Space M₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
    (o₀ : Manifold.Orientation (𝓡 3) M₀),
    Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 0) (fun _ => 1)
      o₀ →
    ∀ (M₁ : Type) [TopologicalSpace M₁] [T2Space M₁]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
      (o₁ : Manifold.Orientation (𝓡 3) M₁),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 1) (fun _ => 1)
        o₁ →
      HasHatTriangle (Manifold.sphereOrientation 3) o₀ o₁)
  (hlarge :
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
                      ⨁ s : {s : ℤ // -p < 2 * s ∧ 2 * s ≤ p}, hatSurgeryHomology C (s : ℤ)))

include hiso hslide htri hlarge

/-- **The staircase of a knot with an L-space surgery**, given invariance under
isotopies and handleslides, the exact triangle and the large surgery isomorphism. -/
theorem exists_isStaircaseOf_of_isLSpace {T : Knot.Tube K} {p : ℤ} (hp : 1 ≤ p)
    (hY : DehnSurgery.IsKnotFilling T p 1 Y) (hL : IsLSpace Y) :
    ∃ (G : Type) (_ : Fintype G) (C : KnotComplex G),
      IsStaircaseOf K (infinityDifferential C.differential) C.alexander C.maslov := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨hc, hn⟩ := compactSpace_and_connectedSpace_of_isKnotFilling hY
  obtain ⟨hz, oY, hs⟩ := id hY
  have I : BP.MoveInputs := INV.moveInputs_of_isotopy_of_handleslide hiso hslide
  obtain ⟨R, hR, hRp, hstep⟩ := exists_surgeryRanks_of_isLSpace I
    (fun N _ _ _ _ _ _ o => (moves_connect_pointed_diagrams_proved o).2.2)
    (fun o => (moves_connect_pointed_diagrams_proved o).2.2)
    (fun D A hD => by
      obtain ⟨G, hG, hd, h⟩ := counts_in_nice_diagrams_polygonDomain D A hD
      exact ⟨G, hG, hd, fun J hJ x y φ hw hμ =>
        ⟨fun f hf hp => ((h J hJ x y φ hw hμ).1 f hf hp).2, (h J hJ x y φ hw hμ).2⟩⟩)
    (fun _ hD => CodeCells.indexOneDomainsArePolygons hD)
    htri hp hY hL
  obtain ⟨⟨D, z, hg, hK⟩, N, hN⟩ := hlarge
  have hd : 0 < D.genus + 1 - 1 := by omega
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  let _ := Fintype.ofFinite D.Generator
  obtain ⟨J, ⟨⟨C, hC, hgr⟩, hall⟩, hmodel⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticBridge.holdsForGenericPath_and_data hd (hN D z hg hK)
      (holdsForGenericPath_isHatKnotComplex_columnComplex (0 : Fin 1)
        (fun K D z hK _ data D' hk' z' hK' hD' data' =>
          BP.exists_equivalent_tensor_vPower_of_moves hiso hslide K D z hK data D' hk' z' hK' hD'
            data') rfl
        (AnalyticBridge.isKnotDiagramOf_pointed D hd hK) (AnalyticBridge.data D hd)))
  refine ⟨D.Generator, inferInstance, C, IsStaircaseOf.of_slopeWindow C.infinityDifferential_sq
    (infinityDifferential_le C) (infinityDifferential_translate C)
    (infinityDifferential_grading C) (hmodel C hC hgr) (N := N) hRp hstep fun n hn => ?_⟩
  obtain ⟨X, _, _, _, _, _, o, hX⟩ := exists_isOrientedDehnSurgery_int hs.2.1 n
  obtain ⟨⟨D', hk, hA', hD', ⟨A⟩⟩, hiso⟩ := hall C hC hgr n hn T hz X o hX
  obtain ⟨J', hJ', ⟨e⟩⟩ := INV.exists_and A.toNearlySymmetricData
    (hR n X o hX D' hk hD' hA' A) (hiso D' hk hA' hD' A)
  have := finite_hatSurgeryHomology C
  let _ : Fintype {s : ℤ // -n < 2 * s ∧ 2 * s ≤ n} :=
    Fintype.subtype (slopeWindow n) fun s => mem_slopeWindow
  rw [← hJ', e.finrank_eq, finrank_directSum_of_subsingleton _ Finset.univ
    fun s hs => absurd (Finset.mem_univ s) hs]
  exact (Finset.sum_subtype (slopeWindow n) (fun s => mem_slopeWindow)
    fun s => finrank (ZMod 2) (hatSurgeryHomology C s)).symm

/-- **The conclusions for knots with L-space surgeries**, given invariance under
isotopies and handleslides, the exact triangle and the large surgery isomorphism. -/
theorem lSpace_conclusions_of_inputs (T : Knot.Tube K) {p : ℤ} (hp : 1 ≤ p)
    (hY : DehnSurgery.IsKnotFilling T p 1 Y) (hL : IsLSpace Y) :
    ((∃ (n : ℕ) (E : Grid.Diagram n), E.Presents K) ∧
      ∀ (n : ℕ) (E : Grid.Diagram n), E.Presents K → ∀ (i : Fin n) (j : ℤ),
        Module.Finite (ZMod 2)
            (⨁ d : ℤ, E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ∧
          finrank (ZMod 2)
            (⨁ d : ℤ, E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ≤ 1) ∧
      (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ →
        (∀ i, Δ.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
          (∀ a b : ℤ, a < b → Δ.coeff a ≠ 0 → Δ.coeff b ≠ 0 →
            (∀ c, a < c → c < b → Δ.coeff c = 0) → Δ.coeff a * Δ.coeff b < 0) ∧
          ∃ t, IsGreatest {i : ℤ | Δ.coeff i ≠ 0} t ∧ Δ.coeff t = 1 := by
  obtain ⟨G, _, C, h⟩ := exists_isStaircaseOf_of_isLSpace hiso hslide htri hlarge hp hY hL
  exact ⟨h.finrank_gridHomology_le_one,
    Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K,
    fun Δ hΔ => h.alexander_shape hΔ⟩

end FloerAnalysis.Surgery

end
