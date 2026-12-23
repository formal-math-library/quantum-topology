/-
The two results on branched double covers from a complex over the states of an extended diagram.
-/
import Canon.Diagram.Presents
import Canon.FloerAnalysis.HatSquaresToZero.Proofs
import Canon.Homology.SpectralSequence
import Canon.Khovanov.Reduced
import Canon.Khovanov.ReducedComplex
import Canon.Lemmas.FloerAnalysis.BDC.CoverHomology
import Canon.Lemmas.FloerAnalysis.BDC.FaceCube
import Canon.Lemmas.FloerAnalysis.BDC.LowerBound
import Canon.Lemmas.FloerAnalysis.BDC.MirrorRank
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CodeSquare
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.DiagramHomology
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.Uniqueness
import Canon.FloerAnalysis.HatSquaresToZero.Statements

/-!
# The two results from a complex over the states of a larger diagram

One nice code with a strip at every crossing of a diagram `E` gives a complex over the states of
`E`.  When `D` is a face of `E`, the homology at every extended state is the reduced Khovanov
group of `E` there, naturally on the edges, and the complex of the face computes the hat Heegaard
Floer homology of the double cover, then the face gives the spectral sequence of Ozsváth and
Szabó for `D` (*On the Heegaard Floer homology of branched double-covers*, Theorem 6.3) and, with
the invariance of hat Floer homology, the bounds on the rank (Corollary 1.2).

## Main definitions

* `FloerAnalysis.BDC.HasStateCube`: such a complex for a marked diagram and a branch set.

## Main results

* `FloerAnalysis.BDC.exists_spectralSequence_reducedChains_of_stateCube`;
* `FloerAnalysis.BDC.determinant_le_finrank_le_of_stateCube`.
-/

open Set Metric Manifold3 Diagram KhovanovB HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

open CodeCells (CountsPolygons)

universe u v

/-- A complex over the states of a diagram with the marked diagram `(D, p)` as a face: at the
extended states it has the reduced Khovanov groups of the larger diagram, naturally on the edges
of the face, and over the face it has the hat Heegaard Floer homology of every double cover
branched along `B`. -/
def HasStateCube (D : PD) (p : D.Edge) (B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Prop :=
  ∃ (E : PD) (f : PD.FaceMap D E) (q : E.Dart) (X : Type) (_ : Finite X) (pos : X → E.State)
    (d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)) (hd : d ∘ₗ d = 0)
    (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y),
    (∀ s, E.dartCircle (f.ext s) q = f.circMap s (D.circleOf s p)) ∧
    (∃ ψ : ∀ s : D.State, differentialHomology (CubeComplex.part pos d {f.ext s}) ≃ₗ[ZMod 2]
        ({x : ReducedState E (E.edgeOf q) // x.1.state = f.ext s} → ZMod 2),
      ∀ (s : D.State) (c : D.Crossing) (hc : s c = false)
        (a : differentialHomology (CubeComplex.part pos d {f.ext s}))
        (y : {y : ReducedState E (E.edgeOf q) //
          y.1.state = f.ext (Function.update s c true)}),
        ψ (Function.update s c true)
            (CubePage.edgeMap hmono KhovanovPage.height_strictMono
              (KhovanovPage.height_ext_update f hc) hd a) y =
          ∑ x : {x : ReducedState E (E.edgeOf q) // x.1.state = f.ext s},
            ψ s a x *
              ((edgeIncidence mulCoeff comulCoeff E (f.cr c) x.1.1 y.1.1 : ℤ) : ZMod 2)) ∧
    ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y]
      (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsDoubleBranchedCover π B →
      IsHatHomology Y (differentialHomology (CubeComplex.part pos d (Set.range f.ext)))

/-- **The spectral sequence from a complex over the states.** -/
theorem exists_spectralSequence_of_hasStateCube {D : PD} (o : D.Orientation) {p : D.Edge}
    {B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : HasStateCube.{u} D p B) :
    ∃ (C : Type) (_ : AddCommGroup C) (_ : Module (ZMod 2) C) (d : C →ₗ[ZMod 2] C)
      (hd : d ∘ₗ d = 0) (F : ℤ → Submodule (ZMod 2) C),
      (∀ q, F (q + 1) ≤ F q) ∧ (∀ q, F q ≤ (F q).comap d) ∧ (∃ a b, F a = ⊤ ∧ F b = ⊥) ∧
      (∃ e : ∀ q, FilteredComplex.page d d F F F 1 q ≃ₗ[ZMod 2]
          KhovanovB.reducedChains (ZMod 2) D p q,
        ∀ q, (e (q + 1)).toLinearMap ∘ₗ
            FilteredComplex.pageDifferential d d d F F F F hd hd 1 q =
          KhovanovB.reducedChainDifferential (ZMod 2) D p q ∘ₗ (e q).toLinearMap) ∧
      (∀ q, Nonempty (FilteredComplex.page d d F F F 2 q ≃ₗ[ZMod 2]
        DirectSum ℤ fun j => KhovanovB.reducedHomology (ZMod 2) D o p
          (q - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) j)) ∧
      FilteredComplex.Converges d d F F F ∧
      (∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y]
        (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsDoubleBranchedCover π B →
          IsHatHomology Y
            (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))) ∧
      Module.finrank (ZMod 2)
          (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≤
        Module.finrank (ZMod 2)
          (DirectSum (ℤ × ℤ) fun ij => KhovanovB.reducedHomology (ZMod 2) D o p ij.1 ij.2) := by
  obtain ⟨E, f, q, X, _, pos, d, hd, hmono, hq, ⟨ψ, hψ⟩, hY⟩ := h
  obtain ⟨hd', F, h1, h2, h3, h4, h5, h6, h7⟩ :=
    KhovanovPage.exists_spectralSequence_face f hmono hd hq ψ hψ o
  exact ⟨_, inferInstance, inferInstance, _, hd', F, h1, h2, h3, h4, h5, h6, hY, h7⟩

/-- **The spectral sequence of Ozsváth and Szabó**, given complexes over states. -/
theorem exists_spectralSequence_reducedChains_of_stateCube
    (hcube : ∀ {k : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
      (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o L → ∀ p : D.mirror.Edge,
        HasStateCube.{0} D.mirror p L.carrier)
    {k : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (D : PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o L)
    (o' : D.mirror.Orientation) (p : D.mirror.Edge) :
    ∃ (C : Type) (_ : AddCommGroup C) (_ : Module (ZMod 2) C) (d : C →ₗ[ZMod 2] C)
      (hd : d ∘ₗ d = 0) (F : ℤ → Submodule (ZMod 2) C),
      (∀ q, F (q + 1) ≤ F q) ∧ (∀ q, F q ≤ (F q).comap d) ∧ (∃ a b, F a = ⊤ ∧ F b = ⊥) ∧
      (∃ e : ∀ q, FilteredComplex.page d d F F F 1 q ≃ₗ[ZMod 2]
          KhovanovB.reducedChains (ZMod 2) D.mirror p q,
        ∀ q, (e (q + 1)).toLinearMap ∘ₗ
            FilteredComplex.pageDifferential d d d F F F F hd hd 1 q =
          KhovanovB.reducedChainDifferential (ZMod 2) D.mirror p q ∘ₗ (e q).toLinearMap) ∧
      (∀ q, Nonempty (FilteredComplex.page d d F F F 2 q ≃ₗ[ZMod 2]
        DirectSum ℤ fun j => KhovanovB.reducedHomology (ZMod 2) D.mirror o' p
          (q - (Finset.univ.filter fun c : Fin D.mirror.numCrossings =>
            D.mirror.sign o' c = -1).card) j)) ∧
      FilteredComplex.Converges d d F F F ∧
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
        (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsDoubleBranchedCover π L.carrier) ∧
      ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
        (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsDoubleBranchedCover π L.carrier →
          IsHatHomology Y
            (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) := by
  obtain ⟨C, i₁, i₂, d, hd, F, h1, h2, h3, h4, h5, h6, hY, -⟩ :=
    exists_spectralSequence_of_hasStateCube o' (hcube L D o hD p)
  exact ⟨C, i₁, i₂, d, hd, F, h1, h2, h3, h4, h5, h6, exists_t2Space_isDoubleBranchedCover L, hY⟩

/-- **The determinant and the reduced Khovanov rank bound the Floer rank**, given complexes over
states, the invariance under moves, the joining of admissible diagrams and the counts of discs on
nice diagrams. -/
theorem determinant_le_finrank_le_of_stateCube (I : BP.MoveInputs)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J)
    (hjoin : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (D D' : PointedDiagram), D.k = 1 → D'.k = 1 →
        D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
          D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hcube : ∀ {k : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
      (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o L → ∀ p : D.mirror.Edge,
        HasStateCube.{u} D.mirror p L.carrier)
    {k : ℕ} (hk : 1 ≤ k) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (D : PD) (o : D.Orientation) (hD : D.IsDiagramOf o L) (p : D.Edge) :
    (∃ n, Knot.IsDeterminant L n) ∧
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
        (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsDoubleBranchedCover π L.toSphere.carrier) ∧
      ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y]
        (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsDoubleBranchedCover π L.toSphere.carrier →
          (∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V), IsHatHomology Y V) ∧
          ∀ (n : ℕ) (V : Type v) [AddCommGroup V] [Module (ZMod 2) V],
            Knot.IsDeterminant L n → IsHatHomology Y V →
              n ≤ Module.finrank (ZMod 2) V ∧
              Module.finrank (ZMod 2) V ≤
                Module.finrank (ZMod 2)
                  (DirectSum (ℤ × ℤ) fun ij =>
                    KhovanovB.reducedHomology (ZMod 2) D o p ij.1 ij.2) := by
  have hDs : D.IsDiagramOfSphere o L.toSphere := ⟨L, Knot.Link.IsotopicB.refl _, hD⟩
  refine ⟨exists_isDeterminant hk hD, exists_t2Space_isDoubleBranchedCover L.toSphere,
    fun Y _ _ π hπ => ?_⟩
  let o' : D.mirror.Orientation := ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩
  obtain ⟨C, _, _, d, _, F, -, -, -, -, -, -, hY, hle⟩ :=
    exists_spectralSequence_of_hasStateCube o' (hcube L.toSphere D o hDs (mirrorEdge p))
  have hV := hY Y π hπ
  refine ⟨⟨_, inferInstance, inferInstance, hV⟩, fun n V _ _ hn hV' => ⟨?_, ?_⟩⟩
  · refine le_finrank_of_isHatHomology (Y := Y) ?_ ?_ hk hD hπ hn hV'
    · intro g H₁ H₂ a b w m edge circ P hd hcode hbs hadm
      obtain ⟨M, _, _, _, _, _, _, oM, ⟨e⟩⟩ := exists_smooth_cover hk L.toSphere hπ
      refine isDartCode_and_comp_self_of_homeomorph oM ?_ (fun D hD A => hcounts D A hD)
        (fun _ => CodeCells.indexOneDomainsArePolygons) e.symm hd hcode hbs hadm
      intro D hD A
      obtain ⟨G, h1, h2, hG⟩ :=
        hatDifferential_finite_comp_self_eq_zero_and_filtered_proved D hD A
      exact ⟨G, h1, h2, fun J hJ => (hG J hJ).2.2.1⟩
    · intro _ g H₁ H₂ a b w m edge circ P hd hcode y₀ _
      obtain ⟨s, hs, h⟩ := exists_endOrientation_natCard_eq hd hcode
      exact ⟨s, hs, h y₀⟩
  · rw [finrank_eq_of_isHatHomology_of_isDoubleBranchedCover I hcounts hjoin hk L.toSphere hπ hV'
      hV, ← finrank_reducedHomology_mirror (p := p) o o' (mirrorEdge p)]
    exact hle

end FloerAnalysis.BDC
