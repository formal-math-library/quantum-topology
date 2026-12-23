/-
The combinatorial differential of a nice admissible code squares to zero.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CodeCircles
import Canon.Lemmas.FloerAnalysis.HAT.CodeCount
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.RealisationOne
import Canon.Lemmas.FloerAnalysis.INV.Chain
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CodeDiagram
import Canon.Lemmas.HeegaardFloer.CellCodeTransport
import Canon.Lemmas.Manifold3.HeegaardDiagram

/-!
# The square of the differential of a code

The differential of a nice admissible code is, up to the side from which the surface is read, the
hat differential of a pointed diagram with that code for a path that counts as in a nice diagram
(Sarkar–Wang).  So it squares to zero when the hat differential does.

## Main results

* `FloerAnalysis.BDC.hatDifferential_comp_self_of_isCellCode`: the square is zero.
* `FloerAnalysis.BDC.isDartCode_and_comp_self_of_homeomorph`: both facts about codes in a space
  homeomorphic to a smooth manifold.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.BDC

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)}

/-- A code squares to zero when its coefficients are those of an endomorphism that does. -/
theorem hatDifferential_comp_self_of_entries {G : Type*}
    (e : {x : Finset (Fin m) // IsGenerator circ x} ≃ G)
    {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} (hδ : δ ∘ₗ δ = 0)
    (h : ∀ x y, δ (Finsupp.single (e x) 1) (e y) = (polygonCount edge P x.1 y.1 : ZMod 2)) :
    hatDifferential edge circ P ∘ₗ hatDifferential edge circ P = 0 := by
  classical
  let Φ : ({x : Finset (Fin m) // IsGenerator circ x} → ZMod 2) ≃ₗ[ZMod 2] (G →₀ ZMod 2) :=
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) _).symm.trans (Finsupp.domLCongr e)
  have hΦ : ∀ v x, Φ v (e x) = v x := fun v x => by simp [Φ]
  have hcomm : δ ∘ₗ Φ.toLinearMap = Φ.toLinearMap ∘ₗ hatDifferential edge circ P := by
    refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
    obtain ⟨y, rfl⟩ := e.surjective z
    have hs : Φ (Pi.single x 1) = Finsupp.single (e x) 1 := by
      simp [Φ, Finsupp.linearEquivFunOnFinite]
    simp [hs, h, hΦ, hatDifferential]
  refine LinearMap.ext fun v => Φ.injective ?_
  have h1 := LinearMap.congr_fun hcomm v
  have h2 := LinearMap.congr_fun hcomm (hatDifferential edge circ P v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
  rw [LinearMap.comp_apply, ← h2, ← h1, LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun hδ (Φ v)

/-- The square is zero for the mirror of a code when it is for the code. -/
theorem hatDifferential_mirror_comp_self (hedge : ∀ d, edge (edge d) = d)
    (h : hatDifferential edge circ P ∘ₗ hatDifferential edge circ P = 0) :
    hatDifferential (mirrorEdge edge) circ (mirrorBase P) ∘ₗ
      hatDifferential (mirrorEdge edge) circ (mirrorBase P) = 0 := by
  classical
  rw [hatDifferential_mirror hedge, ← Matrix.mulVecLin_mul, ← Matrix.transpose_mul]
  have h0 := h
  rw [hatDifferential, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_zero] at h0
  rw [Matrix.toLin'.injective h0, Matrix.transpose_zero, Matrix.mulVecLin_zero]

/-- **The differential of a nice admissible code squares to zero**, given that the hat
differential of an admissible diagram does and the counts in nice diagrams. -/
theorem hatDifferential_comp_self_of_isCellCode {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (hsq : ∀ D : PointedDiagram, D.IsAdmissible → ∀ A : AnalyticData D,
      A.HoldsForGenericPath fun J => D.hatDifferential J ∘ₗ D.hatDifferential J = 0)
    (hcount : ∀ D : PointedDiagram,
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        ∀ A : AnalyticData D, A.HoldsForGenericPath (CodeCells.CountsPolygons D))
    (hpoly : ∀ D : PointedDiagram,
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        CodeCells.IndexOneDomainsArePolygons D)
    {H₁ H₂ : Set M} {a b : Fin g → Circle → M} {w : M}
    (hd : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P)
    (hbs : HasBigonSquareFaces edge P) (hadm : IsAdmissibleCode edge P) :
    hatDifferential edge circ P ∘ₗ hatDifferential edge circ P = 0 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : IsEmpty (Fin m) := ⟨fun p => (circ (p, false)).elim0⟩
    have hz : ∀ x y : Finset (Fin m), polygonCount edge P x y = 0 := fun x y => by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun F _ hF => ?_)
      rcases hF with ⟨-, -, -, -, -, -, d, -⟩ | ⟨-, -, -, -, -, -, d, -⟩ <;> exact isEmptyElim d
    ext v y
    simp [hatDifferential, hz, Matrix.mulVec, dotProduct]
  obtain ⟨D, hgd, w', -, -, hA, hw, hc⟩ :=
    Surgery.exists_pointedDiagram_of_isCellCode o hd hcode hadm hg
  subst hgd
  have hnice := CodeCells.isNiceDiagram_of_isCellCode hc hw hbs
  have hoff : w' ∈ (Cells.cellPair D).off := by
    obtain ⟨pt, c, -, -, -, -, -, ⟨hw', -⟩, -, -⟩ := id hc
    rw [Cells.CurvePair.mem_off_iff, Bool.forall_bool]
    simp only [Cells.cellPair, Cells.CurvePair.union, curveUnion] at *
    exact ⟨fun h => hw'.2 (Or.inl (by simpa [Function.uncurry] using h)),
      fun h => hw'.2 (Or.inr (by simpa [Function.uncurry] using h))⟩
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨J, hJ, hJ2⟩ := INV.exists_and A.toNearlySymmetricData (hcount D hnice A) (hsq D hA A)
  have hclass := CodeCells.realisesIndexOne hnice
  rcases CodeCells.exists_isReading (Cells.cellPair D) hc with ⟨σ, h⟩ | ⟨σ, h⟩
  · obtain ⟨e, he⟩ := CodeCells.exists_generators h
    exact hatDifferential_comp_self_of_entries e hJ2 fun x y =>
      CodeCells.hatDifferential_eq_polygonCount h he hoff hw hbs hadm hJ hclass (hpoly D hnice) x y
  · have hinv' := h.isDartCode.edge_edge
    have hinv : ∀ d, edge (edge d) = d := fun d => by
      simpa using mirrorEdge_involutive hinv' d
    obtain ⟨e, he⟩ := CodeCells.exists_generators h
    have := hatDifferential_mirror_comp_self hinv' <|
      hatDifferential_comp_self_of_entries e hJ2 fun x y =>
        CodeCells.hatDifferential_eq_polygonCount h he hoff hw
          ((hasBigonSquareFaces_mirror hinv).2 hbs) ((isAdmissibleCode_mirror hinv).2 hadm) hJ
          hclass (hpoly D hnice) x y
    rw [mirrorEdge_mirrorEdge, mirrorBase_mirrorBase] at this
    exact this

/-- **The two facts about codes** that the lower bound uses, in a space homeomorphic to a smooth
closed oriented manifold. -/
theorem isDartCode_and_comp_self_of_homeomorph {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (hsq : ∀ D : PointedDiagram, D.IsAdmissible → ∀ A : AnalyticData D,
      A.HoldsForGenericPath fun J => D.hatDifferential J ∘ₗ D.hatDifferential J = 0)
    (hcount : ∀ D : PointedDiagram,
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        ∀ A : AnalyticData D, A.HoldsForGenericPath (CodeCells.CountsPolygons D))
    (hpoly : ∀ D : PointedDiagram,
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        CodeCells.IndexOneDomainsArePolygons D)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] (e : Y ≃ₜ M)
    {H₁ H₂ : Set Y} {a b : Fin g → Circle → Y}
    {w : Y} (hd : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P)
    (hbs : HasBigonSquareFaces edge P) (hadm : IsAdmissibleCode edge P) :
    CodeDarts.IsDartCode edge circ ∧
      hatDifferential edge circ P ∘ₗ hatDifferential edge circ P = 0 := by
  have hd' := hd.image e
  have hcode' : IsCellCode (e '' H₁ ∩ e '' H₂) (uncurry fun i => e ∘ a i)
      (uncurry fun i => e ∘ b i) (e w) edge circ P := by
    rw [← Set.image_inter e.injective]
    exact hcode.image e.isEmbedding
  exact ⟨isDartCode_of_isHeegaardDiagram hd' hcode',
    hatDifferential_comp_self_of_isCellCode o hsq hcount hpoly hd' hcode' hbs hadm⟩

end FloerAnalysis.BDC
