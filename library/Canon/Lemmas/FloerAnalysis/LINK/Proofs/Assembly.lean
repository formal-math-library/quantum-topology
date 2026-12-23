/-
Grid homology computes knot Floer homology, from the comparison of minus complexes.
-/
import Canon.Algebra.Module.GradedModule.GradedTensor
import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.FloerAnalysis.TensorV
import Canon.Grid.Filtered
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.Agreement
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.KnotPointedDiagram
import Canon.Lemmas.FloerAnalysis.LINK.DiagramData
import Canon.Lemmas.FloerAnalysis.LINK.DiagramOf
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.GenusZeroCase
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.KnotTheorem

/-!
# Assembly of grid homology computes knot Floer homology

The theorem of Manolescu, Ozsváth and Sarkar asserts, for every diagram with one pair of
basepoints on each component of a link, gradings that serve both the tilde and the minus
comparison with a grid.  The comparison of minus complexes of diagrams with circles and the effect
of extra basepoints are hypotheses; the rest is assembled here: part one for knots, generic paths
common to both parts, and the diagrams without circles.

## Main results

* `FloerAnalysis.Link.holdsForGenericPath_both_of_knot`: both parts on a doubly pointed diagram.
* `FloerAnalysis.Link.exists_triple_and_holdsForGenericPath_both`: the theorem on one diagram.
-/

open Set Metric HeegaardFloer
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {n l : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
  {G : Diagram n} {start : Fin l → Fin n}

/-- The numbered diagram of a doubly pointed diagram. -/
abbrev LinkPointed.ofKnot (D : PointedDiagram) (hk : D.k = 1) (i₀ : Fin D.k)
    (z : Fin D.k → D.Surface) : LinkPointed 1 where
  D := D
  w _ := D.w i₀
  z _ := z i₀
  w_injective _ _ _ := Subsingleton.elim _ _
  range_w := by
    have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
    have : Unique (Fin D.k) := uniqueOfSubsingleton i₀
    rw [range_unique, range_unique]
    exact congrArg (fun i => {D.w i}) (Subsingleton.elim i₀ default)

/-- It is a diagram of the knot. -/
theorem LinkPointed.isDiagramOfLink_ofKnot {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1} {D : PointedDiagram}
    (hk : D.k = 1) (i₀ : Fin D.k) {z : Fin D.k → D.Surface} (hK : D.IsKnotDiagramOf o z K) :
    (LinkPointed.ofKnot D hk i₀ z).IsDiagramOfLink o K id := by
  obtain ⟨H₁, H₂, ι, hc, hz⟩ := hK
  obtain ⟨g, k, d, hd1, hd0, S, hS, lo, up, v, hls, hus, hld, hud, htr, hwi, hwn, hlc, huc⟩ := D
  dsimp only at hk
  subst hk
  obtain rfl : i₀ = 0 := Subsingleton.elim _ _
  have e : ∀ f : Fin 1 → S, (fun _ : Fin 1 => f 0) = f := fun f =>
    funext fun i => congrArg f (Subsingleton.elim 0 i)
  obtain ⟨hL, hK⟩ := Grid.isLinkDiagram_of_isKnotDiagram hz
  refine ⟨H₁, H₂, ι, ?_, ?_, fun i => ?_⟩
  · simpa only [e] using hc
  · simpa only [e] using hL
  · obtain rfl := Subsingleton.elim i 0
    exact hK 0

/-- Two generic properties hold together. -/
theorem holdsForGenericPath_and {D : PointedDiagram} {A : NearlySymmetricData D}
    {P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) :
    A.HoldsForGenericPath fun J => P J ∧ Q J := by
  obtain ⟨U, hU, hd, h⟩ := A.holdsForGenericPath_forall (ι := Bool)
    (P := fun i => cond i P Q) (Bool.forall_bool.2 ⟨hQ, hP⟩)
  exact ⟨U, hU, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩

variable (hcore : ∀ P : LinkPointed l, P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id →
    P.D.IsAdmissible → ∀ A : NearlySymmetricData P.D,
      Disjoint (closure A.nearDiagonal) (torus (range ∘ P.D.lower) ∪ torus (range ∘ P.D.upper)) →
      A.HoldsForGenericPath fun J =>
      ∃ (M : P.D.Generator → ℤ) (A' : P.D.Generator → Fin l → ℚ),
        IsGrading (range ∘ P.D.lower) (range ∘ P.D.upper) P.w P.z J id M A' ∧
        letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
          MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
        Grid.FilteredQuasiIsomorphic
          (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
          (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
          (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
            (MvPolynomial (Fin l) (ZMod 2)))
          ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
            (MvPolynomial (Fin l) (ZMod 2)))
          (maslovPiece M)
          (fun s => alexanderLevel id A' fun i => s (G.comp (start i)))
          (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) P.w J))
  (hBP : ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
      ∀ (data : AnalyticData D) (D' : PointedDiagram), D'.k = 1 →
      ∀ z' : Fin D'.k → D'.Surface,
      D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K → D'.IsAdmissible →
      ∀ data' : AnalyticData D',
      ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
        ∀ J J', P J → P' J' →
          (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
          (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
            Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
            ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
          ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
            IsHatComplex D' J' (Set.finite_range z').toFinset C' →
            Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
            ∃ μ a : ℤ,
              C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) μ a) ∧
              (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + μ) (s + a) ≃ₗ[ZMod 2]
                GradedModule.GradedTensor (ZMod 2)
                  (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                  (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                    fun _ => (p.2 : ℚ)) (e, s))) ∧
              ∀ e : ℤ, Nonempty (degreeHomology C (e + μ) ≃ₗ[ZMod 2]
                degreeHomology (vPower (D.k - 1)) e))

include hBP in
/-- The comparison of hat complexes with a grid that presents a knot. -/
theorem gridComparison {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
    {G₀ : Diagram (m + 1)} (hG : G₀.Presents K) :
    ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface), D.k = 1 →
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
      ∀ data : AnalyticData D, data.HoldsForGenericPath fun J =>
        ∃ (C : GridConcordance.FilteredComplex) (μ κ : ℤ),
          IsHatComplex D J (Set.finite_range z).toFinset C ∧
          (∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) ∧
          (GridConcordance.tildeComplex G₀.transpose).Equivalent
            (GridConcordance.shiftComplex (C.tensor (GridConcordance.wPower m)) μ κ) :=
  (Grid.exists_gridComparison hG
    (fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ)
    counts_in_nice_diagrams_polygonDomain
    fun D z hK hD data D' hk' z' hK' hD' data' =>
      hBP K D z hK hD data D' hk' z' hK' hD' data').2

include hcore hBP in
/-- **Both parts on a doubly pointed diagram.** -/
theorem holdsForGenericPath_both_of_knot (hl : l = 1) (hG : G.PresentsAt start L)
    (D : PointedDiagram) (i₀ : Fin D.k) (z : Fin D.k → D.Surface) (hk : D.k = 1)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z (hl ▸ L)) (A : NearlySymmetricData D)
    (hA : Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    A.HoldsForGenericPath fun J =>
      ∃ (M : D.Generator → ℤ) (A' : D.Generator → Fin l → ℚ),
        ∃ hMA : IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin l => D.w i₀)
          (fun _ : Fin l => z i₀) J id M A',
        (2 ≤ n → ∀ (d : ℤ) (s : G.Component → ℚ),
          Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
            GradedModule.GradedTensor (ZMod 2)
              (fun q : ℤ × (Fin l → ℚ) => hatLinkHomology (range ∘ D.lower) (range ∘ D.upper)
                (fun _ : Fin l => D.w i₀) (fun _ : Fin l => z i₀) J hMA q.1 q.2)
              (fun q : ℤ × (Fin l → ℚ) => vSpacePower (fun _ : Fin l => n - 1) q.1 q.2)
              (d, fun i => s (G.comp (start i))))) ∧
        letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
          MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
        Grid.FilteredQuasiIsomorphic
          (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
          (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
          (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
            (MvPolynomial (Fin l) (ZMod 2)))
          ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
            (MvPolynomial (Fin l) (ZMod 2)))
          (maslovPiece M)
          (fun s => alexanderLevel id A' fun i => s (G.comp (start i)))
          (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin l => D.w i₀) J) := by
  subst hl
  have hP := hcore (LinkPointed.ofKnot D hk i₀ z) (LinkPointed.isDiagramOfLink_ofKnot hk i₀ hK)
    (Grid.isAdmissible_of_isKnotDiagramOf_sphere hk hK) A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (start 0).isLt; omega⟩
  have hG₀ : G.Presents L := ⟨start, hG⟩
  have h1 := holdsForGenericPath_forall_isGrading_tensor
    (fun D x y φ => (existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).1.exists)
    (fun D D' e he hD A A' z hz =>
      areEquivalentForGenericPaths_of_offCurves D D' e he hD A A' z hz)
    hG₀ (gridComparison hBP hG₀) D hk i₀ z hK A hA
  obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_and hP h1
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨⟨M, A', hMA, hfqi⟩, hten⟩ := hUP J hJ
  exact ⟨M, A', hMA, fun _ d s => hten M A' hMA start d s, hfqi⟩

include hcore hBP in
/-- **The theorem on one diagram**: a triple exists, and for every triple a generic path has
gradings for which both parts hold. -/
theorem exists_triple_and_holdsForGenericPath_both (hl : 1 ≤ l) (hG : G.PresentsAt start L)
    {g : ℕ} {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {α β : Fin (g + l - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {w z : Fin l → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hL : Manifold3.IsLinkDiagram g l H₁ H₂ α β w z L)
    (hwzL : ∀ i, w i ∈ range (L i) ∧ z i ∈ range (L i))
    (hadm : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w))
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {a b : Fin (g + l - 1) → Circle → S} {w' z' : Fin l → S}
    (hc : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g l H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    (hwz : ∀ i, ι (w' i) = w i ∧ ι (z' i) = z i) :
    (∃ (B : Set S) (W : Set (SymmetricProductSpace S (g + l - 1)))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀) ∧
      MeetsEveryRegion (range ∘ a) (range ∘ b) B ∧
      Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b))) ∧
    ∀ (B : Set S) (W : Set (SymmetricProductSpace S (g + l - 1)))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      ∀ hT : (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀),
      MeetsEveryRegion (range ∘ a) (range ∘ b) B →
      Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b)) →
      HoldsForGenericPath hT fun J =>
        ∃ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
          (A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Fin l → ℚ),
          ∃ hMA : IsGrading (range ∘ a) (range ∘ b) w' z' J id M A,
          (l = 1 → 2 ≤ n → ∀ (d : ℤ) (s : G.Component → ℚ),
            Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
              GradedModule.GradedTensor (ZMod 2)
                (fun p : ℤ × (Fin l → ℚ) =>
                  hatLinkHomology (range ∘ a) (range ∘ b) w' z' J hMA p.1 p.2)
                (fun p : ℤ × (Fin l → ℚ) => vSpacePower (fun _ : Fin l => n - 1) p.1 p.2)
                (d, fun i => s (G.comp (start i))))) ∧
          letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
            MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
          Grid.FilteredQuasiIsomorphic
            (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
            (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
            (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
              (MvPolynomial (Fin l) (ZMod 2)))
            ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
              (MvPolynomial (Fin l) (ZMod 2)))
            (maslovPiece M)
            (fun s => alexanderLevel id A fun i => s (G.comp (start i)))
            (minusDifferential (range ∘ a) (range ∘ b) w' J) := by
  refine ⟨exists_triple_of_isComplexHeegaardDiagram hc hab, fun B W η hT hB hW => ?_⟩
  rcases Nat.eq_zero_or_pos (g + l - 1) with h0 | hd
  · -- no circles
    obtain ⟨rfl, rfl⟩ : g = 0 ∧ l = 1 := ⟨by omega, by omega⟩
    refine ⟨univ, IsGδ.univ, dense_univ, fun J _ => ?_⟩
    obtain ⟨M, A, hMA, h1, h2⟩ := exists_isGrading_and_comparison_genus_zero
      (fun D i₀ z hk hK A hA =>
        holdsForGenericPath_both_of_knot hcore hBP rfl hG D i₀ z hk hK A hA)
      hL hc hwz J.1
    exact ⟨M, A, hMA, fun _ => h1, h2⟩
  · obtain rfl : z = ι ∘ z' := funext fun i => ((hwz i).2).symm
    let P := LinkPointed.ofComplex hc hd hab (fun i => (hwz i).1) z'
    let A : NearlySymmetricData P.D := ⟨B, W, η, hT.elim fun _ h => h.1, hB⟩
    have hP : P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id :=
      LinkPointed.isDiagramOfLink_ofComplex hc hd hab (fun i => (hwz i).1) (fun _ => rfl) hL hwzL
    have h2 := hcore P hP ((PointedDiagram.isAdmissible_ofComplex_iff hc hd hab fun i => (hwz i).1).2 hadm) A hW
    by_cases hl1 : l = 1
    · subst hl1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (start 0).isLt; omega⟩
      have hG₀ : G.Presents L := ⟨start, hG⟩
      have h1 := holdsForGenericPath_knot_tensor
        (fun D x y φ => (existsUnique_isMaslovIndex_and_index_formula_proved D x y φ).1.exists)
        (gridComparison hBP hG₀)
        (fun D D' e he hD A A' z hz =>
          areEquivalentForGenericPaths_of_offCurves D D' e he hD A A' z hz)
        hG₀ hd hL hc hab hwz hT hB hW
      obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_and h2 (A := A) h1
      refine ⟨U, hU, hUd, fun J hJ => ?_⟩
      obtain ⟨⟨M, A', hMA, hfqi⟩, hten⟩ := hUP J hJ
      exact ⟨M, A', hMA, fun _ _ d s => hten M A' hMA start d s, hfqi⟩
    · obtain ⟨U, hU, hUd, hUP⟩ := h2
      refine ⟨U, hU, hUd, fun J hJ => ?_⟩
      obtain ⟨M, A', hMA, hfqi⟩ := hUP J hJ
      exact ⟨M, A', hMA, fun h => absurd h hl1, hfqi⟩

end FloerAnalysis.Link
