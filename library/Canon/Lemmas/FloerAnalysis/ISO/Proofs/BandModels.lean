/-
The models of short steps from the counts of discs and of small triangles.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandQuadrupleModel
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCycles
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandTriangles

/-!
# The models of short steps

For all small third waves the quadruple of a short step has the properties of a slide model, given
the counts of discs in nice diagrams, an odd count of triangles near the complex structure on the
small triangles at the tops, and one from every generator to its translate.

## Main results

* `FloerAnalysis.Isotopy.exists_top_of_bandModel`: the class of triangles at the tops.
* `FloerAnalysis.Isotopy.eventually_bandComputations_of_counts`: the computations.
-/

open Set Filter Topology Manifold3 HeegaardFloer
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The class of triangles at the tops avoids the points outside the bands. -/
theorem exists_top_of_bandModel {D : PointedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
    {G : Fin D.d → ℝ × ℝ → D.Surface} {r : ℝ} {u : ℝ × ℝ}
    (h : IsBandModel D (z : Set D.Surface) Q G ![0, (r, 0), u]) (hr : 0 < r) :
    ∃ ψ : TriangleClass (torus (range ∘ (bandQuadruple h).curve 1))
      (torus (range ∘ (bandQuadruple h).curve 2)) (torus (range ∘ (bandQuadruple h).curve 3))
      (bandTop h 0 1).1 (bandTop h 1 2).1 (bandTop h 0 2).1,
      IsWFreeTriangle D.w ψ ∧
        IsTriangleIndex (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 2)
          (range ∘ (bandQuadruple h).curve 3) ψ 0 ∧
        ∀ p ∈ z, IsTriangleMultiplicity p ψ 0 := by
  obtain ⟨T⟩ := nonempty_bandTriangles h hr
  obtain ⟨ψ, hw, hμ, h0⟩ := T.exists_class
  exact ⟨ψ, hw, hμ, fun p hp => h0 p (T.notMem_of_mem (Or.inl (Or.inr hp)))⟩

/-- **The computations hold for all small third waves**, given the counts in nice diagrams and
the two odd counts of triangles near the complex structure. -/
theorem eventually_bandComputations_of_counts
    (hcounts : ∀ (E : PointedDiagram) (A : AnalyticData E),
      IsNiceDiagram (univ : Set E.Surface) E.lower E.upper (range E.w) →
      A.HoldsForGenericPath fun J => ∀ (x y : E.Generator)
        (φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1),
      IsWFree (range ∘ E.lower) (range ∘ E.upper) E.w φ →
      IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) φ 1 →
        (∀ f, IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f →
            (IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 2 x.1 y.1 f) →
          (¬ (E.genus = 2 ∧ E.k = 1) →
            Odd (unparametrizedModuli 𝓘(ℝ, Fin E.d → ℂ) J (torus (range ∘ E.lower))
              (torus (range ∘ E.upper)) x.1 y.1 φ).ncard) ∧
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1)
              (_ : IsDomain (range ∘ E.lower) (range ∘ E.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin E.d → ℂ) J (torus (range ∘ E.lower))
              (torus (range ∘ E.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f ∧
            (IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin E.d → ℂ) J (torus (range ∘ E.lower))
            (torus (range ∘ E.upper)) x.1 y.1 φ = ∅))
    (htop : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
      (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η : ℝ), 0 < r → 0 < η → Real.sin φ ≠ 0 →
      ∀ (h : IsBandModel D (z : Set D.Surface) Q G
          ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]) (_ : BandTriangles h)
        (Δ : MultiAnalyticData (bandQuadruple h)),
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
        ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
          (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
          ∀ P, HoldsForGenericTriangleFamily (range ∘ (bandQuadruple h).curve 1)
              (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3)
              Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
            ∃ K, P K ∧ Odd (rigidTriangles (range ∘ (bandQuadruple h).curve 1)
              (range ∘ (bandQuadruple h).curve 2) (range ∘ (bandQuadruple h).curve 3) D.w K
              (bandTop h 0 1).1 (bandTop h 1 2).1 (bandTop h 0 2).1).ncard)
    (hsmall : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
      (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ), 0 < η₀ →
      (∀ p ∈ z, p ∉ circleSet D.lower) →
      ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
          ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀,
        ∀ Δ : MultiAnalyticData (bandQuadruple (h η hη)),
        ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
          ∃ e : (bandQuadruple (h η hη)).Generator 0 1 ≃ (bandQuadruple (h η hη)).Generator 0 3,
            HS.HasTranslateTriangles ((bandQuadruple (h η hη)).curve 0)
              ((bandQuadruple (h η hη)).curve 1) ((bandQuadruple (h η hη)).curve 3) (range D.w)
              (z : Set D.Surface) (bandTop (h η hη) 0 2).1 e ∧
            ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
              (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
              ∀ P, HoldsForGenericTriangleFamily (range ∘ (bandQuadruple (h η hη)).curve 0)
                  (range ∘ (bandQuadruple (h η hη)).curve 1)
                  (range ∘ (bandQuadruple (h η hη)).curve 3)
                  Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
                ∃ K, P K ∧ ∀ x, Odd (rigidTriangles (range ∘ (bandQuadruple (h η hη)).curve 0)
                  (range ∘ (bandQuadruple (h η hη)).curve 1)
                  (range ∘ (bandQuadruple (h η hη)).curve 3) D.w K
                  x.1 (bandTop (h η hη) 0 2).1 (e x).1).ncard)
    (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ) (hr : 0 < r) (hη₀ : 0 < η₀)
    (hφ : Real.sin φ ≠ 0) (hz : ∀ p ∈ z, p ∉ circleSet D.lower)
    (h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
        ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))]) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, BandComputations (h η hη) := by
  filter_upwards [hsmall D z Q G r φ η₀ hη₀ hz h, self_mem_nhdsWithin] with η hs hη' hη
  set M := h η hη
  obtain ⟨T⟩ := nonempty_bandTriangles M hr
  exact
    { cycle := fun Δ l l' hl => M.holdsForGenericPath_cycle hcounts Δ l l' hl
      degree := fun v ψ hμ hw => M.eq_bandTop_of_index_zero v ψ hμ hw
      top := exists_top_of_bandModel M hr
      counts := fun Δ => by
        obtain ⟨O, hO, htc⟩ := htop D z Q G r φ η hr hη.1 hφ M T Δ
        obtain ⟨O', hO', e, htr, hsc⟩ := hs hη Δ
        exact ⟨O ∩ O', inter_mem hO hO',
          fun J₁ h₁ J₂ h₂ J₃ h₃ => htc J₁ h₁.1 J₂ h₂.1 J₃ h₃.1,
          e, htr, fun J₁ h₁ J₂ h₂ J₃ h₃ => hsc J₁ h₁.2 J₂ h₂.2 J₃ h₃.2⟩ }

end FloerAnalysis.Isotopy
