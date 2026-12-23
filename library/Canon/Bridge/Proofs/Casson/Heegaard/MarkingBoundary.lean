/-
Bases of the punctured surface over given generators, with the sense of a boundary.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingModel
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingPuncturedBasis
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingSlide

/-!
# Bases with the sense of a boundary

For generators of a positive torus, the basis of the surface less a point over them gives the
word of the surface the sense of the boundary of the surface less a disc of a side chart: the
other sense is excluded by the map to the torus.

## Main definitions

* `Bridge.HasBoundaryBasis`

## Main results

* `Bridge.hasBoundaryBasis_of_torus`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff ComplexConjugate unitInterval
open Path.Homotopic.Quotient (mk)
open FundamentalGroup (RepresentsLoop fromPath fundamentalGroupMulEquivOfPath)
open Canon.SurfaceWord (orientableWord)
open Canon.CassonHeegaard (IsSideChart sideOrientation torusBase torusChart farTorus diagonalArc)

namespace Bridge

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A family in the group of the surface lifts, up to a path, to a free basis of the surface less
the centre of a side chart in which the word of the surface represents the boundary circle. -/
def HasBoundaryBasis (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M) {g : ℕ}
    {z : ↥(H₁ ∩ H₂)} (v : Fin g × Fin 2 → FundamentalGroup ↥(H₁ ∩ H₂) z) : Prop :=
  ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (h : IsSideChart o.toOther H₁ H₂ φ)
    (x : ({boundaryPlane h 0}ᶜ : Set ↥(H₁ ∩ H₂)))
    (θ : FreeGroup (Fin g × Fin 2) ≃*
      FundamentalGroup ({boundaryPlane h 0}ᶜ : Set ↥(H₁ ∩ H₂)) x)
    (c : Path z (x : ↥(H₁ ∩ H₂))),
    RepresentsLoop (θ (orientableWord g)) (planeCircle (isOpenEmbedding_boundaryPlane h) rfl) ∧
    ∀ j, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(({boundaryPlane h 0}ᶜ : Set ↥(H₁ ∩ H₂)), ↥(H₁ ∩ H₂))) x (θ (FreeGroup.of j)) =
      fundamentalGroupMulEquivOfPath c (v j)

variable {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {g : ℕ}

/-- The centre of the plane of a side chart. -/
theorem coe_plane_zero {φ : EuclideanSpace ℝ (Fin 3) → M} (h : IsSideChart o.toOther H₁ H₂ φ) :
    (h.plane 0 : M) = φ 0 := by
  show φ _ = φ 0
  congr 1
  ext i
  fin_cases i <;> simp

variable [T2Space M] [ConnectedSpace M]

/-- Generators that fit a positive torus have a basis with the sense of a boundary. -/
theorem hasBoundaryBasis_of_torus (hs : Canon.IsHeegaardSplitting g H₁ H₂) (hg : 0 < g)
    {ι : Circle × Circle → ↥(H₁ ∩ H₂)}
    (hι : IsOpenEmbedding fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z)
    (hpos : (sideOrientation o.toOther hs).IsPositiveAt (ι ∘ torusChart) 0)
    {a b : Fin g → FundamentalGroup ↥(H₁ ∩ H₂) (ι torusBase)}
    (hab : Canon.CharacterVariety.IsStandardSurfaceGenerators a b)
    (hpq : ∀ i : Fin g, (i : ℕ) = 0 → ∃ p q : Path (ι torusBase) (ι torusBase),
      fromPath (mk p) = a i ∧ fromPath (mk q) = b i ∧
      (∀ t : I, p t = ι (Circle.exp (Real.pi + 2 * Real.pi * t), Circle.exp Real.pi)) ∧
      ∀ t : I, q t = ι (Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * t)))
    (hout : ∀ i : Fin g, (i : ℕ) ≠ 0 → ∀ j : Fin 2,
      ∃ (x : ↥(H₁ ∩ H₂)) (w : Path (ι torusBase) x) (c : Path x x),
        (∀ t, w t = ι (diagonalArc t).1) ∧ (∀ t, c t ∉ ι '' {z | (z, 0) ∈ farTorus}) ∧
        fromPath (mk ((w.trans c).trans w.symm)) = ![a i, b i] j) :
    HasBoundaryBasis o H₁ H₂ fun j => ![a j.1, b j.1] j.2 := by
  have : ConnectedSpace ↥(H₁ ∩ H₂) := isConnected_iff_connectedSpace.1 hs.isConnected_inter
  obtain ⟨y, f, hf, h0, x, θ, c, hR, hgen⟩ := exists_puncturedBasis
    (Canon.CassonHeegaard.isClosedTopologicalManifold_inter o.toOther hs)
    (Canon.CassonHeegaard.isOrientableManifold_inter o.toOther hs) hg hab
  obtain ⟨φ, h, hφ0⟩ := Canon.CassonHeegaard.exists_isSideChart o.toOther hs y.2
  have hy : h.plane 0 = y := Subtype.ext ((coe_plane_zero h).trans hφ0)
  have hb : boundaryPlane h 0 = y := by simpa [boundaryPlane] using hy
  subst hb
  refine ⟨φ, h, x, θ, c, ?_, hgen⟩
  rcases Canon.SurfaceOrientation.isPositiveAt_or_conj (sideOrientation o.toOther hs) hf
    with hp | hp
  · -- counterclockwise about the point: carried to the torus, this is impossible
    exfalso
    have hplane : RepresentsLoop (θ (orientableWord g)) (planeCircle h.isOpenEmbedding_plane hy) :=
      hR.of_homotopic (homotopic_planeCircle_of_isPositiveAt h.isOpenEmbedding_plane hf hy h0
        (h.isPositiveAt_plane hs 0) (hp 0))
    obtain ⟨φ', k, hφ'0⟩ := Canon.CassonHeegaard.exists_isSideChart o.toOther hs (ι torusBase).2
    have hk : k.plane 0 = ι torusBase := Subtype.ext ((coe_plane_zero k).trans hφ'0)
    have hP := Canon.CassonHeegaard.isOpenEmbedding_comp_torusChart hι
    have hP0 : (ι ∘ torusChart) 0 = ι torusBase := by simp [torusChart, torusBase]
    obtain ⟨x', E, τ, hE, hEplane, -⟩ := exists_slide hs h k hy hk rfl
      (show boundaryPlane k 0 = ι torusBase by simpa [boundaryPlane] using hk) x
    have := (pathConnectedSpace_compl hs o (ι torusBase)).1
    refine not_representsLoop_torusChart hι hg hpq hout (E.toMonoidHom.comp θ.toMonoidHom)
      (c.trans τ) (fun j => ?_) hP hP0 ?_
    · exact ((hE _).trans (congrArg _ (hgen j))).trans (Canon.equivOfPath_trans c τ _).symm
    · exact (hEplane _ hplane).of_homotopic (homotopic_planeCircle_of_isPositiveAt hP
        k.isOpenEmbedding_plane hP0 hk hpos (k.isPositiveAt_plane hs 0))
  · have hf' : IsOpenEmbedding (f ∘ conj) :=
      hf.comp Complex.conjLIE.toHomeomorph.isOpenEmbedding
    refine (representsLoop_boundaryPlane_iff h hy rfl).2 ?_
    exact (hR.inv fun z => planeCircle_conj hf hf' h0 z).of_homotopic
      (homotopic_planeCircle_of_isPositiveAt h.isOpenEmbedding_plane hf' hy _
        (h.isPositiveAt_plane hs 0) (hp 0))

end Bridge
