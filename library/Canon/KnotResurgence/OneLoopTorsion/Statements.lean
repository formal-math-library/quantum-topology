/-
The one-loop invariant and the adjoint Reidemeister torsion.
-/
import Canon.Hyperbolic.StructureHolonomy
import Canon.Knot.Hyperbolic
import Canon.Knot.TwoBridge
import Canon.KnotResurgence.OctahedralSplitting
import Canon.KnotResurgence.OneLoopInvariant
import Canon.KnotResurgence.ShapeHolonomy
import Canon.KnotResurgence.TriangulationDatum
import Canon.Manifold3.PuncturedSurfaceBundle
import Canon.ThreeDIndex.Index
import Canon.Torsion.Adjoint

/-!
# The one-loop invariant equals the adjoint torsion

The conjecture of Dimofte and Garoufalidis and the cases in which it is known: fibred manifolds,
two-bridge knots and complements of fundamental shadow links.  A triangulated manifold is a
space `M` glued from truncated tetrahedra; the hyperbolic manifold is `M` without its cusp tori.
-/

open scoped Manifold

namespace TuraevViro.GluedTetrahedra

/-- The one-loop conjecture: for a one-cusped ideal triangulation of a complete hyperbolic
manifold of finite volume, shapes that recover its holonomy and a simple closed curve that is
not null-homotopic in the cusp torus, flattenings and the torsion exist, and the one-loop
invariant is the adjoint torsion at the curve up to sign.

This is wider than the printed conjecture in three respects: the manifold need not be a knot
complement, the curve need not be the meridian, and every triangulation with such shapes is covered,
not only those that refine the Epstein–Penner decomposition.  A preprint of September 2026 claims a
proof: Ming and Wu, arXiv 2609.29299.

Catalogue: qt-thm-w-dimoftegaroufalidis-1-loop-conjecture-1-loop-inv
First proved or stated (we believe): Dimofte, Garoufalidis (2012), The quantum content of the gluing equations [conjecture]; Siejakowski (2017), Infinitesimal gluing equations and the adjoint hyperbolic Reidemeister torsion [general form]; Ming, Wu (2026), Adjoint Reidemeister torsion from hyperbolic gluing equations [proof].
See more: dimofte-garoufalidis-quantum-content-gluing p.5
Convention: the manifold is `M` without its cusp tori, with the orientation of the numbering of the tetrahedra or its opposite; a holonomy representation is given on the fundamental group of `M`; every deleted edge, every loop representing the curve and every flattening is allowed. -/
theorem oneLoopInvariant_eq_adjointTorsion {M : Type} [TopologicalSpace M]
    (T : GluedTetrahedra M) (hT : T.IsOneCusped)
    (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (hvol : S.volume < ⊤)
    (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
    (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)))
    (μ : C(Circle, M)) (hμ : Function.Injective μ) (hμT : ∀ θ, ∃ h, μ θ ∈ T.cuspTorus h)
    (hess : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h)
    (L : T.CuspLoop) (hL : L.Represents μ)
    (z : T.Tet → ℂ) (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ)
    (e : T.Tet ≃ T.Edge) (r : Fin 1 ↪ T.Tet) :
    (∃ f, T.IsCombinatorialFlattening L f) ∧
      (∃ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
        (fun _ => μ) τ) ∧
      ∀ f, T.IsCombinatorialFlattening L f →
        ∀ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
            (fun _ => μ) τ →
          T.oneLoopInvariant e r (fun _ => L) z f = τ ∨
            T.oneLoopInvariant e r (fun _ => L) z f = -τ :=
  sorry

/-- Dunfield, Garoufalidis and Yoon: when the hyperbolic manifold is moreover the mapping torus
of a homeomorphism of a punctured surface, that is a bundle over the circle with such a fibre, the
one-loop invariant is non-zero, independent of the flattening up to sign and equal to the adjoint
torsion up to sign.

Catalogue: qt-thm-w-dunfieldgaroufalidisyoon-1-loop-invariant-equals
Convention: stated for every ideal triangulation with shapes recovering the holonomy, so in particular for the layered ones of the fibration: the one-loop invariant is unchanged by 2–3 and 0–2 moves, and triangulations with essential edges are connected by such moves (Kalelkar, Schleimer and Segerman).
First proved or stated (we believe): Dunfield, Garoufalidis, Yoon (2023), 1-loop equals torsion for fibered 3-manifolds; Pandey, Wong (2023), Geometry of fundamental shadow link complements and applications to the 1-loop conjecture [other triangulations and curves]. -/
theorem oneLoopInvariant_eq_adjointTorsion_of_fibred {M : Type} [TopologicalSpace M]
    (T : GluedTetrahedra M) (hT : T.IsOneCusped)
    (hfib : Manifold3.IsPuncturedSurfaceBundle ↥(⋃ h, T.cuspTorus h)ᶜ)
    (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (hvol : S.volume < ⊤)
    (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
    (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)))
    (μ : C(Circle, M)) (hμ : Function.Injective μ) (hμT : ∀ θ, ∃ h, μ θ ∈ T.cuspTorus h)
    (hess : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h)
    (L : T.CuspLoop) (hL : L.Represents μ)
    (z : T.Tet → ℂ) (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ)
    (e : T.Tet ≃ T.Edge) (r : Fin 1 ↪ T.Tet) :
    (∃ f, T.IsCombinatorialFlattening L f) ∧
      (∃ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
        (fun _ => μ) τ) ∧
      ∀ f, T.IsCombinatorialFlattening L f →
        T.oneLoopInvariant e r (fun _ => L) z f ≠ 0 ∧
        (∀ f', T.IsCombinatorialFlattening L f' →
          T.oneLoopInvariant e r (fun _ => L) z f' = T.oneLoopInvariant e r (fun _ => L) z f ∨
            T.oneLoopInvariant e r (fun _ => L) z f' =
              -T.oneLoopInvariant e r (fun _ => L) z f) ∧
        ∀ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
            (fun _ => μ) τ →
          T.oneLoopInvariant e r (fun _ => L) z f = τ ∨
            T.oneLoopInvariant e r (fun _ => L) z f = -τ :=
  sorry

/-- Garoufalidis and Yoon: for a hyperbolic two-bridge knot, a triangulation of its exterior with
shapes of positive imaginary part that give the complete structure, and a meridian, the one-loop
invariant is the adjoint torsion at the meridian up to sign.

Catalogue: qt-thm-w-one-loop-invariant-equals-adjoint-torsion-for-hy
First proved or stated (we believe): Garoufalidis, Yoon (2024), 1-loop equals torsion for two-bridge knots.
See more: garoufalidis-yoon-1-loop-equals p.2
Convention: every such triangulation is allowed, the Sakuma–Weeks one among them, as the page's invariance of the one-loop invariant permits; a flattening need not satisfy the condition at the longitude. -/
theorem oneLoopInvariant_eq_adjointTorsion_of_isTwoBridge
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsHyperbolic) {p : ℕ} {m : ℤ} (hpm : Knot.IsTwoBridge p m K)
    (N : Knot.Tube K) (T : GluedTetrahedra ↥N.exterior) (hT : T.IsOneCusped)
    (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (hvol : S.volume < ⊤)
    (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
    (ρ : FundamentalGroup ↥N.exterior x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)))
    (L : T.CuspLoop) (hmer : N.IsMeridianLoop T L)
    (μ : C(Circle, ↥N.exterior)) (hL : L.Represents μ)
    (z : T.Tet → ℂ) (him : ∀ t, 0 < (z t).im) (hz : T.IsCompleteShape z)
    (hdev : T.HasDevelopingHolonomy z ρ)
    (e : T.Tet ≃ T.Edge) (r : Fin 1 ↪ T.Tet) :
    (∃ f, T.IsCombinatorialFlattening L f) ∧
      (∃ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
        (fun _ => μ) τ) ∧
      ∀ f, T.IsCombinatorialFlattening L f →
        ∀ τ, TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h)
            (fun _ => μ) τ →
          T.oneLoopInvariant e r (fun _ => L) z f = τ ∨
            T.oneLoopInvariant e r (fun _ => L) z f = -τ :=
  sorry

open Classical in
/-- Pandey and Wong: the complement of a fundamental shadow link is hyperbolic, the shapes of an
octahedral splitting give its holonomy, and for one curve on each cusp the one-loop invariant is
the adjoint torsion at these curves up to sign.

Catalogue: qt-thm-w-the-1-loop-conjecture-for-fundamental-shadow-lin
Convention: the edges whose rows are kept form a set of basic edges, the meaning of suitably chosen: their rows are an integer basis of all edge rows; the triangulated compact space without its cusp tori is the complement of the link.
First proved or stated (we believe): Pandey, Wong (2023), Geometry of fundamental shadow link complements and applications to the 1-loop conjecture. -/
theorem oneLoopInvariant_eq_adjointTorsion_of_fundamentalShadowLink {g : ℕ}
    (D : FundamentalShadowLink g) {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M)
    (hT : T.IsTorusCusped) (hM : Nonempty (↥(⋃ h, T.cuspTorus h)ᶜ ≃ₜ ↥D.linkᶜ))
    (z : T.Tet → ℂ) (hD : D.IsOctahedralSplitting T z) :
    (T.IsCompleteShape z ∧
      ∃ (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
        (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
        S.volume < ⊤ ∧
        S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) ∧
        T.HasDevelopingHolonomy z ρ) ∧
    ∀ (x₀ : M) (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      T.HasDevelopingHolonomy z ρ →
    ∀ (n : ℕ) (c : Fin n ≃ T.Cusp) (μ : Fin n → C(Circle, M)),
      (∀ i, Function.Injective (μ i) ∧ (∀ θ, μ i θ ∈ T.cuspTorus (c i)) ∧
        ¬∃ b, (μ i).HomotopicWith (ContinuousMap.const Circle b)
          fun l => ∀ θ, l θ ∈ T.cuspTorus (c i)) →
    ∀ (L : Fin n → T.CuspLoop), (∀ i, (L i).Represents (μ i)) →
    ∀ (e : T.Tet ≃ T.Edge) (r : Fin n ↪ T.Tet),
      T.IsBasicEdges (fun _ => 1) ((Finset.univ \ Finset.univ.map r).map e.toEmbedding) →
      (∃ f, ∀ i, T.IsCombinatorialFlattening (L i) f) ∧
        (∃ τ, TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ) ∧
        ∀ f, (∀ i, T.IsCombinatorialFlattening (L i) f) →
          ∀ τ, TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ →
            T.oneLoopInvariant e r L z f = τ ∨ T.oneLoopInvariant e r L z f = -τ :=
  sorry

end TuraevViro.GluedTetrahedra
