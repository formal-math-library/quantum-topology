/-
The Chern–Simons lines extend to bordered fields.
-/
import Canon.ChernSimons.Classical.BorderedCategory
import Canon.ChernSimons.Classical.DisjointUnion
import Canon.FurtherNotions.ClassicalLine
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The extension of the Chern–Simons lines: statement
-/

open CategoryTheory FurtherTheory.BorderedField FiniteGauge FurtherNotions.ClassicalLine
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- Let `λ` be a class in the fourth integral cohomology of the classifying space `BG` of a compact
Lie group, the base of a universal bundle `ξ : EG → BG`. Universal data refining it exist, and for
any of them the functor that takes a connection on a closed oriented surface to its Hermitian line
extends to a functor `L` from the bordered fields to the Hermitian lines and isometries (`closed`).
The line of the empty surface is `ℂ` (`unit`). The line of a disjoint union is the tensor product,
naturally, associatively and symmetrically (`prod`). The line of the surface with the opposite
orientation is the complex conjugate line (`rev`), and that of a surface cut along circles over which
a section is chosen is the line of the surface (`glue`); both are natural and compatible with
disjoint unions and with each other.

Catalogue: qt-thm-w-monoidal-orientation-and-gluing-properties-of-th
Convention: a connection is given with its bundle and its surface, as a `SurfaceField` on a closed surface and as a `BorderedField` on one with boundary; that it is one is `PrincipalBundle.IsConnection`.
First proved or stated (we believe): Freed, Quinn (1993), Chern–Simons theory with finite gauge group (finite groups); Freed (1995), Classical Chern–Simons theory, Part 1 (connected simply connected groups). -/
theorem chernSimons_lineExtension (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) :
    Nonempty (UniversalData I G ξ lam) ∧ ∀ D : UniversalData I G ξ lam,
    ∃ (L : BorderedField I G ⥤ HermitianSpace.{0})
      (closed : ∀ S : SurfaceField I G, L.obj S.toBordered ≃ₗᵢ[ℂ] hermitianLine D S)
      (unit : ∀ (W : BorderedField I G) [IsEmpty W.carrier], L.obj W ≃ₗᵢ[ℂ] ℂ)
      (prod : ∀ {W₁ W₂ W : BorderedField I G}, DisjointUnion W₁ W₂ W →
        (L.obj W₁ ⊗[ℂ] L.obj W₂ ≃ₗᵢ[ℂ] L.obj W))
      (rev : ∀ W : BorderedField I G, L.obj W ≃ₛₗᵢ[starRingEnd ℂ] L.obj W.reverse)
      (glue : ∀ {W : BorderedField I G} (C : W.Cut), L.obj W ≃ₗᵢ[ℂ] L.obj C.cut),
      (∀ W, Module.finrank ℂ (L.obj W) = 1) ∧
      (∀ {S' S : SurfaceField I G} (h : S'.Iso S)
          (Ψ : hermitianLine D S' →ₗ[ℂ] hermitianLine D S),
        IsPushforwardOf D h Ψ ↔ ∀ x, Ψ (closed S' x) =
          closed S (L.map (X := S'.toBordered) (Y := S.toBordered) h.toBordered x)) ∧
      (∀ {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W) (x : L.obj W₁) (y : L.obj W₂),
        (∀ {V₁ V₂ V : BorderedField I G} (v : DisjointUnion V₁ V₂ V) (g : W ⟶ V) (g₁ : W₁ ⟶ V₁)
            (g₂ : W₂ ⟶ V₂), g.map ∘ u.mapLeft = v.mapLeft ∘ g₁.map →
          g.map ∘ u.mapRight = v.mapRight ∘ g₂.map →
            L.map g (prod u (x ⊗ₜ y)) = prod v (L.map g₁ x ⊗ₜ L.map g₂ y)) ∧
        (∀ {W₃ W₂₃ V : BorderedField I G} (v : DisjointUnion W W₃ V) (u' : DisjointUnion W₂ W₃ W₂₃)
            (v' : DisjointUnion W₁ W₂₃ V), v'.mapLeft = v.mapLeft ∘ u.mapLeft →
          v'.mapRight ∘ u'.mapLeft = v.mapLeft ∘ u.mapRight →
          v'.mapRight ∘ u'.mapRight = v.mapRight → ∀ z,
            prod v (prod u (x ⊗ₜ y) ⊗ₜ z) = prod v' (x ⊗ₜ prod u' (y ⊗ₜ z))) ∧
        (∀ v : DisjointUnion W₂ W₁ W, v.mapLeft = u.mapRight → v.mapRight = u.mapLeft →
          prod u (x ⊗ₜ y) = prod v (y ⊗ₜ x)) ∧
        (∀ [IsEmpty W₂.carrier] (g : W₁ ⟶ W), g.map = u.mapLeft →
          prod u (x ⊗ₜ y) = unit W₂ y • L.map g x) ∧
        (∀ v : DisjointUnion W₁.reverse W₂.reverse W.reverse, v.mapLeft = u.mapLeft →
          v.mapRight = u.mapRight → rev W (prod u (x ⊗ₜ y)) = prod v (rev W₁ x ⊗ₜ rev W₂ y)) ∧
        ∀ (C₁ : W₁.Cut) (C₂ : W₂.Cut) (C : W.Cut) (v : DisjointUnion C₁.cut C₂.cut C.cut),
          C.glueMap ∘ v.mapLeft = u.mapLeft ∘ C₁.glueMap →
          C.glueMap ∘ v.mapRight = u.mapRight ∘ C₂.glueMap →
            glue C (prod u (x ⊗ₜ y)) = prod v (glue C₁ x ⊗ₜ glue C₂ y)) ∧
      ∀ {W V : BorderedField I G} (h : W ⟶ V),
        (L.map h).trans (rev V) =
          (rev W).trans (L.map (X := W.reverse) (Y := V.reverse) h.reverse) ∧
        ∀ C : W.Cut, (rev W).trans (glue C.reverse) = (glue C).trans (rev C.cut) ∧
          ∀ (B : V.Cut) (k : C.cut ⟶ B.cut), B.glueMap ∘ k.map = h.map ∘ C.glueMap →
            (L.map h).trans (glue B) = (glue C).trans (L.map k) :=
  sorry

end ChernSimons
