/-
Deligne's weight filtration on the compactly supported cohomology of a complex variety.
-/
import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Canon.AlgebraicGeometry.Analytic.ComplexPoints
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration
import Canon.AlgebraicTopology.CompactSupportCohomology
import Canon.Lemmas.FurtherTheory.CompactSupportWeights.OnePointExcision
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The weight filtration on cohomology with compact supports

Let `X` be a complex variety and `M = X(ℂ)`.  The cohomology with compact supports of `M` maps to
that of the one-point compactification `M⁺`.  Deligne computes its weights from a hypercovering of
`M⁺` by smooth projective varieties, regular over `M`: cohomological descent gives a spectral
sequence with the cohomology `H^q` of the level `p` of weight `q` in degree `p + q`, so that a
class of `H_c^i(M)` has weight at most `k` exactly when it vanishes on the levels `p < i - k`.  As
pull-backs respect weights, such a class vanishes on every semi-simplicial smooth projective
variety over `M⁺` with at most `i - k` levels, and this gives the filtration without a choice of
compactification or hypercovering.

## Main definitions

* `FurtherTheory.compactSupportToOnePoint M i`: the map `H_c^i(M; ℚ) → H^i(M⁺; ℚ)`.
* `FurtherTheory.IsRegularToOnePoint π S ε`: `ε` is a regular map of a smooth projective variety
  `S` to the one-point compactification of the complex points.
* `FurtherTheory.IsRegularAugmentation π D g`: `g` makes `D` a semi-simplicial smooth projective
  variety over the one-point compactification.
* `FurtherTheory.compactSupportWeightFiltration π i`: the filtration `W` on `H_c^i(X(ℂ); ℚ)`.
-/

open CategoryTheory MvPolynomial AlgebraicTopology AlgebraicGeometry Module

namespace FurtherTheory

attribute [local instance] Grassmannian.classicalTopology

/-- Excision of the point at infinity, as an isomorphism. -/
noncomputable def onePointExcision {M : Type} [TopologicalSpace M] [T2Space M] (i : ℕ)
    (K : TopologicalSpace.Compacts M) :
    relativeCohomology ℚ (OnePoint M) ℚ (OnePoint.some '' (K : Set M))ᶜ i ≃ₗ[ℚ]
      relativeCohomology ℚ M ℚ (K : Set M)ᶜ i :=
  LinearEquiv.ofBijective (relativeCohomology.map ℚ ℚ i OnePointExcision.coe
    (OnePointExcision.mapsTo_coe (K : Set M))) (OnePointExcision.bijective_map_coe ℚ ℚ i K)

/-- The extension by excision of a class relative to the complement of a compact set to the
one-point compactification, read absolutely. -/
noncomputable def onePointClass {M : Type} [TopologicalSpace M] [T2Space M] (i : ℕ)
    (K : TopologicalSpace.Compacts M) :
    relativeCohomology ℚ M ℚ (K : Set M)ᶜ i →ₗ[ℚ] singularCohomologyB ℚ (OnePoint M) ℚ i where
  toFun c := relativeCohomology.forget ℚ (OnePoint M) ℚ (OnePoint.some '' (K : Set M))ᶜ i
    ((onePointExcision i K).symm c)
  map_add' a b := by rw [map_add, map_add]
  map_smul' a b := by rw [map_smul, map_smul, RingHom.id_apply]

/-- The extension of the restriction of a class of the compactification is that class, read
absolutely. -/
theorem onePointClass_map_coe {M : Type} [TopologicalSpace M] [T2Space M] (i : ℕ)
    (K : TopologicalSpace.Compacts M)
    (d : relativeCohomology ℚ (OnePoint M) ℚ (OnePoint.some '' (K : Set M))ᶜ i) :
    onePointClass i K (relativeCohomology.map ℚ ℚ i OnePointExcision.coe
        (OnePointExcision.mapsTo_coe (K : Set M)) d) =
      relativeCohomology.forget ℚ (OnePoint M) ℚ (OnePoint.some '' (K : Set M))ᶜ i d :=
  congrArg (relativeCohomology.forget ℚ (OnePoint M) ℚ (OnePoint.some '' (K : Set M))ᶜ i)
    ((onePointExcision i K).symm_apply_apply d)

/-- The extension does not depend on the compact set. -/
theorem onePointClass_complRestrict {M : Type} [TopologicalSpace M] [T2Space M] (i : ℕ)
    (K L : TopologicalSpace.Compacts M) (h : K ≤ L)
    (c : relativeCohomology ℚ M ℚ (K : Set M)ᶜ i) :
    onePointClass i L (relativeCohomology.complRestrict ℚ ℚ i (SetLike.coe_subset_coe.2 h) c) =
      onePointClass i K c := by
  obtain ⟨d, rfl⟩ := (OnePointExcision.bijective_map_coe ℚ ℚ i K).2 c
  have hid := OnePointExcision.mapsTo_id_compl_image (SetLike.coe_subset_coe.2 h)
  have key : relativeCohomology.complRestrict ℚ ℚ i (SetLike.coe_subset_coe.2 h)
        (relativeCohomology.map ℚ ℚ i OnePointExcision.coe
          (OnePointExcision.mapsTo_coe (K : Set M)) d) =
      relativeCohomology.map ℚ ℚ i OnePointExcision.coe
        (OnePointExcision.mapsTo_coe (L : Set M))
        (relativeCohomology.map ℚ ℚ i (ContinuousMap.id _) hid d) := by
    induction d using Submodule.Quotient.induction_on with
    | _ φ => rfl
  rw [key, onePointClass_map_coe, onePointClass_map_coe, relativeCohomology.forget_map_id]

open Classical in
/-- The homomorphism `H_c^i(M; ℚ) → H^i(M⁺; ℚ)` to the one-point compactification: a class
relative to the complement of a compact set is extended by excision and read absolutely. -/
noncomputable def compactSupportToOnePoint (M : Type) [TopologicalSpace M] [T2Space M] (i : ℕ) :
    compactSupportCohomology ℚ M ℚ i →ₗ[ℚ] singularCohomologyB ℚ (OnePoint M) ℚ i :=
  Module.DirectLimit.lift ℚ (TopologicalSpace.Compacts M)
    (fun K : TopologicalSpace.Compacts M => relativeCohomology ℚ M ℚ (K : Set M)ᶜ i)
    (fun _ _ h => relativeCohomology.complRestrict ℚ ℚ i (SetLike.coe_subset_coe.2 h))
    (onePointClass i) (onePointClass_complRestrict i)

variable {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))

/-- The map `ε` of a smooth projective variety `S` to the one-point compactification of `X(ℂ)` is
regular: it sends a Zariski closed subset to the point at infinity, and on the rest it is a
morphism to `X`, so that near each point every regular function of `X` pulls back to a quotient
of two polynomials in the Plücker coordinates. -/
def IsRegularToOnePoint (S : Grassmannian.SmoothProjectiveVariety)
    (ε : S.points → OnePoint (analyticPoints (Over.mk π))) : Prop :=
  Grassmannian.IsZariskiClosedPair (Subtype.val '' (ε ⁻¹' {OnePoint.infty})) ∧
    ∀ (y : S.points) (q : analyticPoints (Over.mk π)), ε y = q →
      ∀ (V : X.Opens) (s : Γ(X, V)),
        q ∈ StatementNotions.SchemePoints.pointsIn (X := Over.mk π) V →
        ∃ P Q : MvPolynomial
            ((Fin S.codimFst → Fin S.dim → ℂ) ⊕ (Fin S.codimSnd → Fin S.dim → ℂ)) ℂ,
          (∀ φ ψ, y.1.1.IsCoframe φ → y.1.2.IsCoframe ψ →
            eval (Grassmannian.pairCoord φ ψ) Q ≠ 0) ∧
          ∀ (z : S.points) (q' : analyticPoints (Over.mk π)), ε z = q' →
            ∀ (h : q' ∈ StatementNotions.SchemePoints.pointsIn (X := Over.mk π) V)
              (φ : Fin S.codimFst → Dual ℂ (Fin S.dim → ℂ))
              (ψ : Fin S.codimSnd → Dual ℂ (Fin S.dim → ℂ)),
              z.1.1.IsCoframe φ → z.1.2.IsCoframe ψ →
                eval (Grassmannian.pairCoord φ ψ) Q * Scheme.ValuedPoints.eval s q' h =
                  eval (Grassmannian.pairCoord φ ψ) P

/-- The variety of one point. -/
abbrev pointPair : Set (Grassmannian ℂ (Fin 0 → ℂ) 0 × Grassmannian ℂ (Fin 0 → ℂ) 0) :=
  Set.univ

/-- The realisation of a semi-simplicial smooth projective variety as a space: the simplices
`{x} × Δ^p` on the points of its levels, glued along their faces, with the quotient topology. -/
noncomputable abbrev realisation {r : ℕ} (D : Grassmannian.SmoothTruncation pointPair r) : TopCat :=
  TopCat.of (Quot D.Glue)

/-- The map `g` of the realisation of a truncated semi-simplicial smooth projective variety `D`
is an augmentation over the one-point compactification of `X(ℂ)`: on each level it is given by a
regular map, and it is constant on the simplices. -/
def IsRegularAugmentation {r : ℕ} (D : Grassmannian.SmoothTruncation pointPair r)
    (g : C(realisation D, OnePoint (analyticPoints (Over.mk π)))) : Prop :=
  ∀ p : Fin r, ∃ ε, IsRegularToOnePoint π (D.obj p) ε ∧
    ∀ (x : (D.obj p).points) (t : stdSimplex ℝ (Fin (p.1 + 1))),
      g (Quot.mk D.Glue ⟨p, x, t⟩) = ε x

/-- **Deligne's weight filtration** on the cohomology with compact supports `H_c^i(X(ℂ); ℚ)` of a
complex variety `X`: a class has weight at most `k` when its image in the cohomology of the
one-point compactification `X(ℂ)⁺` vanishes on every semi-simplicial smooth projective variety
over it, regular over `X(ℂ)`, with at most `i - k` levels.  So every class has weight at most `i`,
and those of weight below `i` are those that vanish on the smooth projective varieties mapping
regularly to the compactification.

See more: ors-hilbert-scheme-plane p.3 (Deligne, Théorie de Hodge III, 8.2)
Convention: weights are indexed by the naturals. Deligne's W_k is the kernel to the levels p < i-k of one smooth projective hypercovering of X(ℂ)⁺; pull-backs respect weights, so it is also the common kernel over all semi-simplicial smooth projective varieties with i-k levels, which needs no choice. -/
noncomputable def compactSupportWeightFiltration [IsSeparated π] [LocallyOfFiniteType π]
    [QuasiCompact π] (i : ℕ) :
    IncreasingFiltration ℚ (compactSupportCohomology ℚ (analyticPoints (Over.mk π)) ℚ i) :=
  haveI : IsSeparated (Over.mk π).hom := ‹IsSeparated π›
  haveI := StatementNotions.SchemePoints.t2Space_analyticPoints (X := Over.mk π)
  { toFun := fun k => ⨅ (r : ℕ) (_ : r ≤ i - k) (D : Grassmannian.SmoothTruncation pointPair r)
      (g : C(realisation D, OnePoint (analyticPoints (Over.mk π))))
      (_ : IsRegularAugmentation π D g),
      LinearMap.ker (singularCohomologyB.map ℚ ℚ i g ∘ₗ compactSupportToOnePoint _ i)
    monotone := fun _ l hkl => iInf_mono fun r => iInf_mono' fun hr =>
      ⟨le_trans hr (by omega), le_rfl⟩ }

end FurtherTheory
