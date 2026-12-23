/-
Deligne's weight filtration on the cohomology of a complex variety.
-/
import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Canon.Lemmas.DeligneWeight.Godement.Truncation
import Canon.FurtherNotions.DeligneWeight.Hypercovering
import Canon.FurtherNotions.DeligneWeight.SheafClass

/-!
# Deligne's weight filtration

Let the smooth varieties `U_p` be a proper hypercovering of the complex variety `X`, with the
inclusions `j_p` in smooth projective varieties `X_p` and normal crossings at infinity.  By
cohomological descent `H^i(X; ℚ)` is the cohomology of the total complex `K` of the complexes
`RΓ(X_p, R j_p_* ℚ)`.  Deligne's `W_k H^i(X; ℚ)` is the image of the cohomology of the subcomplex of
the `RΓ(X_p, τ≤(k - i + p) R j_p_* ℚ)`.

## Main definitions

* `ComparisonTheorems.DeligneWeight.SmoothHypercovering.weightFiltration S i`: the filtration `W` of
  `H^i(X; ℚ)` that the hypercovering `S` gives.
-/

open AlgebraicTopology CategoryTheory Module Opposite FurtherNotions TopCat.Presheaf
open scoped AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.DeligneWeight.SmoothHypercovering

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} (S : SmoothHypercovering X)

/-- The complex `R j_p_* ℚ` on `X_p`: the direct image of Godement's resolution of `ℚ` on `U_p`. -/
abbrev directImage (p q : ℕ) : RationalPresheaf (S.space p) :=
  S.inclusion p _* godement (constantPresheaf _) (q + 1)

/-- The coboundary of the complex `R j_p_* ℚ`. -/
def directImageCoboundary (p q : ℕ) : S.directImage p q ⟶ S.directImage p (q + 1) :=
  (pushforward _ (S.inclusion p)).map (godementCoboundary (constantPresheaf _) (q + 1))

theorem directImageCoboundary_comp (p q : ℕ) :
    S.directImageCoboundary p q ≫ S.directImageCoboundary p (q + 1) = 0 :=
  ((pushforward _ (S.inclusion p)).map_comp _ _).symm.trans
    (congrArg (pushforward _ (S.inclusion p)).map
      (godementCoboundary_comp (constantPresheaf _) (q + 1)))

/-- The complex `R j_p_* ℚ` with its coboundary. -/
def directImageComplex (p : ℕ) : CochainComplex (RationalPresheaf (S.space p)) ℕ :=
  .of (S.directImage p) (S.directImageCoboundary p) (S.directImageCoboundary_comp p)

/-- The pull-back of the complex `R j_p_* ℚ` along a face of the hypercovering. -/
def directImageFace (p : ℕ) (j : Fin (p + 2)) (q : ℕ) :
    S.directImage p q ⟶ TopCat.ofHom (S.face p j) _* S.directImage (p + 1) q :=
  (pushforward _ (S.inclusion p)).map
    (godementPullback (S.openFace p j) (constantPresheaf _) (q + 1))

/-- The double complex of the complexes `RΓ(X_p, R j_p_* ℚ)`, the columns `p = 0, 1, …`. -/
abbrev Cochain : Type :=
  ∀ p, DerivedSections (S.directImage p)

/-- The coboundary from the column `p` to the column `p + 1`, with the sign of a total complex: the
alternating sum of the pull-backs along the faces of the hypercovering. -/
def faceCoboundary (p : ℕ) :
    DerivedSections (S.directImage p) →ₗ[ℚ] DerivedSections (S.directImage (p + 1)) :=
  LinearMap.pi fun b => LinearMap.pi fun q => (-1 : ℚ) ^ (q + b) •
    ∑ j : Fin (p + 2), (-1 : ℚ) ^ (j : ℕ) •
      ((godementMap (S.directImageFace p j q) (b + 1) ≫
        godementPullback (TopCat.ofHom (S.face p j)) (S.directImage (p + 1) q) (b + 1)).app
          (op ⊤)).hom ∘ₗ LinearMap.proj q ∘ₗ LinearMap.proj b

/-- The coboundary of the total complex `K`, the sum of that of the columns and of that between
them. -/
def coboundary : S.Cochain →ₗ[ℚ] S.Cochain :=
  LinearMap.pi fun p =>
    DerivedSections.coboundary (S.directImageCoboundary p) ∘ₗ LinearMap.proj p +
    match p with
      | 0 => 0
      | p + 1 => S.faceCoboundary p ∘ₗ LinearMap.proj p

/-- The subcomplex `W_m K`: its column `p` is the complex `RΓ(X_p, τ≤(m + p) R j_p_* ℚ)`. -/
def weightSubcomplex (m : ℤ) : Submodule ℚ S.Cochain :=
  Submodule.pi Set.univ fun p => LinearMap.range
    (DerivedSections.map (DerivedSections.truncationInclusion (S.directImageComplex p) (m + p)).f)

/-- The pull-back to the column `0` of the sections of Godement's resolution of `ℚ` on `X`. -/
def pullback (i : ℕ) :
    (godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤) →ₗ[ℚ] S.Cochain :=
  LinearMap.single ℚ _ 0 ∘ₗ LinearMap.single ℚ _ 0 ∘ₗ LinearMap.single ℚ _ i ∘ₗ
    ((toDiscontinuous (S.directImage 0 i)).app (op ⊤)).hom ∘ₗ
      ((godementPullback (S.augmentation 0) (constantPresheaf _) (i + 1)).app (op ⊤)).hom

/-- **Deligne's weight filtration** of the cohomology `H^i(X; ℚ)` of the complex variety `X`, found
from the smooth proper hypercovering `S` of `X` with the inclusions `j_p` of the levels `U_p` in
their compactifications `X_p`.  By cohomological descent `H^i(X; ℚ)` is the cohomology of the total
complex `K` of the complexes `RΓ(X_p, R j_p_* ℚ)`.  The classes of `W_k` are those that come from
the subcomplex `W_(k - i) K`, the total complex of the `RΓ(X_p, τ≤(k - i + p) R j_p_* ℚ)`.

See more: Deligne, Théorie de Hodge III, 8.1.12
Convention: weights are indexed by the naturals. The derived functors are computed by Godement's flabby resolution, and singular classes are compared with those of the constant sheaf on `X`. -/
def weightFiltration (i : ℕ) : IncreasingFiltration ℚ (singularCohomologyB ℚ M ℚ i) where
  toFun k := singularClasses
    ((S.weightSubcomplex (k - i) ⊔ LinearMap.range S.coboundary).comap (S.pullback i))
  monotone k l hkl := singularClasses_mono (Submodule.comap_mono (sup_le_sup_right (fun v hv p hp =>
    DerivedSections.range_map_truncationInclusion_mono _ (by omega) (hv p hp)) _))

end ComparisonTheorems.DeligneWeight.SmoothHypercovering
