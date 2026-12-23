/-
The universal pairing along the empty manifold.
-/
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.DiagonalDominance
import Canon.Lemmas.UniversalPairing.Algebra
import Canon.Lemmas.UniversalPairing.ComponentClasses
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.ModelChange

/-!
# The universal pairing along the empty manifold

An `S`-manifold with `S` empty is a closed manifold charted over the half-space; charted over
Euclidean space it gives a class of closed manifolds, and different classes give different ones.
The union along `S` is the disjoint union with the reverse, so the pairing is positive by unique
decomposition into components.

## Main results

* `FieldTheoryResults.UniversalPairing.mk_eq_disjointUnion_of_isEmpty`: the union is the disjoint union.
* `FieldTheoryResults.UniversalPairing.self_ne_zero_of_isEmpty`: positivity along the empty manifold.
-/

open scoped Manifold ContDiff ComplexConjugate
open Function Set

noncomputable section

namespace FieldTheoryResults.UniversalPairing

open BordismB

variable {m : ℕ} {S : ClosedOrientedManifold m} [IsEmpty S.carrier]

/-- An `S`-manifold with `S` empty has no boundary. -/
theorem boundaryless (A : SigmaManifold S) :
    BoundarylessManifold (𝓡∂ (m + 1)) A.carrier :=
  ModelWithCorners.Boundaryless.of_boundary_eq_empty
    (A.isBoundary_boundaryMap.2.2.1.symm.trans (range_eq_empty _))

/-- An `S`-manifold with `S` empty, charted over Euclidean space, is a closed oriented manifold. -/
def toClosed (A : SigmaManifold S) : ClosedOrientedManifold (m + 1) :=
  haveI := boundaryless A
  { carrier := Manifold.OverEuclidean (m + 1) A.carrier
    orientation := Manifold.OverEuclidean.orientation (m + 1) A.orientation }

/-- The identity, as a diffeomorphism of an `S`-manifold with its closed manifold. -/
def toClosedDiffeo (A : SigmaManifold S) :
    A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡 (m + 1)⟯ (toClosed A).carrier :=
  haveI := boundaryless A
  Manifold.OverEuclidean.diffeomorph (m + 1) A.carrier ∞

/-- The identity onto the closed manifold preserves orientation. -/
theorem preserves_toClosedDiffeo (A : SigmaManifold S) :
    A.orientation.Preserves (toClosed A).orientation (toClosedDiffeo A) :=
  haveI := boundaryless A
  Manifold.ModelChange.preserves_equiv _ _ _

/-- Two `S`-manifolds with `S` empty have the same class exactly when their closed manifolds
have. -/
theorem mk_toClosed_eq_iff {A B : SigmaManifold S} :
    DiffeoClass.mk (toClosed A) = DiffeoClass.mk (toClosed B) ↔
      SigmaManifold.Class.mk A = SigmaManifold.Class.mk B := by
  rw [DiffeoClass.mk_eq_mk, SigmaManifold.Class.mk_eq_mk]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨((toClosedDiffeo A).trans g).trans (toClosedDiffeo B).symm,
      ((preserves_toClosedDiffeo A).diffeomorph_trans hg).diffeomorph_trans
        (preserves_toClosedDiffeo B).diffeomorph_symm, fun p => isEmptyElim p⟩
  · rintro ⟨g, hg, -⟩
    exact ⟨((toClosedDiffeo A).symm.trans g).trans (toClosedDiffeo B),
      ((preserves_toClosedDiffeo A).diffeomorph_symm.diffeomorph_trans hg).diffeomorph_trans
        (preserves_toClosedDiffeo B)⟩

/-- The disjoint union of the first closed manifold and the reverse of the second is a union
along the empty manifold. -/
theorem isUnion_sum_reverse (A B : SigmaManifold S) :
    A.IsUnion B ((toClosed A).sum (toClosed B).reverse) := by
  refine ⟨isEmptyElim, isEmptyElim, fun x => Sum.inl (toClosedDiffeo A x),
    fun y => Sum.inr (toClosedDiffeo B y),
    ⟨fun q => isEmptyElim q, fun q => isEmptyElim q, fun p => isEmptyElim p⟩,
    ⟨fun q => isEmptyElim q, fun q => isEmptyElim q, fun p => isEmptyElim p⟩,
    ContMDiff.inl.comp (toClosedDiffeo A).contMDiff,
    ContMDiff.inr.comp (toClosedDiffeo B).contMDiff,
    Sum.inl_injective.comp (toClosedDiffeo A).injective,
    Sum.inr_injective.comp (toClosedDiffeo B).injective, ?_, ?_, ?_, ?_, fun p => isEmptyElim p⟩
  · change range (Sum.inl ∘ toClosedDiffeo A) ∪ range (Sum.inr ∘ toClosedDiffeo B) = univ
    rw [range_comp, range_comp, EquivLike.range_eq_univ, EquivLike.range_eq_univ, image_univ,
      image_univ]
    exact range_inl_union_range_inr
  · intro x y
    exact ⟨fun h => absurd h Sum.inl_ne_inr, fun ⟨p, _⟩ => isEmptyElim p⟩
  · intro x
    exact Manifold.Orientation.PreservesAt.comp (Manifold.Orientation.preserves_inl _ _ _)
      (preserves_toClosedDiffeo A x) (ContMDiff.inl.mdifferentiable (n := ∞) (by simp) _)
      ((toClosedDiffeo A).mdifferentiable (by simp) _)
  · intro x
    have hneg : (toClosed B).orientation.PreservesAt
        (-((toClosed A).orientation.sum (-(toClosed B).orientation))) Sum.inr
        (toClosedDiffeo B x) := by
      rw [← Manifold.Orientation.preservesAt_neg_neg_iff, Manifold.Orientation.neg_neg]
      exact Manifold.Orientation.preserves_inr _ _ _
    exact Manifold.Orientation.PreservesAt.comp hneg (preserves_toClosedDiffeo B x)
      (ContMDiff.inr.mdifferentiable (n := ∞) (by simp) _)
      ((toClosedDiffeo B).mdifferentiable (by simp) _)

/-- Every union along the empty manifold has the class of the disjoint union with the reverse. -/
theorem mk_eq_disjointUnion_of_isEmpty {A B : SigmaManifold S}
    {X : ClosedOrientedManifold (m + 1)} (h : A.IsUnion B X) :
    DiffeoClass.mk X =
      (DiffeoClass.mk (toClosed A)).disjointUnion (DiffeoClass.mk (toClosed B)).reverse :=
  h.mk_eq_mk rfl rfl (isUnion_sum_reverse A B)

/-- **Along an empty manifold the universal pairing is positive**, in every dimension. -/
theorem self_ne_zero_of_isEmpty
    {f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
      (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass (m + 1) →₀ ℂ)}
    (hf : IsUniversalPairing S f) {x : SigmaManifold.Class S →₀ ℂ} (hx : x ≠ 0) :
    f x x ≠ 0 := by
  have hrep : ∀ P : SigmaManifold.Class S, ∃ A, SigmaManifold.Class.mk A = P := Quotient.exists_rep
  choose rep hrep using hrep
  let σ : SigmaManifold.Class S → DiffeoClass (m + 1) := fun P => DiffeoClass.mk (toClosed (rep P))
  have hσ : Injective σ := fun P Q h => by
    rw [← hrep P, ← hrep Q]
    exact mk_toClosed_eq_iff.1 h
  have huv : ∀ P Q, unionClass P Q = (σ P).disjointUnion (σ Q).reverse := by
    intro P Q
    obtain ⟨X, hX⟩ := (rep P).exists_isUnion (rep Q)
    rw [← mk_eq_disjointUnion_of_isEmpty hX, ← unionClass_mk hX, hrep, hrep]
  have hne : x.mapDomain σ ≠ 0 := fun h => hx (Finsupp.mapDomain_injective hσ
    (h.trans Finsupp.mapDomain_zero.symm))
  have key := UniversalPairing.sum_sum_single_ne_zero DiffeoClass.disjointUnion
    DiffeoClass.reverse DiffeoClass.componentCount DiffeoClass.componentCount_injective
    DiffeoClass.reverse_injective DiffeoClass.componentCount_disjointUnion hne
  simp only [Finsupp.sum_mapDomain_index_inj hσ] at key
  simpa only [apply_self_eq_sum hf, huv] using key

end FieldTheoryResults.UniversalPairing
