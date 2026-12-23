/-
Mutation-finiteness of surface quivers and of the exceptional quivers, and the classification
of mutation-finite quivers.
-/
import Canon.Cluster.ExceptionalQuiver
import Canon.Cluster.MutationFinite
import Canon.Cluster.SurfaceMatrix

/-!
# Mutation-finite quivers

The theorems of Fomin, Shapiro and Thurston and of Felikson, Shapiro and Tumarkin: the quivers of
triangulated surfaces and the eleven exceptional quivers have finite mutation classes, and every
connected quiver with at least three vertices and a finite mutation class is one of these, up to
mutation in the exceptional case.
-/

namespace Cluster

open scoped Manifold

universe u v

/-- **Quivers of triangulated surfaces have finite mutation class.**  For an ideal triangulation
`T` of a bordered surface with marked points `(S, M)`, the arcs are finitely many, as many as
those of every other ideal triangulation of `(S, M)`, the signed adjacency matrix `B(T)` is
skew-symmetric, and only finitely many matrices are obtained from it by sequences of mutations.

Catalogue: qt-thm-w-quivers-of-triangulated-surfaces-have-finite-mut
First proved or stated (we believe): Fomin, Shapiro, Thurston (2008), Cluster algebras and triangulated surfaces. Part I: Cluster complexes. -/
theorem isMutationFinite_signedAdjacency {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} [Fact (Module.finrank ℝ E = 2)]
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold 𝓜 1 S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] (o : Manifold.Orientation 𝓜 S) (M : Finset S)
    (hM : MarkedSurface.IsBordered o M) {F : Type u} {A : Type v} [Fintype F] [DecidableEq A]
    (T : Surface.PuncturedIdealTriangulation S (M : Set S) F A) :
    Finite T.Arc ∧
      (∀ {F' : Type u} {A' : Type v}
          (T' : Surface.PuncturedIdealTriangulation S (M : Set S) F' A'),
        Nat.card T'.Arc = Nat.card T.Arc) ∧
      T.signedAdjacency.transpose = -T.signedAdjacency ∧
      IsMutationFinite T.signedAdjacency := sorry

/-- **The exceptional quivers have finite mutation class.**  Every standard quiver of each of the
eleven exceptional types, with any choice of the free directions of its edges, is
mutation-finite.

Catalogue: qt-thm-w-the-eleven-exceptional-quivers-have-finite-mutat
First proved or stated (we believe): Buan, Reiten (2006), Acyclic quivers of finite mutation type [affine types; Dynkin types due to Fomin and Zelevinsky, 2003]; Fomin, Shapiro, Thurston (2008), Cluster algebras and triangulated surfaces. Part I: Cluster complexes [elliptic types]; Derksen, Owen (2008), New graphs of finite mutation type [X_6 and X_7]. -/
theorem IsExceptionalQuiver.isMutationFinite {V : Type*} [DecidableEq V] {t : ExceptionalType}
    {B : Matrix V V ℤ} (hB : IsExceptionalQuiver t B) : IsMutationFinite B := sorry

/-- **The classification of mutation-finite quivers** (Felikson, Shapiro and Tumarkin).  A
connected quiver with at least three vertices and finite mutation class, given by its
skew-symmetric matrix `Q`, is the quiver of an ideal triangulation of a bordered surface with
marked points, or it is mutation-equivalent to a quiver of one of the eleven exceptional types.
Within each type all the allowed orientations are mutation-equivalent.

Catalogue: qt-thm-w-feliksonshapirotumarkin-classification-of-mutati
First proved or stated (we believe): Felikson, Shapiro, Tumarkin (2012), Skew-symmetric cluster algebras of finite mutation type. -/
theorem isSurfaceMatrix_or_exists_isExceptionalQuiver {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℤ) (hQ : Q.transpose = -Q) (hc : IsConnectedQuiver Q)
    (h3 : 3 ≤ Fintype.card V) (hf : IsMutationFinite Q) :
    (IsSurfaceMatrix Q ∨ ∃ (t : ExceptionalType) (Q' : Matrix V V ℤ),
      IsExceptionalQuiver t Q' ∧ SameExchangeType Q Q') ∧
    ∀ (n : ℕ) (t : ExceptionalType) (B B' : Matrix (Fin n) (Fin n) ℤ),
      IsExceptionalQuiver t B → IsExceptionalQuiver t B' → SameExchangeType B B' := sorry

end Cluster
