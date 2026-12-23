/-
The Legendrian contact homology algebra of the unit conormal torus of a knot.
-/
import Canon.KnotContact.DiscOrientation
import Canon.KnotContact.DiscWeight
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The differential graded algebra of a conormal torus

Over `R = ℤ[λ^±1, μ^±1, U^±1]` the algebra is free on the Reeb chords, in their degrees.  The
differential of a chord is the signed count of rigid discs positive at it, each giving its weight
times the word of its negative chords in the order of the boundary.

## Main definitions

* `KnotContact.IsRegularStructure K J`: the data are regular.
* `Supplements.RigidDisc J hN path c`: the rigid discs positive at `c`.
* `KnotContact.IsConormalDifferential K J d`: `d` gives the differential on the generators.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The group ring of `ℤ³`, the exponents of `λ`, `μ` and `U`. -/
abbrev Coefficient : Type := AddMonoidAlgebra ℤ (Fin 3 →₀ ℤ)

/-- The field is the standard one `(v, w) ↦ (w/‖p‖, -‖p‖ v)` at the points of `S` with large
`‖q‖`. -/
def IsStandardFar (J : Phase → Phase →L[ℝ] Phase) (S : Set Phase) : Prop :=
  ∃ R : ℝ, ∀ x ∈ S, x.2 ≠ 0 → R ≤ ‖x.1‖ → ∀ v : Phase,
    J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))

/-- On the contact planes the field is lifted from the space `T*S²` of lines of the Reeb flow: it is
invariant under the flow, which is linear and so its own derivative. Cylindrical fields that are
lifted, and standard far away on `T*S²`, are exactly the lifts of the compatible almost complex
structures of `T*S²` that far away are that of the round sphere
(`KnotContact.IsCylindrical.isLifted_and_isStandardFar_iff`). -/
def IsLifted (J : Phase → Phase →L[ℝ] Phase) : Prop :=
  ∀ (τ : ℝ) (x : Phase), ‖x.2‖ = 1 → ∀ v ∈ contactSpace x,
    J (reebFlow τ x) (reebFlow τ v) = reebFlow τ (J x v)

variable (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)

/-- Every disc with one positive puncture is regular. -/
def AllDiscsRegular : Prop :=
  ∀ D : ConeDisc K J, D.IsRegular

/-- The transversality that the algebra uses: all chords are nondegenerate and every disc with
one positive puncture is regular. -/
def IsTransverse : Prop :=
  HasNondegenerateChords K ∧ AllDiscsRegular K J

/-- Generic data for the Legendrian algebra of the conormal of the knot: all chords are
nondegenerate, and `J` is a cylindrical structure for which every disc with one positive puncture is
regular.  Far away in `ℝ³` it is the standard one; if it is lifted from `T*S²`, far away there.
The discs are those of the symplectisation, as in the general definition of the Legendrian algebra
on p. 14 of the source, which on p. 15 uses discs in `T*S²` instead: for a cylindrical structure
lifted from there and standard far away, the data are regular exactly if the chords are
nondegenerate and every disc there is regular (`KnotContact.isRegularStructure_iff_sphereDisc`).
Regular data have a differential (`KnotContact.IsRegularStructure.exists_isConormalDifferential`).

See more: eens-knot-contact-homology p.15
Convention: generic is the transversality that the algebra uses; `J` is on the symplectisation of `ST*ℝ³`, the page has `T*S²`; as `ST*ℝ³` is not compact, it is `(v, w) ↦ (w/‖p‖, -‖p‖ v)` for large `‖q‖`; one lifted from `T*S²` only where `q` is normal to `p`, that is, on `T*S²`. -/
structure IsRegularStructure : Prop where
  /-- The chords are nondegenerate and every disc is regular. -/
  transverse : IsTransverse K J
  /-- The structure is cylindrical. -/
  cylindrical : IsCylindrical J
  /-- Far away it is standard. -/
  standard : IsStandardFar J Set.univ ∨ IsLifted J ∧ IsStandardFar J {x | ⟪x.1, x.2⟫ = 0}

end KnotContact

namespace Supplements

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}
  {hN : IsSeifertNormal K N} {b : unitConormal K} {path : ∀ c : ReebChord K, CappingPath b c}
  {c : ReebChord K}

variable (J hN path c) in
/-- The rigid discs positive at the chord `c`, up to automorphisms of the domain and translation in
the symplectisation: the points of the moduli spaces `M_A(c; q₁, …, q_k)` of dimension zero. -/
def RigidDisc : Type :=
  Σ (q : List (ReebChord K)) (A : List (Fin 2 → ℤ)),
    {x : PuncturedDisc J hN path c q A // ∀ D ∈ discs x, D.IsRigid}

/-- The negative chords `q₁, …, q_k` of a rigid disc. -/
def RigidDisc.negative (x : RigidDisc J hN path c) : List (ReebChord K) :=
  x.1

/-- The rigid disc as a point of its moduli space. -/
def RigidDisc.point (x : RigidDisc J hN path c) : PuncturedDisc J hN path c x.1 x.2.1 :=
  x.2.2

/-- The word `q₁ ⋯ q_k`. -/
def chordProduct (q : List (ReebChord K)) : FreeAlgebra Coefficient (ReebChord K) :=
  (q.map (FreeAlgebra.ι Coefficient)).prod

/-- The monomial `σ λ ^ m 0 μ ^ m 1 U ^ m 2`. -/
def signedMonomial (σ : ℤˣ) (m : Fin 3 → ℤ) : Coefficient :=
  AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm m) (σ : ℤ)

end Supplements

namespace KnotContact

open Supplements

variable (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)

/-- The values `d` on the chords are those of the differential of the Legendrian algebra of the
unit conormal lift over `R = ℤ[λ^±1, μ^±1, U^±1]`, for generic data `J` and some choice of Seifert
normal field, of capping operators and paths and of a field `w` whose rays are the 4-cycle dual to
the fibre sphere: for each chord the rigid discs positive at it are finitely many, and `d` is the
sum over them of sign, weight and word `q₁ ⋯ q_k`.  By
`KnotContact.Links.isConormalDifferential_iff` it is the differential of the link with this one
component; the pages treat links.  For generic data there is such a `d`
(`KnotContact.IsRegularStructure.exists_isConormalDifferential`), it squares to zero
(`Supplements.isSemifree_conormalDifferential`), and isotopic knots have stable tame isomorphic
algebras (`Supplements.isStableTameIsomorphic_of_isotopicB`).

See more: aenv-topological-strings-d p.26
See more: aenv-topological-strings-d p.27
Convention: `V = ST*ℝ³`, `J` as in `IsCylindrical`; a knot, as on ENS p. 9, for the pages' links in `S³`; values on generators, extended by signed Leibniz; relative to the choices, caps changing generator signs; `w`, `U` as in `HasWeight`; Lie group spin structure; words from the chord's start on (EENS p. 15). -/
def IsConormalDifferential (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)) : Prop :=
  IsRegularStructure K J ∧ ∃ (N : ℝ → Space) (hN : IsSeifertNormal K N)
      (cap : ∀ c : ReebChord K, CappingOperator J c) (b : unitConormal K)
      (path : ∀ c : ReebChord K, CappingPath b c) (w : Space → Space) (hw : IsDualField K w),
    ∀ c : ReebChord K, ∃ (_ : Fintype (RigidDisc J hN path c))
      (σ : RigidDisc J hN path c → ℤˣ) (m : RigidDisc J hN path c → Fin 3 → ℤ),
      (∀ x : RigidDisc J hN path c,
        (∀ D ∈ discs x.point, D.HasSign cap (σ x)) ∧ x.point.HasWeight hw (m x)) ∧
      d c = ∑ x, signedMonomial (σ x) (m x) • chordProduct x.negative

end KnotContact
