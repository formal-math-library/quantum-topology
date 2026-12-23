/-
Boundary conditions of open-closed two-dimensional topological field theories.
-/
import Canon.RingTheory.Frobenius.Basic
import Canon.RepresentationTheory.Modular.GAlgebra
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Boundary conditions of an open-closed topological field theory

An open-closed two-dimensional topological field theory with a category `B` of boundary conditions
consists, algebraically, of a commutative Frobenius algebra `C` of closed states, a linear
category `B` whose morphism spaces are the open state spaces, traces on the endomorphisms of each
boundary condition, and maps between `C` and these endomorphisms subject to the Cardy condition
(Moore–Segal, §2.2).

Composition is written in diagrammatic order: `ψ ≫ φ` is first `ψ`, then `φ`.

## Main definitions

* `OpenClosed.BoundaryTheory C B`: the algebraic data and axioms.
* `OpenClosed.BoundaryTheory.IsRestriction`: one theory restricts to another along a functor.
* `OpenClosed.BoundaryTheory.IsMaximal`: the category of boundary conditions is additive,
  idempotent complete and cannot be properly enlarged.
* `CommFrobeniusAlgebra.Points C`: the primitive idempotents of the closed algebra, the points of
  space-time when `C` is semisimple.
* `OpenClosed.BoundaryTheory.homFamilyFunctor`: the functor `b ↦ (a x ⟶ b)ₓ` to families of
  finite-dimensional vector spaces indexed by the points.
-/

open CategoryTheory Limits Module

universe u v u₁ w

noncomputable section

namespace CommFrobeniusAlgebra

variable {k : Type u₁} [Field k]

/-- The points of space-time of a commutative Frobenius algebra `C`: its primitive idempotents.
For semisimple `C` over an algebraically closed field this is the finite set `Spec C`.

See more: moore-segal-dbranes-ktheory-2d-tft p.25 -/
abbrev Points (C : CommFrobeniusAlgebra.{u₁, w} k) : Type w :=
  {e : C // IsPrimitiveIdempotentElem e}

/-- Two different primitive idempotents of a commutative algebra are orthogonal. -/
theorem Points.mul_eq_zero {C : CommFrobeniusAlgebra.{u₁, w} k} {e f : C.Points} (h : e ≠ f) :
    (e : C) * (f : C) = 0 := by
  obtain ⟨e, he⟩ := e
  obtain ⟨f, hf⟩ := f
  by_contra hne
  have key : ∀ {p q : C}, IsPrimitiveIdempotentElem p → IsPrimitiveIdempotentElem q →
      p * q ≠ 0 → p * q = p := fun {p q} hp hq hpq => by
    have hp' := hp.isIdempotentElem.eq
    have hq' := hq.isIdempotentElem.eq
    rcases hp.eq_zero_or_eq_zero (p * q) (p - p * q)
        (by rw [IsIdempotentElem]; linear_combination q * q * hp' + p * hq')
        (by rw [IsIdempotentElem]; linear_combination (1 - 2 * q + q * q) * hp' + p * hq')
        (by linear_combination (q - q * q) * hp' - p * hq')
        (by linear_combination (q - q * q) * hp' - p * hq') (by ring) with h | h
    · exact absurd h hpq
    · exact (sub_eq_zero.mp h).symm
  exact h (Subtype.ext <|
    (key he hf hne).symm.trans <| (mul_comm e f).trans (key hf he (mul_comm e f ▸ hne)))

/-- A commutative Frobenius algebra has finitely many points. -/
instance (C : CommFrobeniusAlgebra.{u₁, w} k) : Finite C.Points := by
  have := C.isFrobeniusForm.finite
  refine LinearIndependent.finite (R := k) (f := fun e : C.Points => (e : C)) ?_
  classical
  rw [linearIndependent_iff']
  intro s g hg e he
  have h := congrArg (· * (e : C)) hg
  simp only [Finset.sum_mul, smul_mul_assoc, zero_mul] at h
  rw [Finset.sum_eq_single e (fun f _ hfe => by rw [Points.mul_eq_zero hfe, smul_zero])
    (fun hn => absurd he hn), e.2.isIdempotentElem.eq] at h
  exact (smul_eq_zero.mp h).resolve_right e.2.ne_zero

end CommFrobeniusAlgebra

namespace OpenClosed

variable {k : Type u₁} [Field k]

/-- The algebraic data of an open-closed two-dimensional topological field theory with closed
algebra `C` and category of boundary conditions `B`. The space of open states from `a` to `b` is
`a ⟶ b`, with composition as product and identities as units. The pairings between `a ⟶ b` and
`b ⟶ a` given by the traces are nondegenerate and cyclic, the maps `toEnd a` from `C` to the
endomorphisms of `a` are unital algebra homomorphisms with central values, `adjoint a` is the
adjoint of `toEnd a`, and the Cardy condition holds for any pair of boundary conditions and dual
bases.

See more: moore-segal-dbranes-ktheory-2d-tft p.7, moore-segal-dbranes-ktheory-2d-tft p.8
See more: moore-segal-dbranes-ktheory-2d-tft p.9
Convention: `ψ ≫ φ` is the product of `ψ ∈ O_ab` and `φ ∈ O_ba` in that order; in the Cardy map the dual vector stands to the left. The ground field is arbitrary. -/
structure BoundaryTheory (C : CommFrobeniusAlgebra.{u₁, w} k) (B : Type u) [Category.{v} B]
    [Preadditive B] [Linear k B] where
  /-- The spaces of open states are finite-dimensional. -/
  finite : ∀ a b : B, FiniteDimensional k (a ⟶ b)
  /-- The trace on the endomorphisms of a boundary condition. -/
  boundaryTrace : ∀ a : B, (a ⟶ a) →ₗ[k] k
  /-- The traces are cyclic. -/
  boundaryTrace_comm : ∀ (a b : B) (ψ : a ⟶ b) (φ : b ⟶ a),
    boundaryTrace a (ψ ≫ φ) = boundaryTrace b (φ ≫ ψ)
  /-- The pairing between `a ⟶ b` and `b ⟶ a` is nondegenerate. -/
  nondegenerate : ∀ (a b : B) (ψ : a ⟶ b), (∀ φ : b ⟶ a, boundaryTrace a (ψ ≫ φ) = 0) → ψ = 0
  /-- The closed-to-open map, a unital algebra homomorphism. -/
  toEnd : ∀ a : B, C →ₐ[k] End a
  /-- The closed-to-open maps are central. -/
  central : ∀ (a b : B) (c : C) (ψ : a ⟶ b), toEnd a c ≫ ψ = ψ ≫ toEnd b c
  /-- The open-to-closed map. -/
  adjoint : ∀ a : B, (a ⟶ a) →ₗ[k] C
  /-- The open-to-closed map is adjoint to the closed-to-open map, which determines it. -/
  adjoint_spec : ∀ (a : B) (ψ : a ⟶ a) (c : C),
    C.form (adjoint a ψ * c) = boundaryTrace a (ψ ≫ toEnd a c)
  /-- The Cardy condition. -/
  cardy : ∀ (a b : B) (n : ℕ) (e : Basis (Fin n) k (a ⟶ b)) (e' : Basis (Fin n) k (b ⟶ a)),
    (∀ μ ν, boundaryTrace b (e' ν ≫ e μ) = if μ = ν then 1 else 0) →
      ∀ ψ : a ⟶ a, ∑ μ, e' μ ≫ ψ ≫ e μ = toEnd b (adjoint a ψ)

namespace BoundaryTheory

variable {C : CommFrobeniusAlgebra.{u₁, w} k} {B : Type u} [Category.{v} B] [Preadditive B]
  [Linear k B]

/-- `T` is the restriction of `T'` along `F`: the traces and the closed-to-open maps of `T'`
restrict to those of `T`.

See more: moore-segal-dbranes-ktheory-2d-tft p.13 -/
def IsRestriction (T : BoundaryTheory C B) {B' : Type u} [Category.{v} B'] [Preadditive B']
    [Linear k B'] (T' : BoundaryTheory C B') (F : B ⥤ B') : Prop :=
  (∀ (a : B) (ψ : a ⟶ a), T'.boundaryTrace (F.obj a) (F.map ψ) = T.boundaryTrace a ψ) ∧
    ∀ (a : B) (c : C), T'.toEnd (F.obj a) c = F.map (T.toEnd a c)

/-- The category of boundary conditions of `T` is maximal: it has a zero object, finite direct
sums and split idempotents, and whenever it is a full subcategory of the boundary category of
another theory with the same closed algebra which restricts to it, every object of the larger
category is isomorphic to one of the smaller.

See more: moore-segal-dbranes-ktheory-2d-tft p.28, moore-segal-dbranes-ktheory-2d-tft p.13
Convention: the source's maximal category is read as additive, idempotent complete and without proper enlargement; enlargements are taken in the same universes and full subcategories as fully faithful linear functors. -/
structure IsMaximal (T : BoundaryTheory C B) : Prop where
  /-- There is a zero object. -/
  hasZeroObject : HasZeroObject B
  /-- There are finite direct sums. -/
  hasFiniteBiproducts : HasFiniteBiproducts B
  /-- Idempotents split. -/
  isIdempotentComplete : IsIdempotentComplete B
  /-- There is no proper enlargement. -/
  essSurj_of_isRestriction : ∀ (B' : Type u) [Category.{v} B'] [Preadditive B'] [Linear k B']
    (T' : BoundaryTheory C B') (F : B ⥤ B') [F.Additive] [F.Linear k] [F.Full] [F.Faithful],
    T.IsRestriction T' F → F.EssSurj

/-- The functor sending a boundary condition `b` to the family of open state spaces `a x ⟶ b`
over the points `x`, for chosen boundary conditions `a x`.

See more: moore-segal-dbranes-ktheory-2d-tft p.28 -/
def homFamilyFunctor (T : BoundaryTheory C B) (a : C.Points → B) :
    B ⥤ (C.Points → FGModuleCat.{v} k) :=
  Functor.pi' fun x =>
    { obj := fun b => haveI := T.finite (a x) b; FGModuleCat.of k (a x ⟶ b)
      map := fun {b b'} f => haveI := T.finite (a x) b; haveI := T.finite (a x) b'
        FGModuleCat.ofHom (Linear.rightComp k (a x) f)
      map_id := fun _ => FGModuleCat.hom_ext (LinearMap.ext fun φ => Category.comp_id φ)
      map_comp := fun f g =>
        FGModuleCat.hom_ext (LinearMap.ext fun φ => (Category.assoc φ f g).symm) }

end BoundaryTheory

end OpenClosed
