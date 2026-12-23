import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits

noncomputable section

universe u

open CategoryTheory Limits Opposite

/-- The `n`-fold Frobenius `x ↦ x ^ p ^ n` of a commutative ring `A` in which the prime `p` is
zero, as a ring map. Additivity is `(x + y) ^ p ^ n = x ^ p ^ n + y ^ p ^ n + p x y r`. This agrees
with Mathlib's `iterateFrobenius A p n` when `A` has characteristic `p`, and is also defined on the
zero ring.
See more: Lurie, Elliptic Cohomology II: Orientations, §2.2.1, unnumbered (before Notation 2.2.2).
Catalogue: ht-con-frobenius-twist-2. -/
def iterateFrobeniusOfCastEqZero (A : Type u) [CommRing A] (p : ℕ) [Fact p.Prime]
    (hA : (p : A) = 0) (n : ℕ) : A →+* A where
  toFun x := x ^ p ^ n
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  map_add' x y := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) x y n
    simp only [hr, hA, zero_mul, add_zero]

namespace CommAlgCat

variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) (n : ℕ)

/-- The Frobenius twist `A ↦ A^{1/p^n}` on commutative `R`-algebras (`R` of characteristic `p`).
`A^{1/p^n}` is the same commutative ring as `A`, with `R`-algebra structure
`R --φ_R^n--> R --f--> A`, i.e. `r • a = r ^ p ^ n • a`: restriction of scalars along the `n`-fold
Frobenius of `R`. `R`-algebra maps are unchanged.
See more: Lurie, Elliptic Cohomology II: Orientations, §2.2.1, unnumbered (before Notation 2.2.2).
Catalogue: ht-con-frobenius-twist-2. -/
def frobeniusTwist : CommAlgCat.{u} R ⥤ CommAlgCat.{u} R :=
  restrictScalars (iterateFrobeniusOfCastEqZero R p hp n)

/-- The `n`-fold Frobenius `φ_A^n : A → A^{1/p^n}`, `a ↦ a ^ p ^ n`, as a natural `R`-algebra map:
`f(r) ^ p ^ n = f(r ^ p ^ n)`. Applied to a functor `X`, it gives the relative Frobenius
`ϕ^n_{X/R}`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 2.2.2.
Catalogue: ht-not-relative-frobenius-morphism. -/
def frobeniusTwistι : 𝟭 (CommAlgCat.{u} R) ⟶ frobeniusTwist p hp n where
  app A := ofHom (X := A) (Y := (frobeniusTwist p hp n).obj A)
    { iterateFrobeniusOfCastEqZero A p (by rw [← map_natCast (algebraMap R A), hp, map_zero]) n with
      commutes' r := (map_pow (algebraMap R A) r _).symm }
  naturality A B f := by
    ext x
    exact (map_pow f.hom x _).symm

/-- The Frobenius `A^{1/p^n} → A^{1/p^(n+1)}`, `a ↦ a ^ p`, as a natural `R`-algebra map: the
transition map of the ladder `X → X^{(p)} → X^{(p^2)} → ⋯` after applying `X`.
See more: Lurie, Elliptic Cohomology II: Orientations, Proposition 2.2.3, unnumbered construction
in the statement.
Catalogue: ht-con-frobenius-colimit-x-p-of-a-scheme. -/
def frobeniusTwistSucc : frobeniusTwist p hp n ⟶ frobeniusTwist p hp (n + 1) where
  app A := ofHom (X := (frobeniusTwist p hp n).obj A) (Y := (frobeniusTwist p hp (n + 1)).obj A)
    { iterateFrobeniusOfCastEqZero A p (by rw [← map_natCast (algebraMap R A), hp, map_zero]) 1 with
      commutes' r := by
        refine (map_pow (algebraMap R A) _ _).symm.trans (congrArg (algebraMap R A) ?_)
        simp only [iterateFrobeniusOfCastEqZero, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        ring }
  naturality A B f := by
    ext x
    exact (map_pow f.hom x _).symm

end CommAlgCat

namespace AlgebraicGeometry.FunctorOfPoints

variable {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] (hp : (p : R) = 0) (n : ℕ)

/-- The Frobenius pullback `X^{(p^n)}` of a functor `X` on commutative `R`-algebras:
`X^{(p^n)}(A) = X(A^{1/p^n})`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 2.2.2.
Catalogue: ht-not-relative-frobenius-morphism. -/
def frobeniusPullback {C : Type*} [Category C] (X : CommAlgCat.{u} R ⥤ C) :
    CommAlgCat.{u} R ⥤ C :=
  CommAlgCat.frobeniusTwist p hp n ⋙ X

/-- The relative Frobenius `ϕ^n_{X/R} : X → X^{(p^n)}` of a functor `X` on commutative
`R`-algebras: at `A` it is `X(φ_A^n) : X(A) → X(A^{1/p^n})`, where `φ_A^n(a) = a ^ p ^ n` is an
`R`-algebra map `A → A^{1/p^n}`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 2.2.2.
Catalogue: ht-not-relative-frobenius-morphism. -/
def relativeFrobenius {C : Type*} [Category C] (X : CommAlgCat.{u} R ⥤ C) :
    X ⟶ frobeniusPullback p hp n X where
  app A := X.map ((CommAlgCat.frobeniusTwistι p hp n).app A)
  naturality A B f := by
    simp only [frobeniusPullback, Functor.comp_map, ← Functor.map_comp]
    congr 1
    exact (CommAlgCat.frobeniusTwistι p hp n).naturality f

/-- The Frobenius ladder `X = X^{(p^0)} → X^{(p)} → X^{(p^2)} → ⋯` of a set-valued functor `X` on
commutative `R`-algebras: the `n`-th map is `X` applied to the Frobenius
`A^{1/p^n} → A^{1/p^(n+1)}`.
See more: Lurie, Elliptic Cohomology II: Orientations, Proposition 2.2.3, unnumbered construction
in the statement.
Catalogue: ht-con-frobenius-colimit-x-p-of-a-scheme. -/
def frobeniusLadder (X : CommAlgCat.{u} R ⥤ Type u) : ℕ ⥤ CommAlgCat.{u} R ⥤ Type u :=
  Functor.ofSequence (X := fun n => frobeniusPullback p hp n X) fun n =>
    Functor.whiskerRight (CommAlgCat.frobeniusTwistSucc p hp n) X

/-- The Frobenius colimit `X^{(p^∞)} = colim_n X^{(p^n)}` of a functor `X` on commutative
`R`-algebras (for Lurie, a flat local complete intersection `R`-scheme): the direct limit, computed
pointwise, of the ladder of relative Frobenius maps. On discrete `A`,
`X^{(p^∞)}(A) = colim_n X(A^{1/p^n})`.
See more: Lurie, Elliptic Cohomology II: Orientations, Proposition 2.2.3, unnumbered construction
in the statement.
Catalogue: ht-con-frobenius-colimit-x-p-of-a-scheme. -/
def frobeniusColimit (X : CommAlgCat.{u} R ⥤ Type u) : CommAlgCat.{u} R ⥤ Type u :=
  colimit (frobeniusLadder p hp X)

/-- The Frobenius kernel `G[F^n]` of a functor `G` from commutative `R`-algebras to abelian groups
(for Lurie, a `p`-divisible group): `G[F^n](A) = ker(ϕ^n_{G/R} : G(A) → G(A^{1/p^n}))`, with
`G[F^n](f)` the restriction of `G(f)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 2.2.5.
Catalogue: ht-not-frobenius-kernel. -/
def frobeniusKernel (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) :
    CommAlgCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of ((relativeFrobenius p hp n G).app A).hom.ker
  map {A B} f := AddCommGrpCat.ofHom <|
    ((G.map f).hom.comp (AddSubgroup.subtype _)).codRestrict _ fun x => by
      have h := congrArg (fun g => g.hom x.1) ((relativeFrobenius p hp n G).naturality f)
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
      rw [h, AddMonoidHom.mem_ker.1 x.2, map_zero]
  map_id A := by
    ext x
    simp only [CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id, AddMonoidHom.id_comp,
      ConcreteCategory.hom_ofHom, AddMonoidHom.codRestrict_apply, AddSubgroup.subtype_apply,
      Subtype.coe_eta, AddMonoidHom.id_apply]
  map_comp f g := by
    ext x
    simp only [Functor.map_comp, AddCommGrpCat.hom_comp, ConcreteCategory.hom_ofHom,
      AddMonoidHom.codRestrict_apply, AddMonoidHom.coe_comp, AddSubgroup.coe_subtype,
      Function.comp_apply]

/-- The inclusion `G[F^n] ⟶ G` of the Frobenius kernel: at `A` it is the inclusion of the subgroup
`ker(ϕ^n_{G/R} : G(A) → G(A^{1/p^n}))` into `G(A)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 2.2.5.
Catalogue: ht-not-frobenius-kernel. -/
def frobeniusKernel.ι (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) :
    frobeniusKernel p hp n G ⟶ G where
  app _ := AddCommGrpCat.ofHom (AddSubgroup.subtype _)
  naturality _ _ _ := rfl

end AlgebraicGeometry.FunctorOfPoints
