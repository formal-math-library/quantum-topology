import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.KanExtension
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.CharacterModule

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial

/-- A finite group `G` is an `S`-group, for a set `S` of primes, if every prime factor of `|G|` lies
in `S`. For `S = {p}` these are the finite `p`-groups, for `S` all primes all finite groups.
See more: Lurie, Elliptic Cohomology I, Notation 6.4.1.
Catalogue: ht-def-s-group-finite-group-whose-order-is-only-divisible-by-primes. -/
@[to_additive IsAddSGroup /-- A finite additive group `G` is an `S`-group, for a set `S` of primes,
if every prime factor of `|G|` lies in `S`.
See more: Lurie, Elliptic Cohomology I, Notation 6.4.1.
Catalogue: ht-def-s-group-finite-group-whose-order-is-only-divisible-by-primes. -/]
def IsSGroup (S : Set Nat.Primes) (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∀ p : Nat.Primes, (p : ℕ) ∣ Nat.card G → p ∈ S

namespace AddCommGrpCat

/-- The abelian groups that are finite `S`-groups: the objects of `Ab^S_fin`.
See more: Lurie, Elliptic Cohomology I, Notation 6.4.1.
Catalogue: ht-def-category-of-finite-abelian-s-groups. -/
def IsFiniteSGroup (S : Set Nat.Primes) : ObjectProperty AddCommGrpCat.{u} :=
  fun M => IsAddSGroup S M

/-- `Ab^S_fin`: finite abelian `S`-groups and all group homomorphisms, full in `Ab`.
See more: Lurie, Elliptic Cohomology I, Notation 6.4.1.
Catalogue: ht-def-category-of-finite-abelian-s-groups. -/
abbrev FiniteSGroup (S : Set Nat.Primes) : Type (u + 1) := (IsFiniteSGroup.{u} S).FullSubcategory

/-- `Ab_fin = Ab^S_fin` for `S` the set of all primes: all finite abelian groups.
See more: Lurie, Elliptic Cohomology I, Notation 6.4.1.
Catalogue: ht-not-notation-abfin-and-abpfin-for-special-cases-of-absfin. -/
abbrev FiniteAbGroup : Type (u + 1) := FiniteSGroup.{u} Set.univ

/-- `Ab^p_fin = Ab^S_fin` for `S = {p}`: the finite abelian `p`-groups.
See more: Lurie, Elliptic Cohomology I, Notation 6.4.1.
Catalogue: ht-not-notation-abfin-and-abpfin-for-special-cases-of-absfin. -/
abbrev FinitePrimaryGroup (p : Nat.Primes) : Type (u + 1) := FiniteSGroup.{u} {p}

/-- The Pontryagin dual `M ↦ M^* = Hom(M, ℚ/ℤ)` on `Ab^S_fin`, a functor `(Ab^S_fin)^op ⥤ Ab`
sending `f : M → N` to `f^* = (- ∘ f) : N^* → M^*`.
See more: Lurie, Elliptic Cohomology I, Notation 6.6.1.
Catalogue: ht-not-pontryagin-dual. -/
def FiniteSGroup.pontryaginDual (S : Set Nat.Primes) :
    (FiniteSGroup.{u} S)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj M := AddCommGrpCat.of (CharacterModule M.unop.obj)
  map f :=
    AddCommGrpCat.ofHom (CharacterModule.dual f.unop.hom.hom.toIntLinearMap).toAddMonoidHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The abelian groups that are lattices or finite `S`-groups: the objects of `Lat(S)`.
See more: Lurie, Elliptic Cohomology I, Notation 6.4.5.
Catalogue: ht-def-the-category-latpsq-of-lattices-and-finite-abelian-s-groups. -/
def IsLatticeOrFiniteSGroup (S : Set Nat.Primes) : ObjectProperty AddCommGrpCat.{u} :=
  fun A => AddCommGroup.IsLattice A ∨ IsFiniteSGroup S A

/-- `Lat(S)`: the full subcategory of `Ab` on the lattices and the finite abelian `S`-groups.
See more: Lurie, Elliptic Cohomology I, Notation 6.4.5.
Catalogue: ht-def-the-category-latpsq-of-lattices-and-finite-abelian-s-groups. -/
abbrev LatticeOrFiniteSGroup (S : Set Nat.Primes) : Type (u + 1) :=
  (IsLatticeOrFiniteSGroup.{u} S).FullSubcategory

/-- `Lat ⊆ Lat(S)`, full.
See more: Lurie, Elliptic Cohomology I, Notation 6.4.5.
Catalogue: ht-def-the-category-latpsq-of-lattices-and-finite-abelian-s-groups. -/
def LatticeOrFiniteSGroup.ofLattice (S : Set Nat.Primes) :
    AbLattice.{u} ⥤ LatticeOrFiniteSGroup S :=
  ObjectProperty.ιOfLE fun _ h => Or.inl h

/-- `Ab^S_fin ⊆ Lat(S)`, full.
See more: Lurie, Elliptic Cohomology I, Notation 6.4.5.
Catalogue: ht-def-the-category-latpsq-of-lattices-and-finite-abelian-s-groups. -/
def LatticeOrFiniteSGroup.ofFinite (S : Set Nat.Primes) :
    FiniteSGroup.{u} S ⥤ LatticeOrFiniteSGroup S :=
  ObjectProperty.ιOfLE fun _ h => Or.inr h

end AddCommGrpCat

namespace SSet

/-- For a full subcategory `P` of `Ab` containing `0`, `F : N(P^op) ⟶ C` carries the exact
sequence `M' →i M →q M''` to a pullback square: `F(M'') → F(M) → F(M')` and `F(M'') → F(0) → F(M')`
(images of `q`, `i`, `M'' ← 0 ← M'`), so `F(M'')` is the fiber of `F(i)` over `F(0)`.
See more: Lurie, Elliptic Cohomology I, Definition 6.4.2.
Catalogue: ht-def-s-torsion-object-of-an-category. -/
def MapsToFiberSquare {P : ObjectProperty AddCommGrpCat.{u}} (h0 : P (AddCommGrpCat.of PUnit))
    {C : SSet.{u + 1}} (F : nerve P.FullSubcategoryᵒᵖ ⟶ C) {M' M M'' : P.FullSubcategory}
    (i : M' ⟶ M) (q : M ⟶ M'') (h : Function.Exact i.hom.hom q.hom.hom) : Prop :=
  let z : P.FullSubcategory := ⟨AddCommGrpCat.of PUnit, h0⟩
  let a : M' ⟶ z := ObjectProperty.homMk (AddCommGrpCat.ofHom 0)
  let b : z ⟶ M'' := ObjectProperty.homMk (AddCommGrpCat.ofHom 0)
  IsPullbackSquare
    ((Classical.choice ((nerve.nonempty_compStruct_iff b.op a.op _).2 rfl)).map F)
    ((Classical.choice ((nerve.nonempty_compStruct_iff q.op i.op (b.op ≫ a.op)).2
      (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (AddCommGrpCat.ext fun x =>
        h.apply_apply_eq_zero x))))).map F)

/-- An *`S`-torsion object* of `C`: a functor `X : (Ab^S_fin)^op → C` preserving finite products
and carrying every exact sequence `0 → M' → M → M'' → 0` of `Ab^S_fin` to a fiber sequence
`X(M'') → X(M) → X(M')` over `X(0)`. Torsion objects: `S` all primes; `p`-torsion: `S = {p}`.
See more: Lurie, Elliptic Cohomology I, Definition 6.4.2.
Catalogue: ht-def-s-torsion-object-of-an-category. -/
structure IsTorsionObject (S : Set Nat.Primes) {C : SSet.{u + 1}}
    (X : nerve (AddCommGrpCat.FiniteSGroup.{u} S)ᵒᵖ ⟶ C) : Prop where
  /-- `X` commutes with finite products. -/
  preservesFiniteProducts : PreservesFiniteProducts X
  /-- `X` carries exact sequences to fiber sequences. -/
  mapsToFiberSquare ⦃M' M M'' : AddCommGrpCat.FiniteSGroup.{u} S⦄ (i : M' ⟶ M) (q : M ⟶ M'')
    (hi : Function.Injective i.hom.hom) (hq : Function.Surjective q.hom.hom)
    (h : Function.Exact i.hom.hom q.hom.hom) :
    MapsToFiberSquare (P := AddCommGrpCat.IsFiniteSGroup S)
      (And.intro inferInstance fun p hp =>
        absurd (Nat.dvd_one.1 (by simpa only [Nat.card_unique] using hp)) p.2.ne_one)
      X i q h

/-- `Tors_S(C)`: the full subcategory of `Fun((Ab^S_fin)^op, C)` on the `S`-torsion objects
(`Tors(C)` for `S` all primes, `Tors_p(C)` for `S = {p}`).
See more: Lurie, Elliptic Cohomology I, Definition 6.4.2.
Catalogue: ht-con-the-category-torss-c-of-s-torsion-objects. -/
def torsionObjects (S : Set Nat.Primes) (C : SSet.{u + 1}) :
    ((ihom (nerve (AddCommGrpCat.FiniteSGroup.{u} S)ᵒᵖ)).obj C).Subcomplex :=
  fullSubcomplex _ fun F => IsTorsionObject S (homOfVertex F)

/-- The `S`-torsion part `X ↦ X[S^∞]`, `Ab(C) → Tors_S(C)` (`X[p^∞]` for `S = {p}`), with the
section `s : Ab(C) → E` of `φ` through which it factors: `s(A) : Lat(S)^op → C` restricts to `A`
on `Lat^op` and is a right Kan extension of it along `Lat^op ⊆ Lat(S)^op` (counit the identity of
`A`), and `A[S^∞]` is `s(A)` restricted to `(Ab^S_fin)^op` (`ψ ∘ s`).
See more: Lurie, Elliptic Cohomology I, Construction 6.4.7.
Catalogue: ht-con-the-localization-functor-x-x-s-from-abelian-group-objects-to. -/
structure TorsionPart (S : Set Nat.Primes) (C : SSet.{u + 1}) where
  /-- The section `s : Ab(C) → Fun(Lat(S)^op, C)`. -/
  extend : (abelianGroupObjects C : SSet.{u + 1}) ⟶
    (ihom (nerve (AddCommGrpCat.LatticeOrFiniteSGroup.{u} S)ᵒᵖ)).obj C
  /-- `φ ∘ s` is the inclusion of `Ab(C)`. -/
  extend_restrict :
    extend ≫ (pre (nerveMap (AddCommGrpCat.LatticeOrFiniteSGroup.ofLattice S).op)).app C =
      (abelianGroupObjects C).ι
  /-- Each `s(A)` is a right Kan extension of `A` along `N(Lat^op) → N(Lat(S)^op)`, with the
  identity counit `s(A) ∘ ι = A → A`. -/
  isRightKanExtension (A : (abelianGroupObjects C : SSet.{u + 1}) _⦋0⦌) :
    IsRightKanExtension (nerveMap (AddCommGrpCat.LatticeOrFiniteSGroup.ofLattice S).op)
      (homOfVertex ((abelianGroupObjects C).ι.app _ A)) (homOfVertex (extend.app _ A))
      (snd _ _ ≫ homOfVertex ((abelianGroupObjects C).ι.app _ A))
  /-- The functor `X ↦ X[S^∞]`. -/
  toFun : (abelianGroupObjects C : SSet.{u + 1}) ⟶ (torsionObjects S C : SSet.{u + 1})
  /-- `X[S^∞] = ψ(s(X))`: restriction of `s(X)` to `(Ab^S_fin)^op`. -/
  toFun_ι : toFun ≫ (torsionObjects S C).ι =
    extend ≫ (pre (nerveMap (AddCommGrpCat.LatticeOrFiniteSGroup.ofFinite S).op)).app C

end SSet
