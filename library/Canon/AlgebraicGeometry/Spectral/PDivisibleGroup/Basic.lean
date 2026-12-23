import Canon.AlgebraicGeometry.Spectral.FormalGroup
import Canon.AlgebraicGeometry.Spectral.Pi0Algebra
import Canon.AlgebraicTopology.Quasicategory.LocalizedNerve
import Canon.AlgebraicTopology.Quasicategory.TorsionObject
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.RingHom.FaithfullyFlat

universe u

open CategoryTheory

/-- Restriction of scalars `CommAlgCat T ⥤ CommAlgCat S` along a ring map `φ : S → T`: a
`T`-algebra `A` becomes an `S`-algebra through `φ`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 2.0.7.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 2.1.9.
Catalogue: ht-con-extension-of-scalars-for-p-divisible-groups. -/
def CommAlgCat.restrictScalars {S T : Type u} [CommRing S] [CommRing T] (φ : S →+* T) :
    CommAlgCat.{u} T ⥤ CommAlgCat.{u} S where
  obj A :=
    letI : Algebra S A := Algebra.compHom _ φ
    CommAlgCat.of S A
  map {A B} g :=
    letI : Algebra S A := Algebra.compHom _ φ
    letI : Algebra S B := Algebra.compHom _ φ
    letI : Algebra S T := φ.toAlgebra
    haveI : IsScalarTower S T A := .of_algebraMap_eq' rfl
    haveI : IsScalarTower S T B := .of_algebraMap_eq' rfl
    CommAlgCat.ofHom (g.hom.restrictScalars S)

/-- The reduction `A → A_red = A ⧸ nil(A)` of a commutative `R`-algebra.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 2.0.10.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, §1.1, unnumbered (p. 10, prose).
Catalogue: ht-def-identity-component-of-a-p-divisible-group. -/
def CommAlgCat.toReduced {R : Type u} [CommRing R] (A : CommAlgCat.{u} R) :
    A ⟶ CommAlgCat.of R (A ⧸ nilradical A) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ R (nilradical A))

/-- For a functor `K : J ⥤ C`, the functor sending `X` to the presheaf `j ↦ Hom(K j, X)` on `J`. It
is contravariant in `K`. -/
abbrev ComplementaryLemmas.mapsOutOf (J : Type*) [Category* J] (C : Type*) [Category.{u} C] :
    (J ⥤ C)ᵒᵖ ⥤ C ⥤ Jᵒᵖ ⥤ Type u :=
  Functor.opHom J C ⋙ Functor.whiskeringLeft Jᵒᵖ Cᵒᵖ (Type u) ⋙
    (Functor.whiskeringLeft C (Cᵒᵖ ⥤ Type u) (Jᵒᵖ ⥤ Type u)).obj yoneda

namespace EInfinityRingSpace

open ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring)

/-- The torsion subscheme `G[M] : A ↦ Map_ℤ(M, G(A)) = Hom(M, G(A))` of a functor
`G : CAlg^cn_R → Mod^cn_ℤ` (on discrete `π₀R`-algebras), with the pointwise group structure and
`G[M](f) = G(f) ∘ -`. For `G` p-divisible and `M` a finite abelian `p`-group it is a finite flat
group scheme.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 2.0.4.
Catalogue: ht-def-torsion-subscheme-g-m-of-a-p-divisible-group. -/
def torsion (G : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u}) (M : Type u) [AddCommGroup M] :
    CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (M →+ G.obj A)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.compHom (G.map f).hom)
  map_id A := by
    ext φ m
    change (G.map (𝟙 A)).hom (φ m) = φ m
    simp only [CategoryTheory.Functor.map_id, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
  map_comp f g := by
    ext φ m
    change (G.map (f ≫ g)).hom (φ m) = (G.map g).hom ((G.map f).hom (φ m))
    simp only [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply]

/-- `G[p^k] = G[ℤ/p^kℤ]`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 2.0.4.
Catalogue: ht-def-torsion-subscheme-g-m-of-a-p-divisible-group. -/
abbrev pPowTorsion (G : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u}) (p k : ℕ) :
    CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u} :=
  torsion R₀ G (ULift.{u} (ZMod (p ^ k)))

/-- `G` is a p-divisible group over the ordinary commutative ring `π₀R`: (1) every element of `G(A)`
is killed by a power of `p`; (2) for every finite abelian `p`-group `M` the functor `G[M]` is
corepresented by a finitely generated projective algebra; (3) every `x ∈ G(A)` becomes divisible by
`p` in `G(B)` for some finite faithfully flat `A → B`. -/
def _root_.ComplementaryLemmas.IsClassicalPDivisibleGroup (p : ℕ) [Fact p.Prime]
    (G : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u}) : Prop :=
  (∀ (A : CommAlgCat.{u} R₀.ring) (x : G.obj A), ∃ n : ℕ, p ^ n • x = 0) ∧
  (∀ (M : Type u) [AddCommGroup M] [Finite M], (∀ m : M, ∃ n : ℕ, p ^ n • m = 0) →
    ∃ B : CommAlgCat.{u} R₀.ring, Module.Finite R₀.ring B ∧ Module.Projective R₀.ring B ∧
      Nonempty (torsion R₀ G M ⋙ forget AddCommGrpCat ≅ coyoneda.obj (Opposite.op B))) ∧
  ∀ (A : CommAlgCat.{u} R₀.ring) (x : G.obj A), ∃ (B : CommAlgCat.{u} R₀.ring) (f : A ⟶ B),
    f.hom.toRingHom.Finite ∧ f.hom.toRingHom.FaithfullyFlat ∧ ∃ y : G.obj B, p • y = (G.map f).hom x

/-- The category of p-divisible groups over the ordinary commutative ring `π₀R`. -/
abbrev PDivisibleGroupCat (p : ℕ) [Fact p.Prime] : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsClassicalPDivisibleGroup R₀ p)

variable {R₀} in
/-- The torsion of a functor `G` from commutative `π₀R`-algebras to abelian groups: an algebra `A`
goes to the presheaf `M ↦ Hom(M, G(A))` on finite abelian `p`-groups. -/
abbrev _root_.ComplementaryLemmas.torsionPresheaf (p : ℕ) [Fact p.Prime]
    (G : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u}) :
    CommAlgCat.{u} R₀.ring ⥤ (AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩)ᵒᵖ ⥤ Type u :=
  G ⋙ (mapsOutOf _ _).obj (Opposite.op (ObjectProperty.ι _))

/-- The points of a family `F` of `E∞`-algebras over `R`, indexed by finite abelian `p`-groups: a
commutative `π₀R`-algebra `A` goes to the presheaf `M ↦ Hom(π₀F(M), A)`. -/
noncomputable abbrev _root_.ComplementaryLemmas.familyPoints (p : ℕ) [Fact p.Prime] :
    (AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under R)ᵒᵖ ⥤
      CommAlgCat.{u} R₀.ring ⥤ (AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩)ᵒᵖ ⥤ Type u :=
  ((Functor.whiskeringRight _ _ _).obj (pathComponentsFunctor R₀)).op ⋙ mapsOutOf _ _

/-- A *p-divisible group* over a connective `E∞`-ring `R`, described by its torsion: a functor `F`
from finite abelian `p`-groups to strict `E∞`-algebras over `R`, where `F(M)` is the algebra of
functions on the group scheme `G[M]` of maps from `M` to the p-divisible group `G`. Each `F(M)` is
flat over `R`, so its homotopy groups are those of `R` tensored with `π₀F(M)`; and the ordinary
algebras `π₀F(M)` describe in the same way a p-divisible group over the ordinary ring `π₀R`. By
flatness this makes each `F(M)` finite flat over `R` and `F` exact.

Two functors joined by a map that is a weak equivalence at every `M` are the same p-divisible group.
For nonconnective `R` this is over `τ≥0 R`, the library's `R`.
See more: Lurie, Elliptic Cohomology I: Spectral Abelian Varieties, Definition 6.5.1 (S = {p}).
See more: Lurie, Elliptic Cohomology II: Orientations, Variant 2.0.6.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 2.0.2.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 2.1.1.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, §1.1, unnumbered (p. 10, prose).
Catalogue: ht-def-p-divisible-group-over-a-connective-e-ring. -/
structure IsPDivisibleGroup (p : ℕ) [Fact p.Prime]
    (F : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under R) : Prop where
  /-- Every `F(M)` is flat over `R`. -/
  isFlat (M : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩) : Hom.IsFlat (F.obj M).hom
  /-- `Hom(M, G(A)) ≅ Hom(π₀F(M), A)` for a p-divisible group `G` over the ring `π₀R`. -/
  exists_iso : ∃ G : PDivisibleGroupCat R₀ p,
    Nonempty (torsionPresheaf p G.obj ≅ (familyPoints R₀ p).obj (Opposite.op F))

/-- A map of p-divisible groups over `R` is an equivalence if it is a weak homotopy equivalence on
every torsion algebra. A map of groups is a map of algebras in the opposite direction. -/
def _root_.ComplementaryLemmas.pDivisibleGroupEquivalences (p : ℕ) [Fact p.Prime] :
    MorphismProperty (ObjectProperty.FullSubcategory (IsPDivisibleGroup R₀ p))ᵒᵖ :=
  fun _ _ f => ∀ M, Hom.IsEquivalence (f.unop.hom.app M).right

/-- `BT^p(R)`, the infinity-category of p-divisible groups over a connective `E∞`-ring `R`.

See more: lurie-ec1 p.121
Convention: strict functors to strict algebras, with the equivalences made invertible. -/
noncomputable def _root_.ComplementaryLemmas.pDivisibleGroups (p : ℕ) [Fact p.Prime] : SSet.{u + 1} :=
  localizedNerve (pDivisibleGroupEquivalences R₀ p)

/-- Extension of scalars `G_S = G ∘ (restriction along π₀f)`, for `f : τ≥0 R → τ≥0 S` with
`π₀f = φ`: an `S`-algebra `A` is regarded as an `R`-algebra and `G_S(A) = G(A)`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 2.0.7.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 2.1.9.
Catalogue: ht-con-extension-of-scalars-for-p-divisible-groups. -/
def extendScalars {S : EInfinityRingSpace P} {S₀ : S.Pi0Ring} (φ : R₀.ring ⟶ S₀.ring)
    (G : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u}) : CommAlgCat.{u} S₀.ring ⥤ AddCommGrpCat.{u} :=
  CommAlgCat.restrictScalars φ.hom ⋙ G

/-- The discrete `p`-nilpotent `π₀R`-algebras (`p` nilpotent in `A`), the discrete part of the
subcategory `E` of truncated `(p)`-nilpotent algebras of Theorem 2.0.8.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 2.0.10.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, §1.1, unnumbered (p. 10, prose).
Catalogue: ht-def-identity-component-of-a-p-divisible-group. -/
def pNilpotentAlgebras (p : ℕ) : ObjectProperty (CommAlgCat.{u} R₀.ring) :=
  fun A => IsNilpotent (p : A)

/-- The formal group `H` is the identity component `G°` of the `p`-divisible group `G`:
`R` is `(p)`-complete (`R`, as an `R`-module, is `(p)`-complete), and on discrete
`p`-nilpotent algebras a natural map `ι : H → G` is injective with image
`ker(G(A) → G(A_red)) = fib(G(A) → G(A_red))`.
See more: Lurie, Elliptic Cohomology II: Orientations, Definition 2.0.10.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, §1.1, unnumbered (p. 10, prose).
Catalogue: ht-def-identity-component-of-a-p-divisible-group. -/
def IsIdentityComponent (p : ℕ) [Fact p.Prime] (G : PDivisibleGroupCat R₀ p)
    (H : FormalGroupCat R₀) : Prop :=
  (∃ M : R.RingSpaceHomotopyModule, M.IsSelf ∧ M.IsComplete R₀ (Ideal.span {(p : R₀.ring)})) ∧
  ∃ ι : (pNilpotentAlgebras R₀ p).ι ⋙ ComplementaryLemmas.ModuleFunctor.discrete R₀ H.obj ⟶
      (pNilpotentAlgebras R₀ p).ι ⋙ G.obj,
    ∀ A : (pNilpotentAlgebras R₀ p).FullSubcategory, Function.Injective (ι.app A).hom ∧
      (ι.app A).hom.range = (G.obj.map (CommAlgCat.toReduced A.obj)).hom.ker

end EInfinityRingSpace
