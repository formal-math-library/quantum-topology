import Canon.AlgebraicGeometry.AbelianVariety.TateModule
import Canon.AlgebraicGeometry.EllipticCurve.TateModule
import Canon.AlgebraicGeometry.Group.Fppf.Basic
import Canon.AlgebraicGeometry.Group.PDivisible.AbelianScheme
import Canon.AlgebraicGeometry.Hitchin.Support.Basic
import Canon.NumberTheory.GaloisRepresentation.Purity
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.KrullDimension

noncomputable section

universe v₁ u₁ v w u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

namespace ComplementaryLemmas

/-- An `S`-scheme `h : X → S` that is separated and of finite type: these are the ones with a direct
image with compact supports `h_!`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2.
Catalogue: nt-con-homology-complex-and-tate-module-of-a-smooth-commutative-gro. -/
class IsSeparatedFiniteType {S : Scheme.{u}} (X : Over S) : Prop extends
    IsSeparated X.hom, LocallyOfFiniteType X.hom, QuasiCompact X.hom

instance {S : Scheme.{u}} : IsSeparatedFiniteType (𝟙_ (Over S)) where
  __ := (inferInstance : IsSeparated (𝟙 S))
  __ := (inferInstance : LocallyOfFiniteType (𝟙 S))
  __ := (inferInstance : QuasiCompact (𝟙 S))

instance {S : Scheme.{u}} (X Y : Over S) [IsSeparatedFiniteType X] [IsSeparatedFiniteType Y] :
    IsSeparatedFiniteType (X ⊗ Y) where
  __ := (inferInstance : IsSeparated (pullback.fst X.hom Y.hom ≫ X.hom))
  __ := (inferInstance : LocallyOfFiniteType (pullback.fst X.hom Y.hom ≫ X.hom))
  __ := (inferInstance : QuasiCompact (pullback.fst X.hom Y.hom ≫ X.hom))

section Twist

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ]

/-- `K(0)[0] ≅ K`, where `K(d)[2d] = Q̄(d) ⊗ K[2d]`, from `Q̄(0) ≅ Q̄`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.1.
Catalogue: nt-con-homology-complex-and-tate-module-of-a-smooth-commutative-gro. -/
def zeroTwistIso {T : ℤ → C} (e : T 0 ≅ 𝟙_ C) (K : C) : T (0 : ℕ) ⊗ K⟦(2 * (0 : ℕ) : ℤ)⟧ ≅ K :=
  (e ⊗ᵢ (shiftFunctorZero' C _ (by simp)).app K) ≪≫ λ_ K

/-- `K(d + e)[2(d + e)] ≅ K(d)[2d](e)[2e]`, from `Q̄(e + d) ≅ Q̄(e) ⊗ Q̄(d)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.1.
Catalogue: nt-con-homology-complex-and-tate-module-of-a-smooth-commutative-gro. -/
def twistTwice [∀ A : C, (tensorLeft A).CommShift ℤ] {T : ℤ → C}
    (a : ∀ m n p : ℤ, m + n = p → (T p ≅ T m ⊗ T n)) (d e : ℕ) (K : C) :
    T (d + e : ℕ) ⊗ K⟦(2 * (d + e : ℕ) : ℤ)⟧ ≅ T e ⊗ (T d ⊗ K⟦(2 * d : ℤ)⟧)⟦(2 * e : ℤ)⟧ :=
  (a e d (d + e : ℕ) (by push_cast; ring) ⊗ᵢ (shiftFunctorAdd' C (2 * d : ℤ) (2 * e : ℤ)
    (2 * (d + e : ℕ) : ℤ) (by push_cast; ring)).app K) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (T e) (((tensorLeft (T d)).commShiftIso (2 * e : ℤ)).app _)

/-- `K(d)[2d] ⊗ L ≅ (K ⊗ L)(d)[2d]`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2.
Catalogue: nt-con-cap-product-morphism-from-the-action-of-p-on-m. -/
def twistTensor [∀ A : C, (tensorRight A).CommShift ℤ] (T : ℤ → C) (d : ℕ) (K L : C) :
    (T d ⊗ K⟦(2 * d : ℤ)⟧) ⊗ L ≅ T d ⊗ (K ⊗ L)⟦(2 * d : ℤ)⟧ :=
  α_ _ _ _ ≪≫ whiskerLeftIso (T d) (((tensorRight L).commShiftIso (2 * d : ℤ)).app K)

end Twist

end ComplementaryLemmas

open ComplementaryLemmas

namespace AlgebraicGeometry

/-- The compactly supported cohomology of `S`-schemes used in §7.4, valued in a monoidal category
`C = D(S)` with shift: `X ↦ h_!Q̄_X` for `h : X → S` separated and of finite type, the Tate twists
`Q̄(n)`, the Künneth isomorphisms `(X ×_S Y)_!Q̄ ≅ X_!Q̄ ⊗ Y_!Q̄`, and, for `u : X → Y` over `S`
smooth of relative dimension `d`, the push-forward `Q̄(d) ⊗ X_!Q̄[2d] → Y_!Q̄` of the trace
`u_!Q̄[2d](d) → Q̄`.

The traces respect composition and products with a third scheme, and the Künneth isomorphisms are
unital and associative. The trace of an affine line is an isomorphism: its cohomology is `Q̄(-1)` in
degree `2`. The cohomology of a disjoint union is the sum of those of its parts. Two things that
`X ↦ h_!Q̄_X` also has are not asked for: inverse images along proper maps, and the exact triangle
of an open subscheme and its closed complement. So the homology of degree `0` of schemes over an
algebraically closed field is an instance too, though it is not cohomology with compact supports.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.1.
Catalogue: nt-con-homology-complex-and-tate-module-of-a-smooth-commutative-gro. -/
structure CompactCohomology (S : Scheme.{u}) (C : Type w) [Category.{v} C] [MonoidalCategory C]
    [HasShift C ℤ] [∀ A : C, (tensorLeft A).CommShift ℤ]
    [∀ A : C, (tensorRight A).CommShift ℤ] where
  /-- `X ↦ h_!Q̄_X`; it has no meaning for `X` not separated or not of finite type. -/
  obj : Over S → C
  /-- The Tate twist `Q̄(n)`. -/
  tate : ℤ → C
  /-- The Künneth isomorphism `(X ×_S Y)_!Q̄ ≅ X_!Q̄ ⊗ Y_!Q̄`. -/
  kunneth (X Y : Over S) [IsSeparatedFiniteType X] [IsSeparatedFiniteType Y] :
    obj (X ⊗ Y) ≅ obj X ⊗ obj Y
  /-- The push-forward to `S` of the trace of `u`, smooth of relative dimension `d`. -/
  traceMap {X Y : Over S} [IsSeparatedFiniteType X] [IsSeparatedFiniteType Y] (u : X ⟶ Y) (d : ℕ)
    (hu : SmoothOfRelativeDimension d u.left) : tate d ⊗ (obj X)⟦(2 * d : ℤ)⟧ ⟶ obj Y
  /-- `h_!Q̄ ≅ Q̄` for `h` the identity of `S`. -/
  unitIso : obj (𝟙_ (Over S)) ≅ 𝟙_ C
  /-- `Q̄(0) ≅ Q̄`. -/
  tateZero : tate 0 ≅ 𝟙_ C
  /-- `Q̄(m + n) ≅ Q̄(m) ⊗ Q̄(n)`. -/
  tateAdd (m n p : ℤ) (h : m + n = p) : tate p ≅ tate m ⊗ tate n
  /-- The trace of the identity is the identity. -/
  traceMap_id (X : Over S) [IsSeparatedFiniteType X]
    (h : SmoothOfRelativeDimension 0 (𝟙 X : X ⟶ X).left) :
    traceMap (𝟙 X) 0 h = (zeroTwistIso tateZero (obj X)).hom
  /-- The trace of a composite is the composite of the traces. -/
  traceMap_comp {X Y Z : Over S} [IsSeparatedFiniteType X] [IsSeparatedFiniteType Y]
    [IsSeparatedFiniteType Z] (u : X ⟶ Y) (v : Y ⟶ Z) (d e : ℕ)
    (hu : SmoothOfRelativeDimension d u.left) (hv : SmoothOfRelativeDimension e v.left)
    (huv : SmoothOfRelativeDimension (d + e) (u ≫ v).left) :
    traceMap (u ≫ v) (d + e) huv = (twistTwice tateAdd d e (obj X)).hom ≫
      tate e ◁ (traceMap u d hu)⟦(2 * e : ℤ)⟧' ≫ traceMap v e hv
  /-- The trace of `u × Z` is the trace of `u`, tensored with `Z_!Q̄`. -/
  traceMap_whiskerRight {X Y : Over S} [IsSeparatedFiniteType X] [IsSeparatedFiniteType Y]
    (u : X ⟶ Y) (d : ℕ) (hu : SmoothOfRelativeDimension d u.left) (Z : Over S)
    [IsSeparatedFiniteType Z] (huZ : SmoothOfRelativeDimension d (u ▷ Z).left) :
    (twistTensor tate d (obj X) (obj Z)).hom ≫ tate d ◁ (kunneth X Z).inv⟦(2 * d : ℤ)⟧' ≫
      traceMap (u ▷ Z) d huZ = traceMap u d hu ▷ obj Z ≫ (kunneth Y Z).inv
  /-- The Künneth isomorphism of `S ×_S X ≅ X` is `Q̄ ⊗ X_!Q̄ ≅ X_!Q̄`. -/
  traceMap_leftUnitor (X : Over S) [IsSeparatedFiniteType X]
    (h : SmoothOfRelativeDimension 0 (λ_ X).hom.left) :
    traceMap (λ_ X).hom 0 h = (zeroTwistIso tateZero _).hom ≫ (kunneth (𝟙_ (Over S)) X).hom ≫
      unitIso.hom ▷ obj X ≫ (λ_ (obj X)).hom
  /-- The Künneth isomorphism of `X ×_S S ≅ X` is `X_!Q̄ ⊗ Q̄ ≅ X_!Q̄`. -/
  traceMap_rightUnitor (X : Over S) [IsSeparatedFiniteType X]
    (h : SmoothOfRelativeDimension 0 (ρ_ X).hom.left) :
    traceMap (ρ_ X).hom 0 h = (zeroTwistIso tateZero _).hom ≫ (kunneth X (𝟙_ (Over S))).hom ≫
      obj X ◁ unitIso.hom ≫ (ρ_ (obj X)).hom
  /-- The Künneth isomorphisms are associative. -/
  traceMap_associator (X Y Z : Over S) [IsSeparatedFiniteType X] [IsSeparatedFiniteType Y]
    [IsSeparatedFiniteType Z] (h : SmoothOfRelativeDimension 0 (α_ X Y Z).hom.left) :
    traceMap (α_ X Y Z).hom 0 h ≫ (kunneth X (Y ⊗ Z)).hom ≫ obj X ◁ (kunneth Y Z).hom =
      (zeroTwistIso tateZero _).hom ≫ (kunneth (X ⊗ Y) Z).hom ≫ (kunneth X Y).hom ▷ obj Z ≫
        (α_ (obj X) (obj Y) (obj Z)).hom
  /-- The trace of an affine line `p : L → Y` is an isomorphism. -/
  isIso_traceMap {L Y : Over S} [IsSeparatedFiniteType L] [IsSeparatedFiniteType Y] (p : L ⟶ Y)
    (e : L.left ≅ 𝔸(PUnit.{u + 1}; Y.left))
    (he : e.hom ≫ 𝔸(PUnit.{u + 1}; Y.left) ↘ Y.left = p.left)
    (hp : SmoothOfRelativeDimension 1 p.left) : IsIso (traceMap p 1 hp)
  /-- The cohomology of a disjoint union is the sum of those of its parts. -/
  nonempty_isColimit {X Y Z : Over S} [IsSeparatedFiniteType X] [IsSeparatedFiniteType Y]
    [IsSeparatedFiniteType Z] (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsColimit (BinaryCofan.mk i j))
    (hi : SmoothOfRelativeDimension 0 i.left) (hj : SmoothOfRelativeDimension 0 j.left) :
    Nonempty (IsColimit (BinaryCofan.mk (traceMap i 0 hi) (traceMap j 0 hj)))

namespace CompactCohomology

variable {S : Scheme.{u}} {C : Type w} [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ]
  [∀ A : C, (tensorLeft A).CommShift ℤ] [∀ A : C, (tensorRight A).CommShift ℤ]
  (H : CompactCohomology S C)

/-- The homology complex `P♮ = g_!Q̄[2d](d) = Q̄(d) ⊗ g_!Q̄[2d]` of `g : P → S`, smooth of
relative dimension `d`; its `H^{-i}` has fibre `H_c^{2d-i}(P_s)(d) = H_i(P_s)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.1.
Catalogue: nt-con-homology-complex-and-tate-module-of-a-smooth-commutative-gro. -/
abbrev homologyComplex (P : Over S) (d : ℕ) : C :=
  H.tate d ⊗ (H.obj P)⟦(2 * d : ℤ)⟧

/-- The cap product `P♮ ⊗ f_!Q̄ → f_!Q̄` of an action `act : P ×_S M → M` (smooth of relative
dimension `d`): `Q̄(d) ⊗ g_!Q̄[2d] ⊗ f_!Q̄ ≅ Q̄(d) ⊗ (P ×_S M)_!Q̄[2d]` by Künneth, then `f_!` of
the trace `act_!Q̄[2d](d) → Q̄`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2.
Catalogue: nt-con-cap-product-morphism-from-the-action-of-p-on-m. -/
def capProduct {P M : Over S} [IsSeparatedFiniteType P] [IsSeparatedFiniteType M] (d : ℕ)
    (act : P ⊗ M ⟶ M) (hact : SmoothOfRelativeDimension d act.left) :
    H.homologyComplex P d ⊗ H.obj M ⟶ H.obj M :=
  (twistTensor H.tate d (H.obj P) (H.obj M)).hom ≫
    H.tate d ◁ (H.kunneth P M).inv⟦(2 * d : ℤ)⟧' ≫ H.traceMap act d hact

/-- The Pontryagin product `P♮ ⊗ P♮ → P♮`: the cap product of the multiplication `P ×_S P → P`
(the case `f = g`), twisted by `[2d](d)`; it induces `H^{-i} ⊗ H^{-j} → H^{-i-j}` on `H^*(P♮)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.3.
Catalogue: nt-con-graded-algebra-structure-on-the-homology-of-p-identification. -/
def pontryaginProduct [BraidedCategory C] (P : Over S) [IsSeparatedFiniteType P] [MonObj P] (d : ℕ)
    (hmul : SmoothOfRelativeDimension d (MonObj.mul : P ⊗ P ⟶ P).left) :
    H.homologyComplex P d ⊗ H.homologyComplex P d ⟶ H.homologyComplex P d :=
  (α_ (H.homologyComplex P d) (H.tate d) ((H.obj P)⟦(2 * d : ℤ)⟧)).inv ≫
    (β_ (H.homologyComplex P d) (H.tate d)).hom ▷ _ ≫ (α_ _ _ _).hom ≫ H.tate d ◁
    (((tensorLeft (H.homologyComplex P d)).commShiftIso (2 * d : ℤ)).hom.app (H.obj P) ≫
      (shiftFunctor C (2 * d : ℤ)).map (H.capProduct d MonObj.mul hmul))

/-- The cap product along `φ : E → P♮`: for `S` strictly henselian with closed point `s` and
`σ : S → Spec k̄`, `E = σ^*(P_s)♮ = ⊕ᵢ ∧ⁱ T_Q̄(P_s)[i]` and `φ` the adjunction map, this is the
action `E ⊗ f_!Q̄ → f_!Q̄` of the graded algebra `P_{P,s}` on `f_!Q̄`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.6.1, unnumbered.
Catalogue: nt-con-graded-action-of-the-tate-algebra-of-p-on-perverse-cohomolog. -/
def henselianCapProduct {P M : Over S} [IsSeparatedFiniteType P] [IsSeparatedFiniteType M] (d : ℕ)
    (act : P ⊗ M ⟶ M) (hact : SmoothOfRelativeDimension d act.left) {E : C}
    (φ : E ⟶ H.homologyComplex P d) : E ⊗ H.obj M ⟶ H.obj M :=
  φ ▷ H.obj M ≫ H.capProduct d act hact

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C]

/-- The Tate module sheaf `T_Q̄(P) = H^{-1}(P♮)` for the standard t-structure `t` on `D(S)`;
its fibre at a geometric point `s` is `T_Q̄(P_s)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.1.
Catalogue: nt-con-homology-complex-and-tate-module-of-a-smooth-commutative-gro. -/
def tateModule (t : Triangulated.TStructure C) (P : Over S) (d : ℕ) : t.heart.FullSubcategory :=
  (t.homology (-1)).obj (H.homologyComplex P d)

end CompactCohomology

open Polynomial in
/-- Lieberman's projector `eᵢ = ∏_{j ≠ i, j ≤ 2d} ([N]_* − N^j)/(N^i − N^j)` in a `ℚ`-algebra
(`End(P♮)`, `x = [N]_*`): the Lagrange polynomial at the nodes `N^0, …, N^{2d}`. It projects
onto the summand `∧ⁱ T_Q̄(P)[i]` of `P♮`, on which `[N]_*` is `N^i`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.4.
Catalogue: nt-con-lieberman-decomposition-of-the-homology-complex-of-p. -/
def GroupScheme.liebermanProjector {A : Type*} [Ring A] [Algebra ℚ A] (x : A) (N : ℚ)
    (d i : ℕ) : A :=
  aeval x (Lagrange.basis (Finset.range (2 * d + 1)) (fun j => N ^ j) i)

end AlgebraicGeometry

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [∀ A : C, (tensorLeft A).CommShift ℤ] (t : TStructure C)

/-- The cap product `ᵖH^0(T ⊗ ᵖH^n K) → ᵖH^{n-1} K` of `ψ : T ⊗ K → K[-1]` (for `K = f_!Q̄`, the
cap product with `T_Q̄(P)[1] ⊂ P♮`): `ᵖH^n` of `T ⊗ ᵖτ≤n K → T ⊗ K → K[-1]`, through
`ᵖH^n(T ⊗ ᵖτ≤n K) ≅ ᵖH^0(T ⊗ ᵖH^n K)`; `ᵖH^n K = ᵖτ≥0 ᵖτ≤0 (K[n])`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.6.
Catalogue: nt-con-cap-product-of-the-tate-module-with-perverse-cohomology-shea. -/
def capHomology {T K : C} (ψ : T ⊗ K ⟶ K⟦(-1 : ℤ)⟧) (n : ℤ)
    [IsIso ((t.truncGELE 0 0).map (T ◁ (t.truncGEπ 0).app ((t.truncLE 0).obj (K⟦n⟧))))] :
    (t.truncGELE 0 0).obj (T ⊗ (t.truncGELE 0 0).obj (K⟦n⟧)) ⟶
      (t.truncGELE 0 0).obj (K⟦n - 1⟧) :=
  inv ((t.truncGELE 0 0).map (T ◁ (t.truncGEπ 0).app ((t.truncLE 0).obj (K⟦n⟧)))) ≫
    (t.truncGELE 0 0).map (T ◁ (t.truncLEι 0).app (K⟦n⟧) ≫
      ((tensorLeft T).commShiftIso n).hom.app K ≫ ψ⟦n⟧' ≫
        (shiftFunctorAdd' C (-1) n (n - 1) (by lia)).inv.app K)

end CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Pseudofunctor.SupportDecomposition

variable {D : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w}} {S : Scheme.{u}}
  [Preadditive (D.obj ⟨op S⟩)] [HasZeroObject (D.obj ⟨op S⟩)] [HasShift (D.obj ⟨op S⟩) ℤ]
  [∀ n : ℤ, (shiftFunctor (D.obj ⟨op S⟩) n).Additive] [Pretriangulated (D.obj ⟨op S⟩)]
  [IsTriangulated (D.obj ⟨op S⟩)] {t : Triangulated.TStructure (D.obj ⟨op S⟩)}
  {K : D.obj ⟨op S⟩} (A : D.SupportDecomposition t K)

/-- The diagonal component `ᵖH^0(T ⊗ K^n_α) → K^{n-1}_α` of a cap product
`c : ᵖH^0(T ⊗ ᵖH^n K) → ᵖH^{n-1} K` for the decomposition by support `ᵖH^n K ≅ ⊕_α K^n_α`; the
off-diagonal components (to `K^{n-1}_β`, `β ≠ α`) need not vanish.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.7.
Catalogue: nt-con-diagonal-component-of-the-cap-product-with-respect-to-the-de. -/
def diagonalCapProduct [MonoidalCategory (D.obj ⟨op S⟩)] (T : D.obj ⟨op S⟩) {n : ℤ}
    (c : (t.truncGELE 0 0).obj (T ⊗ ((t.homology n).obj K).obj) ⟶
      ((t.homology (n - 1)).obj K).obj) (α : A.ι) :
    (t.truncGELE 0 0).obj (T ⊗ (A.piece α n).obj) ⟶ (A.piece α (n - 1)).obj :=
  (t.truncGELE 0 0).map (T ◁ t.heart.ι.map ((A.bicone n).ι α ≫ (A.ptIso n).hom)) ≫ c ≫
    t.heart.ι.map ((A.ptIso (n - 1)).inv ≫ (A.bicone (n - 1)).π α)

end CategoryTheory.Pseudofunctor.SupportDecomposition

namespace ComplementaryLemmas

section LocalSystem

variable {k : Type u} [Field k] [Fintype k] {E : Type w} [Field E] [CharZero E] [IsAlgClosed E]
  (H : FrobeniusCohomology.{v₁, u₁} k E) {V : Scheme.{u}} (s : V ⟶ Spec (.of k))

/-- `L ∈ D(V)` is a local system: it has a dual for the tensor product, and its stalk `x^*L` at
every point `x : Spec F → V` over `k`, for `F` a finite field, lies in degree `0`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.8.
Catalogue: nt-con-local-devissage-and-weight-computation-on-a-dense-open-of-z. -/
def IsLocalSystem (L : H.formalism.Fiber V) : Prop :=
  Nonempty (HasRightDual L) ∧
    ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F] (x : Spec (.of F) ⟶ V),
      x ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k F)) → ∀ i : ℤ, i ≠ 0 →
        Subsingleton (H.pullbackCohomology F (𝟙 _) x L i).V

/-- `K ∈ D(V)` is pointwise pure of weight `w`: at every point `x : Spec F → V` over `k`, for `F` a
finite field, the eigenvalues of the geometric Frobenius on `H^i(x^*K)` are Weil numbers of weight
`w + i` relative to `|F|`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.8.
Catalogue: nt-con-local-devissage-and-weight-computation-on-a-dense-open-of-z. -/
def IsPointwisePure (w : ℤ) (K : H.formalism.Fiber V) : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F] (x : Spec (.of F) ⟶ V),
    x ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k F)) → ∀ (i : ℤ) (α : E),
      Module.End.HasEigenvalue ((H.pullbackCohomology F (𝟙 _) x K i).frobenius :
        Module.End E (H.pullbackCohomology F (𝟙 _) x K i).V) α →
          IsWeilNumber (Fintype.card F) (w + i) α

end LocalSystem

/-- The locally closed subset `U ∩ Z` of `S`, for `U` open and `Z` closed, with its reduced scheme
structure, as a scheme over `S`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.8.
Catalogue: nt-con-local-devissage-and-weight-computation-on-a-dense-open-of-z. -/
def reducedStratum {S : Scheme.{u}} (U : S.Opens) (Z : Set S) : Over S :=
  Over.mk ((Scheme.IdealSheafData.vanishingIdeal (.closure (U.ι ⁻¹' Z))).subschemeι ≫ U.ι)

/-- The `ℓ`-adic Tate module of a commutative group scheme `P` over `V` is a local system, pure of
weight `w`: the torsion sheaves `P[ℓⁿ]` form a lisse `ℓ`-adic sheaf, and at every point
`x : Spec F → V`, for `F` a finite field, the Galois representation `V_ℓ(P_x)` is pure of weight
`w`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.8.
Catalogue: nt-con-local-devissage-and-weight-computation-on-a-dense-open-of-z. -/
def HasPureTateModule {V : Scheme.{u}} (P : CommGrp (Over V)) (ℓ : ℕ) [Fact ℓ.Prime] (w : ℤ) :
    Prop :=
  Scheme.IsLisseEllAdic V ℓ (Scheme.ellAdicTateModule P ℓ) ∧
    ∀ (F : Type u) [Field F] [Fintype F] (x : Spec (.of F) ⟶ V),
      ∃ _ : FiniteDimensional ℚ_[ℓ]
          (GroupScheme.rationalTateModule ((Over.pullback x).mapCommGrp.obj P).X ℓ),
        (GroupScheme.rationalTateModuleGaloisRep
          ((Over.pullback x).mapCommGrp.obj P).X ℓ).IsPureOfWeight w

/-- A dévissage of a commutative group scheme `P` over `V`: after a finite radicial surjective base
change `V' → V`, an exact sequence `1 → R → P → A → 1` with `A` an abelian scheme and `R` a smooth
affine commutative group scheme with connected fibres, whose Tate module is a local system, pure of
weight `-2`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.8.
Catalogue: nt-con-local-devissage-and-weight-computation-on-a-dense-open-of-z. -/
structure GroupDevissage {V : Scheme.{u}} (P : CommGrp (Over V)) (ℓ : ℕ) [Fact ℓ.Prime] where
  /-- The scheme `V'`. -/
  cover : Scheme.{u}
  /-- The base change `V' → V`. -/
  toBase : cover ⟶ V
  isFinite_toBase : IsFinite toBase
  universallyInjective_toBase : UniversallyInjective toBase
  surjective_toBase : Surjective toBase
  /-- The affine part `R`. -/
  affinePart : CommGrp (Over cover)
  /-- The abelian part `A`. -/
  abelianPart : CommGrp (Over cover)
  /-- `R → P`. -/
  incl : affinePart.X ⟶ ((Over.pullback toBase).mapCommGrp.obj P).X
  /-- `P → A`. -/
  proj : ((Over.pullback toBase).mapCommGrp.obj P).X ⟶ abelianPart.X
  [isMonHom_incl : IsMonHom incl]
  [isMonHom_proj : IsMonHom proj]
  /-- `1 → R → P → A → 1` is exact. -/
  isExtension : GroupScheme.IsExtension incl proj
  isAffineHom_affinePart : IsAffineHom affinePart.X.hom
  smooth_affinePart : Smooth affinePart.X.hom
  geometricallyConnected_affinePart : GeometricallyConnected affinePart.X.hom
  isAbelianScheme_abelianPart : IsAbelianScheme abelianPart.X
  /-- `T_ℓ(R)` is a local system, pure of weight `-2`. -/
  hasPureTateModule_affinePart : HasPureTateModule affinePart ℓ (-2)

end ComplementaryLemmas

namespace CategoryTheory.Pseudofunctor.SupportDecomposition

variable {k : Type u} [Field k] [Fintype k] {E : Type w} [Field E] [CharZero E] [IsAlgClosed E]
  {H : FrobeniusCohomology.{v₁, u₁} k E} {S : Scheme.{u}}
  [Preadditive (H.formalism.sheaves.obj ⟨op S⟩)] [HasZeroObject (H.formalism.sheaves.obj ⟨op S⟩)]
  [HasShift (H.formalism.sheaves.obj ⟨op S⟩) ℤ]
  [∀ n : ℤ, (shiftFunctor (H.formalism.sheaves.obj ⟨op S⟩) n).Additive]
  [Pretriangulated (H.formalism.sheaves.obj ⟨op S⟩)]
  [IsTriangulated (H.formalism.sheaves.obj ⟨op S⟩)]
  {t : Triangulated.TStructure (H.formalism.sheaves.obj ⟨op S⟩)}
  {K : H.formalism.sheaves.obj ⟨op S⟩} (A : H.formalism.sheaves.SupportDecomposition t K)

/-- For a support `Z_α` of `K = f_*Q̄`, an open `U_α ⊆ S` such that `V_α = U_α ∩ Z_α` is dense in
`Z_α` and
* each `K^n_α` is on `V_α` of the form `𝒦[dim V_α]` for a local system `𝒦`, and pure of weight `n`;
* `P` has on `V_α` a dévissage `1 → R_α → P → A_α → 1` (after a finite radicial base change) such
  that the Tate module of `R_α` is a local system, pure of weight `-2`. That of the abelian scheme
  `A_α` is then one of weight `-1`, which is not recorded;
* `V_α ∩ Z_β = ∅` unless `Z_α ⊆ Z_β`.

Here `S` is of finite type over the finite field `k`, which is so large that the `Z_α` and `K^n_α`
are defined over it, and `ℓ` is a prime invertible in `k`. The weight `n` is that of the complex
`K^n_α`, so the local system `𝒦` has weight `n - dim V_α`; the source writes `n` for it.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.8.
Catalogue: nt-con-local-devissage-and-weight-computation-on-a-dense-open-of-z. -/
structure DevissageOpen (s : S ⟶ Spec (.of k)) (P : CommGrp (Over S)) (ℓ : ℕ) [Fact ℓ.Prime]
    (α : A.ι) where
  /-- The open `U_α ⊆ S`, with `V_α = U_α ∩ Z_α`. -/
  U : S.Opens
  /-- `V_α` is dense in `Z_α`. -/
  subset_closure : A.supp α ⊆ closure ((U : Set S) ∩ A.supp α)
  /-- `V_α` meets a support `Z_β` only if `Z_α ⊆ Z_β`. -/
  supp_subset (β : A.ι) : ((U : Set S) ∩ A.supp α ∩ A.supp β).Nonempty → A.supp α ⊆ A.supp β
  /-- The dimension of `V_α`. -/
  dim : ℕ
  topologicalKrullDim_eq : topologicalKrullDim (reducedStratum U (A.supp α)).left = dim
  /-- `K^n_α[-dim V_α]` is a local system on `V_α`. -/
  isLocalSystem (n : ℤ) : IsLocalSystem H ((reducedStratum U (A.supp α)).hom ≫ s)
    ((H.formalism.inverseImage (reducedStratum U (A.supp α)).hom).obj
      ((A.piece α n).obj⟦(-dim : ℤ)⟧))
  /-- `K^n_α` is pure of weight `n` on `V_α`. -/
  isPointwisePure (n : ℤ) : IsPointwisePure H ((reducedStratum U (A.supp α)).hom ≫ s) n
    ((H.formalism.inverseImage (reducedStratum U (A.supp α)).hom).obj (A.piece α n).obj)
  /-- The dévissage of `P` on `V_α`. -/
  devissage : GroupDevissage
    ((Over.pullback (reducedStratum U (A.supp α)).hom).mapCommGrp.obj P) ℓ

end CategoryTheory.Pseudofunctor.SupportDecomposition

namespace CategoryTheory

variable {DU DV : Type*} [Category* DU] [Category* DV] [MonoidalCategory DU] [MonoidalCategory DV]

/-- For a closed immersion `i : V → U` (`i^* i_* ≅ 𝟭`) and the projection formula
`T ⊗ i_*L ≅ i_*(i^*T ⊗ L)`, the map `i^*T ⊗ L → L'` obtained by applying `i^*` to
`c : T ⊗ i_*L → i_*L'` (for `c` the diagonal cap product on `U_α`, `L = K^n_α`).
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.9.
Catalogue: nt-con-restriction-of-the-diagonal-cap-product-map-to-v-via-the-pro. -/
def projectionFormulaRestriction (iUpperStar : DU ⥤ DV) (iLowerStar : DV ⥤ DU)
    (counit : iLowerStar ⋙ iUpperStar ≅ 𝟭 DV) {T : DU} {L L' : DV}
    (proj : T ⊗ iLowerStar.obj L ≅ iLowerStar.obj (iUpperStar.obj T ⊗ L))
    (c : T ⊗ iLowerStar.obj L ⟶ iLowerStar.obj L') : iUpperStar.obj T ⊗ L ⟶ L' :=
  counit.inv.app _ ≫ iUpperStar.map (proj.inv ≫ c) ≫ counit.hom.app L'

end CategoryTheory
