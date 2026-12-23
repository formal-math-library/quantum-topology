import Canon.AlgebraicGeometry.FundamentalGroup.PartialFrobenius
import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic
import Canon.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace AlgebraicGeometry

open Scheme

variable {S : Scheme.{u}}

/-- An fppf group scheme over `S`: a group scheme `G ⟶ S` whose structure morphism is fppf
(faithfully flat and locally of finite presentation).
Original citation: Poonen (2017), Rational points on varieties, p. 120.
See more: Stacks Project, Tag 022S.
Catalogue: nt-def-fppf-group-scheme. -/
def GroupScheme.IsFppf (G : Over S) [GrpObj G] : Prop :=
  Fppf G.hom

/-- Base extension of group schemes along `f : S' ⟶ S`: `G ↦ G_{S'} = G ×_S S'`, with the group
law base changed (`Over.pullback f` preserves finite products).
Original citation: Poonen (2017), Rational points on varieties.
See more: Stacks Project, Lemma 39.4.2 and Examples 39.5.1-39.5.4; Ciappara–Williamson, Lectures on
the geometry and modular representation theory of algebraic groups, arXiv:2004.14791, 1.3; Bhatt,
Abelian varieties, Remark 1.3.3.
Catalogue: nt-not-base-extension-notation-for-group-schemes. -/
noncomputable def GroupScheme.baseChange {S' : Scheme.{u}} (f : S' ⟶ S) :
    Grp (Over S) ⥤ Grp (Over S') :=
  (Over.pullback f).mapGrp

/-- The group scheme `G_S` over `S` of a group scheme `G` over `ℤ` (e.g. `𝔾_{a,S}`, `SL_{n,S}`):
base extension along the unique morphism `S ⟶ Spec ℤ`.
Original citation: Poonen (2017), Rational points on varieties.
See more: Stacks Project, Lemma 39.4.2 and Examples 39.5.1-39.5.4; Ciappara–Williamson, Lectures on
the geometry and modular representation theory of algebraic groups, arXiv:2004.14791, 1.3; Bhatt,
Abelian varieties, Remark 1.3.3.
Catalogue: nt-not-base-extension-notation-for-group-schemes. -/
noncomputable def GroupScheme.baseChangeFromZ (S : Scheme.{u}) :
    Grp (Over (Spec (.of (ULift.{u} ℤ)))) ⥤ Grp (Over S) :=
  GroupScheme.baseChange (specULiftZIsTerminal.from S)

/-- The group sheaf `h_G : T ↦ G(T) = Hom_S(T, G)` of a group scheme `G` over `S` on the big fppf
site of `S` (a sheaf because the fppf topology is subcanonical); one often writes `G` for it.
Original citation: Poonen (2017), Rational points on varieties, Remark 6.3.20.
See more: Stacks Project, Tag 0497; Edixhoven–van der Geer–Moonen, Abelian Varieties.
Catalogue: nt-not-writing-g-for-the-sheaf-h-g. -/
noncomputable def GroupScheme.sheaf (G : Over S) [GrpObj G] :
    Sheaf (Scheme.fppfTopology.over S) GrpCat.{u} :=
  ⟨yonedaGrpObj G, Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat.{u})
    ((isSheaf_iff_isSheaf_of_type _ _).2
      (have := (yonedaGrpObjRepresentableBy G).isRepresentable
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _))⟩

/-- The functor `G ↦ h_G`, `f ↦ h_f` from group schemes over `S` to sheaves of groups on the big
fppf site of `S` (on morphisms, `h_f : h_G(T) ⟶ h_H(T)` is `x ↦ f ∘ x`; this is Mathlib's
`yonedaGrp`).
Original citation: Poonen (2017), Rational points on varieties, Remark 6.3.20.
See more: Stacks Project, Section 39.11 and Lemma 35.13.7; Edixhoven–van der Geer–Moonen, Abelian
Varieties, (11.31).
Catalogue: nt-not-writing-g-for-the-sheaf-h-g. -/
noncomputable def GroupScheme.sheafFunctor :
    Grp (Over S) ⥤ Sheaf (Scheme.fppfTopology.over S) GrpCat.{u} where
  obj G := GroupScheme.sheaf G.X
  map f := ⟨yonedaGrp.map f⟩
  map_id G := Sheaf.hom_ext (yonedaGrp.map_id G)
  map_comp f g := Sheaf.hom_ext (yonedaGrp.map_comp f g)

/-- The absolute Frobenius `F_{G₀}` of a group scheme `G₀` over `𝔽_p`, an endomorphism over
`Spec 𝔽_p` (the Frobenius of `𝔽_p` is the identity): identity on spaces, `s ↦ s^p` on sections.
Original citation: Poonen (2017), Rational points on varieties, p. 119-120.
See more: Stacks Project, Definitions 33.36.1 and 33.36.4; Ciappara–Williamson, Lectures on the
geometry and modular representation theory of algebraic groups, arXiv:2004.14791; Edixhoven–van der
Geer–Moonen, Abelian Varieties.
Catalogue: nt-def-frobenius-endomorphism-4. -/
noncomputable def GroupScheme.frobeniusFp (p : ℕ) [Fact p.Prime]
    (G : Grp (Over (Spec (.of (ULift.{u} (ZMod p)))))) : G.X ⟶ G.X :=
  Over.homMk (G.X.left.absoluteFrobenius p (by
      have h : ((p : ℕ) : ULift.{u} (ZMod p)) = 0 := congrArg ULift.up (ZMod.natCast_self p)
      rw [← map_natCast G.X.hom.appTop.hom p, ← map_natCast (ΓSpecIso _).inv.hom p]
      exact (congrArg (fun x => G.X.hom.appTop.hom ((ΓSpecIso _).inv.hom x)) h).trans
        ((congrArg _ (map_zero _)).trans (map_zero _))))
    (ext_of_isAffine ((cancel_epi (ΓSpecIso _).inv).1 (CommRingCat.hom_ext
      (RingHom.ext fun x => by
        have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
        obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective x.down
        have hx : x = ((n : ℕ) : ULift.{u} (ZMod p)) := congrArg ULift.up hn.symm
        rw [hx, map_natCast, map_natCast]))))

/-- The Frobenius endomorphism `F_G = F_{G₀} × 1` of `G = G₀ ×_{𝔽_p} S`, the base change of a group
scheme `G₀` over `𝔽_p` to an `𝔽_p`-scheme `s : S ⟶ Spec 𝔽_p`: the relative Frobenius
`F_{G/S} : G ⟶ G^{(p)}` composed with `G^{(p)} ≅ G`.
Original citation: Poonen (2017), Rational points on varieties, p. 119-120.
See more: Stacks Project, Definitions 33.36.1 and 33.36.4; Ciappara–Williamson, Lectures on the
geometry and modular representation theory of algebraic groups, arXiv:2004.14791; Edixhoven–van der
Geer–Moonen, Abelian Varieties.
Catalogue: nt-def-frobenius-endomorphism-4. -/
noncomputable def GroupScheme.frobeniusEndomorphism (p : ℕ) [Fact p.Prime]
    (s : S ⟶ Spec (.of (ULift.{u} (ZMod p)))) (G : Grp (Over (Spec (.of (ULift.{u} (ZMod p)))))) :
    ((GroupScheme.baseChange s).obj G).X ⟶ ((GroupScheme.baseChange s).obj G).X :=
  (Over.pullback s).map (GroupScheme.frobeniusFp p G)

/-- The group scheme `α_p` over a field `k` of characteristic `p`: the kernel of Frobenius
`t ↦ t^p` on `𝔾_a`, i.e. `Spec k[t]/(t^p)` with `t` primitive; `α_p(R) = {r ∈ R | r^p = 0}` under
addition. It is `α_{p^m}` for `m = 1`.
Original citation: Poonen (2017), Rational points on varieties, Example 5.1.14.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, §2.3; Edixhoven–van
der Geer–Moonen, Abelian Varieties.
Original citation: Milne (2008), Abelian Varieties, Remark 7.4.
See more: Edixhoven–van der Geer–Moonen, Abelian Varieties (preliminary version), (3.8) Examples, item
4; Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291.
Catalogue: nt-def-the-group-scheme-p. -/
noncomputable def GroupScheme.alphaP (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    CommGrp (Over (Spec (.of k))) :=
  GroupScheme.alpha (Spec (.of k)) p 1 (by
    rw [← map_natCast (ΓSpecIso (.of k)).inv.hom p]
    exact (congrArg _ (CharP.cast_eq_zero k p)).trans (map_zero _))

/-- A homomorphism `f : B ⟶ C` is (fppf-)surjective if for every `S`-scheme `T` and `c ∈ C(T)`
there are an fppf morphism `T' ⟶ T` and `b ∈ B(T')` with `c|_{T'} = f(b)`.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.1.18.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Definition 2.8.1.
Catalogue: nt-def-fppf-surjective-homomorphism-of-group-schemes. -/
def GroupScheme.IsFppfSurjective {B C : Over S} (f : B ⟶ C) : Prop :=
  ∀ (T : Over S) (c : T ⟶ C), ∃ (T' : Over S) (g : T' ⟶ T) (b : T' ⟶ B),
    Fppf g.left ∧ g ≫ c = b ≫ f

/-- `A --f--> B --g--> C` is exact at `B`: `g ∘ f` is trivial and the induced homomorphism
`A ⟶ ker g` is fppf-surjective.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.1.18.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Definition 2.8.1;
Edixhoven–van der Geer–Moonen, Abelian Varieties.
Catalogue: nt-def-exact-sequence-of-group-schemes. -/
def GroupScheme.ExactAt {A B C : Over S} [GrpObj A] [GrpObj B] [GrpObj C] (f : A ⟶ B) (g : B ⟶ C)
    [IsMonHom f] [IsMonHom g] : Prop :=
  ∃ h : f ≫ g = 1, GroupScheme.IsFppfSurjective
    (pullback.lift f (toUnit A) (h.trans Hom.one_def) : A ⟶ GrpObj.ker g)

/-- `i : A ⟶ B`, `q : B ⟶ C` exhibit `B` as an extension of `C` by `A`, and `C` as the quotient
`B/A`: `i` identifies `A` with the kernel of `q` and `q` is fppf-surjective, so
`1 → A → B → C → 1` is exact.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.1.18.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Definition 2.8.1.
Catalogue: nt-def-quotient-group-scheme-extension-of-group-schemes. -/
structure GroupScheme.IsExtension {A B C : Over S} [GrpObj A] [GrpObj B] [GrpObj C] (i : A ⟶ B)
    (q : B ⟶ C) [IsMonHom i] [IsMonHom q] : Prop where
  comp_eq_one : i ≫ q = 1
  isIso_lift : IsIso (pullback.lift i (toUnit A) (comp_eq_one.trans Hom.one_def) :
    A ⟶ GrpObj.ker q)
  surjective : GroupScheme.IsFppfSurjective q

/-- `q : B ⟶ C` is a cokernel of `f : A ⟶ B`: `C` is an fppf group scheme and
`A → B → C → 1` is exact.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.1.18.
See more: Edixhoven–van der Geer–Moonen, Abelian Varieties.
Catalogue: nt-def-cokernel-of-a-group-scheme-homomorphism. -/
structure GroupScheme.IsCokernel {A B C : Over S} [GrpObj A] [GrpObj B] [GrpObj C] (f : A ⟶ B)
    (q : B ⟶ C) [IsMonHom f] [IsMonHom q] : Prop where
  isFppf : GroupScheme.IsFppf C
  exactAt : GroupScheme.ExactAt f q
  surjective : GroupScheme.IsFppfSurjective q

end AlgebraicGeometry
