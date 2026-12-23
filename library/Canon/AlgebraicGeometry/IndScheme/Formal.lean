import Canon.AlgebraicGeometry.IndScheme.Basic
import Canon.AlgebraicGeometry.Prestack.FormalCompletion
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.RingTheory.LocalRing.Defs

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

namespace FormalAffineScheme

variable {R : Type u} [CommRing R] {m : ℕ}

/-- The formal affine scheme `Y = colim_n Spec Rₙ` presented by `f : Fin m → R`,
`Rₙ = R ⊗_{e[t₁,…,tₘ]} e[t₁,…,tₘ]/(t₁ⁿ,…,tₘⁿ)` (`tᵢ ↦ fᵢ`), as a prestack over `Spec R`: the colimit
in prestacks over `Spec R` of the exhaustion `Yₙ → Spec R`. `(overSpec f).left` is `Y` and
`(overSpec f).hom` is `i∞ : Y → Spec R`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.1, display (7.1).
Contrast (a wider notion, not realised here): Beilinson–Drinfeld §7.12.17 call any ind-scheme
`lim→ Spec R_α` with surjective nilpotent-kernel transitions a formal affine scheme.
Catalogue: rt-def-formal-affine-scheme. -/
noncomputable def overSpec (f : Fin m → R) :
    Over (Scheme.affinePoints.obj (Spec (CommRingCat.of R))) :=
  colimit (exhaustion f ⋙ Over.post Scheme.affinePoints)

end FormalAffineScheme

/-- A prestack `Y` is a formal affine scheme if `Y ≅ colim_n Spec Rₙ` for a commutative ring `R`
and finitely many `f₁, …, fₘ ∈ R`, with `Rₙ = R ⧸ (f₁ⁿ, …, fₘⁿ)`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §7.1, display (7.1).
Contrast (a wider notion, not realised here): Beilinson–Drinfeld §7.12.17 call any ind-scheme
`lim→ Spec R_α` with surjective nilpotent-kernel transitions a formal affine scheme.
Catalogue: rt-def-formal-affine-scheme. -/
def IsFormalAffineScheme (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (R : CommRingCat.{u}) (m : ℕ) (f : Fin m → R),
    Nonempty (Y ≅ (FormalAffineScheme.overSpec f).left)

/-- A formal scheme is an ind-scheme `Y` such that `Y_red` is a scheme: some reduced scheme `Z`
maps to `Y` bijectively on `S`-points for every reduced affine scheme `S`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.1, unnumbered.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Example 0.3.8.
Catalogue: rt-def-formal-scheme. -/
def IsFormalScheme (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  IsIndScheme Y ∧ ∃ (Z : Scheme.{u}) (_ : IsReduced Z) (z : Scheme.affinePoints.obj Z ⟶ Y),
    ∀ S : AffineScheme.{u}, IsReduced S.obj → Function.Bijective (z.app (op S))

/-- An ℵ₀-formal scheme is a formal scheme with a presentation `Y = colim_i Yᵢ` over a countable
index category by quasi-compact schemes `Yᵢ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.1, unnumbered.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Example 0.3.8.
Catalogue: rt-def-formal-scheme. -/
def IsAleph0FormalScheme (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  IsFormalScheme Y ∧ ∃ P : IndPresentation Scheme.affinePoints Y,
    Countable P.I ∧ ∀ i, CompactSpace (P.X.obj i)

/-- An affine formal scheme is an ind-affine formal scheme (for formal schemes "affine" is used
instead of "ind-affine").
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.1, unnumbered.
Catalogue: rt-def-affine-formal-scheme. -/
def IsAffineFormalScheme (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  IsFormalScheme Y ∧ IsIndAffine Y

namespace AffineScheme

variable {Y' Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}

/-- The `n`-th infinitesimal neighbourhood of `f : Y' → Y` (for `f` the unit `1 : pt → H` of a
group prestack, `H^(n)`): the sub-prestack of `Y` of the `y ∈ Y(S)` for which some ideal
`J ⊆ Γ(S, O_S)` with `J^{n+1} = 0` has `y|_T ∈ Y'(T)` for every affine `g : T → S` with
`g^*(J) = 0`, i.e. `y` restricted to `V(J)` lies in `Y'`. `n = 0` gives the image of `f`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§20.4, unnumbered.
Catalogue: rt-def-infinitesimal-neighborhood-identity. -/
def infinitesimalNeighborhood (f : Y' ⟶ Y) (n : ℕ) : Subfunctor Y where
  obj S := {y | ∃ J : Ideal (AffineScheme.Γ.obj S), J ^ (n + 1) = ⊥ ∧
    ∀ ⦃T : AffineScheme.{u}⦄ (g : T ⟶ S.unop), J.map (AffineScheme.Γ.map g.op).hom = ⊥ →
      Y.map g.op y ∈ Set.range (f.app (op T))}
  map {S S'} i y := by
    rintro ⟨J, hJ, hy⟩
    refine Exists.intro (J.map (AffineScheme.Γ.map i).hom) (And.intro ?_ fun T g hg => ?_)
    · rw [← Ideal.map_pow, hJ, Ideal.map_bot]
    · have := hy (g ≫ i.unop) (by
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp, CommRingCat.hom_comp,
          ← Ideal.map_map])
      rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this

/-- The first infinitesimal neighbourhood of `f : Y' → Y`; for the unit `1 : pt → G` of a group
ind-scheme with Lie algebra `𝔤` this is `G(1) = Spf(k ⊕ ε·𝔤*)`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§22.1, p. 137, unnumbered.
Catalogue: rt-def-first-infinitesimal-neighborhood. -/
abbrev firstInfinitesimalNeighborhood (f : Y' ⟶ Y) : Subfunctor Y :=
  infinitesimalNeighborhood f 1

end AffineScheme

/-- A prestack `X` is an inf-scheme (classical shadow): `ʳᵉᵈX` is a reduced scheme, i.e. some reduced
scheme `Z` maps to `X` bijectively on points over reduced affines, and `X` is infinitesimally
cohesive: it takes every pushout `T ⊔_S S'` of affine schemes along a square-zero closed embedding
`S → T` to a pullback of sets. (With an ind-scheme in place of `Z` these are the ind-inf-schemes.)
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Preface §1.4, unnumbered.
Catalogue: rt-def-inf-scheme. -/
structure IsInfScheme (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop where
  /-- `ʳᵉᵈX` is a reduced scheme. -/
  exists_reduced : ∃ (Z : Scheme.{u}) (_ : IsReduced Z) (z : Scheme.affinePoints.obj Z ⟶ X),
    ∀ S : AffineScheme.{u}, IsReduced S.obj → Function.Bijective (z.app (op S))
  /-- Infinitesimal cohesiveness along square-zero closed embeddings of affine schemes. -/
  isPullback_of_isPushout ⦃S T S' P : AffineScheme.{u}⦄ (i : S ⟶ T) (g : S ⟶ S') (j : T ⟶ P)
    (k : S' ⟶ P) : IsPushout i g j k → Function.Surjective (AffineScheme.Γ.map i.op).hom →
      RingHom.ker (AffineScheme.Γ.map i.op).hom ^ 2 = ⊥ →
      IsPullback (X.map j.op) (X.map k.op) (X.map i.op) (X.map g.op)

/-- The category `Art` of Artinian local schemes over `Spec k`: the schemes
`S = Spec O_S` with `O_S` a local `k`-algebra of finite length (finite-dimensional), as the
opposite of the full subcategory of such algebras.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-category-art-artinian-local-c-schemes. -/
abbrev ArtinianLocalScheme (k : Type u) [Field k] : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    fun A : (CommAlgCat.{u} k)ᵒᵖ => IsLocalRing A.unop ∧ Module.Finite k A.unop

end AlgebraicGeometry
