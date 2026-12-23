import Canon.AlgebraicGeometry.Adic.ValuedRingedSpace
import Canon.AlgebraicGeometry.Adic.AdicSpace
import Canon.AlgebraicTopology.ModelCategory.SimplicialAlgebra.AndreQuillen
import Canon.RingTheory.Almost.Etale
import Canon.RingTheory.Perfectoid.Integral
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.ValuationRing

universe u v

open CategoryTheory Opposite TopologicalSpace Simplicial

noncomputable section

namespace AlgebraicGeometry.ValuedRingedSpace

variable (X : ValuedRingedSpace.{u})

/-- `𝒪_X⁺(U) ⊆ 𝒪_X(U)`, the integral (power-bounded) sections: the `f` with `|f(x)| ≤ 1` for every
`x ∈ U`, `|f(x)|` being the canonical valuation of `|·(x)|` on `𝒪_{X,x}` at the germ of `f`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 2, prose.
Catalogue: nt-not-integral-structure-sheaf-on-an-adic-rigid-space. -/
def integralSections (U : Opens X.carrier) : Subring (X.presheaf.obj (op U)) :=
  ⨅ x : U, letI := X.valuation x.1
    (ValuativeRel.valuation _).integer.comap
      (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) U x.1 x.2).hom

/-- The integral structure presheaf `𝒪_X⁺ ⊆ 𝒪_X` of topological rings: `U ↦ 𝒪_X⁺(U)` with the
subspace topology and the restriction maps of `𝒪_X` (a sheaf when `𝒪_X` is one).
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 2, prose.
Catalogue: nt-not-integral-structure-sheaf-on-an-adic-rigid-space. -/
def integralPresheaf : TopCat.Presheaf TopCommRingCat.{u} X.carrier where
  obj U := TopCommRingCat.of (X.integralSections U.unop)
  map {U V} i := ⟨(X.presheaf.map i).1.restrict _ _ fun f hf => Subring.mem_iInf.2 fun x => by
      have h := Subring.mem_iInf.1 hf ⟨x.1, i.unop.le x.2⟩
      refine Subring.mem_comap.2 ?_
      have e : (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) V.unop x.1
          x.2).hom ((X.presheaf.map i).1 f) = (TopCat.Presheaf.germ (X.presheaf ⋙
            forget₂ TopCommRingCat CommRingCat) U.unop x.1 (i.unop.le x.2)).hom f :=
        TopCat.Presheaf.germ_res_apply' (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) i x.1
          x.2 f
      exact (congrArg (· ∈ _) e).mpr (Subring.mem_comap.1 h),
    continuous_induced_rng.2 ((X.presheaf.map i).2.comp continuous_subtype_val)⟩
  map_id U := Subtype.ext <| RingHom.ext fun f => Subtype.ext <| by
    show (X.presheaf.map (𝟙 U)).1 f.1 = f.1
    rw [X.presheaf.map_id]; rfl
  map_comp i j := Subtype.ext <| RingHom.ext fun f => Subtype.ext <| by
    show (X.presheaf.map (i ≫ j)).1 f.1 = (X.presheaf.map j).1 ((X.presheaf.map i).1 f.1)
    rw [X.presheaf.map_comp]; rfl

end AlgebraicGeometry.ValuedRingedSpace

namespace Algebra

variable (A : Type u) (B : Type v) [CommRing A] [IsDomain A] [ValuationRing A] [CommRing B]
  [IsDomain B] [ValuationRing B] [Algebra A B]

/-- The extension `A → B` of valuation rings is almost étale: the maximal ideal `𝔪_B` kills the
Kähler differentials `Ω¹_{B/A}`, where étaleness would ask `Ω¹_{B/A} = 0`. This is asked only when
`A` has a valuation that is neither trivial nor discrete and `B` is the integral closure of `A` in a
finite extension of its fraction field, as for `O_{K∞} → O_M` in the source.

In the source `K∞` is an infinitely ramified extension of a `p`-adic field. Here the valuation of
`A` may be any one for which `𝔪_A` is nonzero and equal to its own square, of any rank.
See more: Brinon–Conrad, *CMI notes on p-adic Hodge theory*, Exercise 13.7.1 (2), unnumbered
definition. -/
structure IsAlmostEtaleExtension : Prop where
  /-- The valuation of `A` is not trivial. -/
  maximalIdeal_ne_bot : IsLocalRing.maximalIdeal A ≠ ⊥
  /-- The valuation of `A` has no smallest positive value. -/
  isIdempotentElem_maximalIdeal : IsIdempotentElem (IsLocalRing.maximalIdeal A)
  /-- `A` is a subring of `B`. -/
  injective : Function.Injective (algebraMap A B)
  /-- `B` is integral over `A`. -/
  isIntegral : Algebra.IsIntegral A B
  /-- The fraction field of `B` is finite over that of `A`. -/
  rank_lt_aleph0 : Module.rank A B < Cardinal.aleph0
  /-- `𝔪_B` kills `Ω¹_{B/A}`. -/
  smul_eq_zero : ∀ a ∈ IsLocalRing.maximalIdeal B, ∀ ω : Ω[B⁄A], a • ω = 0

end Algebra

namespace Ideal

variable {R : Type u} [CommRing R]

/-- The datum of `J`-almost mathematics for an ideal `J` of a ring `R` (`p`-complete in a
perfectoid ring in the source): the perfectoidization `R → (R/J)_perfd`, a perfectoid ring with a
surjection from `R` (Theorem 1.12 (2)) killing `J`, initial among maps from `R` to perfectoid rings
that kill `J`.
See more: Bhatt–Scholze, *Prisms and prismatic cohomology*, Remark 1.13.
Catalogue: nt-con-almost-mathematics-with-respect-to-an-arbitrary-closed-set. -/
structure PerfdAlmostSetup (p : ℕ) [Fact p.Prime] (J : Ideal R) where
  /-- The ring `(R/J)_perfd`. -/
  perfd : Type u
  [commRing : CommRing perfd]
  /-- The map `R → R/J → (R/J)_perfd`. -/
  toPerfd : R →+* perfd
  /-- `R → (R/J)_perfd` is surjective. -/
  surjective : Function.Surjective toPerfd
  /-- `R → (R/J)_perfd` kills `J`. -/
  le_ker : J ≤ RingHom.ker toPerfd
  /-- `(R/J)_perfd` is a perfectoid ring. -/
  isPerfectoid : IsPerfectoidRing perfd p
  /-- Every map from `R` to a perfectoid ring that kills `J` factors uniquely through
  `R → (R/J)_perfd`. -/
  lift : ∀ (T : Type u) [CommRing T], IsPerfectoidRing T p → ∀ f : R →+* T,
    J ≤ RingHom.ker f → ∃! g : perfd →+* T, g.comp toPerfd = f

attribute [instance] PerfdAlmostSetup.commRing

namespace PerfdAlmostSetup

variable {p : ℕ} [Fact p.Prime] {J : Ideal R} (S : J.PerfdAlmostSetup p)

/-- `J_perfd = ker(R → (R/J)_perfd)`, the ideal of `J`-almost mathematics.
See more: Bhatt–Scholze, *Prisms and prismatic cohomology*, Remark 1.13.
Catalogue: nt-con-almost-mathematics-with-respect-to-an-arbitrary-closed-set. -/
def perfdIdeal : Ideal R :=
  RingHom.ker S.toPerfd

/-- An `R`-module is `J`-almost zero: it is killed by `J_perfd`.
See more: Bhatt–Scholze, *Prisms and prismatic cohomology*, Remark 1.13.
Catalogue: nt-con-almost-mathematics-with-respect-to-an-arbitrary-closed-set. -/
def IsAlmostZero (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ ε ∈ S.perfdIdeal, ∀ m : M, ε • m = 0

/-- The `J`-almost isomorphisms of derived `p`-complete `R`-modules: maps whose kernel and
cokernel are `J`-almost zero. Completeness is derived (the source's convention, §1.2; §10.1,
Definition 10.1): for the one element `p`, `M` is derived `p`-complete iff
`Hom_R(R[1/p], M) = Ext¹_R(R[1/p], M) = 0`, i.e. `(x_n) ↦ (x_n - p x_{n+1})` is bijective on
`ℕ → M`.
See more: Bhatt–Scholze, *Prisms and prismatic cohomology*, Remark 1.13; §10.1, Definition 10.1.
Catalogue: nt-con-almost-mathematics-with-respect-to-an-arbitrary-closed-set. -/
def almostIso : MorphismProperty (ObjectProperty.FullSubcategory fun M : ModuleCat.{v} R =>
    Function.Bijective fun x : ℕ → M => fun n => x n - (p : R) • x (n + 1)) :=
  (almostIsoModule S.perfdIdeal).inverseImage (ObjectProperty.ι _)

/-- The category of `J`-almost derived `p`-complete `R`-modules: derived `p`-complete `R`-modules
with the `J`-almost isomorphisms inverted.
See more: Bhatt–Scholze, *Prisms and prismatic cohomology*, Remark 1.13; §10.1, Proposition 10.2.
Catalogue: nt-con-almost-mathematics-with-respect-to-an-arbitrary-closed-set. -/
abbrev AlmostModuleCat : Type _ :=
  (S.almostIso : MorphismProperty _).Localization

end PerfdAlmostSetup

end Ideal

namespace Algebra

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- The almost cotangent complex `L^a_{S/R}`, in the connective almost world `D^{≤0}(Sᵃ)`: the
simplicial almost `Sᵃ`-module `[n] ↦ (Lₙ)ᵃ` for the ideal `I S`, `I` the almost ideal of `R`, where
`L = L_{S/R}`, `[n] ↦ S ⊗_{Qₙ} Ω_{Qₙ/R}`, is the cotangent complex of a cofibrant resolution
`Q• → S` of `S` over `R`.
See more: Scholze, *Perfectoid spaces*, §5, p. 25, unnumbered (after Remark 5.14).
Catalogue: nt-con-almost-cotangent-complex. -/
def almostCotangentComplex (I : Ideal R)
    (Q : CommAlgCat.CofibrantResolution
      ((SimplicialObject.const _).obj (CommAlgCat.of R S))) :
    SimplicialObject (Ideal.AlmostModuleCat.{u, u} (I.map (algebraMap R S))) :=
  CommAlgCat.cotangentComplex Q ⋙ Ideal.almostificationModule _

end Algebra

end
