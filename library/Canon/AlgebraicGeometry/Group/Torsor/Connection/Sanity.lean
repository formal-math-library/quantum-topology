import Canon.AlgebraicGeometry.Group.Torsor.Connection
import Canon.Lemmas.ComplementaryLemmas.Torsor.Prestack
import Canon.Lemmas.ComplementaryLemmas.Torsor.SquareRoot
import Canon.Lemmas.ComplementaryLemmas.Torsor.Trivial
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The total space `G × X` of the trivial `G`-torsor over `X`. -/
abbrev trivialTot (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (X : CommAlgCat.{u} k ⥤ Type u) :
    CommAlgCat.{u} k ⥤ Type u where
  obj R := G.obj R × X.obj R
  map f := TypeCat.ofHom fun p => ((G.map f).hom p.1, X.map f p.2)
  map_id R := by ext p <;> simp
  map_comp f g := by ext p <;> simp

/-- `G` acts on `G × X` by left multiplication on the first factor. -/
local instance trivialTotMulAction (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (X : CommAlgCat.{u} k ⥤ Type u) (R : CommAlgCat.{u} k) : MulAction (G.obj R) (G.obj R × X.obj R) where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul g h p := Prod.ext (mul_assoc g h p.1) rfl

/-- The projection `G × X → X` of the trivial torsor. -/
def trivialProj (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (X : CommAlgCat.{u} k ⥤ Type u) :
    trivialTot G X ⟶ X where
  app R := TypeCat.ofHom Prod.snd
  naturality R S f := by ext; rfl

/-- The trivial torsor `G × X → X` is a `G`-torsor. Catches a definition that asks for more
than a trivialisation after a faithfully flat cover, or one with the action on the wrong side.
Catalogue: rt-def-g-torsor. -/
theorem isTorsor_trivial (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (X : CommAlgCat.{u} k ⥤ Type u) :
    IsTorsor G (trivialProj G X) :=
  ComplementaryLemmas.Torsor.isTorsor_of_equiv_prod (fun _ => Equiv.refl _) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ _ => rfl

/-- The multiplicative group `𝔾_m : R ↦ Rˣ` over `ℚ`. -/
abbrev gm : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of Rˣ
  map f := GrpCat.ofHom (Units.map f.hom.toMonoidHom)
  map_id _ := GrpCat.ext fun _ => Units.ext rfl
  map_comp _ _ := GrpCat.ext fun _ => Units.ext rfl

/-- Test, concrete: the trivial `𝔾_m`-torsor `𝔾_m × 𝔸¹ → 𝔸¹` over `ℚ` is a torsor, `𝔾_m` acting
by left multiplication on the first factor (named explicitly: `Prod.mulAction` would act on `𝔸¹`
too). Catches the same defects as `isTorsor_trivial`, on a nontrivial group over a non-point base.
Catalogue: rt-def-g-torsor. -/
theorem isTorsor_gm_affineLine :
    @IsTorsor ℚ _ gm _ _ (fun R => trivialTotMulAction gm (forget (CommAlgCat.{0} ℚ)) R)
      (trivialProj gm (forget (CommAlgCat.{0} ℚ))) :=
  isTorsor_trivial _ _

/-- The constant group `ℤ/2` over `ℚ`. -/
abbrev constZ2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2)))

/-- The point prestack over `ℚ`. -/
abbrev pt : CommAlgCat.{0} ℚ ⥤ Type := (Functor.const _).obj PUnit

/-- The trivial action of `ℤ/2` on the point. -/
local instance (R : CommAlgCat.{0} ℚ) : MulAction (constZ2.obj R) (pt.obj R) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Non-instance: the point with the trivial action of `ℤ/2` is not a `ℤ/2`-torsor over itself.
Catches a local triviality that asks only for some `g` with `g e₀ = e` (a transitive, not free,
action). Catalogue: rt-def-g-torsor. -/
theorem not_isTorsor_trivialAction : ¬ IsTorsor constZ2 (𝟙 pt) := by
  intro h
  obtain ⟨R', φ, -, e₀, -, hu⟩ := h.locallyTrivial (CommAlgCat.of ℚ ℚ) PUnit.unit
  obtain ⟨g, -, hg⟩ := hu R' (𝟙 R') e₀ rfl
  have h1 : (1 : Multiplicative (ZMod 2)) = g := hg 1 rfl
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) = g := hg (Multiplicative.ofAdd (1 : ZMod 2)) rfl
  exact absurd (h1.trans h2.symm) (by decide)

/-- The prestack `R ↦ {1 = 0 in R}`: a point over the zero ring, empty over every other ring. -/
abbrev zeroLocus : CommAlgCat.{0} ℚ ⥤ Type where
  obj R := PLift ((1 : R) = 0)
  map f := TypeCat.ofHom fun h => ⟨by simpa using congrArg f.hom h.down⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The trivial group over `ℚ`. -/
abbrev trivGrp : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := (Functor.const _).obj (GrpCat.of PUnit)

/-- The trivial group acts trivially on `zeroLocus`. -/
local instance (R : CommAlgCat.{0} ℚ) : MulAction (trivGrp.obj R) (zeroLocus.obj R) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The structure map `zeroLocus → pt`. -/
def zeroLocusToPt : zeroLocus ⟶ pt where
  app _ := TypeCat.ofHom fun _ => PUnit.unit
  naturality _ _ _ := by ext; rfl

/-- Non-instance: `zeroLocus → pt` is not a torsor under the trivial group (its fibre over `ℚ` is
empty), although it becomes trivial after the base change `ℚ → 0`. Catches a local triviality over
an arbitrary, not faithfully flat, `R → R'`. Catalogue: rt-def-g-torsor. -/
theorem not_isTorsor_zeroLocus : ¬ IsTorsor trivGrp zeroLocusToPt := by
  intro h
  obtain ⟨R', φ, hφ, e₀, -⟩ := h.locallyTrivial (CommAlgCat.of ℚ ℚ) PUnit.unit
  have h1 : (1 : R') = 0 := e₀.down
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (hφ.injective (by rw [map_one, map_zero]; exact h1))

/-- The prestack `R ↦ {-1 is a square in R}`: a point over the algebras with a square root of `-1`,
empty over `ℚ` and over every other algebra. -/
abbrev squareLocus : CommAlgCat.{0} ℚ ⥤ Type where
  obj R := PLift (∃ r : R, r ^ 2 = -1)
  map f := TypeCat.ofHom fun h => ⟨h.down.imp' f.hom fun r hr => by
    rw [← map_pow, hr, map_neg, map_one]⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The trivial group acts trivially on `squareLocus`. -/
local instance (R : CommAlgCat.{0} ℚ) : MulAction (trivGrp.obj R) (squareLocus.obj R) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The structure map `squareLocus → pt`. -/
def squareLocusToPt : squareLocus ⟶ pt where
  app _ := TypeCat.ofHom fun _ => PUnit.unit
  naturality _ _ _ := by ext; rfl

/-- Characterisation: a torsor under the trivial group is its base. Catches a definition whose total
space is only locally right (its points need not glue). Catalogue: rt-def-g-torsor. -/
theorem bijective_app_of_subsingleton (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [∀ R, Subsingleton (G.obj R)] {E X : CommAlgCat.{u} k ⥤ Type u}
    [∀ R, MulAction (G.obj R) (E.obj R)] (π : E ⟶ X) [IsTorsor G π] (R : CommAlgCat.{u} k) :
    Function.Bijective (π.app R) :=
  ComplementaryLemmas.Torsor.bijective_app_of_subsingleton G R

/-- Non-instance: `squareLocus → pt` is not a torsor under the trivial group, although it is a point
after the faithfully flat base change `R → R ⊗ ℂ`: it has no rational point, and a torsor under the
trivial group is its base. Catches a total space whose points need not glue.
Catalogue: rt-def-g-torsor. -/
theorem not_isTorsor_squareLocus : ¬ IsTorsor trivGrp squareLocusToPt := by
  intro h
  have (R : CommAlgCat.{0} ℚ) : Subsingleton (trivGrp.obj R) :=
    inferInstanceAs (Subsingleton PUnit)
  obtain ⟨⟨r, hr⟩, -⟩ :=
    (bijective_app_of_subsingleton trivGrp squareLocusToPt (CommAlgCat.of ℚ ℚ)).2 PUnit.unit
  nlinarith [sq_nonneg (r : ℚ), (hr : (r : ℚ) ^ 2 = -1)]

open ComplementaryLemmas.Torsor in
/-- Test, a torsor without a section: over the real numbers the square roots of `-1` form a torsor
under the square roots of `1`, whose points glue, and there is no real one. Catches a definition that
admits only trivial torsors. Catalogue: rt-def-g-torsor. -/
theorem isTorsor_squareRoots_neg_one :
    IsTorsor (unitRoots ℝ) (squareRootsProj (-1 : ℝ)) ∧
      GluesPoints (unitRoots ℝ ⋙ forget GrpCat.{0}) ∧
        IsEmpty ((squareRoots (-1 : ℝ)).obj (CommAlgCat.of ℝ ℝ)) :=
  ⟨isTorsor_squareRoots isUnit_one.neg (Complex.I_mul_I.trans (by simp)), gluesPoints_unitRoots,
    isEmpty_squareRoots_neg_one (AlgHom.id ℝ ℝ)⟩

open ComplementaryLemmas.Torsor in
/-- Characterisation (the source's torsors are `k`-spaces): over a base whose points glue, the total
space of a torsor under a group whose points glue has points that glue. Catches a total space whose
points need not glue. Catalogue: rt-def-g-torsor. -/
theorem gluesPoints_total {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (hG : GluesPoints (G ⋙ forget GrpCat.{u})) {E X : CommAlgCat.{u} k ⥤ Type u}
    [∀ R, MulAction (G.obj R) (E.obj R)] (π : E ⟶ X) [h : IsTorsor G π] (hX : GluesPoints X) :
    GluesPoints E :=
  (h.glues hG).gluesPoints hX

open ComplementaryLemmas.Torsor in
/-- Characterisation (the source's second description of a torsor): if the points of `G` glue, as
those of a `k`-group do, the action map `G × E → E ×_X E` is bijective. Catches a torsor whose group
acts simply transitively only after a base change. Catalogue: rt-def-g-torsor. -/
theorem bijective_smul_prod {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (hG : GluesPoints (G ⋙ forget GrpCat.{u})) {E X : CommAlgCat.{u} k ⥤ Type u}
    [∀ R, MulAction (G.obj R) (E.obj R)] (π : E ⟶ X) [h : IsTorsor G π] (R : CommAlgCat.{u} k) :
    Function.Bijective fun p : G.obj R × E.obj R =>
      (⟨(p.1 • p.2, p.2), h.app_smul p.1 p.2⟩ :
        {q : E.obj R × E.obj R // π.app R q.1 = π.app R q.2}) := by
  refine ⟨fun p q hpq => ?_, fun ⟨⟨e, e'⟩, he⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val hpq)
    refine Prod.ext ?_ h2
    refine (existsUnique_smul_eq (π := π) hG (h.app_smul p.1 p.2).symm).unique rfl ?_
    exact (congrArg (q.1 • ·) h2).trans h1.symm
  · obtain ⟨g, hg, -⟩ := existsUnique_smul_eq (π := π) hG he.symm
    exact ⟨(g, e'), Subtype.ext (Prod.ext hg rfl)⟩

open ComplementaryLemmas.Torsor in
/-- Agreement with `PrestackTorsor`: under a group whose points glue and that turns finite products of
algebras into products, as a `k`-group does, every torsor is the projection of a `PrestackTorsor`
with the same action. Catalogue: rt-def-g-torsor. -/
theorem exists_prestackTorsor {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [PreservesFiniteProducts (G ⋙ forget GrpCat.{u})] (hG : GluesPoints (G ⋙ forget GrpCat.{u}))
    {E X : CommAlgCat.{u} k ⥤ Type u} [∀ R, MulAction (G.obj R) (E.obj R)] (π : E ⟶ X)
    [IsTorsor G π] : ∃ (P : PrestackTorsor G X) (i : P.total ≅ E), i.hom ≫ π = P.proj ∧
      ∀ (R : CommAlgCat.{u} k) (g : G.obj R) (e : P.total.obj R),
        i.hom.app R (P.act R g e) = g • i.hom.app R e :=
  ⟨prestackTorsor π hG, Iso.refl _, Category.id_comp _, fun _ _ _ => rfl⟩

open ComplementaryLemmas.Torsor in
/-- Agreement with `PrestackTorsor`, the converse: the projection of a `PrestackTorsor` is a torsor
for its action. Catalogue: rt-def-g-torsor. -/
theorem isTorsor_prestackTorsor {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    {X : CommAlgCat.{u} k ⥤ Type u} (P : PrestackTorsor G X) :
    @IsTorsor k _ G _ _ (mulAction P) P.proj :=
  isTorsor_proj P

end AlgebraicGeometry.Prestack

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- For the trivial torsor `S = G`, the orbit map `s ↦ s v` lies in `M_G`. Catches invariant
maps (`f (g s) = f s`) or the contragredient convention in place of equivariant maps.
Catalogue: rt-con-twist-representation-torsor. -/
theorem orbit_mem_twistByGSet (ρ : Representation k G V) (v : V) :
    (fun s : G => ρ s v) ∈ ρ.twistByGSet G := by
  intro g s
  simp only [smul_eq_mul, map_mul, Module.End.mul_apply]

/-- Characterisation: for `S = G` an element of `M_G` is determined by its value at `1`
(evaluation `M_G → M` is injective). Catches a carrier larger than the equivariant maps.
Catalogue: rt-con-twist-representation-torsor. -/
theorem eq_of_mem_twistByGSet_of_apply_one {ρ : Representation k G V} {f f' : G → V}
    (hf : f ∈ ρ.twistByGSet G) (hf' : f' ∈ ρ.twistByGSet G) (h : f 1 = f' 1) : f = f' := by
  funext s
  have e1 : f (s • 1) = ρ s (f 1) := hf s 1
  have e2 : f' (s • 1) = ρ s (f' 1) := hf' s 1
  rw [smul_eq_mul, mul_one] at e1 e2
  rw [e1, e2, h]

/-- Degenerate: twisting by the one-point `G`-set gives the invariants `M^G`. Catches a carrier of
all (or of invariant) maps, which would give all of `M`.
Catalogue: rt-con-twist-representation-torsor. -/
theorem mem_twistByGSet_punit_iff (ρ : Representation k G V) (f : PUnit → V) :
    f ∈ ρ.twistByGSet PUnit ↔ ∀ g : G, ρ g (f PUnit.unit) = f PUnit.unit :=
  ⟨fun hf g => (hf g PUnit.unit).symm, fun hf g _ => (hf g).symm⟩

end Representation

namespace AlgebraicGeometry.PrincipalBundle

open Polynomial

/-- Degenerate: for `P = C` (`B = A`) the adjoint bundle is `0`. Catches a carrier of `k`-linear
(non-vertical) derivations. Catalogue: rt-def-adjoint-bundle. -/
theorem adjointBundle_self (G : Type*) [Group G] (A : Type u) [CommRing A]
    [MulSemiringAction G A] [SMulCommClass G A A] : adjointBundle G A A = ⊥ := by
  rw [eq_bot_iff]
  intro D _
  rw [LieSubalgebra.mem_bot]
  ext a
  simpa using D.map_algebraMap a

/-- Non-instance: `d/dx` on `ℚ[x]` is not invariant under `x ↦ -x`, so it is not a section of the
adjoint bundle for `Aut_ℚ(ℚ[x])` acting on `ℚ[x]`. Catches a dropped invariance condition.
Catalogue: rt-def-adjoint-bundle. -/
theorem derivative'_not_mem_adjointBundle :
    (derivative' : Derivation ℚ ℚ[X] ℚ[X]) ∉ adjointBundle (ℚ[X] ≃ₐ[ℚ] ℚ[X]) ℚ ℚ[X] := by
  intro h
  have h' : ∀ (g : ℚ[X] ≃ₐ[ℚ] ℚ[X]) (b : ℚ[X]), derivative' (g • b) = g • derivative' b := h
  have h1 := h' algEquivAevalNegX X
  norm_num at h1

/-- Characterisation (first half of exactness): for `P = C` with the trivial group, the anchor `σ`
of the Atiyah sequence is bijective. Catches a zero anchor and a dropped lifting condition.
Catalogue: rt-def-atiyah-sequence. -/
theorem atiyahSequence_g_bijective_self (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    Function.Bijective (atiyahSequence (A ≃ₐ[A] A) k A A).g.hom := by
  show Function.Bijective (atiyahAnchor (A ≃ₐ[A] A) k A A)
  have hfix : ∀ (g : A ≃ₐ[A] A) (b : A), g • b = b := fun g b => by simpa using g.commutes b
  refine ⟨fun p p' h => ?_, fun δ => ⟨⟨(δ, δ), show _ ∧ _ from
    ⟨fun g b => by rw [hfix, hfix], fun a => rfl⟩⟩, by simp [atiyahAnchor]⟩⟩
  have h2 : p.1.2 = p'.1.2 := by simpa [atiyahAnchor] using h
  have hp : (∀ (g : A ≃ₐ[A] A) (b : A), p.1.1 (g • b) = g • p.1.1 b) ∧
      ∀ a : A, p.1.1 (algebraMap A A a) = algebraMap A A (p.1.2 a) := p.2
  have hp' : (∀ (g : A ≃ₐ[A] A) (b : A), p'.1.1 (g • b) = g • p'.1.1 b) ∧
      ∀ a : A, p'.1.1 (algebraMap A A a) = algebraMap A A (p'.1.2 a) := p'.2
  refine Subtype.ext (Prod.ext (Derivation.ext fun a => ?_) h2)
  have e := hp.2 a
  have e' := hp'.2 a
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at e e'
  rw [e, e', h2]

/-- For `P = C` with the trivial group, every connection is the trivial one, `δ ↦ (δ, δ)`.
Catches `σ ∘ ∇ = 0` for `σ ∘ ∇ = id`, a zero anchor, and a dropped lifting condition.
Catalogue: rt-con-torsor-connections-principal-bundle. -/
theorem connections_self_apply (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]
    {c : Derivation k A A →ₗ[A] atiyahAlgebra (A ≃ₐ[A] A) k A A}
    (hc : c ∈ connections (A ≃ₐ[A] A) k A A) (δ : Derivation k A A) :
    ((c δ : atiyahAlgebra (A ≃ₐ[A] A) k A A) : Derivation k A A × Derivation k A A) = (δ, δ) := by
  have h : atiyahAnchor (A ≃ₐ[A] A) k A A ∘ₗ c = LinearMap.id := hc
  have h2 := LinearMap.congr_fun h δ
  simp only [atiyahAnchor, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.snd_apply,
    LinearMap.id_apply] at h2
  have hp : (∀ (g : A ≃ₐ[A] A) (b : A), (c δ).1.1 (g • b) = g • (c δ).1.1 b) ∧
      ∀ a : A, (c δ).1.1 (algebraMap A A a) = algebraMap A A ((c δ).1.2 a) := (c δ).2
  refine Prod.ext (Derivation.ext fun a => ?_) h2
  have e := hp.2 a
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at e
  rw [e, h2]

variable (G : Type*) [Group G] (k A B : Type u) [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B] [MulSemiringAction G B]
  [SMulCommClass G A B]

/-- Characterisation (exactness at `ad P`): `ι : ad P → E(P)` is injective. Catches a zero or
non-injective inclusion. Catalogue: rt-def-atiyah-sequence. -/
theorem adjointToAtiyah_injective : Function.Injective (adjointToAtiyah G k A B) := by
  intro D D' h
  refine Subtype.ext (Derivation.ext fun b => ?_)
  have h3 := congrArg (fun p : atiyahAlgebra G k A B => p.1.1 b) h
  simpa [adjointToAtiyah] using h3

/-- Characterisation: the action of `Hom_A(T_C, ad P)` on connections is free. Catches an action
that ignores `φ` and a zero inclusion `ι`. Catalogue: rt-con-torsor-connections-principal-bundle. -/
theorem connectionVAdd_injective {φ ψ : Derivation k A A →ₗ[A] adjointBundle G A B}
    (c : connections G k A B) (h : connectionVAdd G k A B φ c = connectionVAdd G k A B ψ c) :
    φ = ψ := by
  have h1 : c.1 + adjointToAtiyah G k A B ∘ₗ φ = c.1 + adjointToAtiyah G k A B ∘ₗ ψ :=
    congrArg Subtype.val h
  refine LinearMap.ext fun δ => Subtype.ext (Derivation.ext fun b => ?_)
  have h3 := congrArg (fun f : Derivation k A A →ₗ[A] atiyahAlgebra G k A B => (f δ).1.1 b) h1
  simpa [adjointToAtiyah] using h3

/-- Test (against `AtiyahSplitting`, FlatConnection.Basic, same source p. 13):
connections are exactly the `1`-splittings `σ ∘ ∇ = 1 · id` of the anchor of the Atiyah sequence.
Catches `σ ∘ ∇ = 0` and a zero anchor. Catalogue: rt-def-atiyah-sequence. -/
theorem nonempty_connections_equiv_atiyahSplitting :
    Nonempty (connections G k A B ≃ AtiyahSplitting (atiyahAnchor G k A B) (1 : k)) :=
  ⟨{ toFun := fun c => ⟨c.1, fun ξ => by rw [one_smul]; exact LinearMap.congr_fun c.2 ξ⟩
     invFun := fun s => ⟨s.toLinearMap, LinearMap.ext fun ξ => by
       rw [LinearMap.comp_apply, s.anchor_apply, one_smul, LinearMap.id_apply]⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

end AlgebraicGeometry.PrincipalBundle

namespace AlgebraicGeometry.PrincipalBundle

open Polynomial

/-- `𝔾_a(A) = Multiplicative A` acts on `A[X]` by translation `p(X) ↦ p(X + a)`: the trivial
`𝔾_a`-torsor `Spec A[X] → Spec A`. -/
@[instance_reducible]
noncomputable def translateAction (A : Type*) [CommRing A] :
    MulSemiringAction (Multiplicative A) A[X] where
  smul a p := taylor (Multiplicative.toAdd a) p
  one_smul p := taylor_zero p
  mul_smul a b p := (taylor_taylor p _ _).symm
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one a := by change taylor _ 1 = 1; simp
  smul_mul a p q := taylor_mul _ p q

attribute [local instance] translateAction

/-- Translation commutes with the scalars `A`. -/
theorem translateAction_smulCommClass (A : Type*) [CommRing A] :
    SMulCommClass (Multiplicative A) A A[X] :=
  ⟨fun a r p => (taylor (Multiplicative.toAdd a)).map_smul r p⟩

attribute [local instance] translateAction_smulCommClass

theorem translateAction_smul_def {A : Type*} [CommRing A] (a : Multiplicative A) (p : A[X]) :
    a • p = taylor (Multiplicative.toAdd a) p := rfl

/-- `d/dX` is translation invariant. -/
theorem derivative'_mem_adjointBundle_translate (A : Type u) [CommRing A] :
    (derivative' : Derivation A A[X] A[X]) ∈ adjointBundle (Multiplicative A) A A[X] := by
  intro g b
  simp only [translateAction_smul_def, derivative'_apply, taylor_apply, derivative_comp,
    derivative_add, derivative_X, derivative_C, add_zero, one_mul]

/-- For the trivial `𝔾_a`-torsor `K[X] → Spec K` over an infinite field `K`, `𝔾_a(K)`
translating, `ad P = K · d/dX = K ⊗ Lie 𝔾_a` (the left-invariant vector fields). Catches
`adjointBundle := ⊥`, a dropped invariance condition (which would admit `X d/dX`) and invariance
under a wrong action. Catalogue: rt-def-adjoint-bundle. -/
theorem mem_adjointBundle_translate_iff (K : Type u) [Field K] [Infinite K]
    (D : Derivation K K[X] K[X]) :
    D ∈ adjointBundle (Multiplicative K) K K[X] ↔ ∃ c : K, D = c • derivative' := by
  constructor
  · intro h
    have hC : ∀ a : K, D (C a) = 0 := fun a => D.map_algebraMap a
    have ht : ∀ a : K, taylor a (D X) = D X := fun a => by
      have h1 : D (taylor a X) = taylor a (D X) := h (Multiplicative.ofAdd a) X
      rw [taylor_X, map_add, hC, add_zero] at h1
      exact h1.symm
    refine ⟨(D X).eval 0, derivation_ext ?_⟩
    rw [Derivation.smul_apply, derivative'_apply, derivative_X, ← C_mul', mul_one]
    refine Polynomial.funext fun r => ?_
    rw [eval_C]
    conv_rhs => rw [← ht r]
    rw [taylor_eval, zero_add]
  · rintro ⟨c, rfl⟩
    exact (adjointBundle (Multiplicative K) K K[X]).smul_mem c
      (derivative'_mem_adjointBundle_translate K)

/-- Boundary: over `𝔽₂` the two points of `𝔾_a(𝔽₂)` are not Zariski dense, and `(X² + X) d/dX`
(`X² + X` vanishes at both) is translation invariant but not in `𝔽₂ · d/dX`: `adjointBundle` is
the source's `ad P` only under `IsDensePointsAction`. Catalogue: rt-def-adjoint-bundle. -/
theorem sq_add_X_smul_derivative'_mem_adjointBundle_zmod_two :
    (((X : (ZMod 2)[X]) ^ 2 + X) • derivative' : Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X]) ∈
      adjointBundle (Multiplicative (ZMod 2)) (ZMod 2) (ZMod 2)[X] ∧
    ∀ c : ZMod 2, ((X : (ZMod 2)[X]) ^ 2 + X) • derivative' ≠
      (c • derivative' : Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X]) := by
  refine ⟨fun g b => ?_, fun c h => ?_⟩
  · have hc : ∀ c : ZMod 2, (X + C c) ^ 2 + (X + C c) = (X : (ZMod 2)[X]) ^ 2 + X := by
      intro c
      have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
      have h3 : C c * C c + C c = 0 := by
        rw [← C_mul, ← C_add]
        have : c * c + c = 0 := by revert c; decide
        rw [this, C_0]
      linear_combination (X * C c) * h2 + h3
    rw [translateAction_smul_def, translateAction_smul_def]
    simp only [Derivation.smul_apply, derivative'_apply, taylor_apply, derivative_comp,
      derivative_add, derivative_X, derivative_C, add_zero, smul_eq_mul, mul_comp,
      add_comp, pow_two, X_comp]
    have := hc (Multiplicative.toAdd g)
    rw [pow_two] at this
    rw [this]
    ring
  · have h1 := congrArg (fun D : Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X] => D X) h
    simp only [Derivation.smul_apply, derivative'_apply, derivative_X, smul_eq_mul, mul_one,
      ← C_mul'] at h1
    have h2 := congrArg natDegree h1
    rw [natDegree_C] at h2
    have h3 : ((X : (ZMod 2)[X]) ^ 2 + X).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
    omega

/-- Non-instance (`B ≠ A`, nontrivial group): with `ℤ` translating `ℤ[X]` over `ℤ`, the Euler field
`X d/dX` lifts `δ = 0` (it is vertical) but is not translation invariant, so `(X d/dX, 0) ∉ E(P)`.
Catches a dropped invariance clause in `atiyahAlgebra`. Catalogue: rt-def-atiyah-sequence. -/
theorem X_smul_derivative'_not_mem_atiyahAlgebra :
    (((X : ℤ[X]) • derivative' : Derivation ℤ ℤ[X] ℤ[X]).restrictScalars ℤ, 0) ∉
      atiyahAlgebra (Multiplicative ℤ) ℤ ℤ ℤ[X] := by
  rintro ⟨h, -⟩
  have h1 := h (Multiplicative.ofAdd 1) X
  simp only [Derivation.restrictScalars_apply, Derivation.smul_apply, derivative'_apply,
    translateAction_smul_def, toAdd_ofAdd, taylor_X, derivative_add, derivative_X, smul_eq_mul,
    mul_one, map_one] at h1
  have h2 := congrArg (eval 0) h1
  simp only [eval_X, eval_add] at h2
  norm_num at h2

/-- Boundary: a single point (the trivial group) is never Zariski dense in a group of positive
dimension (`1 < dim_k O(G)`, e.g. `𝔾_a`, `𝔾_m`), so a trivial action is not a `IsDensePointsAction`
there. Catches the bridge without its density clause (which the counit point `g • b = b` always
satisfies). Catalogue: rt-def-atiyah-sequence. -/
theorem not_isDensePointsAction_punit (k H A : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] (P : AffineGroupScheme.Torsor k H A)
    [MulSemiringAction PUnit P.carrier] (hH : 1 < Module.rank k H) :
    ¬ IsDensePointsAction PUnit k H A P := by
  rintro ⟨χ, -, hd⟩
  have hinj : Function.Injective (χ PUnit.unit).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun h h0 => hd h fun _ => h0
  have := LinearMap.rank_le_of_injective _ hinj
  rw [Module.rank_self] at this
  exact absurd hH (not_lt.2 this)

section SplitTorsor

open TensorProduct AffineGroupScheme

variable (k : Type u) [Field k] (Γ : Type u) [CommGroup Γ]

/-- The coaction `id ⊗ Δ` of the trivial torsor under `D = Spec k[Γ]`, `g ↦ g ⊗ (1 ⊗ g)`. -/
noncomputable def splitCoact :
    MonoidAlgebra k Γ →ₐ[k] MonoidAlgebra k Γ ⊗[k] (k ⊗[k] MonoidAlgebra k Γ) :=
  (Algebra.TensorProduct.map (AlgHom.id k _)
    (Algebra.TensorProduct.lid k (MonoidAlgebra k Γ)).symm.toAlgHom).comp
    (Bialgebra.comulAlgHom k (MonoidAlgebra k Γ))

theorem splitCoact_single (g : Γ) :
    splitCoact k Γ (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g 1 ⊗ₜ ((1 : k) ⊗ₜ MonoidAlgebra.single g 1) := by
  simp [splitCoact]

/-- The coaction `id ⊗ Δ` as a right `k ⊗ k[Γ]`-comodule. -/
noncomputable def splitComod :
    RightComodule k (k ⊗[k] MonoidAlgebra k Γ) (MonoidAlgebra k Γ) where
  coact := (splitCoact k Γ).toLinearMap
  coassoc := by
    ext g
    simp [splitCoact_single]
  coact_counit := by
    ext g
    simp [splitCoact_single]

/-- `g ↦ g⁻¹ ⊗ g`. -/
noncomputable def splitShear : Γ →* MonoidAlgebra k Γ ⊗[k] MonoidAlgebra k Γ where
  toFun g := MonoidAlgebra.single g⁻¹ 1 ⊗ₜ MonoidAlgebra.single g 1
  map_one' := by simp [Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]
  map_mul' a b := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, mul_comm]

/-- The inverse `p ⊗ (c ⊗ h) ↦ c • (p h⁻¹ ⊗ h)` of the Galois map. -/
noncomputable def splitGaloisInv :
    MonoidAlgebra k Γ ⊗[k] (k ⊗[k] MonoidAlgebra k Γ) →ₐ[k]
      MonoidAlgebra k Γ ⊗[k] MonoidAlgebra k Γ :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    ((MonoidAlgebra.lift k _ Γ (splitShear k Γ)).comp
      (Algebra.TensorProduct.lid k (MonoidAlgebra k Γ)).toAlgHom) fun _ _ => Commute.all _ _

theorem splitGaloisInv_comp :
    (splitGaloisInv k Γ).comp (galoisMap k (MonoidAlgebra k Γ) (splitCoact k Γ)) =
      AlgHom.id k _ := by
  ext g
  · simp [splitGaloisInv, galoisMap]
  · simp [splitGaloisInv, galoisMap, splitCoact_single, splitShear, ← MonoidAlgebra.one_def]

theorem comp_splitGaloisInv :
    (galoisMap k (MonoidAlgebra k Γ) (splitCoact k Γ)).comp (splitGaloisInv k Γ) =
      AlgHom.id k _ := by
  ext g
  · simp [splitGaloisInv, galoisMap]
  · simp [splitGaloisInv, galoisMap, splitCoact_single, splitShear, ← MonoidAlgebra.one_def]

/-- The trivial torsor `P = D` over `Spec k` under `D = Spec k[Γ]` (built here: Canon has no
trivial-torsor constructor): `O(P) = k[Γ]`, coaction `id ⊗ Δ`, Galois map `g ⊗ h ↦ gh ⊗ h`
inverted by `g ⊗ h ↦ gh⁻¹ ⊗ h`. -/
noncomputable def splitTorsor : AffineGroupScheme.Torsor k (MonoidAlgebra k Γ) k where
  carrier := MonoidAlgebra k Γ
  coact := splitCoact k Γ
  comodule := splitComod k Γ
  comodule_coact := rfl
  faithfullyFlat := inferInstance
  bijective_galoisMap := Function.bijective_iff_has_inverse.2
    ⟨splitGaloisInv k Γ, fun x => congrArg (· x) (splitGaloisInv_comp k Γ),
      fun x => congrArg (· x) (comp_splitGaloisInv k Γ)⟩

/-- Translation `g ↦ χ(g) g` of `k[Γ]` by the `k`-point `χ` of `D = Spec k[Γ]`. -/
noncomputable def splitTranslate (χ : Γ →* k) : MonoidAlgebra k Γ →ₐ[k] MonoidAlgebra k Γ :=
  MonoidAlgebra.lift k (MonoidAlgebra k Γ) Γ
    { toFun g := MonoidAlgebra.single g (χ g)
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' a b := by simp [MonoidAlgebra.single_mul_single] }

theorem splitTranslate_single (χ : Γ →* k) (g : Γ) (c : k) :
    splitTranslate k Γ χ (MonoidAlgebra.single g c) = MonoidAlgebra.single g (c * χ g) := by
  simp [splitTranslate]

/-- Translation by `χ` is `b ↦ (id ⊗ χ)(coact b)`, the action through the `k`-point `χ`. -/
theorem splitTranslate_eq (χ : Γ →* k) :
    splitTranslate k Γ χ = (Algebra.TensorProduct.rid k k (MonoidAlgebra k Γ)).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id k (MonoidAlgebra k Γ))
        (Algebra.TensorProduct.lift (AlgHom.id k k)
          ((Algebra.ofId k k).comp (MonoidAlgebra.lift k k Γ χ)) fun _ _ => Commute.all _ _)).comp
        (splitCoact k Γ)) := by
  refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, splitCoact_single, splitTranslate_single]
  simp

end SplitTorsor

/-- `O(𝔾_m) = ℚ[x, x⁻¹]`, the group algebra `ℚ[ℤ]` with Mathlib's Hopf structure. -/
abbrev GmRing : Type := MonoidAlgebra ℚ (Multiplicative ℤ)

/-- The point `u ∈ 𝔾_m(ℚ) = ℚˣ` as the character `n ↦ uⁿ` of `ℤ`. -/
noncomputable def gmChar (u : ℚˣ) : Multiplicative ℤ →* ℚ :=
  (Units.coeHom ℚ).comp (zpowersHom ℚˣ u)

theorem gmChar_apply (u : ℚˣ) (n : Multiplicative ℤ) :
    gmChar u n = (u : ℚ) ^ Multiplicative.toAdd n := by
  simp [gmChar]

/-- The `ℚ`-point `u` of `𝔾_m`: evaluation `ℚ[x, x⁻¹] → ℚ` at `x = u`. -/
noncomputable def gmPoint (u : ℚˣ) : GmRing →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ (Multiplicative ℤ) (gmChar u)

/-- `𝔾_m(ℚ) = ℚˣ` as the acting group of the witness: a `def` (not an `abbrev`), so that the only
`SMul` of it on `O(𝔾_m)` is the scaling action below. On `ℚˣ` itself Mathlib's `Units.instSMul`
already acts on every `ℚ`-algebra by scalars (`u • p = (u : ℚ) • p`), a second path that disagrees
with scaling (`2 • 1 = 2` by scalars, `1` by scaling). -/
def GmPt : Type := ℚˣ

instance : Group GmPt := inferInstanceAs (Group ℚˣ)

/-- A point of `GmPt` is a unit of `ℚ`. -/
def GmPt.toUnits : GmPt ≃* ℚˣ := MulEquiv.refl _

/-- Scaling `xⁿ ↦ uⁿ xⁿ` of `ℚ[x, x⁻¹]` by `u ∈ 𝔾_m(ℚ)` (`f(x) ↦ f(u x)`). -/
noncomputable abbrev gmScale (u : GmPt) : GmRing →ₐ[ℚ] GmRing :=
  splitTranslate ℚ (Multiplicative ℤ) (gmChar (GmPt.toUnits u))

/-- `𝔾_m(ℚ)` acting on `O(𝔾_m)` by scaling. -/
noncomputable instance gmScaleAction : MulSemiringAction GmPt GmRing where
  smul u p := gmScale u p
  one_smul p := by
    have h : gmScale 1 = AlgHom.id ℚ GmRing := by
      ext n; simp [splitTranslate_single, gmChar_apply]
    exact congrArg (· p) h
  mul_smul u v p := by
    have h : gmScale (u * v) = (gmScale u).comp (gmScale v) := by
      ext n; simp [splitTranslate_single, gmChar_apply, mul_zpow, mul_comm]
    exact congrArg (· p) h
  smul_zero u := map_zero (gmScale u)
  smul_add u := map_add (gmScale u)
  smul_one u := map_one (gmScale u)
  smul_mul u := map_mul (gmScale u)

/-- The trivial `𝔾_m`-torsor `𝔾_m → Spec ℚ`. -/
noncomputable abbrev gmTorsor : AffineGroupScheme.Torsor ℚ GmRing ℚ :=
  splitTorsor ℚ (Multiplicative ℤ)

/-- `𝔾_m(ℚ)` acting on the trivial `𝔾_m`-torsor by scaling. -/
noncomputable instance : MulSemiringAction GmPt gmTorsor.carrier := gmScaleAction

/-- Scaling is `ℚ`-linear: the binder `[SMulCommClass G A P.carrier]` at the witness. -/
instance gmSMulComm : SMulCommClass GmPt ℚ gmTorsor.carrier :=
  ⟨fun u c p => map_smul (gmScale u) c p⟩

/-- Instance (non-degenerate): `𝔾_m(ℚ)` scaling the trivial `𝔾_m`-torsor over `Spec ℚ` is an
`IsDensePointsAction`: `u` acts through the point `χ_u = ev_u`, `xⁿ ↦ uⁿ xⁿ = (id ⊗ χ_u)(Δ xⁿ)`, and
a Laurent polynomial vanishing at every `u ∈ ℚˣ` is zero (Dedekind: the characters `u ↦ uⁿ` are
linearly independent). So the bridge is satisfiable at an infinite group acting on a group of
positive dimension. Catches `IsDensePointsAction := False` (under which exactness and
transitivity would hold vacuously). Catalogue: rt-def-atiyah-sequence. -/
theorem isDensePointsAction_gm : IsDensePointsAction GmPt ℚ GmRing ℚ gmTorsor := by
  refine ⟨fun u => gmPoint (GmPt.toUnits u), fun u b => ?_, fun h hh => ?_⟩
  · exact congrArg (· b) (splitTranslate_eq ℚ (Multiplicative ℤ) (gmChar (GmPt.toUnits u)))
  · have hinj : Function.Injective fun n : Multiplicative ℤ =>
        (Units.coeHom ℚ).comp (zpowGroupHom (α := ℚˣ) (Multiplicative.toAdd n)) := by
      intro m n hmn
      have h2 := congrArg (fun f : ℚˣ →* ℚ => f (Units.mk0 2 two_ne_zero)) hmn
      simp only [MonoidHom.coe_comp, Function.comp_apply, zpowGroupHom_apply,
        Units.coeHom_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h2
      exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) h2
    have hli := (linearIndependent_monoidHom ℚˣ ℚ).comp _ hinj
    have hsum : ∑ i ∈ h.coeff.support, h.coeff i •
        (fun n : Multiplicative ℤ => (((Units.coeHom ℚ).comp
          (zpowGroupHom (α := ℚˣ) (Multiplicative.toAdd n)) : ℚˣ →* ℚ) : ℚˣ → ℚ)) i = 0 := by
      funext u
      have hu := hh (GmPt.toUnits.symm u)
      simp only [gmPoint, MonoidAlgebra.lift_apply, Finsupp.sum, gmChar_apply,
        MulEquiv.apply_symm_apply] at hu
      simpa [Finset.sum_apply, Units.val_zpow_eq_zpow_val] using hu
    have h0 := linearIndependent_iff'.1 hli _ _ hsum
    refine MonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    by_cases hi : i ∈ h.coeff.support
    · simpa using h0 i hi
    · simpa using hi

/-- The Euler operator `xⁿ ↦ n xⁿ` on `ℚ[x, x⁻¹]`, as a `ℚ`-linear map. -/
noncomputable def gmEulerLin : GmRing →ₗ[ℚ] GmRing :=
  Finsupp.lsum ℚ (fun n : Multiplicative ℤ => ((Multiplicative.toAdd n : ℤ) : ℚ) •
    MonoidAlgebra.lsingle (R := ℚ) n) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem gmEulerLin_single (n : Multiplicative ℤ) (c : ℚ) :
    gmEulerLin (MonoidAlgebra.single n c) =
      MonoidAlgebra.single n (((Multiplicative.toAdd n : ℤ) : ℚ) * c) := by
  simp [gmEulerLin]

theorem gmEulerLin_mul (a b : GmRing) :
    gmEulerLin (a * b) = a • gmEulerLin b + b • gmEulerLin a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy, add_smul, smul_add]; abel
  | single m r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, add_smul, smul_add]; abel
    | single n s =>
      simp only [MonoidAlgebra.single_mul_single, gmEulerLin_single, smul_eq_mul, toAdd_mul]
      rw [mul_comm n m, ← MonoidAlgebra.single_add]
      congr 1
      push_cast
      ring

/-- The Euler operator commutes with scaling: `n (uⁿ c) = uⁿ (n c)`. -/
theorem gmEulerLin_gmScale (u : GmPt) (b : GmRing) :
    gmEulerLin (gmScale u b) = gmScale u (gmEulerLin b) := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single n c =>
    rw [splitTranslate_single, gmEulerLin_single, gmEulerLin_single, splitTranslate_single,
      mul_assoc]

/-- The vector field `x d/dx` on `𝔾_m`, a `ℚ`-derivation of `O(P) = ℚ[x, x⁻¹]`. -/
noncomputable def gmEuler : Derivation ℚ gmTorsor.carrier gmTorsor.carrier :=
  Derivation.mk' gmEulerLin gmEulerLin_mul

/-- Instance (non-degenerate): at the witness `isDensePointsAction_gm`, characterisation 1's binder
block (`Algebra ℚ P.carrier`, `IsScalarTower ℚ ℚ P.carrier`, `MulSemiringAction GmPt P.carrier`,
`SMulCommClass GmPt ℚ P.carrier`) is met by instance search, and the invariant vector field
`x d/dx` of `𝔾_m` (`ad P = Lie 𝔾_m` for the trivial torsor) lies in `ad P`, so the first map
`ad P → E(P)` of the Atiyah sequence is nonzero there. Catches `adjointBundle := ⊥` and a zero
`ι`. Catalogue: rt-def-atiyah-sequence. -/
theorem gmEuler_mem_adjointBundle_and_f_ne_zero :
    gmEuler ∈ adjointBundle GmPt ℚ gmTorsor.carrier ∧
      (atiyahSequence GmPt ℚ ℚ gmTorsor.carrier).f ≠ 0 := by
  have hmem : gmEuler ∈ adjointBundle GmPt ℚ gmTorsor.carrier := fun u b =>
    gmEulerLin_gmScale u b
  refine ⟨hmem, fun h => ?_⟩
  have h1 : adjointToAtiyah GmPt ℚ ℚ gmTorsor.carrier ⟨gmEuler, hmem⟩ = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) _
  have h2 := congrArg (fun p : atiyahAlgebra GmPt ℚ ℚ gmTorsor.carrier =>
    p.1.1 (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ))) h1
  change gmEulerLin (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ)) = 0 at h2
  rw [gmEulerLin_single] at h2
  simp at h2

end AlgebraicGeometry.PrincipalBundle

namespace CategoryTheory.CharacterLineBundles

variable {Λ : Type*} [AddCommGroup Λ] {C : Type*} [Category C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The commutativity compatibility of a monoidal system `λ ↦ L_λ` (a lax monoidal functor, not
necessarily braided): `μ_{a,b} ≫ L(a + b = b + a) = β ≫ μ_{b,a}`. -/
def IsSymmetric (F : Discrete Λ ⥤ C) [F.LaxMonoidal] : Prop :=
  ∀ a b : Λ, Functor.LaxMonoidal.μ F ⟨a⟩ ⟨b⟩ ≫ F.map (eqToHom (Discrete.ext (add_comm a b))) =
    (β_ _ _).hom ≫ Functor.LaxMonoidal.μ F ⟨b⟩ ⟨a⟩

/-- Characterisation (commutativity): every system satisfies
`μ_{b,a} ∘ β = L(a + b = b + a) ∘ μ_{a,b}`, the compatibility with the commutativity constraint
that systems coming from `H`-bundles have. Catches a carrier of monoidal functors that need not
be braided.
Catalogue: rt-con-h-bundle-compatible-system-line-bundles-indexed-character-la. -/
theorem isSymmetric (L : CharacterLineBundles Λ C) : IsSymmetric L.toFunctor := fun a b =>
  Functor.LaxBraided.braided (F := L.toFunctor) ⟨a⟩ ⟨b⟩

/-- Characterisation: each `L_λ` is invertible, `L_λ ⊗ L_{-λ} ≅ 𝟙`. Catches a lax system (maps
`L_λ ⊗ L_μ → L_{λ+μ}` that need not be isomorphisms).
Catalogue: rt-con-h-bundle-compatible-system-line-bundles-indexed-character-la. -/
theorem nonempty_tensor_neg_iso (L : CharacterLineBundles Λ C) (l : Λ) :
    Nonempty (L.toFunctor.obj ⟨l⟩ ⊗ L.toFunctor.obj ⟨-l⟩ ≅ 𝟙_ C) :=
  ⟨Functor.Monoidal.μIso L.toFunctor ⟨l⟩ ⟨-l⟩ ≪≫ L.toFunctor.mapIso
    (Discrete.eqToIso (X := ⟨l⟩ ⊗ ⟨-l⟩) (Y := 𝟙_ (Discrete Λ)) (add_neg_cancel l)) ≪≫
      (Functor.Monoidal.εIso L.toFunctor).symm⟩

/-- Characterisation: a morphism of systems `α : L → L'` is compatible with the multiplications,
`α_{λ+μ} ∘ (L_λ ⊗ L_μ → L_{λ+μ}) = (L'_λ ⊗ L'_μ → L'_{λ+μ}) ∘ (α_λ ⊗ α_μ)`. Catches a category of
plain natural transformations (the morphisms must be monoidal).
Catalogue: rt-con-h-bundle-compatible-system-line-bundles-indexed-character-la. -/
theorem hom_app_comp_μ {L L' : CharacterLineBundles Λ C} (α : L ⟶ L') (a b : Λ) :
    Functor.LaxMonoidal.μ L.toFunctor ⟨a⟩ ⟨b⟩ ≫ α.hom.hom.app (⟨a⟩ ⊗ ⟨b⟩) =
      (α.hom.hom.app ⟨a⟩ ⊗ₘ α.hom.hom.app ⟨b⟩) ≫ Functor.LaxMonoidal.μ L'.toFunctor ⟨a⟩ ⟨b⟩ :=
  α.hom.isMonoidal.tensor _ _

/-- Degenerate: the line bundle at the zero character is trivial, `L_0 ≅ 𝟙`. Catches a lax system.
Catalogue: rt-con-h-bundle-compatible-system-line-bundles-indexed-character-la. -/
theorem nonempty_zero_iso (L : CharacterLineBundles Λ C) :
    Nonempty (L.toFunctor.obj ⟨0⟩ ≅ 𝟙_ C) :=
  ⟨(Functor.Monoidal.εIso L.toFunctor).symm⟩

/-- The trivial system `λ ↦ 𝟙` (the trivial `H`-bundle) on `ℤ`, in the discrete monoidal category
`ℤ`. -/
def trivialSystem : CharacterLineBundles ℤ (Discrete ℤ) where
  toFunctor := Discrete.addMonoidalFunctor (0 : ℤ →+ ℤ)

/-- Degenerate: every line bundle of the trivial system is the unit. Catches a carrier whose
values are not the line bundles themselves.
Catalogue: rt-con-h-bundle-compatible-system-line-bundles-indexed-character-la. -/
theorem trivialSystem_obj (l : ℤ) : trivialSystem.toFunctor.obj ⟨l⟩ = 𝟙_ (Discrete ℤ) := rfl

/-- `F_λ̌` has `L_μ = Ω^{⟨μ, λ̌⟩}`. Catches push-forward along `-λ̌` and precomposition with
`-f` in `map`. Catalogue: rt-con-h-bundle-f-associated-cocharacter. -/
theorem ofCocharacter_obj (Ω : CharacterLineBundles ℤ C) (χ : Λ →+ ℤ) (μ : Λ) :
    (Ω.ofCocharacter χ).toFunctor.obj ⟨μ⟩ = Ω.toFunctor.obj ⟨χ μ⟩ := rfl

/-- Test, concrete: for the universal system `n ↦ n` on `Discrete ℤ` and `λ̌ = 2`,
`L_3 = Ω^6`. Catches a sign or a scaling error in `map` or `ofCocharacter`.
Catalogue: rt-con-h-bundle-f-associated-cocharacter. -/
theorem ofCocharacter_two_obj_three :
    ((⟨Discrete.addMonoidalFunctor (AddMonoidHom.id ℤ)⟩ : CharacterLineBundles ℤ (Discrete ℤ)
      ).ofCocharacter (2 • AddMonoidHom.id ℤ)).toFunctor.obj ⟨3⟩ = ⟨6⟩ := by
  rfl

/-- Degenerate: for the trivial cocharacter, `F_0` is the trivial `H`-bundle, `L_μ ≅ 𝟙`.
Catalogue: rt-con-h-bundle-f-associated-cocharacter. -/
theorem nonempty_ofCocharacter_zero_iso (Ω : CharacterLineBundles ℤ C) (μ : Λ) :
    Nonempty ((Ω.ofCocharacter (0 : Λ →+ ℤ)).toFunctor.obj ⟨μ⟩ ≅ 𝟙_ C) :=
  ⟨(Functor.Monoidal.εIso Ω.toFunctor).symm⟩

section universalGm

variable {k : Type} [CommRing k] {G : Type} [Group G] (χ : G →* kˣ)

/-- The character `χ^n : G → kˣ` as a one-dimensional representation of `G` on `k`. -/
noncomputable def charRep (n : ℤ) : Representation k G k where
  toFun g := ((χ g ^ n : kˣ) : k) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_zpow, mul_comm]

/-- `g` acts on `k_{χ^n}` by multiplication by `χ(g)^n`. -/
@[simp] theorem charRep_apply (n : ℤ) (g : G) (x : k) :
    charRep χ n g x = ((χ g ^ n : kˣ) : k) * x := rfl

/-- The line bundles `n ↦ k_{χ^n}` on `BG`; the maps of `Discrete ℤ` go to identities of `k`. -/
noncomputable def charFunctor : Discrete ℤ ⥤ Rep k G where
  obj n := Rep.of (charRep χ n.as)
  map f := Rep.ofHom ⟨LinearMap.id, fun g => by rw [Discrete.eq_of_hom f]; rfl⟩

/-- `k_{χ^m} ⊗ k_{χ^n} ≅ k_{χ^{m+n}}`, `a ⊗ b ↦ a b`. -/
noncomputable def charMu (m n : ℤ) :
    (charFunctor χ).obj ⟨m⟩ ⊗ (charFunctor χ).obj ⟨n⟩ ≅ (charFunctor χ).obj ⟨m + n⟩ :=
  Rep.mkIso (.mk (TensorProduct.lid k k) fun g => by
    refine TensorProduct.ext' fun x y => ?_
    have h (x y : k) : ((χ g ^ m : kˣ) : k) * x * (((χ g ^ n : kˣ) : k) * y) =
        ((χ g ^ (m + n) : kˣ) : k) * (x * y) := by
      rw [zpow_add, Units.val_mul]; ring
    exact h x y)

/-- `𝟙 ≅ k_{χ^0}`, the identity of `k`. -/
noncomputable def charEps : 𝟙_ (Rep k G) ≅ (charFunctor χ).obj ⟨0⟩ :=
  Rep.mkIso (.mk (LinearEquiv.refl k k) fun g => by ext; simp)

/-- The multiplication `k_{χ^m} ⊗ k_{χ^n} ≅ k_{χ^{m+n}}` is associative and unital. -/
noncomputable instance charFunctorMonoidal : (charFunctor χ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := charEps χ
    μIso := fun m n => charMu χ m.as n.as
    μIso_hom_natural_left := by
      rintro ⟨a⟩ ⟨b⟩ ⟨⟨⟨⟩⟩⟩ ⟨c⟩
      ext1; ext1
      refine TensorProduct.ext' fun x y => ?_
      simp [charMu, charFunctor]
    μIso_hom_natural_right := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨⟨⟨⟩⟩⟩
      ext1; ext1
      refine TensorProduct.ext' fun x y => ?_
      simp [charMu, charFunctor]
    associativity := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
      ext1; ext1
      refine TensorProduct.ext_threefold fun x y z => ?_
      have h (x y z : k) : x * y * z = x * (y * z) := mul_assoc x y z
      exact h x y z
    left_unitality := by
      rintro ⟨a⟩
      ext1; ext1
      refine TensorProduct.ext' fun x y => ?_
      rfl
    right_unitality := by
      rintro ⟨a⟩
      ext1; ext1
      refine TensorProduct.ext' fun x y => ?_
      exact mul_comm (y : k) (x : k) }

/-- The multiplication `k_{χ^m} ⊗ k_{χ^n} ≅ k_{χ^{m+n}}` commutes with the symmetry of `Rep k G`
(`ab = ba`). -/
noncomputable instance charFunctorBraided : (charFunctor χ).Braided :=
  { charFunctorMonoidal χ with
    braided := by
      rintro ⟨a⟩ ⟨b⟩
      ext1; ext1
      refine TensorProduct.ext' fun (x y : k) => ?_
      exact mul_comm x y }

end universalGm

/-- The universal `𝔾_m`-bundle `pt → B𝔾_m` over `ℚ` (`H = 𝔾_m`, `Λ = ℤ`), seen on `ℚ`-points: the
line bundles on `B ℚˣ` are `L_n = ℚ` with `t` acting by `tⁿ`, `L_m ⊗ L_n ≅ L_{m+n}` by `a ⊗ b ↦ ab`,
braided because multiplication in `ℚ` commutes (`charFunctorBraided`).
See more: frenkel-langlands-loop-groups, §4.2.3, unnumbered, p. 111.
Catalogue: rt-con-h-bundle-compatible-system-line-bundles-indexed-character-la. -/
noncomputable def universalGm : CharacterLineBundles ℤ (Rep ℚ ℚˣ) :=
  ⟨charFunctor (MonoidHom.id ℚˣ)⟩

/-- In `universalGm`, `2 ∈ ℚˣ` acts on `L_3` by `2³ = 8`. Catches the trivial system
(`t` acting by `1`) and a sign or scaling error in the character `t ↦ tⁿ`.
Catalogue: rt-con-h-bundle-compatible-system-line-bundles-indexed-character-la. -/
theorem universalGm_rho_three :
    (universalGm.toFunctor.obj ⟨3⟩).ρ (Units.mk0 2 two_ne_zero) = (8 : ℚ) • LinearMap.id := by
  have h (x : ℚ) : ((Units.mk0 (2 : ℚ) two_ne_zero ^ (3 : ℤ) : ℚˣ) : ℚ) * x = 8 • x := by
    norm_num
  exact LinearMap.ext fun x => h x

section Cocycle

/-- The constant system `x ↦ ℚ` on `ℤ²`, in `ℚ`-lines. -/
abbrev cocycleFunctor : Discrete (ℤ × ℤ) ⥤ ModuleCat.{0} ℚ :=
  (Functor.const _).obj (ModuleCat.of ℚ ℚ)

/-- `ℚ ⊗ ℚ ≅ ℚ`, `a ⊗ b ↦ 2^{x₂ y₁} a b`. -/
noncomputable def cocycleMu (x y : ℤ × ℤ) :
    ModuleCat.of ℚ ℚ ⊗ ModuleCat.of ℚ ℚ ≅ ModuleCat.of ℚ ℚ :=
  LinearEquiv.toModuleIso ((TensorProduct.lid ℚ ℚ).trans
    (LinearEquiv.smulOfUnit (Units.mk0 ((2 : ℚ) ^ (x.2 * y.1)) (by positivity))))

theorem cocycleMu_hom_tmul (x y : ℤ × ℤ) (a b : ℚ) :
    (cocycleMu x y).hom (a ⊗ₜ b) = (2 : ℚ) ^ (x.2 * y.1) * (a * b) := by
  simp only [cocycleMu, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, smul_eq_mul,
    LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply, Units.smul_mk0]
  exact congrArg _ (TensorProduct.lid_tmul b a)

/-- The `2^{x₂ y₁}`-cocycle system: `L_x = ℚ`, `μ_{x,y} = 2^{x₂ y₁}`, `ε = id`. It is associative
and unital because `x₂ y₁` is bilinear, so it is a monoidal functor `Discrete ℤ² ⥤ ModuleCat ℚ`. -/
@[instance_reducible]
noncomputable def cocycleMonoidal : cocycleFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := Iso.refl _
    μIso := fun x y => cocycleMu x.as y.as
    μIso_hom_natural_left := by
      rintro ⟨a⟩ ⟨b⟩ ⟨⟨⟨⟩⟩⟩ ⟨c⟩
      ext1
      refine TensorProduct.ext' fun x y => ?_
      simp
    μIso_hom_natural_right := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨⟨⟨⟩⟩⟩
      ext1
      refine TensorProduct.ext' fun x y => ?_
      simp
    associativity := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
      ext1
      refine TensorProduct.ext_threefold fun (x y z : ℚ) => ?_
      change (cocycleMu (a + b) c).hom ((cocycleMu a b).hom (x ⊗ₜ y) ⊗ₜ z) =
        (cocycleMu a (b + c)).hom (x ⊗ₜ (cocycleMu b c).hom (y ⊗ₜ z))
      rw [cocycleMu_hom_tmul, cocycleMu_hom_tmul, cocycleMu_hom_tmul, cocycleMu_hom_tmul]
      have e : (a + b).2 * c.1 + a.2 * b.1 = a.2 * (b + c).1 + b.2 * c.1 := by
        simp only [Prod.fst_add, Prod.snd_add]; ring
      calc _ = (2 : ℚ) ^ ((a + b).2 * c.1 + a.2 * b.1) * (x * y * z) := by
            rw [zpow_add₀ two_ne_zero]; ring
        _ = _ := by rw [e, zpow_add₀ two_ne_zero]; ring
    left_unitality := by
      rintro ⟨a⟩
      ext1
      refine TensorProduct.ext' fun x y => ?_
      change x • y = (cocycleMu 0 a).hom (x ⊗ₜ y)
      rw [cocycleMu_hom_tmul]
      simp
    right_unitality := by
      rintro ⟨a⟩
      ext1
      refine TensorProduct.ext' fun x y => ?_
      change y • x = (cocycleMu a 0).hom (x ⊗ₜ y)
      rw [cocycleMu_hom_tmul]
      simp [mul_comm] }

theorem cocycle_μ (x y : Discrete (ℤ × ℤ)) :
    @Functor.LaxMonoidal.μ _ _ _ _ _ _ cocycleFunctor cocycleMonoidal.toLaxMonoidal x y =
      (cocycleMu x.as y.as).hom :=
  rfl

/-- The cocycle system is not symmetric: `μ_{(0,1),(1,0)} = 2` but `μ_{(1,0),(0,1)} ∘ β = 1`. -/
theorem not_isSymmetric_cocycle :
    ¬ @IsSymmetric _ _ _ _ _ _ cocycleFunctor cocycleMonoidal.toLaxMonoidal := by
  intro h
  have h1 := h (0, 1) (1, 0)
  rw [cocycle_μ, cocycle_μ] at h1
  have h2 := congrArg (fun f => ModuleCat.Hom.hom f ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) h1
  change (cocycleMu (0, 1) (1, 0)).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
    (cocycleMu (1, 0) (0, 1)).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) at h2
  rw [cocycleMu_hom_tmul, cocycleMu_hom_tmul] at h2
  norm_num at h2

/-- Non-instance (rank 2): over `Λ = ℤ × ℤ`, the `2^{x₂ y₁}`-cocycle system into `ModuleCat ℚ` is a
monoidal functor (associative, unital) but is not symmetric, so it underlies no
`CharacterLineBundles`: no system has this functor and this monoidal structure. Every
`𝔾_m²`-bundle on a point is trivial with a symmetric system, so the monoidal carrier admitted a
system from no `H`-bundle (monoidal functors `Discrete ℤ² ⥤ Lines` are classified by
`H²(ℤ², ℚˣ) ≠ 0`). Catches the carrier without commutativity.
Catalogue: rt-con-h-bundle-compatible-system-line-bundles-indexed-character-la. -/
theorem not_exists_cocycleSystem : ¬ ∃ L : CharacterLineBundles (ℤ × ℤ) (ModuleCat.{0} ℚ),
    ∃ _ : L.toFunctor = cocycleFunctor, HEq L.braided.toMonoidal cocycleMonoidal := by
  rintro ⟨L, h, he⟩
  have key : ∀ (F : Discrete (ℤ × ℤ) ⥤ ModuleCat.{0} ℚ) (i : F.Monoidal), F = cocycleFunctor →
      HEq i cocycleMonoidal → @IsSymmetric _ _ _ _ _ _ F i.toLaxMonoidal → False := by
    rintro F i rfl he hs
    rw [eq_of_heq he] at hs
    exact not_isSymmetric_cocycle hs
  exact key L.toFunctor L.braided.toMonoidal h he (isSymmetric L)

end Cocycle

end CategoryTheory.CharacterLineBundles
