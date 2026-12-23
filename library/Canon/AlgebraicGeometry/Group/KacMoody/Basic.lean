import Canon.AlgebraicGeometry.Group.KacMoody.Lattice
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
open ComplementaryLemmas CategoryTheory

universe u

namespace KacMoodyRootDatum
variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (D : KacMoodyRootDatum I X)

/-- Auxiliary: a Kac–Moody Tits system of type `D` on a group `G` over a field `k`: a Borel
subgroup `B`, its unipotent radical `U`, `N` with `N → W` (`W` the Coxeter group of `A`) of kernel
`T = B ∩ N`, the torus `T = Hom(X, kˣ)`, simple root groups `x_i`; the BN-pair axioms, `B = T ⋉ U`,
the actions of `T` on `x_i` (through `α_i`) and of `N` on `T` (through `s_i`), and the positive
real root groups `n x_i(k) n⁻¹` (`ℓ(w s_i) > ℓ(w)`) in `U`. Wider than the Kac–Moody groups (with
`S` on `G`, `G × H` is one for every group `H`); the Kac–Moody group is `MinimalKacMoodyGroup`.
See more: amrw-koszul-tilting, §1.3, unnumbered (prose).
Catalogue: infrastructure (auxiliary Kac–Moody Tits system, for the Bruhat decomposition). -/
structure TitsSystem (k : Type*) [Field k] (G : Type*) [Group G] where
  /-- The Borel subgroup `B`. -/
  borel : Subgroup G
  /-- The unipotent radical `U` of `B`. -/
  unipotentRadical : Subgroup G
  /-- The subgroup `N`, with `N / T = W`. -/
  normalizer : Subgroup G
  /-- The torus `T(k) = Hom(X, kˣ) ↪ G`. -/
  torus : (Multiplicative X →* kˣ) →* G
  /-- The projection `N → W`. -/
  toWeyl : normalizer →* D.cartan.toCoxeterMatrix.Group
  /-- The simple root groups `x_i : 𝔾_a(k) → U_{α_i}`. -/
  rootHom : I → Multiplicative k →* G
  torus_injective : Function.Injective torus
  rootHom_injective : ∀ i, Function.Injective (rootHom i)
  torus_range : torus.range = borel ⊓ normalizer
  toWeyl_surjective : Function.Surjective toWeyl
  toWeyl_eq_one_iff : ∀ n : normalizer, toWeyl n = 1 ↔ (n : G) ∈ borel
  sup_eq_top : borel ⊔ normalizer = ⊤
  /-- `s B w ⊆ B w B ∪ B s w B`. -/
  bruhat : ∀ (i : I) (n m : normalizer), toWeyl n = D.cartan.toCoxeterMatrix.simple i →
    ∀ b ∈ borel, ∃ b₁ ∈ borel, ∃ b₂ ∈ borel,
      (n : G) * b * m = b₁ * m * b₂ ∨ (n : G) * b * m = b₁ * (n * m : normalizer) * b₂
  /-- `s B s ≠ B`. -/
  not_normalizes : ∀ (i : I) (n : normalizer), toWeyl n = D.cartan.toCoxeterMatrix.simple i →
    ∃ b ∈ borel, (n : G) * b * (n : G)⁻¹ ∉ borel
  unipotentRadical_le : unipotentRadical ≤ borel
  unipotentRadical_normal : ∀ b ∈ borel, ∀ u ∈ unipotentRadical, b * u * b⁻¹ ∈ unipotentRadical
  torus_sup : torus.range ⊔ unipotentRadical = borel
  torus_inf : torus.range ⊓ unipotentRadical = ⊥
  /-- `t x_i(a) t⁻¹ = x_i(t(α_i) a)`. -/
  torus_conj_rootHom : ∀ (i : I) (t : Multiplicative X →* kˣ) (a : k),
    torus t * rootHom i (.ofAdd a) * (torus t)⁻¹ =
      rootHom i (.ofAdd ((t (.ofAdd (D.root i)) : k) * a))
  /-- `n t n⁻¹ = s_i(t) = t ∘ s_i` for `n ↦ s_i`, `s_i(x) = x - ⟨α_i^∨, x⟩ α_i`. -/
  normalizer_conj_torus : ∀ (i : I) (n : normalizer),
    toWeyl n = D.cartan.toCoxeterMatrix.simple i → ∀ t : Multiplicative X →* kˣ,
      (n : G) * torus t * (n : G)⁻¹ = torus (t.comp (AddMonoidHom.toMultiplicative
        (LinearMap.id - (D.coroot i).smulRight (D.root i)).toAddMonoidHom))
  /-- The root group `U_{w α_i} = n x_i(k) n⁻¹` lies in `U` when `w α_i > 0`. -/
  conj_rootHom_mem : ∀ (i : I) (n : normalizer) (a : Multiplicative k),
    D.cartan.toCoxeterMatrix.toCoxeterSystem.length (toWeyl n) <
      D.cartan.toCoxeterMatrix.toCoxeterSystem.length
        (toWeyl n * D.cartan.toCoxeterMatrix.simple i) →
    (n : G) * rootHom i a * (n : G)⁻¹ ∈ unipotentRadical

end KacMoodyRootDatum

namespace ComplementaryLemmas.MinimalKacMoody
variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The free product of the torus `Hom(X, kˣ)` and of the root groups `x_i(k)` and `x_{-i}(k)`,
which are copies of the additive group of `k`. -/
abbrev Words (I X k : Type*) [AddCommGroup X] [Field k] : Type _ :=
  Monoid.Coprod (Multiplicative X →* kˣ) (Monoid.CoprodI fun _ : ℤˣ × I ↦ Multiplicative k)

/-- The action of words in the torus and the root groups on `M ⊗ k`, for an integrable lattice
`M`. -/
def wordAction (k : Type*) [Field k] {D : KacMoodyRootDatum I X} (M : IntegrableLattice D) :
    Words I X k →* Module.End k (M.basis →₀ k) :=
  Monoid.Coprod.lift (M.torusEnd k) (Monoid.CoprodI.lift fun p ↦ M.rootEnd k p.1 p.2)

/-- The words that act trivially on all integrable lattices. -/
def trivialWords (D : KacMoodyRootDatum I X) (k : Type*) [Field k] : Subgroup (Words I X k) :=
  ⨅ M : IntegrableLattice D, (wordAction k M).ker

instance (D : KacMoodyRootDatum I X) (k : Type*) [Field k] : (trivialWords D k).Normal :=
  Subgroup.normal_iInf_normal fun _ ↦ inferInstance

end ComplementaryLemmas.MinimalKacMoody

namespace KacMoodyRootDatum
variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (D : KacMoodyRootDatum I X) (k : Type*) [Field k]

/-- The minimal Kac–Moody group `G(k)` of type `D` over a field `k`, as Kac and Peterson define it:
it is generated by the torus `T = Hom(X, kˣ)` and by the root groups `x_i(k)` and `x_{-i}(k)` of the
simple roots and their negatives, and two words in these generators are equal in `G(k)` if and only
if they act in the same way on `M ⊗ k` for every integrable lattice `M`.  That this is also the
group which Tits defines by generators and relations is not proved here.
See more: amrw-koszul-tilting, §1.3, unnumbered (prose).
Catalogue: rt-con-general-kac-moody-group-borel-unipotent-radical. -/
def MinimalKacMoodyGroup : Type _ :=
  ComplementaryLemmas.MinimalKacMoody.Words I X k ⧸ ComplementaryLemmas.MinimalKacMoody.trivialWords D k

instance : Group (D.MinimalKacMoodyGroup k) :=
  inferInstanceAs (Group (_ ⧸ ComplementaryLemmas.MinimalKacMoody.trivialWords D k))

end KacMoodyRootDatum

namespace ComplementaryLemmas.MinimalKacMoody
variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (D : KacMoodyRootDatum I X) (k : Type*) [Field k]

/-- The torus `T = Hom(X, kˣ) → G`. -/
def torus : (Multiplicative X →* kˣ) →* D.MinimalKacMoodyGroup k :=
  (QuotientGroup.mk' (trivialWords D k)).comp Monoid.Coprod.inl

/-- The simple root groups `x_i : k → G` (for `s = 1`) and `x_{-i} : k → G` (for `s = -1`). -/
def rootHom (s : ℤˣ) (i : I) : Multiplicative k →* D.MinimalKacMoodyGroup k :=
  (QuotientGroup.mk' (trivialWords D k)).comp (Monoid.Coprod.inr.comp
    (Monoid.CoprodI.of (M := fun _ : ℤˣ × I ↦ Multiplicative k) (i := (s, i))))

variable {D} in
/-- The action of the Kac–Moody group on `M ⊗ k`, for an integrable lattice `M`. -/
def rep (M : IntegrableLattice D) : D.MinimalKacMoodyGroup k →* Module.End k (M.basis →₀ k) :=
  QuotientGroup.lift (trivialWords D k) (wordAction k M) fun _ h ↦ Subgroup.mem_iInf.1 h M

/-- The lift `n_{i_1} ⋯ n_{i_r}` of the Weyl group element `s_{i_1} ⋯ s_{i_r}`, where
`n_i = x_i(1) x_{-i}(-1) x_i(1)`. -/
def weylLift (w : List I) : D.MinimalKacMoodyGroup k :=
  (w.map fun i ↦ rootHom D k 1 i (.ofAdd 1) * rootHom D k (-1) i (.ofAdd (-1)) *
    rootHom D k 1 i (.ofAdd 1)).prod

variable [DecidableEq I]

/-- The group generated by the root groups `n_w x_i(k) n_w⁻¹` of the positive real roots `w α_i`
(for `s = 1`), or by the root groups `n_w x_{-i}(k) n_w⁻¹` of their negatives (for `s = -1`). -/
def realRootGroup (s : ℤˣ) : Subgroup (D.MinimalKacMoodyGroup k) :=
  Subgroup.closure {g | ∃ (w : List I) (i : I) (a : Multiplicative k),
    D.cartan.toCoxeterMatrix.toCoxeterSystem.IsReduced (w ++ [i]) ∧
      g = weylLift D k w * rootHom D k s i a * (weylLift D k w)⁻¹}

/-- The unipotent radical `U` of the Borel subgroup, generated by the root groups of the positive
real roots.
See more: amrw-koszul-tilting, §1.3, unnumbered (prose).
Catalogue: rt-con-general-kac-moody-group-borel-unipotent-radical. -/
def unipotentRadical : Subgroup (D.MinimalKacMoodyGroup k) := realRootGroup D k 1

/-- The Borel subgroup `B = T U`.
See more: amrw-koszul-tilting, §1.3, unnumbered (prose).
Catalogue: rt-con-general-kac-moody-group-borel-unipotent-radical. -/
def borel : Subgroup (D.MinimalKacMoodyGroup k) := (torus D k).range ⊔ unipotentRadical D k

end ComplementaryLemmas.MinimalKacMoody

namespace KacMoodyRootDatum
variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (D : KacMoodyRootDatum I X)

/-- The negative unipotent radical `U⁻`, generated by the root groups of the negative real roots.
See more: amrw-koszul-tilting, §1.3, unnumbered (prose); the twin structure of the notion's
characterisation (Kac–Peterson).
Catalogue: rt-con-general-kac-moody-group-borel-unipotent-radical. -/
def MinimalKacMoodyGroup.unipotentRadicalNeg (k : Type*) [Field k] :
    Subgroup (D.MinimalKacMoodyGroup k) := MinimalKacMoody.realRootGroup D k (-1)

/-- The negative Borel subgroup `B⁻ = T U⁻`.
See more: amrw-koszul-tilting, §1.3, unnumbered (prose); the twin structure of the notion's
characterisation (Kac–Peterson).
Catalogue: rt-con-general-kac-moody-group-borel-unipotent-radical. -/
def MinimalKacMoodyGroup.borelNeg (k : Type*) [Field k] : Subgroup (D.MinimalKacMoodyGroup k) :=
  (MinimalKacMoody.torus D k).range ⊔ unipotentRadicalNeg D k

end KacMoodyRootDatum

namespace ComplementaryLemmas.IntegralKacMoody
variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (D : KacMoodyRootDatum I X)

/-- The ring of functions on the minimal Kac–Moody group `G(ℚ)` that is generated by the matrix
entries of all integrable lattices. -/
def regularFunctions : Subring (D.MinimalKacMoodyGroup ℚ → ℚ) :=
  Subring.closure {f | ∃ (M : IntegrableLattice D) (b b' : M.basis),
    f = fun g ↦ MinimalKacMoody.rep ℚ M g (.single b 1) b'}

variable [DecidableEq I]

/-- The Schubert piece `P_{i_1} ⋯ P_{i_r} B` of `G(ℚ)`, where `P_i` is the subgroup generated by `B`
and `x_{-i}(ℚ)`. -/
def schubertPiece : List I → Set (D.MinimalKacMoodyGroup ℚ)
  | [] => MinimalKacMoody.borel D ℚ
  | i :: w => {g | ∃ p ∈ MinimalKacMoody.borel D ℚ ⊔ (MinimalKacMoody.rootHom D ℚ (-1) i).range,
      ∃ h ∈ schubertPiece w, g = p * h}

end ComplementaryLemmas.IntegralKacMoody

namespace KacMoodyRootDatum
variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (D : KacMoodyRootDatum I X)

/-- Mathieu's integral Kac–Moody group `G_ℤ ⊇ B_ℤ ⊇ U_ℤ`, a group ind-scheme over `ℤ`, by its points
on commutative rings.  Let `A` be the ring of functions on the minimal group `G(ℚ)` that is
generated by the matrix entries of all integrable lattices.  The restrictions of these functions to
a Schubert piece `P_{i_1} ⋯ P_{i_r} B` form the coordinate ring of an affine scheme, flat over `ℤ`,
and `G_ℤ` is the union of these schemes: its points over `R` are the homomorphisms `A → R` that kill
every function vanishing on a suitable piece.  The multiplication of `G_ℤ` extends that of `G(ℚ)`,
and `B_ℤ` and `U_ℤ` are the closures of `B(ℚ)` and `U(ℚ)`.  These laws determine `G_ℤ` up to
isomorphism.  It is not proved here that such a group exists for every `D`, nor that the coordinate
rings of Mathieu's construction are the rings described above; in type `A₁` the group is `SL₂`.
See more: amrw-koszul-tilting, §2.2, unnumbered (prose).
Catalogue: rt-con-integral-kac-moody-group-scheme-borel-base-change. -/
structure IntegralKacMoodyGroup where
  /-- The points `R ↦ G_ℤ(R)`. -/
  functor : CommRingCat.{u} ⥤ GrpCat.{u}
  /-- The values of the regular functions at a point. -/
  value {R : CommRingCat.{u}} (g : functor.obj R) : IntegralKacMoody.regularFunctions D →+* R
  value_map {R S : CommRingCat.{u}} (φ : R ⟶ S) (g : functor.obj R) :
    value ((functor.map φ).hom g) = φ.hom.comp (value g)
  value_injective (R : CommRingCat.{u}) : Function.Injective (value (R := R))
  /-- The points are the homomorphisms that are supported on a Schubert piece. -/
  mem_range_value {R : CommRingCat.{u}} (χ : IntegralKacMoody.regularFunctions D →+* R) :
    χ ∈ Set.range (value (R := R)) ↔ ∃ w, ∀ f : IntegralKacMoody.regularFunctions D,
      (∀ g ∈ IntegralKacMoody.schubertPiece D w, f.1 g = 0) → χ f = 0
  /-- The homomorphism `G(ℚ) → G_ℤ(ℚ)` from the minimal group. -/
  ofMinimal : D.MinimalKacMoodyGroup ℚ →* functor.obj (.of (ULift ℚ))
  value_ofMinimal (g : D.MinimalKacMoodyGroup ℚ) (f : IntegralKacMoody.regularFunctions D) :
    value (ofMinimal g) f = ⟨f.1 g⟩
  /-- The Borel subgroup `B_ℤ(R)`. -/
  borel (R : CommRingCat.{u}) : Subgroup (functor.obj R)
  mem_borel {R : CommRingCat.{u}} (g : functor.obj R) : g ∈ borel R ↔
    ∀ f : IntegralKacMoody.regularFunctions D,
      (∀ b ∈ MinimalKacMoody.borel D ℚ, f.1 b = 0) → value g f = 0
  /-- The pro-unipotent radical `U_ℤ(R)` of `B_ℤ(R)`. -/
  unipotentRadical (R : CommRingCat.{u}) : Subgroup (functor.obj R)
  mem_unipotentRadical {R : CommRingCat.{u}} (g : functor.obj R) : g ∈ unipotentRadical R ↔
    ∀ f : IntegralKacMoody.regularFunctions D,
      (∀ b ∈ MinimalKacMoody.unipotentRadical D ℚ, f.1 b = 0) → value g f = 0

namespace IntegralKacMoodyGroup
variable {D} (G : IntegralKacMoodyGroup.{u} D) (k : Type u) [CommRing k]

/-- The base change `G = G_ℤ ×_ℤ k` (AMRW: `k = ℂ`), by its points on `k`-algebras `A`: `G_ℤ(A)`.
See more: amrw-koszul-tilting, §2.2, unnumbered (prose).
Catalogue: rt-con-integral-kac-moody-group-scheme-borel-base-change. -/
def baseChange : CommAlgCat.{u} k ⥤ GrpCat.{u} := forget₂ (CommAlgCat.{u} k) CommRingCat ⋙ G.functor

/-- The Borel subgroup `B = B_ℤ ×_ℤ k` of the base change: `B(A) = B_ℤ(A)`.
See more: amrw-koszul-tilting, §2.2, unnumbered (prose).
Catalogue: rt-con-integral-kac-moody-group-scheme-borel-base-change. -/
def baseChangeBorel (A : CommAlgCat.{u} k) : Subgroup ((G.baseChange k).obj A) := G.borel _

/-- The unipotent radical `U = U_ℤ ×_ℤ k` of the base change: `U(A) = U_ℤ(A)`.
See more: amrw-koszul-tilting, §2.2, unnumbered (prose).
Catalogue: rt-con-integral-kac-moody-group-scheme-borel-base-change. -/
def baseChangeUnipotentRadical (A : CommAlgCat.{u} k) : Subgroup ((G.baseChange k).obj A) :=
  G.unipotentRadical _

end IntegralKacMoodyGroup
end KacMoodyRootDatum

namespace Submodule

/-- The building of `GL(V)` as the incidence graph of the proper nonzero subspaces of `V`, two
being adjacent when distinct and one contains the other (for `V = 𝔽₂³`: 7 lines, 7 planes,
21 edges, bipartite); its flag complex is the Tits building of `GL(V)`, `GL(V)` acting by `map`.
See more: webb-finite-group-rep-theory, p. 279, prose.
Catalogue: rt-con-tits-building. -/
def incidenceGraph (k V : Type*) [DivisionRing k] [AddCommGroup V] [Module k V] :
    SimpleGraph {W : Submodule k V // W ≠ ⊥ ∧ W ≠ ⊤} :=
  SimpleGraph.fromRel fun W W' ↦ W.1 ≤ W'.1

end Submodule
