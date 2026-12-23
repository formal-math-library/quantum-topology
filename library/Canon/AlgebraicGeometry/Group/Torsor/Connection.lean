import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Canon.AlgebraicGeometry.Stack.ClassifyingStack
import Canon.Geometry.Manifold.VectorBundle.FlatConnection.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.RingHom.FaithfullyFlat

universe u

open CategoryTheory Limits MonoidalCategory

namespace ComplementaryLemmas.Torsor

variable {k : Type u} [CommRing k]

/-- The points of a functor `F` on `k`-algebras glue along faithfully flat maps: for a faithfully
flat `R → S`, a point over `S` whose images under any two maps from `S` that agree on `R` are equal
(so its two images over `S ⊗_R S`) comes from exactly one point over `R`. A `k`-space is such a
functor that respects finite products.
See more: zhu-intro-affine-grassmannians, §0.3.1, (0.3.1). -/
def GluesPoints (F : CommAlgCat.{u} k ⥤ Type u) : Prop :=
  ∀ ⦃R S : CommAlgCat.{u} k⦄ (φ : R ⟶ S), φ.hom.toRingHom.FaithfullyFlat → ∀ e : F.obj S,
    (∀ ⦃T : CommAlgCat.{u} k⦄ (a b : S ⟶ T), φ ≫ a = φ ≫ b → F.map a e = F.map b e) →
      ∃! e₀ : F.obj R, F.map φ e₀ = e

variable {E X : CommAlgCat.{u} k ⥤ Type u} {π : E ⟶ X}

/-- The points of `E` above those of `X` glue along faithfully flat maps: the condition (0.3.1) on
`Spec R ×_X E` for every `Spec R → X`.
See more: zhu-intro-affine-grassmannians, §0.3.1, (0.3.1). -/
def Glues (π : E ⟶ X) : Prop :=
  ∀ ⦃R S : CommAlgCat.{u} k⦄ (φ : R ⟶ S), φ.hom.toRingHom.FaithfullyFlat →
    ∀ (x : X.obj R) (e : E.obj S), π.app S e = X.map φ x →
      (∀ ⦃T : CommAlgCat.{u} k⦄ (a b : S ⟶ T), φ ≫ a = φ ≫ b → E.map a e = E.map b e) →
        ∃! e₀ : E.obj R, π.app R e₀ = x ∧ E.map φ e₀ = e

/-- The points of a product `G × X` above those of `X` glue when the points of `G` do. -/
theorem glues_of_equiv_prod {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (e : ∀ R, E.obj R ≃ G.obj R × X.obj R)
    (hmap : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (p : E.obj R),
      e S (E.map φ p) = ((G.map φ).hom (e R p).1, X.map φ (e R p).2))
    (hπ : ∀ (R : CommAlgCat.{u} k) (p : E.obj R), π.app R p = (e R p).2)
    (hG : GluesPoints (G ⋙ forget GrpCat.{u})) : Glues π := by
  intro R S φ hφ x p hx hc
  obtain ⟨g, hg, hu⟩ := hG φ hφ (e S p).1 fun T a b h =>
    (congrArg Prod.fst (hmap a p)).symm.trans
      ((congrArg (fun q => (e T q).1) (hc a b h)).trans (congrArg Prod.fst (hmap b p)))
  have hg' : (G.map φ).hom g = (e S p).1 := hg
  refine ⟨(e R).symm (g, x), ⟨by rw [hπ, Equiv.apply_symm_apply], (e S).injective ?_⟩, ?_⟩
  · rw [hmap, Equiv.apply_symm_apply, hg', ← hx, hπ]
  · rintro q ⟨hq, rfl⟩
    refine (e R).eq_symm_apply.2 (Prod.ext (hu _ ?_) ((hπ R q).symm.trans hq))
    exact (congrArg Prod.fst (hmap φ q)).symm

end ComplementaryLemmas.Torsor

namespace AlgebraicGeometry.Prestack

open ComplementaryLemmas.Torsor

variable {k : Type u} [CommRing k]

/-- A `G`-torsor `π : E → X` over a prestack: `G` acts on `E` naturally in `R`, `π` is invariant,
for every `x ∈ X(R)` there is a faithfully flat `R → R'` with `Spec R' ×_X E ≅ Spec R' × G`
`G`-equivariantly (a point `e₀` over `x` whose orbit map is bijective onto every fibre), and `E` is
a `k`-space over `X`: its points above those of `X` glue along faithfully flat maps. The last is
asked when the points of `G` glue, as they do for the source's `k`-groups; for another functor `G`
to groups the trivial torsor `G × X` need not glue either.
See more: zhu-intro-affine-grassmannians, §0.3.3, prose.
Catalogue: rt-def-g-torsor.
Convention: `E` and `X` are presheaves of sets, and `E` is a `k`-space over `X`: its points over those of `X` glue along faithfully flat maps. Without this an affine group `G` could have torsors that are not schematic, against the last sentence of the definition. -/
class IsTorsor (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {E X : CommAlgCat.{u} k ⥤ Type u}
    [∀ R, MulAction (G.obj R) (E.obj R)] (π : E ⟶ X) : Prop where
  map_smul {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : G.obj R) (e : E.obj R) :
    E.map f (g • e) = (G.map f).hom g • E.map f e
  app_smul {R : CommAlgCat.{u} k} (g : G.obj R) (e : E.obj R) : π.app R (g • e) = π.app R e
  locallyTrivial (R : CommAlgCat.{u} k) (x : X.obj R) : ∃ (R' : CommAlgCat.{u} k) (φ : R ⟶ R'),
    φ.hom.toRingHom.FaithfullyFlat ∧ ∃ e₀ : E.obj R', π.app R' e₀ = X.map φ x ∧
      ∀ (S : CommAlgCat.{u} k) (ψ : R' ⟶ S) (e : E.obj S), π.app S e = X.map (φ ≫ ψ) x →
        ∃! g : G.obj S, g • E.map ψ e₀ = e
  /-- `E` is a `k`-space over `X`. The default proof is the one for a product `G × X`. -/
  glues : GluesPoints (G ⋙ forget GrpCat.{u}) → Glues π := by
    exact ComplementaryLemmas.Torsor.glues_of_equiv_prod (fun _ => Equiv.refl _) (fun _ _ => rfl)
      fun _ _ => rfl

end AlgebraicGeometry.Prestack

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- The module of `G`-equivariant maps `f : S → M`, `f (g • s) = g f(s)`, for a set `S` with a left
action of `G`; a `k`-module, `≅ M` when `S` is a torsor. For a torsor it is the twist
`M_S = S ×_G M` of the representation `M` by `S`.
The source twists by a torsor with a right action; here `S` carries the left action
`g • s = s·g⁻¹`. For a torsor the class `[s, m]` of `S ×_G M` (with `[s·g, m] = [s, g·m]`)
corresponds to the equivariant map `s·g ↦ g⁻¹·m`, and every equivariant map arises once. For a
`G`-set that is not a torsor the equivariant maps are in general not `S ×_G M`: for a one-point set
`S` they are the invariants `{m | g·m = m for all g}`, and `S ×_G M` is the module `M/⟨g·m − m⟩` of
coinvariants.
See more: frenkel-langlands-loop-groups, p. 91, prose.
Catalogue: rt-con-twist-representation-torsor. -/
def twistByGSet (ρ : Representation k G V) (S : Type*) [MulAction G S] : Submodule k (S → V) where
  carrier := {f | ∀ (g : G) (s : S), f (g • s) = ρ g (f s)}
  add_mem' := by intro f f' hf hf' g s; simp only [Pi.add_apply, hf g s, hf' g s, map_add]
  zero_mem' := by intro g s; simp only [Pi.zero_apply, map_zero]
  smul_mem' := by intro c f hf g s; simp only [Pi.smul_apply, hf g s, map_smul]

end Representation

namespace AlgebraicGeometry.PrincipalBundle

variable (G : Type*) [Group G] (k A B : Type u) [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B] [MulSemiringAction G B]
  [SMulCommClass G A B]

/-- The adjoint bundle `ad P = P ×^G 𝔤` of `P = Spec B → Spec A`, by its sections: the Lie algebra
of `G`-invariant vertical vector fields on `P` (`A`-linear derivations `D` with `D(g b) = g D(b)`).
It is the source's `Γ(P ×^G 𝔤)` when `G` acts through Zariski-dense `k`-points of a smooth affine
group (`IsDensePointsAction`, e.g. a connected group over an infinite field); for finitely many
points it can be larger (`𝔾_a(𝔽₂)` on `𝔽₂[X]` fixes `(X² + X) d/dX`).
See more: frenkel-lectures-langlands-cft, §7.3, p. 78, prose.
Catalogue: rt-def-adjoint-bundle. -/
def adjointBundle : LieSubalgebra A (Derivation A B B) where
  carrier := {D | ∀ (g : G) (b : B), D (g • b) = g • D b}
  add_mem' := by intro D D' hD hD' g b; simp only [Derivation.add_apply, hD g b, hD' g b, smul_add]
  zero_mem' := by intro g b; simp only [Derivation.zero_apply, smul_zero]
  smul_mem' := by
    intro a D hD g b
    rw [Derivation.smul_apply, Derivation.smul_apply, hD g b]
    exact (smul_comm g a _).symm
  lie_mem' := by
    intro D D' hD hD' g b
    rw [Derivation.commutator_apply, Derivation.commutator_apply, hD' g b, hD g b, hD g, hD' g]
    exact (smul_sub g _ _).symm

/-- The Atiyah algebra `E(P) = (π_* T_P)^G`: pairs `(D, δ)` of a `G`-invariant `k`-derivation `D`
of `B` and a `k`-derivation `δ` of `A` with `D ∘ π^* = π^* ∘ δ` (`D` lifts `δ`). It is the source's
object when `G` acts through Zariski-dense `k`-points (`IsDensePointsAction`), as for
`adjointBundle`.
See more: donagi-pantev-langlands-hitchin, §2, unnumbered, p. 13.
Catalogue: rt-def-atiyah-sequence. -/
def atiyahAlgebra : Submodule A (Derivation k B B × Derivation k A A) where
  carrier := {p | (∀ (g : G) (b : B), p.1 (g • b) = g • p.1 b) ∧
    ∀ a : A, p.1 (algebraMap A B a) = algebraMap A B (p.2 a)}
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨fun g b => ?_, fun a => ?_⟩
    · simp only [Prod.fst_add, Derivation.coe_add, Pi.add_apply, hp g b, hq g b, smul_add]
    · simp only [Prod.fst_add, Derivation.coe_add, Pi.add_apply, hp' a, hq' a, Prod.snd_add,
        map_add]
  zero_mem' := by
    refine ⟨fun g b => ?_, fun a => ?_⟩
    · simp only [Prod.fst_zero, Derivation.coe_zero, Pi.zero_apply, smul_zero]
    · simp only [Prod.fst_zero, Derivation.coe_zero, Pi.zero_apply, Prod.snd_zero, map_zero]
  smul_mem' := by
    rintro c p ⟨hp, hp'⟩; refine ⟨fun g b => ?_, fun a => ?_⟩
    · simp only [Prod.smul_fst, Derivation.smul_apply, hp g b]; exact (smul_comm g c _).symm
    · simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, hp' a, Algebra.smul_def,
        map_mul, Algebra.algebraMap_self, RingHom.id_apply]

/-- The anchor `σ : E(P) → T_C`, `(D, δ) ↦ δ`, induced from `dπ : T_P → π^* T_C`.
See more: donagi-pantev-langlands-hitchin, §2, unnumbered, p. 13.
Catalogue: rt-def-atiyah-sequence. -/
def atiyahAnchor : atiyahAlgebra G k A B →ₗ[A] Derivation k A A :=
  LinearMap.snd A _ _ ∘ₗ (atiyahAlgebra G k A B).subtype

/-- The inclusion `ad P → E(P)` of invariant vertical vector fields, `D ↦ (D, 0)`.
See more: donagi-pantev-langlands-hitchin, §2, unnumbered, p. 13.
Catalogue: rt-def-atiyah-sequence. -/
def adjointToAtiyah : adjointBundle G A B →ₗ[A] atiyahAlgebra G k A B where
  toFun D := ⟨(D.1.restrictScalars k, 0), show _ ∧ _ from
    ⟨fun g b => by simpa only [Derivation.restrictScalars_apply] using D.2 g b, fun a => by
      simp only [Derivation.restrictScalars_apply, Derivation.map_algebraMap, Derivation.coe_zero,
        Pi.zero_apply, map_zero]⟩⟩
  map_add' _ _ := Subtype.ext (Prod.ext (Derivation.ext fun _ => rfl) (add_zero 0).symm)
  map_smul' a _ := Subtype.ext (Prod.ext (Derivation.ext fun _ => rfl) (smul_zero a).symm)

/-- See more: donagi-pantev-langlands-hitchin, §2, unnumbered, p. 13.
Catalogue: rt-def-atiyah-sequence. -/
def atiyahSequence : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk (ModuleCat.ofHom (adjointToAtiyah G k A B))
    (ModuleCat.ofHom (atiyahAnchor G k A B)) (by ext x : 2; rfl)

/-- The connections `Conn(P)`: `A`-linear splittings `∇ : T_C → E(P)` of the anchor, `σ ∘ ∇ = id`
(the `1`-splittings `AtiyahSplitting (atiyahAnchor G k A B) 1` of the Atiyah sequence).
See more: beilinson-drinfeld-hitchin, §3.1.2, unnumbered.
See more: donagi-pantev-langlands-hitchin, §2, unnumbered, p. 13.
Catalogue: rt-con-torsor-connections-principal-bundle. -/
def connections : Set (Derivation k A A →ₗ[A] atiyahAlgebra G k A B) :=
  {c | atiyahAnchor G k A B ∘ₗ c = LinearMap.id}

/-- The action of `ad P ⊗ ω_C = Hom_A(T_C, ad P)` on `Conn(P)`: `∇ ↦ ∇ + ι ∘ φ`.
See more: beilinson-drinfeld-hitchin, §3.1.2, unnumbered.
Catalogue: rt-con-torsor-connections-principal-bundle. -/
def connectionVAdd (φ : Derivation k A A →ₗ[A] adjointBundle G A B) (c : connections G k A B) :
    connections G k A B :=
  ⟨c.1 + adjointToAtiyah G k A B ∘ₗ φ, by
    have h0 : atiyahAnchor G k A B ∘ₗ adjointToAtiyah G k A B ∘ₗ φ = 0 := by
      ext x : 1
      rfl
    have h := c.2; simp only [connections, Set.mem_ofPred_eq] at h ⊢
    rw [LinearMap.comp_add, h, h0, add_zero]⟩

end AlgebraicGeometry.PrincipalBundle

namespace AlgebraicGeometry.PrincipalBundle

variable (G : Type*) [Group G] (k H A : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A]

/-- The bridge from a torsor `P → Spec A` under `Spec H` (Canon's `AffineGroupScheme.Torsor`, a
coaction `O(P) → O(P) ⊗_A (A ⊗_k H)`) to the `(G, A, B)` data above: `G` acts on `O(P)` through
`k`-points `χ g : H → k` of the group, `g • b = (id ⊗ χ g)(coact b)`, and these points are
Zariski dense (no nonzero function on the group vanishes at all of them). Under it, invariance
under `G` is invariance under the group scheme, so `adjointBundle` and `atiyahAlgebra` are the
source's objects and the Atiyah sequence is short exact.
See more: donagi-pantev-langlands-hitchin, §2, unnumbered, p. 13.
Catalogue: rt-def-atiyah-sequence. -/
def IsDensePointsAction (P : AffineGroupScheme.Torsor k H A) [MulSemiringAction G P.carrier] :
    Prop :=
  ∃ χ : G → (H →ₐ[k] k), (∀ (g : G) (b : P.carrier), g • b =
      Algebra.TensorProduct.rid A A P.carrier (Algebra.TensorProduct.map (AlgHom.id A P.carrier)
        (Algebra.TensorProduct.lift (AlgHom.id A A) ((Algebra.ofId k A).comp (χ g))
          fun _ _ => Commute.all _ _) (P.coact b))) ∧
    ∀ h : H, (∀ g : G, χ g h = 0) → h = 0

end AlgebraicGeometry.PrincipalBundle

namespace CategoryTheory

section AddBraided

variable (M : Type*) [AddCommMonoid M]

/-- The symmetric braiding `β_{a,b} : a + b = b + a` of the discrete monoidal category of an
additive commutative monoid (Mathlib has it for multiplicative `M` only): the commutativity
constraint of the character lattice, with which a system of line bundles must be compatible.
See more: frenkel-langlands-loop-groups, §4.2.3, unnumbered, p. 111.
Catalogue: rt-con-h-bundle-compatible-system-line-bundles-indexed-character-la. -/
instance Discrete.addBraidedCategory : BraidedCategory (Discrete M) where
  braiding X Y := Discrete.eqToIso (add_comm X.as Y.as)

variable {M} {N : Type*} [AddCommMonoid N]

/-- An additive map `f : M → N` of commutative monoids is a braided functor
`Discrete M ⥤ Discrete N` (the additive `Discrete.monoidalFunctorBraided`).
See more: frenkel-langlands-loop-groups, §4.2.3, unnumbered, p. 112.
Catalogue: rt-con-h-bundle-f-associated-cocharacter. -/
instance Discrete.addMonoidalFunctorBraided (f : M →+ N) :
    (Discrete.addMonoidalFunctor f).Braided where

end AddBraided

/-- An `H`-bundle as a compatible system of line bundles `L_λ`, `λ ∈ Λ` (the character lattice):
a braided monoidal functor `Discrete Λ ⥤ C`, i.e. `L_λ ⊗ L_μ ≅ L_{λ+μ}` and `L_0 ≅ 𝟙`,
associatively and commutatively (`L_λ ⊗ L_μ ≅ L_{λ+μ}` composed with the braiding of `C` is
`L_μ ⊗ L_λ ≅ L_{μ+λ}`). The source names only the associativity condition; commutativity is
needed for the equivalence with `H`-bundles (a monoidal functor on `ℤ²` twisted by a
non-symmetric `2`-cocycle comes from no `H`-bundle).
See more: frenkel-langlands-loop-groups, §4.2.3, unnumbered, p. 111.
Catalogue: rt-con-h-bundle-compatible-system-line-bundles-indexed-character-la. -/
structure CharacterLineBundles (Λ : Type*) [AddCommGroup Λ] (C : Type*) [Category C]
    [MonoidalCategory C] [BraidedCategory C] where
  /-- The line bundles `λ ↦ L_λ` with their multiplication isomorphisms. -/
  toFunctor : Discrete Λ ⥤ C
  /-- `L_λ ⊗ L_μ ≅ L_{λ+μ}`, `𝟙 ≅ L_0`, associative, unital and commutative. -/
  [braided : toFunctor.Braided]

attribute [instance] CharacterLineBundles.braided

namespace CharacterLineBundles

variable {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] {C : Type*} [Category C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The category of systems of line bundles: a morphism `L → L'` is a monoidal natural
transformation, maps `L_λ → L'_λ` compatible with `L_λ ⊗ L_μ ≅ L_{λ+μ}` and `𝟙 ≅ L_0` (a full
subcategory of Mathlib's `LaxMonoidalFunctor (Discrete Λ) C`).
See more: frenkel-langlands-loop-groups, §4.2.3, unnumbered, p. 111.
Catalogue: rt-con-h-bundle-compatible-system-line-bundles-indexed-character-la. -/
instance category : Category (CharacterLineBundles Λ C) :=
  inferInstanceAs (Category (InducedCategory (LaxMonoidalFunctor (Discrete Λ) C)
    fun L : CharacterLineBundles Λ C => LaxMonoidalFunctor.of L.toFunctor))

/-- Push-forward along a map of tori, by its dual `f : Λ' → Λ` on characters: `μ ↦ L_{f μ}`, the
braided composite of `Discrete.addMonoidalFunctor f` with `L`.
See more: frenkel-langlands-loop-groups, §4.2.3, unnumbered, p. 112.
Catalogue: rt-con-h-bundle-f-associated-cocharacter. -/
def map (L : CharacterLineBundles Λ C) (f : Λ' →+ Λ) : CharacterLineBundles Λ' C where
  toFunctor := Discrete.addMonoidalFunctor f ⋙ L.toFunctor

/-- `F_λ̌ = λ̌_*(Ω^×)` for a cocharacter `λ̌ : 𝔾_m → H`: `L_μ = Ω^{⟨μ, λ̌⟩}`, from the `ℤ`-system
`n ↦ Ω^n` of `Ω^×` (the braided composite `Ω.map χ`).
See more: frenkel-langlands-loop-groups, §4.2.3, unnumbered, p. 112.
Catalogue: rt-con-h-bundle-f-associated-cocharacter. -/
def ofCocharacter (Ω : CharacterLineBundles ℤ C) (χ : Λ →+ ℤ) : CharacterLineBundles Λ C := Ω.map χ

end CharacterLineBundles

end CategoryTheory
