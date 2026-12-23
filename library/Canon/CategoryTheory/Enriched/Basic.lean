import Canon.Topology.Category.CompactlyGenerated
import Canon.Topology.Homotopy.Basic
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.CompactOpen

universe w u u₁ u₂ u₃ v v₁ v₂ v₃

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

section Free

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] {C : Type u₁} [Category.{v₁} C]
  [∀ a b : C, HasCoproduct fun _ : a ⟶ b => 𝟙_ V]

/-- The hom-object `∐_{C(a,b)} 𝟙` of the free `V`-category on `C`: the copower of the unit.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.3.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733.
Catalogue: ht-con-free-enriched-category. -/
noncomputable abbrev freeEnrichedHom (a b : C) : V := ∐ fun _ : a ⟶ b => 𝟙_ V

variable (C) in
/-- The free `V`-category on an ordinary category `C`: hom-objects `∐_{C(a,b)} 𝟙`, identity the
inclusion of the summand of `𝟙 a`, and a composition whose restriction to the summands `(f, g)`
is the inclusion of the summand `f ≫ g` (after `𝟙 ⊗ 𝟙 ≅ 𝟙`), subject to the `V`-category laws.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.3.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733.
Catalogue: ht-con-free-enriched-category. -/
structure FreeEnrichedCategory where
  /-- Composition `∐_{C(a,b)} 𝟙 ⊗ ∐_{C(b,c)} 𝟙 → ∐_{C(a,c)} 𝟙`. -/
  comp (a b c : C) : freeEnrichedHom V a b ⊗ freeEnrichedHom V b c ⟶ freeEnrichedHom V a c
  /-- Composition reindexes summands along the composition of `C`. -/
  ι_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (Sigma.ι (fun _ : a ⟶ b => 𝟙_ V) f ⊗ₘ Sigma.ι (fun _ : b ⟶ c => 𝟙_ V) g) ≫ comp a b c =
      (λ_ (𝟙_ V)).hom ≫ Sigma.ι (fun _ : a ⟶ c => 𝟙_ V) (f ≫ g)
  /-- Left unit law. -/
  id_comp (a b : C) : (λ_ (freeEnrichedHom V a b)).inv ≫
    Sigma.ι (fun _ : a ⟶ a => 𝟙_ V) (𝟙 a) ▷ _ ≫ comp a a b = 𝟙 _
  /-- Right unit law. -/
  comp_id (a b : C) : (ρ_ (freeEnrichedHom V a b)).inv ≫
    _ ◁ Sigma.ι (fun _ : b ⟶ b => 𝟙_ V) (𝟙 b) ≫ comp a b b = 𝟙 _
  /-- Associativity. -/
  assoc (a b c d : C) : (α_ _ _ _).inv ≫ comp a b c ▷ freeEnrichedHom V c d ≫ comp a c d =
    freeEnrichedHom V a b ◁ comp b c d ≫ comp a b d

variable {V}

/-- The objects of the free `V`-category on `C`: those of `C`.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.3.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733.
Catalogue: ht-con-free-enriched-category. -/
@[nolint unusedArguments]
def FreeEnrichedCategory.Obj (_S : FreeEnrichedCategory V C) : Type u₁ := C

/-- The free `V`-category on `C` as a `V`-category.
Original citation: Riehl, Categorical Homotopy Theory, Example 3.3.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733.
Catalogue: ht-con-free-enriched-category. -/
noncomputable instance FreeEnrichedCategory.enrichedCategory (S : FreeEnrichedCategory V C) :
    EnrichedCategory V S.Obj where
  Hom a b := freeEnrichedHom V (C := C) a b
  id a := (fun a : C => Sigma.ι (fun _ : a ⟶ a => 𝟙_ V) (𝟙 a)) a
  comp := S.comp
  id_comp := S.id_comp
  comp_id := S.comp_id
  assoc := S.assoc

end Free

section Bilinear

open MonoidalLeftAction Functor.LeftLinear

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  {M : Type u₁} {N : Type u₂} {P : Type u₃} [Category.{v₁} M] [Category.{v₂} N]
  [Category.{v₃} P] [MonoidalLeftAction V M] [MonoidalLeftAction V N] [MonoidalLeftAction V P]

/-- A `V`-bilinear functor `F : M × N → P` between categories acted on by `V`: `V`-linear
structures `v ⊙ F(m,n) ≅ F(v ⊙ m, n)` and `v ⊙ F(m,n) ≅ F(m, v ⊙ n)`, each natural in the other
variable, whose two composites `(v ⊗ w) ⊙ F(m,n) ≅ F(v ⊙ m, w ⊙ n)` agree via the symmetry.

The lineators are isomorphisms, since this is to encode the left adjoint of a two-variable
`V`-adjunction, which preserves tensors in each variable. Comparison maps that are not invertible
only make `F` a `V`-functor in each variable, and an ordinary right adjoint of such an `F` need not
be enriched.
Original citation: Riehl, Categorical Homotopy Theory, p. 120.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 14.9.
Catalogue: ht-def-v-bilinear-functor-encoding-of-a-two-variable-v-adjunction. -/
structure Functor.Bilinear (F : M ⥤ N ⥤ P) where
  /-- The lineator in the first variable, `v ⊙ F(m,n) ≅ F(v ⊙ m, n)`. -/
  linearLeft (n : N) : (F.flip.obj n).LeftLinear V
  /-- The lineator in the second variable, `v ⊙ F(m,n) ≅ F(m, v ⊙ n)`. -/
  linearRight (m : M) : (F.obj m).LeftLinear V
  /-- The first lineator is natural in `n`. -/
  linearLeft_naturality (v : V) (m : M) {n n' : N} (g : n ⟶ n') :
    letI := linearLeft n; letI := linearLeft n'
    v ⊴ₗ (F.obj m).map g ≫ (μₗIso (F.flip.obj n') v m).hom =
      (μₗIso (F.flip.obj n) v m).hom ≫ (F.obj (v ⊙ₗ m)).map g
  /-- The second lineator is natural in `m`. -/
  linearRight_naturality (v : V) {m m' : M} (f : m ⟶ m') (n : N) :
    letI := linearRight m; letI := linearRight m'
    v ⊴ₗ (F.map f).app n ≫ (μₗIso (F.obj m') v n).hom =
      (μₗIso (F.obj m) v n).hom ≫ (F.map f).app (v ⊙ₗ n)
  /-- The two lineators commute, up to the symmetry `v ⊗ w ≅ w ⊗ v`. -/
  compatibility (v w : V) (m : M) (n : N) :
    letI := linearLeft n; letI := linearLeft (w ⊙ₗ n)
    letI := linearRight m; letI := linearRight (v ⊙ₗ m)
    (αₗ v w _).hom ≫ v ⊴ₗ (μₗIso (F.obj m) w n).hom ≫ (μₗIso (F.flip.obj (w ⊙ₗ n)) v m).hom =
      (β_ v w).hom ⊵ₗ (F.obj m).obj n ≫ (αₗ w v _).hom ≫
        w ⊴ₗ (μₗIso (F.flip.obj n) v m).hom ≫ (μₗIso (F.obj (v ⊙ₗ m)) w n).hom

end Bilinear

/-- A `V`-functor `F : C → D` is a `V`-equivalence when it is essentially surjective (every `d` is
isomorphic in the underlying category `D₀` to some `F c`) and `V`-fully faithful (every
`F_{c,c'} : C(c,c') → D(Fc,Fc')` is an isomorphism in `V`).
Original citation: Riehl, Categorical Homotopy Theory, Definition 3.5.13.
See more: van der Weide, Univalent Enriched Categories and the Enriched Rezk Completion, Definition
4.3.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition A.3.15.
See more: van der Weide, Univalent Enriched Categories and the Enriched Rezk Completion, Definition
4.3.
Catalogue: ht-def-equivalence-of-enriched-categories. -/
structure EnrichedFunctor.IsEquivalence {V : Type u} [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) : Prop where
  essSurj (d : D) : ∃ c : C, Nonempty (ForgetEnrichment.of V (F.obj c) ≅ ForgetEnrichment.of V d)
  fullyFaithful (c c' : C) : IsIso (F.map c c')

/-- The hom-space `Top^G(X, Y)` of two `G`-spaces (`G` discrete): the `G`-equivariant continuous
maps `X → Y`, with the k-ification of their subspace topology in the space `C(X, Y)` of all
continuous maps (compact-open topology). Spaces of maps are topologised as usual,
by the k-ification of the compact-open topology. The compact Hausdorff test spaces
of the k-ification lie in the universe `v` of `X` and `Y`.
`C(X, Y)` carries Mathlib's usual compact-open topology; a variant used for k-spaces
differs from the usual one if `X` has non-Hausdorff compact subspaces. Not claimed: agreement
with `TopCat.mappingSpace` there.
Ours: `X` and `Y` range over all of `TopCat`, a wider domain than the usual convenient category
of spaces. Not claimed: that composition of these hom-spaces is continuous (the enrichment), and
that this topology differs from the subspace topology when `X` and `Y` are k-spaces.
Also not claimed: that for `X` with non-Hausdorff compact subspaces this is the internal hom of
k-spaces (the usual caveat), nor agreement with `TopCat.mappingSpace`, whose
test spaces are compact Hausdorff.
Original citation: Riehl, Categorical Homotopy Theory, §3.4.
See more: Guillou, Equivariant homotopy and cohomology.
Catalogue: ht-con-top-enrichment-of-top-g-via-the-subspace-of-equivariant-maps. -/
def Action.equivariantMapSpace {G : Type u} [Group G] (X Y : Action TopCat.{v} G) : TopCat.{v} :=
  (TopCat.toCompactlyGenerated.{v, v}.obj
    (TopCat.of {f : C(X.V, Y.V) // ∀ g : G, f.comp (X.ρ g).hom = (Y.ρ g).hom.comp f})).toTop

end CategoryTheory

namespace ContinuousMap

variable (G : Type u) [Group G] (X : Type v₁) (Y : Type v₂) [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X]
  [ContinuousConstSMul G Y]

/-- The conjugation action of `G` on the mapping space `map(X, Y) = C(X, Y)` of two `G`-spaces,
`(g • f)(x) = g • f(g⁻¹ • x)`. Not an instance: `C(X, Y)` carries the pointwise action.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, G-spaces and G-maps, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory, §3.4.
See more: Guillou, Equivariant homotopy and cohomology.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered.
Catalogue: ht-con-conjugation-g-action-on-the-space-of-maps-between-g-spaces-t. -/
@[instance_reducible]
def conjAction : MulAction G C(X, Y) where
  smul g f := ⟨fun x => g • f (g⁻¹ • x),
    (continuous_const_smul g).comp (f.continuous.comp (continuous_const_smul g⁻¹))⟩
  one_smul f := by
    ext x; change (1 : G) • f ((1 : G)⁻¹ • x) = f x; simp only [inv_one, one_smul]
  mul_smul g h f := by
    ext x; change (g * h) • f ((g * h)⁻¹ • x) = g • h • f (h⁻¹ • g⁻¹ • x)
    simp only [mul_inv_rev, mul_smul]

variable {G X Y}

/-- The conjugation action on the based mapping space `F(X, Y)` of two based `G`-spaces (whose
basepoints are `G`-fixed), restricted from `map(X, Y)`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, G-spaces and G-maps, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory, §3.4.
See more: Guillou, Equivariant homotopy and cohomology.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered.
Catalogue: ht-con-conjugation-g-action-on-the-space-of-maps-between-g-spaces-t. -/
@[instance_reducible]
def basedConjAction {x₀ : X} {y₀ : Y} (hx : ∀ g : G, g • x₀ = x₀) (hy : ∀ g : G, g • y₀ = y₀) :
    MulAction G (BasedMap x₀ y₀) where
  smul g f := ⟨(conjAction G X Y).smul g f.1, by
    change g • f.1 (g⁻¹ • x₀) = y₀; rw [hx, f.2, hy]⟩
  one_smul f := Subtype.ext ((conjAction G X Y).one_smul f.1)
  mul_smul g h f := Subtype.ext ((conjAction G X Y).mul_smul g h f.1)

end ContinuousMap
