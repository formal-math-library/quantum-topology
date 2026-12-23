import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Lemmas.Topology.CompactlyGeneratedProd
import Canon.Topology.Category.CompactlyGenerated.PointedSmash
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Stable equivalences of diagram spectra

For a domain category `D` with topologized morphism sets, a functor `ι : N → D` from the
discrete monoidal category of natural numbers and a sphere `D`-monoid `S`, the category of
`D`-spectra over `S` has as weak equivalences the maps that are weak homotopy equivalences at
every level `ι n`.  Writing `[X, E]` for the morphisms of the category obtained by inverting these
maps, a map `f : X → Y` is a stable equivalence when `f* : [Y, E] → [X, E]` is bijective for
every `E` whose underlying prespectrum is an Ω-spectrum.

## Main definitions

* `DiagramSpectra.IsDSpace`: continuous based functors into based spaces.
* `DiagramSpectra.Spectra`: the category of `D`-spectra over `S`.
* `DiagramSpectra.levelEquivalences`, `DiagramSpectra.levelHom`: the maps inverted and `[X, Y]`.
* `DiagramSpectra.IsOmegaSpectrum`, `DiagramSpectra.IsStableEquivalence`.
-/

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal KTop KTopStar Topology OnePoint

noncomputable section

namespace DiagramSpectra

/-- The compactly generated refinement of a Hausdorff space, based at any point, is weak
Hausdorff. -/
theorem isWH_kify_of_t2 {T : Type} [TopologicalSpace T] [T2Space T] (t : T) :
    IsWH (ofPt (kify T) (toK t)) := by
  refine ⟨fun K g ↦ ?_⟩
  have hc : Continuous fun k ↦ fromK (T := T) (g k) :=
    (WithGeneratedByTopology.continuous_equiv (X := KTest.{0}) (Y := T)).comp g.continuous
  have hr : Set.range g = fromK ⁻¹' Set.range fun k ↦ fromK (T := T) (g k) := by
    ext x
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg (fromK (T := T)) hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, (WithGeneratedByTopology.equiv (X := KTest.{0}) (Y := T)).injective hk⟩⟩
  rw [hr]
  exact (isCompact_range hc).isClosed.preimage WithGeneratedByTopology.continuous_equiv

/-- For a compact Hausdorff space `T` the map `(a, s) ↦ [a, s]` into the smash product is
continuous on the product `A × T`. -/
theorem continuous_smk_prod (A : Obj.{0}) (T : Type) [TopologicalSpace T] [CompactSpace T]
    [T2Space T] (t : T) :
    Continuous fun p : A.right × T ↦ smk (A := A) (B := ofPt (kify T) (toK t)) p.1 (toK p.2) := by
  have : UCompactlyGeneratedSpace.{0} A.right := (KTop.isGeneratedBy_iff _).1 A.right.property
  have : CompactlyGeneratedSpace (A.right × T) := compactlyGeneratedSpace_prod_of_compactSpace
  have : IsGeneratedBy KTest.{0} (A.right × T) := (KTop.isGeneratedBy_iff _).2 inferInstance
  have hT : IsGeneratedBy KTest.{0} T :=
    (KTop.isGeneratedBy_iff _).2 (inferInstanceAs (CompactlyGeneratedSpace T))
  have hk : Continuous fun s : T ↦ (toK s : WithGeneratedByTopology KTest.{0} T) :=
    continuous_toK_comp (A := GeneratedByTopCat.of T) id continuous_id
  exact continuous_quot_mk.comp
    (continuous_toK_comp (A := GeneratedByTopCat.of (A.right × T)) (T := A.right × kify T)
      (fun p ↦ (p.1, toK p.2)) (continuous_fst.prodMk (hk.comp continuous_snd)))

/-- The circle `S¹` of the category of based spaces: the one-point compactification of `ℝ¹`,
based at `∞`, as a based compactly generated weak Hausdorff space. -/
abbrev circle : TObj.{0} :=
  ⟨ofPt (kify (OnePoint (Fin 1 → ℝ))) (toK ∞), isWH_kify_of_t2 ∞⟩

/-- The underlying function of a map of based spaces. -/
abbrev pointMap {A B : TObj.{0}} (f : A ⟶ B) : A.obj.right → B.obj.right :=
  ap f.hom.right

universe w

variable {D : Type w} [Category.{0} D] [∀ d e : D, TopologicalSpace (d ⟶ e)]

/-- A functor `X` from `D` to the category of based compactly generated weak Hausdorff spaces is
a `D`-space when it is continuous, in the sense that for all objects the evaluation
`D(d, e) × X(d) → X(e)` is continuous on the compactly generated product, and based, in the sense
that it sends a base object of `D` to a one-point space.

Convention: the base object of `D` is its zero object; a category without a zero object is read as having one adjoined, so that the second condition is then empty. -/
def IsDSpace (X : D ⥤ TObj.{0}) : Prop :=
  (∀ d e : D, Continuous fun p : kify ((d ⟶ e) × (X.obj d).obj.right) =>
      pointMap (X.map (fromK (T := (d ⟶ e) × (X.obj d).obj.right) p).1)
        (fromK (T := (d ⟶ e) × (X.obj d).obj.right) p).2) ∧
    ∀ z : D, IsZero z → Subsingleton (X.obj z).obj.right

/-- A monoid in `D`-spaces, as a `D`-space `S` with external products
`S(d) ∧ S(e) → S(d ⊗ e)`, natural in both objects, and a unit `S⁰ → S(𝟙)`, associative and
unital.

Convention: a monoid for the smash product of `D`-spaces is given in external form, by products of values; the symmetry of `D` is not needed.

See more: mmss-diagram-spectra p.8
See more: mmss-diagram-spectra p.62 -/
structure DMonoid (D : Type w) [Category.{0} D] [∀ d e : D, TopologicalSpace (d ⟶ e)]
    [MonoidalCategory D] where
  /-- The functor `d ↦ S(d)`. -/
  space : D ⥤ TObj.{0}
  /-- It is continuous and based. -/
  isDSpace : IsDSpace space
  /-- The unit `S⁰ → S(𝟙)`. -/
  unit : S0 ⟶ (space.obj (𝟙_ D)).obj
  /-- The product `S(d) ∧ S(e) → S(d ⊗ e)`. -/
  mul : ∀ d e : D, smash (space.obj d).obj (space.obj e).obj ⟶ (space.obj (d ⊗ e)).obj
  /-- The product is natural in both objects. -/
  mul_natural : ∀ {d d' e e' : D} (f : d ⟶ d') (g : e ⟶ e') (a : (space.obj d).obj.right)
    (b : (space.obj e).obj.right),
    ap (mul d' e').right (smk (pointMap (space.map f) a) (pointMap (space.map g) b)) =
      pointMap (space.map (f ⊗ₘ g)) (ap (mul d e).right (smk a b))
  /-- The unit is a left unit. -/
  one_mul : ∀ (d : D) (a : (space.obj d).obj.right),
    pointMap (space.map (λ_ d).hom) (ap (mul (𝟙_ D) d).right (smk (ap unit.right s0one) a)) = a
  /-- The unit is a right unit. -/
  mul_one : ∀ (d : D) (a : (space.obj d).obj.right),
    pointMap (space.map (ρ_ d).hom) (ap (mul d (𝟙_ D)).right (smk a (ap unit.right s0one))) = a
  /-- The product is associative. -/
  mul_assoc : ∀ (d e f : D) (a : (space.obj d).obj.right) (b : (space.obj e).obj.right)
    (c : (space.obj f).obj.right),
    pointMap (space.map (α_ d e f).hom)
        (ap (mul (d ⊗ e) f).right (smk (ap (mul d e).right (smk a b)) c)) =
      ap (mul d (e ⊗ f)).right (smk a (ap (mul e f).right (smk b c)))

variable [MonoidalCategory D]

/-- A `D`-spectrum over a monoid `S` in `D`-spaces: a `D`-space `X` with maps
`σ : X(d) ∧ S(e) → X(d ⊗ e)`, natural in both objects, unital and associative.

See more: standard textbooks
See more: mmss-diagram-spectra p.8 -/
structure Spectra (S : DMonoid D) where
  /-- The functor `d ↦ X(d)`. -/
  space : D ⥤ TObj.{0}
  /-- It is continuous and based. -/
  isDSpace : IsDSpace space
  /-- The action `σ : X(d) ∧ S(e) → X(d ⊗ e)`. -/
  σ : ∀ d e : D, smash (space.obj d).obj (S.space.obj e).obj ⟶ (space.obj (d ⊗ e)).obj
  /-- The action is natural in both objects. -/
  σ_natural : ∀ {d d' e e' : D} (f : d ⟶ d') (g : e ⟶ e') (x : (space.obj d).obj.right)
    (a : (S.space.obj e).obj.right),
    ap (σ d' e').right (smk (pointMap (space.map f) x) (pointMap (S.space.map g) a)) =
      pointMap (space.map (f ⊗ₘ g)) (ap (σ d e).right (smk x a))
  /-- The unit acts as the identity. -/
  σ_one : ∀ (d : D) (x : (space.obj d).obj.right),
    pointMap (space.map (ρ_ d).hom) (ap (σ d (𝟙_ D)).right (smk x (ap S.unit.right s0one))) = x
  /-- Acting twice is acting by the product. -/
  σ_assoc : ∀ (d e f : D) (x : (space.obj d).obj.right) (a : (S.space.obj e).obj.right)
    (b : (S.space.obj f).obj.right),
    pointMap (space.map (α_ d e f).hom)
        (ap (σ (d ⊗ e) f).right (smk (ap (σ d e).right (smk x a)) b)) =
      ap (σ d (e ⊗ f)).right (smk x (ap (S.mul e f).right (smk a b)))

namespace Spectra

variable {S : DMonoid D}

/-- A map of `D`-spectra: a natural map of the underlying `D`-spaces commuting with the
actions.

See more: mmss-diagram-spectra p.8 -/
@[ext]
structure Hom (X Y : Spectra S) where
  /-- The map of underlying `D`-spaces. -/
  app : X.space ⟶ Y.space
  /-- It commutes with the actions. -/
  comm : ∀ (d e : D) (x : (X.space.obj d).obj.right) (a : (S.space.obj e).obj.right),
    ap (Y.σ d e).right (smk (pointMap (app.app d) x) a) =
      pointMap (app.app (d ⊗ e)) (ap (X.σ d e).right (smk x a))

instance : Category (Spectra S) where
  Hom := Hom
  id X := ⟨𝟙 X.space, fun _ _ _ _ => rfl⟩
  comp f g := ⟨f.app ≫ g.app, fun d e x a =>
    (g.comm d e _ a).trans (congrArg (pointMap (g.app.app (d ⊗ e))) (f.comm d e x a))⟩
  id_comp f := Hom.ext (Category.id_comp f.app)
  comp_id f := Hom.ext (Category.comp_id f.app)
  assoc f g h := Hom.ext (Category.assoc f.app g.app h.app)

end Spectra

variable {S : DMonoid D} (ι : Discrete ℕ ⥤ D)

/-- The `n`-th space of the underlying prespectrum of a `D`-spectrum: its value at `ι n`. -/
abbrev level (X : Spectra S) (n : ℕ) : TObj.{0} :=
  X.space.obj (ι.obj ⟨n⟩)

/-- The `n`-th component of a map of `D`-spectra, as a continuous map. -/
abbrev levelMap {X Y : Spectra S} (f : X ⟶ Y) (n : ℕ) :
    C((level ι X n).obj.right, (level ι Y n).obj.right) :=
  ⟨pointMap (f.app.app (ι.obj ⟨n⟩)),
    (f.app.app (ι.obj ⟨n⟩)).hom.right.hom.hom.continuous⟩

/-- The level equivalences of `D`-spectra relative to `N`: the maps that are weak homotopy
equivalences at `ι n` for every natural number `n`. -/
def levelEquivalences : MorphismProperty (Spectra S) :=
  fun _ _ f => ∀ n : ℕ, (levelMap ι f n).IsWeakHomotopyEquiv

/-- `[X, Y]`: the morphisms from `X` to `Y` in the homotopy category of the level model structure
relative to `N`, formed by inverting the level equivalences relative to `N`. -/
abbrev levelHom (X Y : Spectra S) : Type _ :=
  (levelEquivalences (S := S) ι).Q.obj X ⟶ (levelEquivalences (S := S) ι).Q.obj Y

variable [ι.Monoidal] (θ : S.space.obj (ι.obj ⟨1⟩) ≅ circle)

/-- The structure map `X(n) ∧ S¹ → X(n + 1)` of the underlying prespectrum of a `D`-spectrum,
under the identification `θ` of `S(ι 1)` with `S¹`. -/
def structureMap (X : Spectra S) (n : ℕ) :
    smash (level ι X n).obj circle.obj ⟶ (level ι X (n + 1)).obj :=
  smashMap (𝟙 _) θ.inv.hom ≫ X.σ (ι.obj ⟨n⟩) (ι.obj ⟨1⟩) ≫ (X.space.map (μ ι ⟨n⟩ ⟨1⟩)).hom

/-- The loop space `ΩX(n)`: the based maps `S¹ → X(n)`, with the compact-open topology. -/
abbrev Loops (X : Spectra S) (n : ℕ) : Type :=
  {φ : C(OnePoint (Fin 1 → ℝ), (level ι X n).obj.right) // φ ∞ = base (level ι X n).obj}

/-- The adjoint `X(n) → ΩX(n + 1)` of the structure map, `x ↦ (v ↦ σ (x ∧ v))`. -/
def adjointStructureMap (X : Spectra S) (n : ℕ) :
    C((level ι X n).obj.right, Loops ι X (n + 1)) :=
  let F : C((level ι X n).obj.right × OnePoint (Fin 1 → ℝ), (level ι X (n + 1)).obj.right) :=
    ⟨fun p => ap (structureMap ι θ X n).right (smk p.1 (toK p.2)),
      (structureMap ι θ X n).right.hom.hom.continuous.comp
        (continuous_smk_prod (level ι X n).obj (OnePoint (Fin 1 → ℝ)) ∞)⟩
  ⟨fun x => ⟨F.curry x,
      (congrArg (ap (structureMap ι θ X n).right) (smk_base_right x)).trans
        (ap_base (structureMap ι θ X n))⟩,
    F.curry.continuous.subtype_mk _⟩

/-- A `D`-spectrum `E` is a `D`-Ω-spectrum when its underlying prespectrum, the spaces `E(ι n)`
with the structure maps `E(n) ∧ S¹ → E(n + 1)`, is an Ω-spectrum: every adjoint structure map
`E(n) → ΩE(n + 1)` is a weak homotopy equivalence.

Convention: loop spaces carry the compact-open topology, whose compactly generated refinement is weakly equivalent to it.

See more: mmss-diagram-spectra p.25 -/
def IsOmegaSpectrum (E : Spectra S) : Prop :=
  ∀ n : ℕ, (adjointStructureMap ι θ E n).IsWeakHomotopyEquiv

/-- A map `f : X → Y` of `D`-spectra is a stable equivalence when for every `D`-Ω-spectrum `E`
precomposition with `f` is a bijection `f* : [Y, E] → [X, E]`, where `[-, -]` are the morphism
sets of the homotopy category of the level model structure relative to `N`.

Convention: a domain category is any monoidal category with topologized morphism sets (symmetry, continuity of composition and product, nondegenerate base points and smallness are not needed); `ι` is any monoidal functor from `N`; of the identification of `S` restricted to `N` with the sphere prespectrum only `θ : S(ι 1) ≅ S¹` enters; the homotopy category is the localization at the weak equivalences.

See more: mmss-diagram-spectra p.24
See more: mmss-diagram-spectra p.25
See more: mmss-diagram-spectra p.25 -/
def IsStableEquivalence {X Y : Spectra S} (f : X ⟶ Y) : Prop :=
  ∀ E : Spectra S, IsOmegaSpectrum ι θ E →
    Function.Bijective fun g : levelHom ι Y E => (levelEquivalences (S := S) ι).Q.map f ≫ g

end DiagramSpectra
