import Canon.AlgebraicTopology.Spectrum.Diagram.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Coordinate-free orthogonal spectra

The morphism spaces of the category `O` are the Thom spaces `O(V, W)` of orthogonal complements
over the spaces of isometric embeddings. A coordinate-free orthogonal spectrum is a based
continuous functor from `O` to based spaces.

## Main definitions

* `OrthogonalEmbeddingSpace`: the based space `O(V, W)`, with its composition and identities.
* `CoordinateFreeOrthogonalSpectrum`, `CoordinateFreeOrthogonalSpectrum.Hom`: the spectra and
  their morphisms.
* `IndexingCategory`: the indexing categories `N`, `Σ` and `O` on the natural numbers.
-/

open CategoryTheory
open scoped OnePoint

universe u v w

noncomputable section

variable {U V W : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable (V W) in
/-- The total space of the orthogonal complement VECTOR bundle `ξ(V, W)` over the isometric
embeddings: pairs `(φ, w)`, `φ : V → W` isometric, `w ⊥ φ(V)` (Schwede's `(w, φ)`; Mandell–May's
`E(V, W)`). It is not Lewis–May–Steinberger's sphere bundle `E(V, V')`, whose fibre over `f` is
the sphere `S^{V' - f(V)}`: that is the fibrewise one-point compactification of this space, and
its Thom space `T(V, V')` is `OrthogonalEmbeddingSpace`. At `V = W = 0` this space is one point.
Not claimed: the comparison with the sphere bundle (no sphere bundle is declared here).
See more: Schwede, Global homotopy theory, Construction 3.1.1.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition II.4.1.
See more: Schwede, Symmetric spectra, Exercise E.I.45, opening definition.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 418, unnumbered prose
(auxiliary; the printed notion there is the Thom space `T(V, V')`, `OrthogonalEmbeddingSpace`).
Catalogue: ht-con-thom-space-of-the-complementary-bundle-over-the-stiefel-mani. -/
abbrev OrthogonalComplementBundle : Type u :=
  {p : (V →L[ℝ] W) × W // (∀ v, ‖p.1 v‖ = ‖v‖) ∧ ∀ v, inner ℝ (p.1 v) p.2 = 0}

variable (V W) in
/-- `O(V, W)`: the Thom space of `ξ(V, W)`, its one-point compactification, based at `∞`
(Lewis–May–Steinberger's `T(V, V')` when `V`, `W` are finite-dimensional: the base is compact).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 418, unnumbered prose.
See more: Schwede, Global homotopy theory, Construction 3.1.1.
See more: Schwede, Symmetric spectra, Exercise E.I.45, opening definition.
Catalogue: ht-con-thom-space-of-the-complementary-bundle-over-the-stiefel-mani. -/
abbrev OrthogonalEmbeddingSpace : Type u := OnePoint (OrthogonalComplementBundle V W)

namespace OrthogonalEmbeddingSpace

variable (V) in
/-- The unit `(Id_V, 0) ∈ O(V, V)`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 418, unnumbered prose.
See more: Schwede, Global homotopy theory, Construction 3.1.1.
See more: Schwede, Symmetric spectra, Exercise E.I.45, opening definition.
Catalogue: ht-con-thom-space-of-the-complementary-bundle-over-the-stiefel-mani. -/
def id : OrthogonalEmbeddingSpace V V :=
  OnePoint.some ⟨(ContinuousLinearMap.id ℝ V, 0), by simp⟩

/-- Composition `O(U, V) ∧ O(V, W) → O(U, W)`, `((φ, v), (ψ, w)) ↦ (ψ ∘ φ, ψ v + w)`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 418, unnumbered prose.
See more: Schwede, Global homotopy theory, Construction 3.1.1.
See more: Schwede, Symmetric spectra, Exercise E.I.45, opening definition.
Catalogue: ht-con-thom-space-of-the-complementary-bundle-over-the-stiefel-mani. -/
def comp : OrthogonalEmbeddingSpace U V → OrthogonalEmbeddingSpace V W →
    OrthogonalEmbeddingSpace U W
  | OnePoint.some p, OnePoint.some q => OnePoint.some ⟨(q.1.1.comp p.1.1, q.1.1 p.1.2 + q.1.2),
      fun u => (q.2.1 _).trans (p.2.1 u), fun u => by
        have hq : ∀ a b, inner ℝ (q.1.1 a) (q.1.1 b) = inner ℝ a b :=
          (⟨q.1.1.toLinearMap, q.2.1⟩ : V →ₗᵢ[ℝ] W).inner_map_map
        simp only [ContinuousLinearMap.comp_apply, inner_add_right, hq, p.2.2, q.2.2, add_zero]⟩
  | _, _ => ∞

/-- The part of `O(ℝ^A, ℝ^B)` over the embeddings `φ v (e a) = v a` of maps `e` with `P e`.
See more: Schwede, Symmetric spectra, formula (7.41) and surrounding prose.
Catalogue: ht-con-indexing-t-categories-n-o-for-sequential-symmetric-and-ortho. -/
def coordinate {A B : Type u} [Fintype A] [Fintype B] (P : (A → B) → Prop) :
    Set (OrthogonalEmbeddingSpace (EuclideanSpace ℝ A) (EuclideanSpace ℝ B)) :=
  {f | ∀ p, f = OnePoint.some p → ∃ e, P e ∧ ∀ v a, p.1.1 v (e a) = v a}

end OrthogonalEmbeddingSpace

/-- A **coordinate-free orthogonal spectrum**: a based continuous functor from the category `O`
(finite-dimensional real inner product spaces, morphisms the Thom spaces `O(V, W)` of pairs of an
isometric embedding and a vector orthogonal to its image) to based spaces. The functor is given
by its action maps `X(V) × O(V, W) → X(W)`, jointly continuous, which send both axes to the base
point, take `(Id_V, 0)` to the identity and turn composition in `O` into composition.

See more: schwede-global-homotopy-theory p.247
Convention: based spaces are topological spaces with a chosen point; a based map out of a smash product is given as the continuous map on the product that sends both axes to the base point. -/
structure CoordinateFreeOrthogonalSpectrum : Type (u + 1) where
  /-- The based space at an inner product space. -/
  X : LinearIsometryEquivCat.{u} → Type u
  [top : ∀ V, TopologicalSpace (X V)]
  /-- The base point. -/
  base : ∀ V, X V
  /-- The action of the morphism spaces. -/
  act : ∀ V W, X V → OrthogonalEmbeddingSpace V.carrier W.carrier → X W
  continuous_act : ∀ V W,
    Continuous fun p : X V × OrthogonalEmbeddingSpace V.carrier W.carrier => act V W p.1 p.2
  act_base : ∀ V W f, act V W (base V) f = base W
  act_infty : ∀ V W x, act V W x ∞ = base W
  act_id : ∀ V x, act V V x (OrthogonalEmbeddingSpace.id _) = x
  act_comp : ∀ U V W x f g, act V W (act U V x f) g = act U W x (f.comp g)

namespace CoordinateFreeOrthogonalSpectrum

instance (X : CoordinateFreeOrthogonalSpectrum.{u}) (V : LinearIsometryEquivCat.{u}) :
    TopologicalSpace (X.X V) := X.top V

/-- A **morphism of orthogonal spectra**: a natural transformation of continuous based functors,
that is, continuous based maps `X(V) → Y(V)` that commute with the actions of `O`.

See more: schwede-global-homotopy-theory p.247 -/
structure Hom (X Y : CoordinateFreeOrthogonalSpectrum.{u}) where
  /-- The map at an inner product space. -/
  f : ∀ V, X.X V → Y.X V
  continuous_f : ∀ V, Continuous (f V)
  f_base : ∀ V, f V (X.base V) = Y.base V
  f_act : ∀ V W x g, f W (X.act V W x g) = Y.act V W (f V x) g

/-- The category of coordinate-free orthogonal spectra. -/
instance : Category CoordinateFreeOrthogonalSpectrum.{u} where
  Hom := Hom
  id _ := ⟨fun _ => _root_.id, fun _ => continuous_id, fun _ => rfl, fun _ _ _ _ => rfl⟩
  comp φ ψ := ⟨fun V => ψ.f V ∘ φ.f V, fun V => (ψ.continuous_f V).comp (φ.continuous_f V),
    fun V => by simp only [Function.comp_apply, φ.f_base, ψ.f_base],
    fun V W x g => by simp only [Function.comp_apply, φ.f_act, ψ.f_act]⟩

end CoordinateFreeOrthogonalSpectrum

/-- The three indexings: sequential (`N`), symmetric (`Σ`), orthogonal (`O`).
See more: Schwede, Symmetric spectra, formula (7.41) and surrounding prose.
Catalogue: ht-con-indexing-t-categories-n-o-for-sequential-symmetric-and-ortho. -/
inductive IndexingKind | nat | perm | orth

namespace IndexingKind

/-- `N(m, n)` (over `ℝᵐ ⊆ ℝⁿ`), `Σ(m, n)` (coordinate) or `O(m, n)` (all) in `O(ℝᵐ, ℝⁿ)`.
See more: Schwede, Symmetric spectra, formula (7.41) and surrounding prose.
Catalogue: ht-con-indexing-t-categories-n-o-for-sequential-symmetric-and-ortho. -/
def homSet : IndexingKind → ∀ m n : ℕ,
    Set (OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
  | nat, _, _ => OrthogonalEmbeddingSpace.coordinate fun e => ∀ a, (e a : ℕ) = a
  | perm, _, _ => OrthogonalEmbeddingSpace.coordinate fun _ => True
  | orth, _, _ => Set.univ

/-- The groups `G(n)`: `{1}`, `Σₙ` (permutation matrices), `O(n)`.
See more: Schwede, Symmetric spectra, formula (7.41) and surrounding prose.
Catalogue: ht-con-indexing-t-categories-n-o-for-sequential-symmetric-and-ortho. -/
abbrev group : IndexingKind → ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)
  | nat => MatrixGroupSpectrum.natGroup
  | perm => MatrixGroupSpectrum.permGroup
  | orth => fun n => Matrix.orthogonalGroup (Fin n) ℝ

/-- The unit `(Id, 0) ∈ k(n, n)` (the non-basepoint `z` of `N(n, n) = S⁰`, `[1 ∧ z]` else).
See more: Schwede, Symmetric spectra, formula (7.41) and surrounding prose.
Catalogue: ht-con-indexing-t-categories-n-o-for-sequential-symmetric-and-ortho. -/
def idHom (k : IndexingKind) (n : ℕ) : k.homSet n n := ⟨OrthogonalEmbeddingSpace.id _, by
  cases k
  case orth => exact Set.mem_univ _
  all_goals
    intro p hp
    obtain rfl := OnePoint.coe_injective hp
    exact ⟨_root_.id, by first | trivial | exact fun _ => rfl, fun _ _ => rfl⟩⟩

/-- Composition `k(l, m) ∧ k(m, n) → k(l, n)`, restricted from `O(ℝˡ, ℝᵐ) ∧ O(ℝᵐ, ℝⁿ)`.
The first morphism comes first, as in Def. 7.39 and the line for `N`; this is the reverse of the
printed `Σ(m, k) ∧ Σ(n, m)`. Under `[τ ∧ z] ↦ (τ|ℝᵐ, τ(0, z))`, `compHom [γ ∧ y] [τ ∧ z]` is the
printed `[τ ∧ z] ◦ [γ ∧ y] = [τ(γ + 1) ∧ (y ∧ z)]`.
See more: Schwede, Symmetric spectra, formula (7.41) and surrounding prose.
Catalogue: ht-con-indexing-t-categories-n-o-for-sequential-symmetric-and-ortho. -/
def compHom (k : IndexingKind) {l m n : ℕ} (f : k.homSet l m) (g : k.homSet m n) :
    k.homSet l n := ⟨f.1.comp g.1, by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  cases k
  case orth => exact Set.mem_univ _
  all_goals
    intro r hr
    induction f using OnePoint.rec with
    | infty => exact absurd hr (OnePoint.infty_ne_coe r)
    | coe p => induction g using OnePoint.rec with
      | infty => exact absurd hr (OnePoint.infty_ne_coe r)
      | coe q =>
        obtain rfl := OnePoint.coe_injective hr
        obtain ⟨e₁, he₁, h₁⟩ := hf p rfl
        obtain ⟨e₂, he₂, h₂⟩ := hg q rfl
        exact ⟨e₂ ∘ e₁, by first | trivial | exact fun a => (he₂ _).trans (he₁ a),
          fun v a => (h₂ _ _).trans (h₁ v a)⟩⟩

end IndexingKind

/-- The indexing category `N`, `Σ` or `O`: objects the natural numbers `⟨n⟩` (a one-field
structure, so that `⟶` is the hom of `N`, `Σ`, `O` and not of `ℕ`'s order). This gives the
objects only; the `T`-category structure is the two instances below, with hom-spaces the parts
`k.homSet` of the one-point compactified orthogonal complement bundles `O(ℝᵐ, ℝⁿ)`.
See more: Schwede, Symmetric spectra, formula (7.41) and surrounding prose.
Catalogue: ht-con-indexing-t-categories-n-o-for-sequential-symmetric-and-ortho. -/
structure IndexingCategory (_k : IndexingKind) : Type where
  /-- The natural number `n` underlying the object. -/
  as : ℕ

/-- `N`, `Σ`, `O` as categories with hom-spaces `k.homSet`.
See more: Schwede, Symmetric spectra, formula (7.41) and surrounding prose.
Catalogue: ht-con-indexing-t-categories-n-o-for-sequential-symmetric-and-ortho. -/
instance (k : IndexingKind) : Category (IndexingCategory k) where
  Hom m n := k.homSet m.as n.as
  id m := k.idHom m.as
  comp := k.compHom
  id_comp f := by
    obtain ⟨f, hf⟩ := f
    induction f using OnePoint.rec
    · rfl
    · refine Subtype.ext (congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_)))
      exacts [ContinuousLinearMap.comp_id _, (congrArg (· + _) (map_zero _)).trans (zero_add _)]
  comp_id f := by
    obtain ⟨f, hf⟩ := f
    induction f using OnePoint.rec
    · rfl
    · refine Subtype.ext (congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_)))
      exacts [ContinuousLinearMap.id_comp _, add_zero _]
  assoc f g h := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    obtain ⟨h, hh⟩ := h
    induction f using OnePoint.rec <;> induction g using OnePoint.rec <;>
      induction h using OnePoint.rec
    case coe.coe.coe p q r =>
      refine Subtype.ext (congrArg OnePoint.some (Subtype.ext (Prod.ext rfl ?_)))
      exact (congrArg (· + _) (map_add _ _ _)).trans (add_assoc _ _ _)
    all_goals rfl

/-- The mapping space `k(m, n)` of `N`, `Σ`, `O`: the hom type carries the subspace topology of
`k.homSet m n ⊆ O(ℝᵐ, ℝⁿ)`, so that the `T`-enrichment is stated on `⟶` itself.
See more: Schwede, Symmetric spectra, formula (7.41) and surrounding prose.
Catalogue: ht-con-indexing-t-categories-n-o-for-sequential-symmetric-and-ortho. -/
instance (k : IndexingKind) (m n : IndexingCategory k) : TopologicalSpace (m ⟶ n) :=
  inferInstanceAs (TopologicalSpace (k.homSet m.as n.as))

end
