import Canon.Bordism.Higher.Structured

/-!
# Families of bordisms that are bounded member by member

An `l`-simplex of the spaces of embedded bordisms of Calaque and Scheimbauer is a family of
manifolds in `V × ℝ^d` over the extended simplex `|Δ^l|_e`, asked to be bounded in the direction
of `V`.  The extended simplex is not compact, so this can be meant of the whole family or of each
of its members.  The library's simplices read it of the whole family.  This file gives the other
reading: the member over each point of the extended simplex has bounded image in `V`, with no
bound that holds for all of them at once.

## Main definitions

* `CobordismLurie.FibPBordSimplex r n d k l`: the fibrewise bounded families of bordisms.
* `CobordismLurie.FibStrSimplex F E r n d k l`: the fibrewise bounded families of bordisms with
  an `(X, E)`-structure.
-/

open Bundle HigherBord

namespace CobordismLurie

/-- An `l`-simplex of the level `k = (k_1, …, k_d)` of the fibrewise bounded bordisms of
dimension `n` embedded in `V × ℝ^d`, `V = ℝ^r`.  It consists of a smooth family `I i` over the
extended simplex of `k i + 1` ordered closed intervals in each direction `i`, and a set
`M ⊆ V × ℝ^d × |Δ^l|_e` with:

* `subset_box`: `M` lies over the open boxes `B(I(s))`;
* `isBounded_fibre`: for each point `s` of the extended simplex the member `M_s` of the family
  has bounded image in `V`; the bound may depend on `s`;
* `isClosed`: `M` is closed in `V` times the boxes;
* `proper`: the projection of `M` to the boxes is proper, so that the part over a compact set is
  compact;
* `submersion`: `M` is a submanifold of dimension `n + l`, submersed onto the extended simplex at
  every one of its points, so that each member is a manifold;
* `cut_submersive`: where the `i`-th coordinate lies in one of the intervals `I i j`, the
  projection of `M` to the coordinates `i, …, d` and the extended simplex is submersive.

Definition 5.6 of the source also asks in (2b) that the family be trivial outside the standard
simplex; Definition 9.10 does not.  The condition adds nothing, since every family with the
conditions above is a trivial family over all of the extended simplex
(`FibPBordSimplex.exists_trivialization`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.38
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
Convention: bounded, said without saying of what, is read member by member (each M_s is a bordism, Remark 5.8); 5.6 (2b) is read as trivial as a family, since constancy is not kept by degeneracies, and follows from (2a), submersivity and (3) (Remark 5.9), so, as in 9.10, is no field; d directions (source: n). -/
@[ext]
structure FibPBordSimplex (r n d : ℕ) (k : Fin d → ℕ) (l : ℕ) where
  /-- The intervals in each direction, varying over the extended simplex. -/
  I (i : Fin d) : IntSimplex (k i) l
  /-- The total space of the family. -/
  M : Set (Total r d l)
  subset_box : ∀ x ∈ M, x.2 ∈ boxFamily I
  isBounded_fibre : ∀ s : ExtSimplex l,
    Bornology.IsBounded (Prod.fst '' {x : Total r d l | x ∈ M ∧ x.2.2 = s})
  isClosed : ∀ x ∈ closure M, x.2 ∈ boxFamily I → x ∈ M
  proper : ∀ K : Set ((Fin d → ℝ) × ExtSimplex l), K ⊆ boxFamily I → IsCompact K →
    IsCompact (M ∩ Prod.snd ⁻¹' K)
  submersion : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l)
    (simplexDirection l) x.toAmbient
  cut_submersive : ∀ i j, ∀ x ∈ M, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (cutProj r d l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient

/-- An `l`-simplex of the level `k` of the fibrewise bounded bordisms of dimension `n` embedded
in `ℝ^r × ℝ^d` with an `(X, E)`-structure, for a space `X` and a real vector bundle `E` over it
with model fibre `F`: a fibrewise bounded family `M` together with

* `base`: a continuous map from `M` to `X`;
* `triv`: at every point of `M` a linear isomorphism from the tangent space along the fibre of
  the projection to the extended simplex onto the fibre of `E` over the image of the point;
* `isHomeomorph_triv`: these isomorphisms form an isomorphism of vector bundles from the vertical
  tangent bundle of `M` to the pullback of `E`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.68
Convention: bounded is read member by member, as for the families without structure; E is a vector bundle in Mathlib's sense with model fibre F (the source's case: F = ℝ^n). -/
structure FibStrSimplex {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] (r n d : ℕ) (k : Fin d → ℕ) (l : ℕ)
    extends FibPBordSimplex r n d k l where
  /-- The map to the space `X`. -/
  base : M → X
  continuous_base : Continuous base
  /-- The isomorphism from each vertical tangent space onto the fibre of `E`. -/
  triv : ∀ x : M, verticalSpace M x ≃ₗ[ℝ] E (base x)
  isHomeomorph_triv : IsHomeomorph fun p : verticalBundle M =>
    (TotalSpace.mk' F (⟨p.1.1, p.2.1⟩ : M) (triv ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩) :
      TotalSpace F (Bundle.Pullback base E))

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The map from the vertical tangent bundle of a fibrewise bounded structured family to the
total space of `E` given by its structure. -/
noncomputable def FibStrSimplex.total {r n d : ℕ} {k : Fin d → ℕ} {l : ℕ}
    (σ : FibStrSimplex F E r n d k l) (q : verticalBundle σ.M) : TotalSpace F E :=
  TotalSpace.mk' F (σ.base ⟨q.1.1, q.2.1⟩) (σ.triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)

/-- The graph in `ℝ^∞` of a fibrewise bounded structured family: the triples of a point of the
family, a vertical tangent vector there and its image in the total space of `E`, with the vectors
of `ℝ^r` extended by zero. -/
noncomputable def FibStrSimplex.graphInf {r n d : ℕ} {k : Fin d → ℕ} {l : ℕ}
    (σ : FibStrSimplex F E r n d k l) : Set (GraphInf F E d l) :=
  Set.range fun q : verticalBundle σ.M =>
    ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), σ.total q)

end CobordismLurie
