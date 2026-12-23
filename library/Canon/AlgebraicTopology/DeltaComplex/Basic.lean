import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.Convex.StdSimplex

universe u

open Set Topology RelCWComplex CategoryTheory

namespace Topology

/-- A *Δ-complex structure* on a space `X`: for each `n` a set of `n`-simplices `α` with
characteristic maps `σ_α : Δⁿ → X` such that
(i) `σ_α` is injective on the open simplex, and each point of `X` lies in the image of the open
  simplex of exactly one `σ_α`;
(ii) for an `(n + 1)`-simplex `α`, the restriction of `σ_α` to the `i`-th face of `Δⁿ⁺¹`, read on
  `Δⁿ` through the order-preserving map `Fin.succAbove i`, equals `σ_β` for some `n`-simplex `β`;
(iii) `A ⊆ X` is open iff every `σ_α⁻¹ A` is open.

Equivalently, a CW complex whose cells carry characteristic maps from `Δⁿ` whose faces
are characteristic maps of lower cells. Vertices of a simplex need not be distinct points.

Original citation: Hatcher, Algebraic Topology, p. 534.
See more: Meakin and Szakács, Inverse monoids and immersions of Δ-complexes, arXiv:1709.03887, §2.2.
Catalogue: ht-def-complex-3. -/
structure DeltaComplexStructure (X : Type u) [TopologicalSpace X] where
  /-- The set of `n`-simplices. -/
  simplex : ℕ → Type u
  /-- The characteristic map `σ_α : Δⁿ → X` of an `n`-simplex `α`. -/
  charMap : ∀ n, simplex n → C(stdSimplex ℝ (Fin (n + 1)), X)
  injOn_charMap : ∀ n (α : simplex n), InjOn (charMap n α) {t | ∀ i, 0 < t i}
  existsUnique_mem : ∀ x : X,
    ∃! p : Σ n, simplex n, x ∈ charMap p.1 p.2 '' {t | ∀ i, 0 < t i}
  face_eq : ∀ n (α : simplex (n + 1)) (i : Fin (n + 2)), ∃ β : simplex n,
    ∀ t, charMap (n + 1) α (stdSimplex.map (Fin.succAbove i) t) = charMap n β t
  isOpen_iff : ∀ A : Set X, IsOpen A ↔ ∀ n (α : simplex n), IsOpen (charMap n α ⁻¹' A)

/-- An *unordered Δ-complex structure* on `X`: as a Δ-complex structure, but the restriction of a
characteristic map `σ_α` to a face of `Δⁿ⁺¹` is only required to be `σ_β ∘ π` for some
`n`-simplex `β` and some symmetry `π` of `Δⁿ` permuting its vertices. Equivalently each cell
carries the `(n + 1)!` characteristic maps `σ_α ∘ π`, and restrictions of these to faces are among
the distinguished maps of the lower cells.

Original citation: Hatcher, Algebraic Topology, p. 534.
See more: Meakin and Szakács, Inverse monoids and immersions of Δ-complexes, arXiv:1709.03887, §2.2;
unordered: Chan–Galatius–Payne, arXiv:1604.03176, §3.2, Def. 3.2; Frigerio and Moraschini, Gromov's
theory of multicomplexes, arXiv:1808.07307.
Catalogue: ht-def-unordered-complex. -/
structure UnorderedDeltaComplexStructure (X : Type u) [TopologicalSpace X] where
  /-- The set of `n`-simplices. -/
  simplex : ℕ → Type u
  /-- A distinguished characteristic map `σ_α : Δⁿ → X` of an `n`-simplex `α`. -/
  charMap : ∀ n, simplex n → C(stdSimplex ℝ (Fin (n + 1)), X)
  injOn_charMap : ∀ n (α : simplex n), InjOn (charMap n α) {t | ∀ i, 0 < t i}
  existsUnique_mem : ∀ x : X,
    ∃! p : Σ n, simplex n, x ∈ charMap p.1 p.2 '' {t | ∀ i, 0 < t i}
  face_eq_perm : ∀ n (α : simplex (n + 1)) (i : Fin (n + 2)),
    ∃ (β : simplex n) (π : Equiv.Perm (Fin (n + 1))),
      ∀ t, charMap (n + 1) α (stdSimplex.map (Fin.succAbove i) t) =
        charMap n β (stdSimplex.map π t)
  isOpen_iff : ∀ A : Set X, IsOpen A ↔ ∀ n (α : simplex n), IsOpen (charMap n α ⁻¹' A)

/-- A *simplicial multicomplex* structure on `X`: a regular unordered Δ-complex structure, one
whose characteristic maps `σ_α : Δⁿ → X` are embeddings. Several simplices may share the same set
of vertices; a simplicial complex is a multicomplex in which they may not.

See more: Frigerio and Moraschini, Gromov's theory of multicomplexes with applications to bounded
cohomology and simplicial volume, arXiv:1808.07307, Def. 1.1.1 and §1.3; regular CW: Friedl,
Algebraic Topology I–VI, §61.8.
Catalogue: ht-def-simplicial-multicomplex. -/
structure SimplicialMulticomplexStructure (X : Type u) [TopologicalSpace X]
    extends UnorderedDeltaComplexStructure X where
  isEmbedding_charMap : ∀ n (α : simplex n), IsEmbedding (charMap n α)

/-- A Δ-complex structure is *simplicial* (a simplicial complex) if its simplices are determined
by their vertices: the `n + 1` vertices `σ_α(eₖ)` of each `n`-simplex `α` are distinct points,
and no other `n`-simplex has the same set of vertices. Combinatorially the vertex sets form an
abstract simplicial complex on the `0`-simplices (Mathlib's `AbstractSimplicialComplex`).

See more: Frigerio and Moraschini, Gromov's theory of multicomplexes with applications to bounded
cohomology and simplicial volume, arXiv:1808.07307, Definition 1.1.2; Friedman, An elementary
illustrated introduction to simplicial sets, arXiv:0809.4221, Definition 2.2; Friedl, Algebraic
topology I-VI.
Catalogue: ht-def-simplicial-complex. -/
def DeltaComplexStructure.IsSimplicial {X : Type u} [TopologicalSpace X]
    (K : DeltaComplexStructure X) : Prop :=
  (∀ n (α : K.simplex n), Function.Injective fun k : Fin (n + 1) ↦
      K.charMap n α (stdSimplex.vertex k)) ∧
    ∀ n (α β : K.simplex n),
      (range fun k : Fin (n + 1) ↦ K.charMap n α (stdSimplex.vertex k)) =
        (range fun k : Fin (n + 1) ↦ K.charMap n β (stdSimplex.vertex k)) → α = β

/-- A CW complex `X` is *regular* if the characteristic maps of its cells can be chosen to be
embeddings: every `n`-cell `eⁿᵢ` admits an embedding `φ : Dⁿ → X` of the closed `n`-disk (the
closed unit ball of `ℝⁿ` with the sup norm, Mathlib's model) carrying the open disk onto `eⁿᵢ` and
the disk onto the closed cell. The closed cells are then homeomorphic to closed balls. A
`0`-dimensional CW complex, in particular the empty space, is regular.

See more: Frigerio and Moraschini, Gromov's theory of multicomplexes with applications to bounded
cohomology and simplicial volume, arXiv:1808.07307, Def. 1.1.1 and §1.3; regular CW: Friedl,
Algebraic Topology I–VI, §61.8.
Catalogue: ht-def-regular-cw-complex. -/
def CWSpace.IsRegular (X : Type u) [TopologicalSpace X] [CWSpace X] : Prop :=
  ∀ (n : ℕ) (i : cell (univ : Set X) n),
    ∃ φ : Metric.closedBall (0 : Fin n → ℝ) 1 → X, IsEmbedding φ ∧
      range φ = closedCell n i ∧ φ '' {x | (x : Fin n → ℝ) ∈ Metric.ball 0 1} = openCell n i

/-- The *semi-simplicial set* (Δ-set) of a Δ-complex structure: the contravariant functor on the
category of the ordered sets `⦋n⦌ₛ = {0, …, n}` and order-preserving injections (Mathlib's
`SemiSimplexCategory`) sending `⦋n⦌ₛ` to the set `Xₙ = K.simplex n` of `n`-simplices and an
injection `g : ⦋k⦌ₛ → ⦋n⦌ₛ` to `g* : Xₙ → Xₖ`, where `g* α` is the unique `k`-simplex `β` with
`σ_α ∘ g_* = σ_β` for the linear inclusion `g_* : Δᵏ → Δⁿ` (it exists by iterating the face
condition and is unique because open simplices partition `X`); `(g ∘ h)* = h* ∘ g*`, `1* = 1`.
A semi-simplicial set means a contravariant functor from `SemiSimplexCategory` to types, i.e. an
object of `CategoryTheory.SemiSimplicialObject (Type u)`; every one arises from a Δ-complex, its
realisation `⊔ₙ Xₙ × Δⁿ / ∼` (not proved here).

Original citation: Hatcher, Algebraic Topology, p. 536.
See more: Friedman, An elementary illustrated introduction to simplicial sets, arXiv:0809.4221,
Definitions 2.9–2.10; Ananthakrishna, Conway, Ergen, Kosanović, Kremer, Nonino, Powell, Ray and
Ruppik, Topological manifolds, Definition 16.2; Ebert and Randal-Williams, Semi-simplicial spaces,
arXiv:1705.03774.
Catalogue: ht-def-semi-simplicial-set. -/
noncomputable def DeltaComplexStructure.toSemiSSet {X : Type u} [TopologicalSpace X]
    (K : DeltaComplexStructure X) : SemiSimplexCategoryᵒᵖ ⥤ Type u :=
  have ex : ∀ n (α : K.simplex n) k (g : Fin (k + 1) → Fin (n + 1)), StrictMono g →
      ∃ β : K.simplex k, ∀ t, K.charMap n α (stdSimplex.map g t) = K.charMap k β t := by
    intro n
    induction n with
    | zero =>
      intro α k g hg
      have hk : k + 1 ≤ 0 + 1 := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg.injective
      obtain rfl : k = 0 := by omega
      exact ⟨α, fun t ↦ by rw [hg.eq_id, stdSimplex.map_id_apply]⟩
    | succ n ih =>
      intro α k g hg
      by_cases hs : Function.Surjective g
      · have hk : n + 1 + 1 ≤ k + 1 := by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective g hs
        have hk' : k + 1 ≤ n + 1 + 1 := by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg.injective
        obtain rfl : k = n + 1 := by omega
        exact ⟨α, fun t ↦ by rw [hg.eq_id, stdSimplex.map_id_apply]⟩
      · obtain ⟨i, hi⟩ := not_forall.1 hs
        have h : ∀ j, ∃ z, i.succAbove z = g j := fun j ↦
          Fin.exists_succAbove_eq fun e ↦ hi ⟨j, e⟩
        choose g' hg' using h
        have hg'm : StrictMono g' := fun a b hab ↦ by
          rw [← Fin.succAbove_lt_succAbove_iff (p := i), hg', hg']
          exact hg hab
        obtain ⟨β, hβ⟩ := K.face_eq n α i
        obtain ⟨γ, hγ⟩ := ih β k g' hg'm
        have hgg : g = i.succAbove ∘ g' := funext fun j ↦ (hg' j).symm
        exact ⟨γ, fun t ↦ by rw [hgg, ← stdSimplex.map_comp_apply, hβ, hγ]⟩
  have uniq : ∀ k (β γ : K.simplex k), (∀ t, K.charMap k β t = K.charMap k γ t) → β = γ := by
    intro k β γ h
    have hb : ∀ i, 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin (k + 1))) i := fun i ↦ by
      change 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin (k + 1))).val i
      rw [stdSimplex.barycenter_apply, Fintype.card_fin]
      positivity
    obtain ⟨p, -, hp⟩ := K.existsUnique_mem (K.charMap k β stdSimplex.barycenter)
    have hβγ := (hp ⟨k, β⟩ ⟨_, hb, rfl⟩).trans (hp ⟨k, γ⟩ ⟨_, hb, (h _).symm⟩).symm
    exact eq_of_heq (Sigma.mk.inj_iff.1 hβγ).2
  { obj n := K.simplex n.unop.len
    map f := TypeCat.ofHom fun α ↦
      (ex _ α _ _ (SemiSimplexCategory.homEquiv f.unop).strictMono).choose
    map_id n := by
      ext α
      change (ex _ α _ _ (SemiSimplexCategory.homEquiv (𝟙 n).unop).strictMono).choose = α
      refine uniq _ _ _ fun t ↦ ?_
      rw [← (ex _ α _ _ (SemiSimplexCategory.homEquiv (𝟙 n).unop).strictMono).choose_spec t]
      exact congrArg (K.charMap _ α) (stdSimplex.map_id_apply t)
    map_comp f h := by
      ext α
      change (ex _ α _ _ (SemiSimplexCategory.homEquiv (f ≫ h).unop).strictMono).choose =
        (ex _ (ex _ α _ _ (SemiSimplexCategory.homEquiv f.unop).strictMono).choose _ _
          (SemiSimplexCategory.homEquiv h.unop).strictMono).choose
      refine uniq _ _ _ fun t ↦ ?_
      rw [← (ex _ α _ _ (SemiSimplexCategory.homEquiv (f ≫ h).unop).strictMono).choose_spec t,
        ← (ex _ _ _ _ (SemiSimplexCategory.homEquiv h.unop).strictMono).choose_spec t,
        ← (ex _ α _ _ (SemiSimplexCategory.homEquiv f.unop).strictMono).choose_spec,
        stdSimplex.map_comp_apply]
      rfl }

end Topology
