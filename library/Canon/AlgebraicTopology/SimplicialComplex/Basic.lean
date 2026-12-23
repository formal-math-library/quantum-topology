import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Topology.Homeomorph.Defs

universe u v

open CategoryTheory

namespace AbstractSimplicialComplex

variable {V : Type u} (K : AbstractSimplicialComplex V)

/-- The disjoint union `⊔_{σ ∈ S} Δ^σ` of one closed simplex for each simplex `σ` of `K`; the
simplex `Δ^σ` consists of the barycentric coordinates on the vertices of `σ`.
Lurie's `(V, S)` need not contain every singleton; this declaration covers it after restricting
`V` to `{v | {v} ∈ S}`. See ht-def-abstract-simplicial-complex-2.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.8.
See more: Friedl, Algebraic Topology I–VI, §61.3; Gutev, Constructing selections stepwise over
skeletons of nerves of covers, arXiv:1809.07745.
See more: Lurie, Higher Algebra, Definition A.6.6, remainder.
Catalogue: ht-def-geometric-realization. -/
abbrev SimplexSum : Type u := Σ σ : K.faces, stdSimplex ℝ σ.1

/-- The gluing relation of `|K|`: the point `x` of the simplex of a face `τ` is related to the
point `y` of the simplex of `σ ⊇ τ` when `y` is `x` extended by zero off `τ`.
Lurie's `(V, S)` need not contain every singleton; this declaration covers it after restricting
`V` to `{v | {v} ∈ S}`. See ht-def-abstract-simplicial-complex-2.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.8.
See more: Friedl, Algebraic Topology I–VI, §61.3; Gutev, Constructing selections stepwise over
skeletons of nerves of covers, arXiv:1809.07745.
See more: Lurie, Higher Algebra, Definition A.6.6, remainder.
Catalogue: ht-def-geometric-realization. -/
def FaceRel (a b : K.SimplexSum) : Prop :=
  a.1.1 ⊆ b.1.1 ∧ ∀ w : b.1.1,
    (∀ h : w.1 ∈ a.1.1, b.2.1 w = a.2.1 ⟨w.1, h⟩) ∧ (w.1 ∉ a.1.1 → b.2.1 w = 0)

/-- The geometric realization `|K|` of an abstract simplicial complex: one
geometric simplex for each simplex of `K`, each face glued to the corresponding face.
Lurie's `(V, S)` need not contain every singleton; this declaration covers it after restricting
`V` to `{v | {v} ∈ S}`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.8.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §61.3, Definition before Lemma 61.5;
Gallier, Notes on Convex Sets, Polytopes, Polyhedra, arXiv:0805.0292.
See more: Lurie, Higher Algebra, Definition A.6.6, remainder.
Catalogue: ht-def-geometric-realization. -/
def realization : Type u := Quot K.FaceRel

/-- The topology of `|K|`: the quotient topology of the disjoint union of the simplices.
Lurie's `(V, S)` need not contain every singleton; this declaration covers it after restricting
`V` to `{v | {v} ∈ S}`. See ht-def-abstract-simplicial-complex-2.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 1.8.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §61.3, Definition before Lemma 61.5;
Gallier, Notes on Convex Sets, Polytopes, Polyhedra, arXiv:0805.0292.
See more: Lurie, Higher Algebra, Definition A.6.6, remainder.
Catalogue: ht-def-geometric-realization. -/
instance instTopologicalSpaceQuotRealization : TopologicalSpace K.realization :=
  inferInstanceAs (TopologicalSpace (Quot K.FaceRel))

/-- A triangulation of a space `X`: an abstract simplicial complex `K` together with a
homeomorphism `|K| ≃ₜ X` from its geometric realization.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §61.4, first Definition (simplicial
structure); §63.1, Definition before Lemma 63.2; Cohen, A general theory of relative regular
neighborhoods; Friedman, Singular intersection homology, Definition 2.5.1.
Catalogue: ht-def-triangulation. -/
structure Triangulation (X : Type u) [TopologicalSpace X] where
  /-- The vertex set of the triangulating complex. -/
  Vertex : Type u
  /-- The triangulating complex `K`. -/
  complex : AbstractSimplicialComplex Vertex
  /-- The homeomorphism `|K| ≃ₜ X`. -/
  homeomorph : complex.realization ≃ₜ X

variable [LinearOrder V] (R : Type v) [CommRing R]

/-- The simplicial `q`-chains `Δ_q(K; R)`: the free `R`-module on the `q`-simplices of `K`
(faces with `q + 1` vertices), as the chains `Finset V →₀ R` supported on them.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §61.4, first Definition (simplicial
structure); §63.1, Definition before Lemma 63.2; Cohen, A general theory of relative regular
neighborhoods; Friedman, Singular intersection homology, Definition 2.5.1.
Catalogue: ht-con-simplicial-chain-complex. -/
def simplicialChains (q : ℕ) : Submodule R (Finset V →₀ R) :=
  Finsupp.supported R R {σ | σ ∈ K.faces ∧ σ.card = q + 1}

/-- The boundary `Σ_m (-1)^m ⟨v₀, …, v̂_m, …, v_q⟩` of `σ = ⟨v₀ < ⋯ < v_q⟩`: the vertex `v`
omitted sits at position `m = #{w ∈ σ | w < v}` in the increasing order.
There is no guard in degree `0`: on a vertex, `simplexBoundary R {v} = Finsupp.single ∅ 1`, the
augmented value. Davis–Kirk's `∂` in degree `0` is `chainComplex.d`, not this operator.
This disagrees on a vertex with `faceBoundary` in `Chains.lean`, which is guarded by
`if 2 ≤ s.card` and gives `faceBoundary {v} = 0`; the two operators agree only on simplices with
at least two vertices.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-con-simplicial-chain-complex. -/
noncomputable def simplexBoundary (σ : Finset V) : Finset V →₀ R :=
  ∑ v ∈ σ, (-1 : R) ^ (σ.filter (· < v)).card • Finsupp.single (σ.erase v) 1

/-- The ungraded boundary operator, the `R`-linear extension of `simplexBoundary`.
On a vertex it takes the augmented value `chainBoundary R (Finsupp.single {v} 1) =
Finsupp.single ∅ 1`. Davis–Kirk's `∂` in degree `0` is `chainComplex.d`, not this operator.
This disagrees on a vertex with `simplicialBoundary` in `Chains.lean`, built from `faceBoundary`
(guarded by `if 2 ≤ s.card`, so `faceBoundary {v} = 0`); the two agree only on simplices with
at least two vertices.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-con-simplicial-chain-complex. -/
noncomputable def chainBoundary : (Finset V →₀ R) →ₗ[R] (Finset V →₀ R) :=
  Finsupp.linearCombination R (simplexBoundary R)

/-- The simplicial chain complex `(Δ_*(K; R), ∂)`: `∂ : Δ_{q+1}(K; R) → Δ_q(K; R)` is the
restriction of `chainBoundary`. The complex is ℕ-graded and not augmented.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §61.4, first Definition (simplicial
structure); §63.1, Definition before Lemma 63.2; Cohen, A general theory of relative regular
neighborhoods; Friedman, Singular intersection homology, Definition 2.5.1.
Catalogue: ht-con-simplicial-chain-complex. -/
noncomputable def chainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun q => ModuleCat.of R (K.simplicialChains R q))
    (fun q => ModuleCat.ofHom <| (chainBoundary R).restrict fun c hc => by
      have hc' : chainBoundary R c ∈
          Submodule.span R (simplexBoundary R '' {σ | σ ∈ K.faces ∧ σ.card = q + 1 + 1}) := by
        rw [Finsupp.span_image_eq_map_linearCombination]
        exact Submodule.mem_map_of_mem hc
      refine Submodule.span_le.2 ?_ hc'
      rintro _ ⟨σ, ⟨hσ, hcard⟩, rfl⟩
      rw [SetLike.mem_coe, simplexBoundary]
      refine Submodule.sum_mem _ fun v hv =>
        Submodule.smul_mem _ _ (Finsupp.single_mem_supported (R := R) _ ?_)
      have hc : (σ.erase v).card = q + 1 := by
        simp only [Finset.card_erase_of_mem hv, hcard, add_tsub_cancel_right]
      exact ⟨(K.isRelLowerSet_faces hσ).2 (Finset.erase_subset v σ)
        (Finset.card_pos.1 (by omega)), hc⟩)
    (fun q => by
      have key : ∀ (s : Finset V) v w, v ∈ s → v < w →
          (-1 : R) ^ (s.filter (· < v)).card * (-1) ^ ((s.erase v).filter (· < w)).card +
            (-1) ^ (s.filter (· < w)).card * (-1) ^ ((s.erase w).filter (· < v)).card = 0 := by
        intro s v w hv hvw
        have h1 : ((s.filter (· < w)).erase v).card + 1 = (s.filter (· < w)).card :=
          Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hv, hvw⟩)
        rw [Finset.filter_erase, Finset.filter_erase, ← h1,
          Finset.erase_eq_of_notMem (a := w) (s := s.filter (· < v))
            fun h => lt_asymm hvw (Finset.mem_filter.1 h).2]
        ring
      have hs : ∀ t : Finset V, chainBoundary R (Finsupp.single t 1) = simplexBoundary R t :=
        fun t => by simp only [chainBoundary, Finsupp.linearCombination_single, one_smul]
      have hdd : ∀ s : Finset V, chainBoundary R (simplexBoundary R s) = 0 := by
        intro s
        conv_lhs => rw [simplexBoundary]
        simp only [map_sum, map_smul, hs, simplexBoundary, Finset.smul_sum, smul_smul]
        rw [Finset.sum_sigma']
        refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ fun _ _ => rfl
        · rintro ⟨v, w⟩ h
          dsimp only
          simp only [Finset.mem_sigma, Finset.mem_erase] at h
          rw [Finset.erase_right_comm (s := s) (a := w) (b := v), ← add_smul]
          rcases lt_or_gt_of_ne h.2.1 with hwv | hvw
          · rw [add_comm, key s w v h.2.2 hwv, zero_smul]
          · rw [key s v w h.1 hvw, zero_smul]
        · rintro ⟨v, w⟩ h _ heq
          exact (Finset.mem_erase.1 (Finset.mem_sigma.1 h).2).1 (Sigma.mk.inj heq).1
        · rintro ⟨v, w⟩ h
          dsimp only
          simp only [Finset.mem_sigma, Finset.mem_erase] at h ⊢
          exact ⟨h.2.2, h.2.1.symm, h.1⟩
      have h2 : chainBoundary (V := V) R ∘ₗ chainBoundary R = 0 :=
        Finsupp.lhom_ext fun s r => by
          have : chainBoundary R (Finsupp.single s r) = r • simplexBoundary R s := by
            simp only [chainBoundary, Finsupp.linearCombination_single]
          rw [LinearMap.comp_apply, LinearMap.zero_apply, this, map_smul, hdd, smul_zero]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
      simpa only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.coe_restrict_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply, ZeroMemClass.coe_zero] using LinearMap.congr_fun h2 x.1)

/-- Simplicial homology `H_q(K; R)`: the homology of the simplicial chain complex
`(Δ_*(K; R), ∂)` in degree `q`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §61.4, first Definition (simplicial
structure); §63.1, Definition before Lemma 63.2; Cohen, A general theory of relative regular
neighborhoods; Friedman, Singular intersection homology, Definition 2.5.1.
Catalogue: ht-def-simplicial-homology. -/
noncomputable def simplicialHomology (q : ℕ) : ModuleCat.{max u v} R :=
  (K.chainComplex R).homology q

end AbstractSimplicialComplex
