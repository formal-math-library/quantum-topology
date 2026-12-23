import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.LinearAlgebra.Determinant

open CategoryTheory Limits Opposite Simplicial

universe u

/-- Euclidean `k`-space `ℝᵏ`. -/
local notation "𝔼" k:max => EuclideanSpace ℝ (Fin k)

namespace Topology

section Spaces

variable (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]

/-- The *space of open embeddings* `Emb(M, N)`: the open embeddings `M → N`, as a subspace of the
mapping space `C(M, N)` with the compact-open topology.
See more: Lurie, Higher Algebra, p. 923, prose.
See more: Lurie, Higher Algebra, §5.4.1, unnumbered prose (before Remark 5.4.1.4).
Catalogue: ht-def-embedding-space. -/
abbrev EmbeddingSpace : Type _ := {f : C(M, N) // IsOpenEmbedding f}

/-- The *space of homeomorphisms* `Homeo(M, N)`: the surjective open embeddings, which are exactly
the homeomorphisms `M ≃ N`, as a subspace of `Emb(M, N)` (the compact-open topology of the forward
maps, not the topology that also makes inversion continuous).
See more: Lurie, Higher Algebra, p. 923, prose.
See more: Lurie, Higher Algebra, §5.4.1, unnumbered prose (before Remark 5.4.1.4).
Catalogue: ht-def-homeomorphism-space. -/
abbrev HomeomorphSpace : Type _ := {f : EmbeddingSpace M N // Function.Surjective f.1}

variable {M N} in
/-- Precomposition `Emb(M', N) → Emb(M, N)` with an open embedding `ι : M → M'`.
See more: Lurie, Higher Algebra, p. 923, prose.
See more: Lurie, Higher Algebra, §5.4.1, unnumbered prose (before Remark 5.4.1.4).
Catalogue: ht-def-embedding-space. -/
def EmbeddingSpace.precomp {M' : Type*} [TopologicalSpace M'] (ι : C(M, M'))
    (hι : IsOpenEmbedding ι) : C(EmbeddingSpace M' N, EmbeddingSpace M N) :=
  ⟨fun f => ⟨f.1.comp ι, f.2.comp hι⟩,
    ((ContinuousMap.continuous_precomp ι).comp continuous_subtype_val).subtype_mk _⟩

/-- The *evaluation at the origin* `θ : Emb(ℝᵏ, M) → M`, `θ(f) = f(0)`.
See more: Lurie, Higher Algebra, Notation 5.4.1.9.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
def EmbeddingSpace.evalOrigin (k : ℕ) : C(EmbeddingSpace (𝔼 k) M, M) :=
  ⟨fun f => f.1 0, (continuous_eval_const _).comp continuous_subtype_val⟩

/-- `Emb_x(ℝᵏ, M)`: the fibre of `θ` over `x`, the embeddings sending the origin to `x`.
See more: Lurie, Higher Algebra, Notation 5.4.1.9.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
abbrev PointedEmbeddingSpace (k : ℕ) (x : M) : Type _ :=
  {f : EmbeddingSpace (𝔼 k) M // EmbeddingSpace.evalOrigin M k f = x}

end Spaces

/-- The radius `2⁻ⁿ` of the `n`-th ball in the colimit defining germs.
See more: Lurie, Higher Algebra, Definition 5.4.1.6.
Catalogue: ht-def-simplicial-set-of-s-germs-in-m-germ-s-m. -/
noncomputable def germRadius (n : ℕ) : ℝ := (2 ^ n)⁻¹

/-- The open ball `B(2⁻ⁿ) ⊆ ℝᵏ` about the origin.
See more: Lurie, Higher Algebra, Definition 5.4.1.6.
Catalogue: ht-def-simplicial-set-of-s-germs-in-m-germ-s-m. -/
abbrev germBall (k n : ℕ) : Set (𝔼 k) := Metric.ball 0 (germRadius n)

/-- The origin, as a point of `B(2⁻ⁿ)`.
See more: Lurie, Higher Algebra, Notation 5.4.1.9.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
noncomputable def germBall.origin (k n : ℕ) : germBall k n :=
  ⟨0, Metric.mem_ball_self (by unfold germRadius; positivity)⟩

namespace EmbeddingGerm

variable (k : ℕ) (S : Type) [TopologicalSpace S] (M : Type u) [TopologicalSpace M]

/-- The `n`-th stage `Emb(B(2⁻ⁿ) × S, M)` of the colimit defining germs.
See more: Lurie, Higher Algebra, Definition 5.4.1.6.
Catalogue: ht-def-simplicial-set-of-s-germs-in-m-germ-s-m. -/
abbrev stage (n : ℕ) : TopCat.{u} := TopCat.of (EmbeddingSpace (germBall k n × S) M)

/-- The restriction `Emb(B(2⁻ⁿ) × S, M) → Emb(B(2⁻⁽ⁿ⁺¹⁾) × S, M)` (Lurie's Lemma 5.4.1.7).
See more: Lurie, Higher Algebra, Definition 5.4.1.6.
Catalogue: ht-def-simplicial-set-of-s-germs-in-m-germ-s-m. -/
noncomputable def restrict (n : ℕ) : stage k S M n ⟶ stage k S M (n + 1) :=
  have h : germBall k (n + 1) ⊆ germBall k n := Metric.ball_subset_ball
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) n.le_succ))
  TopCat.ofHom (EmbeddingSpace.precomp ⟨_, (continuous_inclusion h).prodMap continuous_id⟩
    ((IsOpenEmbedding.inclusion h (Metric.isOpen_ball.preimage continuous_subtype_val)).prodMap
      IsOpenEmbedding.id))

/-- The sequential diagram of the restrictions.
See more: Lurie, Higher Algebra, Definition 5.4.1.6.
Catalogue: ht-def-simplicial-set-of-s-germs-in-m-germ-s-m. -/
noncomputable def diagram : ℕ ⥤ TopCat.{u} := Functor.ofSequence (restrict k S M)

end EmbeddingGerm

/-- The *simplicial set of `S`-germs in `M`*, `Germ(S, M) = colimₙ Sing Emb(B(2⁻ⁿ) × S, M)`.
See more: Lurie, Higher Algebra, Definition 5.4.1.6.
Catalogue: ht-def-simplicial-set-of-s-germs-in-m-germ-s-m. -/
noncomputable def EmbeddingGerm (k : ℕ) (S : Type) [TopologicalSpace S] (M : Type u)
    [TopologicalSpace M] : SSet.{u} :=
  colimit (EmbeddingGerm.diagram k S M ⋙ TopCat.toSSet)

namespace EmbeddingGerm

section

variable (k : ℕ) (S : Type) [TopologicalSpace S] (M : Type u) [TopologicalSpace M]

/-- The germ of a simplex of `Sing Emb(B(2⁻ⁿ) × S, M)` (the colimit injection).
See more: Lurie, Higher Algebra, Definition 5.4.1.6.
Catalogue: ht-def-simplicial-set-of-s-germs-in-m-germ-s-m. -/
noncomputable def germ (n : ℕ) : TopCat.toSSet.obj (stage k S M n) ⟶ EmbeddingGerm k S M :=
  colimit.ι (diagram k S M ⋙ TopCat.toSSet) n

/-- Evaluation at the origin, `Emb(B(2⁻ⁿ) × {∗}, M) → M`.
See more: Lurie, Higher Algebra, Notation 5.4.1.9.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
noncomputable def stageEval (n : ℕ) : stage k Unit M n ⟶ TopCat.of M :=
  TopCat.ofHom ⟨fun f => f.1 (germBall.origin k n, ()),
    (continuous_eval_const _).comp continuous_subtype_val⟩

/-- The evaluation `Germ(M) → Sing M` at the origin, `Germ(M) = Germ({∗}, M)`.
See more: Lurie, Higher Algebra, Notation 5.4.1.9.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
noncomputable def eval : EmbeddingGerm k Unit M ⟶ TopCat.toSSet.obj (TopCat.of M) :=
  colimit.desc _ ⟨TopCat.toSSet.obj (TopCat.of M),
    NatTrans.ofSequence (fun n => TopCat.toSSet.map (stageEval k M n)) fun n => by
      simp only [Functor.comp_map, diagram, Functor.ofSequence_map_homOfLE_succ,
        Functor.const_obj_map]
      rfl⟩

/-- `Germ_x(M)`: the fibre over the vertex `x` of the evaluation `Germ(M) → Sing M`.
See more: Lurie, Higher Algebra, Notation 5.4.1.9.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
noncomputable def fiber (x : M) : (EmbeddingGerm k Unit M).Subcomplex :=
  (SSet.Subcomplex.ofSimplex ((TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋0⦌)).symm
    (ContinuousMap.const _ x))).preimage (eval k M)

/-- `Germ₀(ℝᵏ)`: germs at the origin of embeddings `ℝᵏ → ℝᵏ` fixing the origin.
See more: Lurie, Higher Algebra, p. 925, prose.
Catalogue: ht-con-simplicial-group-structure-on-germ-0-r-k. -/
noncomputable abbrev atOrigin : (EmbeddingGerm k Unit (𝔼 k)).Subcomplex := fiber k (𝔼 k) 0

/-- `ψ′ : Sing Emb(ℝᵏ, M) → Germ(M)`, the germ at the origin (restriction to `B(1)`); it covers
`𝟙 (Sing M)` (Lurie's `ψ″`) and restricts to `ψ` on the fibres.
See more: Lurie, Higher Algebra, Notation 5.4.1.9.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
noncomputable def ofEmbedding :
    TopCat.toSSet.obj (TopCat.of (EmbeddingSpace (𝔼 k) M)) ⟶ EmbeddingGerm k Unit M :=
  TopCat.toSSet.map (TopCat.ofHom (EmbeddingSpace.precomp
    ⟨fun w : germBall k 0 × Unit => (w.1 : 𝔼 k), continuous_subtype_val.comp continuous_fst⟩
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp
      (Homeomorph.prodPUnit (germBall k 0)).isOpenEmbedding))) ≫ germ k Unit M 0

/-- `ψ : Sing Emb_x(ℝᵏ, M) → Germ_x(M)`, the restriction of `ψ′` to the fibres over `x`: `Sing` of
the inclusion `Emb_x(ℝᵏ, M) ⊆ Emb(ℝᵏ, M)` followed by `ψ′` lands in `Germ_x(M)`.
See more: Lurie, Higher Algebra, Notation 5.4.1.9.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
noncomputable def ofPointedEmbedding (x : M) :
    TopCat.toSSet.obj (TopCat.of (PointedEmbeddingSpace M k x)) ⟶ (fiber k M x : SSet) :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) ≫
    ofEmbedding k M) (by
      rintro n _ ⟨σ, rfl⟩
      refine ⟨(SimplexCategory.const n.unop ⦋0⦌ 0).op, ?_⟩
      have h : ofEmbedding k M ≫ eval k M =
          TopCat.toSSet.map (TopCat.ofHom (EmbeddingSpace.evalOrigin M k)) := by
        have he : germ k Unit M 0 ≫ eval k M = TopCat.toSSet.map (stageEval k M 0) := by
          rw [germ, eval]
          exact colimit.ι_desc _ _
        rw [ofEmbedding, Category.assoc, he, ← Functor.map_comp]
        rfl
      change _ = (_ ≫ ofEmbedding k M ≫ eval k M).app n σ
      rw [h, ← Functor.map_comp]
      apply (TopCat.toSSetObjEquiv _ _).injective
      ext z
      exact (TopCat.toSSetObjEquiv _ _ σ z).2.symm)

/-- `ρ` is the composite `τ ∘ σ` of the families `σ` (into `ℝᵏ`) and `τ` (into `M`) on its ball:
each `w` of the ball of `ρ` lies in the ball of `σ`, `σ` sends it into the ball of `τ`, and
`ρ(w) = τ(σ(w))`.
See more: Lurie, Higher Algebra, Remark 5.4.1.10.
Catalogue: ht-con-action-of-germ-0-r-k-on-germ-m-by-composition. -/
def IsComp {X : Type*} {a b c : ℕ} (σ : X → EmbeddingSpace (germBall k a × Unit) (𝔼 k))
    (τ : X → EmbeddingSpace (germBall k b × Unit) M)
    (ρ : X → EmbeddingSpace (germBall k c × Unit) M) : Prop :=
  ∀ z w, ∃ (x : germBall k a × Unit) (y : germBall k b × Unit),
    (x.1 : 𝔼 k) = w.1 ∧ (σ z).1 x = y.1 ∧ (ρ z).1 w = (τ z).1 y

/-- The *simplicial group* `Germ₀(ℝᵏ)` *under composition of germs*: a group on each set of
simplices, preserved by the simplicial operators, in which the product of the germs of `τ` and
`σ` is the germ of any family representing `τ ∘ σ`.
See more: Lurie, Higher Algebra, p. 925, prose.
Catalogue: ht-con-simplicial-group-structure-on-germ-0-r-k. -/
structure OriginGroup where
  /-- The group of `n`-simplices. -/
  group (n : SimplexCategoryᵒᵖ) : Group ((atOrigin k : SSet).obj n)
  map_mul {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (g h : (atOrigin k : SSet).obj n) :
    letI := group n
    letI := group m
    (atOrigin k : SSet).map φ (g * h) = (atOrigin k : SSet).map φ g * (atOrigin k : SSet).map φ h
  germ_comp (n : SimplexCategoryᵒᵖ) {a b c : ℕ}
    (σ : (TopCat.toSSet.obj (stage k Unit (𝔼 k) a)).obj n)
    (τ : (TopCat.toSSet.obj (stage k Unit (𝔼 k) b)).obj n)
    (ρ : (TopCat.toSSet.obj (stage k Unit (𝔼 k) c)).obj n) (g h r : (atOrigin k : SSet).obj n)
    (hg : g.1 = (germ k Unit (𝔼 k) a).app n σ) (hh : h.1 = (germ k Unit (𝔼 k) b).app n τ)
    (hr : r.1 = (germ k Unit (𝔼 k) c).app n ρ) :
    IsComp k (𝔼 k) (TopCat.toSSetObjEquiv _ n σ) (TopCat.toSSetObjEquiv _ n τ)
      (TopCat.toSSetObjEquiv _ n ρ) →
      letI := group n
      r = h * g

end

/-- The *right action of `Germ₀(ℝᵏ)` on `Germ(M)` by composition*: a simplicial right action in
which the germ of `σ` acts on the germ of `τ` to give the germ of any family representing `τ ∘ σ`.
See more: Lurie, Higher Algebra, Remark 5.4.1.10.
Catalogue: ht-con-action-of-germ-0-r-k-on-germ-m-by-composition. -/
structure OriginGroup.Action {k : ℕ} (G : OriginGroup k) (M : Type u) [TopologicalSpace M] where
  /-- The action on `n`-simplices. -/
  smul (n : SimplexCategoryᵒᵖ) :
    (EmbeddingGerm k Unit M).obj n → (atOrigin k : SSet).obj n → (EmbeddingGerm k Unit M).obj n
  smul_one (n : SimplexCategoryᵒᵖ) (x : (EmbeddingGerm k Unit M).obj n) :
    letI := G.group n
    smul n x 1 = x
  smul_mul (n : SimplexCategoryᵒᵖ) (x : (EmbeddingGerm k Unit M).obj n)
    (g h : (atOrigin k : SSet).obj n) :
    letI := G.group n
    smul n x (g * h) = smul n (smul n x g) h
  map_smul {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : (EmbeddingGerm k Unit M).obj n)
    (g : (atOrigin k : SSet).obj n) :
    (EmbeddingGerm k Unit M).map φ (smul n x g) =
      smul m ((EmbeddingGerm k Unit M).map φ x) ((atOrigin k : SSet).map φ g)
  germ_comp (n : SimplexCategoryᵒᵖ) {a b c : ℕ}
    (σ : (TopCat.toSSet.obj (stage k Unit (𝔼 k) a)).obj n)
    (τ : (TopCat.toSSet.obj (stage k Unit M b)).obj n)
    (ρ : (TopCat.toSSet.obj (stage k Unit M c)).obj n)
    (g : (atOrigin k : SSet).obj n) (hg : g.1 = (germ k Unit (𝔼 k) a).app n σ) :
    IsComp k M (TopCat.toSSetObjEquiv _ n σ) (TopCat.toSSetObjEquiv _ n τ)
      (TopCat.toSSetObjEquiv _ n ρ) →
      smul n ((germ k Unit M b).app n τ) g = (germ k Unit M c).app n ρ

end EmbeddingGerm

end Topology

namespace EuclideanSpace

variable {k : ℕ}

/-- A *projective isometry* of the open unit ball `B(1) ⊆ ℝᵏ`: a self-map `w ↦ v₀ + λ γ(w)` with
`γ ∈ O(k)`, `λ > 0` and `v₀ ∈ B(1)`.
See more: Lurie, Higher Algebra, §5.4.2, unnumbered (in Example 5.4.2.16).
See more: Lurie, Higher Algebra, Example 5.4.2.16, unnumbered.
Catalogue: ht-def-projective-isometry-of-the-unit-ball. -/
def IsProjectiveIsometry (f : Metric.ball (0 : 𝔼 k) 1 → Metric.ball (0 : 𝔼 k) 1) : Prop :=
  ∃ (γ : (𝔼 k) ≃ₗᵢ[ℝ] 𝔼 k) (c : ℝ) (v : Metric.ball (0 : 𝔼 k) 1),
    0 < c ∧ ∀ w, (f w : 𝔼 k) = v + c • γ w

/-- An *orientation-preserving* projective isometry of `B(1)`: one with `γ ∈ SO(k)`.
See more: Lurie, Higher Algebra, §5.4.2, unnumbered (in Example 5.4.2.16).
See more: Lurie, Higher Algebra, Example 5.4.2.16, unnumbered.
Catalogue: ht-def-projective-isometry-of-the-unit-ball. -/
def IsOrientedProjectiveIsometry (f : Metric.ball (0 : 𝔼 k) 1 → Metric.ball (0 : 𝔼 k) 1) :
    Prop :=
  ∃ (γ : (𝔼 k) ≃ₗᵢ[ℝ] 𝔼 k) (c : ℝ) (v : Metric.ball (0 : 𝔼 k) 1),
    LinearMap.det (γ.toLinearEquiv : (𝔼 k) →ₗ[ℝ] 𝔼 k) = 1 ∧ 0 < c ∧ ∀ w, (f w : 𝔼 k) = v + c • γ w

end EuclideanSpace
