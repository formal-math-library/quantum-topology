import Canon.Geometry.Manifold.Topological.Germ
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Limits.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Topology.Compactness.Paracompact
import Canon.Geometry.Manifold.Topological

open CategoryTheory Limits Opposite Simplicial Topology Topology.EmbeddingGerm

/-- Euclidean `k`-space `ℝᵏ`. -/
local notation "𝔼" k:max => EuclideanSpace ℝ (Fin k)

namespace Topology.GermSanity

/-- The vertex of `Sing X` at `x`. -/
noncomputable abbrev vtx {X : TopCat.{0}} (x : X) : (TopCat.toSSet.obj X) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv X (op ⦋0⦌)).symm (ContinuousMap.const _ x)

/-- The restriction of a homeomorphism `φ` of `ℝᵏ` to `B(1) × {∗}`. -/
noncomputable def ballEmb (k : ℕ) (φ : 𝔼 k ≃ₜ 𝔼 k) :
    EmbeddingSpace (germBall k 0 × Unit) (𝔼 k) :=
  ⟨⟨fun w => φ w.1, φ.continuous.comp (continuous_subtype_val.comp continuous_fst)⟩,
    φ.isOpenEmbedding.comp (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp
      (Homeomorph.prodPUnit (germBall k 0)).isOpenEmbedding)⟩

/-- Evaluation on germs at stage `a` is `Sing` of evaluation on `Emb(B(2⁻ᵃ) × {∗}, M)`. -/
theorem germ_eval {k : ℕ} {M : Type} [TopologicalSpace M] (a : ℕ) :
    germ k Unit M a ≫ eval k M = TopCat.toSSet.map (stageEval k M a) := by
  rw [germ, eval]
  exact colimit.ι_desc _ _

/-- The germ of a vertex `f` of a stage lies over `f(0)`. -/
theorem germ_mem_fiber {k : ℕ} {M : Type} [TopologicalSpace M] {a : ℕ}
    (f : EmbeddingSpace (germBall k a × Unit) M) (x : M)
    (hf : f.1 (⟨0, Metric.mem_ball_self (by unfold germRadius; positivity)⟩, ()) = x) :
    (germ k Unit M a).app (op ⦋0⦌) (vtx (X := stage k Unit M a) f) ∈
      (fiber k M x).obj (op ⦋0⦌) := by
  subst hf
  show ((germ k Unit M a ≫ eval k M).app (op ⦋0⦌) (vtx (X := stage k Unit M a) f)) ∈
    (SSet.Subcomplex.ofSimplex _).obj _
  rw [ConcreteCategory.congr_hom (NatTrans.congr_app (germ_eval (k := k) (M := M) a) (op ⦋0⦌))]
  exact Subfunctor.mem_ofSection_obj _

/-- The germ of `φ|B(1)` as a vertex of `Germ₀(ℝᵏ)`, for `φ(0) = 0`. -/
noncomputable def originElt (k : ℕ) (φ : 𝔼 k ≃ₜ 𝔼 k) (hφ : φ 0 = 0) :
    (atOrigin k : SSet) _⦋0⦌ :=
  ⟨_, germ_mem_fiber (ballEmb k φ) 0 hφ⟩

/-- `-w` lies in `B(1)` with `w`. -/
theorem neg_mem_germBall {k : ℕ} (w : germBall k 0) : -(w : 𝔼 k) ∈ germBall k 0 :=
  mem_ball_zero_iff.2 (by rw [norm_neg]; exact mem_ball_zero_iff.1 w.2)

/-- `Emb(∗, ℝ)` is empty: a point is not an open subset of `ℝ`, so no map from a point is an
open embedding (although every such map is an embedding).
Catalogue: ht-def-embedding-space. -/
theorem isEmpty_embeddingSpace_unit_real : IsEmpty (EmbeddingSpace Unit ℝ) :=
  ⟨fun f => by
    have h := f.2.isOpen_range
    rw [Set.range_unique] at h
    exact not_isOpen_singleton _ h⟩

/-- The translations `x ↦ x + t` form a continuous path `ℝ → Emb(ℝ, ℝ)` for the compact-open
topology.
Catalogue: ht-def-embedding-space. -/
theorem continuous_translation :
    Continuous fun t : ℝ => (⟨⟨(· + t), continuous_id.add continuous_const⟩,
      (Homeomorph.addRight t).isOpenEmbedding⟩ : EmbeddingSpace ℝ ℝ) := by
  refine Continuous.subtype_mk ?_ _
  exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_add.comp continuous_swap)

/-- `Emb(∗, {0, 1})` is nonempty but `Homeo(∗, {0, 1})` is empty.
Catalogue: ht-def-homeomorphism-space. -/
theorem homeomorphSpace_unit_bool :
    Nonempty (EmbeddingSpace Unit Bool) ∧ IsEmpty (HomeomorphSpace Unit Bool) :=
  ⟨⟨⟨⟨fun _ => true, continuous_const⟩,
    .of_isEmbedding_isOpenMap (.of_subsingleton _) fun _ _ => isOpen_discrete _⟩⟩,
   ⟨fun f => by
    obtain ⟨a, ha⟩ := f.2 true
    obtain ⟨b, hb⟩ := f.2 false
    rw [Subsingleton.elim a b, hb] at ha
    exact absurd ha (by decide)⟩⟩

/-- The points of `Homeo(M, N)` are exactly the homeomorphisms `M ≃ N`.
Catalogue: ht-def-homeomorphism-space. -/
theorem exists_homeomorphSpace_iff {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (g : M → N) : (∃ f : HomeomorphSpace M N, ⇑f.1.1 = g) ↔ ∃ e : M ≃ₜ N, ⇑e = g := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨(Equiv.ofBijective _ ⟨f.1.2.injective, f.2⟩).toHomeomorphOfContinuousOpen
      f.1.1.continuous f.1.2.isOpenMap, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨⟨⟨e, e.isOpenEmbedding⟩, e.surjective⟩, rfl⟩

/-- Two embeddings of `B(1) × S` that agree on `B(1/2) × S` have the same germ.
Catalogue: ht-def-simplicial-set-of-s-germs-in-m-germ-s-m. -/
theorem germ_eq_of_eqOn_half {k : ℕ} {S : Type} [TopologicalSpace S] {M : Type}
    [TopologicalSpace M] (f g : EmbeddingSpace (germBall k 0 × S) M)
    (h : ∀ x : germBall k 0 × S, ‖(x.1 : 𝔼 k)‖ < 1 / 2 → f.1 x = g.1 x) :
    (germ k S M 0).app (op ⦋0⦌) (vtx (X := stage k S M 0) f) =
      (germ k S M 0).app (op ⦋0⦌) (vtx (X := stage k S M 0) g) := by
  have hfg : restrict k S M 0 f = restrict k S M 0 g := by
    apply Subtype.ext
    ext x
    apply h
    have hx := mem_ball_zero_iff.1 x.1.2
    have hr : germRadius 1 = 1 / 2 := by norm_num [germRadius]
    rw [hr] at hx
    exact hx
  have hw := colimit.w (diagram k S M ⋙ TopCat.toSSet) (homOfLE (Nat.le_add_right 0 1))
  have key : ∀ v, (germ k S M 0).app (op ⦋0⦌) v = (germ k S M 1).app (op ⦋0⦌)
      ((TopCat.toSSet.map (restrict k S M 0)).app (op ⦋0⦌) v) := by
    intro v
    rw [germ, ← hw]
    rfl
  rw [key, key]
  refine congrArg ((germ k S M 1).app (op ⦋0⦌)) ?_
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext z : 1
  exact hfg

/-- `Germ(∅, M)` has a vertex: `Emb(B(1) × ∅, M)` is a point.
Catalogue: ht-def-simplicial-set-of-s-germs-in-m-germ-s-m. -/
theorem nonempty_embeddingGerm_empty (k : ℕ) (M : Type) [TopologicalSpace M] :
    Nonempty ((EmbeddingGerm k Empty M) _⦋0⦌) :=
  ⟨(germ k Empty M 0).app _ (vtx (X := stage k Empty M 0)
    ⟨⟨Empty.elim ∘ Prod.snd, continuous_of_discreteTopology.comp continuous_snd⟩, .of_isEmpty _⟩)⟩

/-- The germ of the translation `w ↦ w + x` of `ℝᵏ` lies in `Germ_x(ℝᵏ)`: evaluation is at the
origin of the ball.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
theorem germ_translation_mem_fiber (k : ℕ) (x : 𝔼 k) :
    (germ k Unit (𝔼 k) 0).app (op ⦋0⦌)
      (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (Homeomorph.addRight x))) ∈
      (fiber k (𝔼 k) x).obj (op ⦋0⦌) :=
  germ_mem_fiber _ x (zero_add x)

/-- For `x ≠ 0` the germ of the translation by `x` is not in `Germ₀(ℝᵏ)`.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
theorem germ_translation_not_mem_atOrigin (k : ℕ) (x : 𝔼 k) (hx : x ≠ 0) :
    (germ k Unit (𝔼 k) 0).app (op ⦋0⦌)
      (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (Homeomorph.addRight x))) ∉
      (atOrigin k).obj (op ⦋0⦌) := by
  intro h
  obtain ⟨φ, hφ⟩ := h
  have e : (eval k (𝔼 k)).app (op ⦋0⦌) ((germ k Unit (𝔼 k) 0).app (op ⦋0⦌)
      (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (Homeomorph.addRight x)))) =
      (TopCat.toSSet.map (stageEval k (𝔼 k) 0)).app (op ⦋0⦌)
        (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (Homeomorph.addRight x))) := by
    change (germ k Unit (𝔼 k) 0 ≫ eval k (𝔼 k)).app _ _ = _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (germ_eval 0) (op ⦋0⦌)) _
  rw [e] at hφ
  have h2 : (0 : 𝔼 k) = 0 + x := congrArg (fun s => TopCat.toSSetObjEquiv _ _ s default) hφ
  exact hx (by rw [zero_add] at h2; exact h2.symm)

/-- `ψ′` covers the evaluation: `Sing Emb(ℝᵏ, M) → Germ(M) → Sing M` is `Sing θ`.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
theorem ofEmbedding_comp_eval (k : ℕ) (M : Type) [TopologicalSpace M] :
    ofEmbedding k M ≫ eval k M =
      TopCat.toSSet.map (TopCat.ofHom (EmbeddingSpace.evalOrigin M k)) := by
  rw [ofEmbedding, Category.assoc, germ_eval, ← Functor.map_comp]
  rfl

/-- `ψ` followed by the inclusion `Germ_x(M) ⊆ Germ(M)` is `Sing` of the inclusion
`Emb_x(ℝᵏ, M) ⊆ Emb(ℝᵏ, M)` followed by `ψ′`.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
theorem ofPointedEmbedding_ι (k : ℕ) (M : Type) [TopologicalSpace M] (x : M) :
    ofPointedEmbedding k M x ≫ (fiber k M x).ι =
      TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(PointedEmbeddingSpace M k x, EmbeddingSpace (𝔼 k) M))) ≫ ofEmbedding k M :=
  SSet.Subcomplex.lift_ι _ _

/-- In `Germ₀(ℝᵏ)` the unit is the germ of the identity.
Catalogue: ht-con-simplicial-group-structure-on-germ-0-r-k. -/
theorem OriginGroup.one_eq_germ_id {k : ℕ} (G : OriginGroup k) :
    letI := G.group (op ⦋0⦌)
    originElt k (Homeomorph.refl _) rfl = 1 := by
  let _ := G.group (op ⦋0⦌)
  have h := G.germ_comp (op ⦋0⦌) (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (.refl _)))
    (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (.refl _)))
    (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (.refl _)))
    (originElt k (.refl _) rfl) (originElt k (.refl _) rfl) (originElt k (.refl _) rfl)
    rfl rfl rfl (fun _ w => ⟨w, w, rfl, rfl, rfl⟩)
  simpa using (congrArg ((originElt k (.refl _) rfl)⁻¹ * ·) h).symm

/-- In `Germ₀(ℝᵏ)` the germ of `-id` is its own inverse.
Catalogue: ht-con-simplicial-group-structure-on-germ-0-r-k. -/
theorem OriginGroup.germ_neg_mul_self {k : ℕ} (G : OriginGroup k) :
    letI := G.group (op ⦋0⦌)
    originElt k (Homeomorph.neg _) neg_zero * originElt k (Homeomorph.neg _) neg_zero = 1 := by
  let _ := G.group (op ⦋0⦌)
  rw [← OriginGroup.one_eq_germ_id G]
  exact (G.germ_comp (op ⦋0⦌) (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (.neg _)))
    (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (.neg _)))
    (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (.refl _)))
    (originElt k (.neg _) neg_zero) (originElt k (.neg _) neg_zero) (originElt k (.refl _) rfl)
    rfl rfl rfl (fun _ w => ⟨w, (⟨_, neg_mem_germBall w.1⟩, ()), rfl, rfl,
      (neg_neg (w.1 : 𝔼 k)).symm⟩)).symm

/-- The germ of `-id` acting on the germ of the identity of `ℝᵏ` is the germ of `-id`.
Catalogue: ht-con-action-of-germ-0-r-k-on-germ-m-by-composition. -/
theorem OriginGroup.Action.smul_germ_id {k : ℕ} {G : OriginGroup k} (A : G.Action (𝔼 k)) :
    A.smul (op ⦋0⦌) ((germ k Unit (𝔼 k) 0).app _
        (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (.refl _))))
      (originElt k (.neg _) neg_zero) =
      (germ k Unit (𝔼 k) 0).app _ (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (.neg _))) :=
  A.germ_comp (op ⦋0⦌) (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (.neg _)))
    (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (.refl _)))
    (vtx (X := stage k Unit (𝔼 k) 0) (ballEmb k (.neg _))) _ rfl
    (fun _ w => ⟨w, (⟨_, neg_mem_germBall w.1⟩, ()), rfl, rfl, rfl⟩)

/-- Acting by the germ of the identity fixes every simplex of `Germ(M)`.
Catalogue: ht-con-action-of-germ-0-r-k-on-germ-m-by-composition. -/
theorem OriginGroup.Action.smul_germ_refl {k : ℕ} {G : OriginGroup k} {M : Type}
    [TopologicalSpace M] (A : G.Action M) (x : (EmbeddingGerm k Unit M) _⦋0⦌) :
    A.smul (op ⦋0⦌) x (originElt k (.refl _) rfl) = x := by
  rw [OriginGroup.one_eq_germ_id G]
  exact A.smul_one _ x

/-- Every simplex of `Germ(M)` is the germ of a simplex of some stage. -/
theorem exists_germ_eq {k : ℕ} {M : Type} [TopologicalSpace M] {n : SimplexCategoryᵒᵖ}
    (x : (EmbeddingGerm k Unit M).obj n) :
    ∃ a σ, (germ k Unit M a).app n σ = x := by
  obtain ⟨a, σ, h⟩ := FunctorToTypes.jointly_surjective' (diagram k Unit M ⋙ TopCat.toSSet) n x
  exact ⟨a, σ, h.symm⟩

/-- For a subsingleton `M` the simplices of `Germ(M)` form a subsingleton: every stage of the
colimit is a point (or empty). -/
theorem subsingleton_embeddingGerm (k : ℕ) (M : Type) [TopologicalSpace M]
    [Subsingleton M] (n : SimplexCategoryᵒᵖ) : Subsingleton ((EmbeddingGerm k Unit M).obj n) := by
  have hs : ∀ a, Subsingleton ((TopCat.toSSet.obj (stage k Unit M a)).obj n) := fun _ =>
    ⟨fun _ _ => (TopCat.toSSetObjEquiv _ n).injective
      (ContinuousMap.ext fun _ => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩
  have hup : ∀ a b (h : a ≤ b) (σ : (TopCat.toSSet.obj (stage k Unit M a)).obj n),
      (germ k Unit M a).app n σ = (germ k Unit M b).app n
        ((TopCat.toSSet.map ((diagram k Unit M).map (homOfLE h))).app n σ) := by
    intro a b h σ
    rw [germ, germ, ← colimit.w (diagram k Unit M ⋙ TopCat.toSSet) (homOfLE h)]
    rfl
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, σ, rfl⟩ := exists_germ_eq x
  obtain ⟨b, τ, rfl⟩ := exists_germ_eq y
  rw [hup a (max a b) (le_max_left a b), hup b (max a b) (le_max_right a b)]
  exact congrArg _ ((hs _).elim _ _)

/-- The one-element group on a subsingleton with a chosen point. -/
@[instance_reducible]
def pointGroup (α : Type) [Subsingleton α] (a : α) : Group α where
  mul _ _ := a
  one := a
  inv _ := a
  mul_assoc _ _ _ := Subsingleton.elim _ _
  one_mul _ := Subsingleton.elim _ _
  mul_one _ := Subsingleton.elim _ _
  inv_mul_cancel _ := Subsingleton.elim _ _

/-- `ℝ⁰` is a point. -/
instance : Subsingleton (𝔼 0) := ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

/-- The simplex of `Germ₀(ℝ⁰)` over `n`: the degenerate image of the germ of the identity. -/
noncomputable def originSimplexZero (n : SimplexCategoryᵒᵖ) : (atOrigin 0 : SSet).obj n :=
  (atOrigin 0 : SSet).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
    (originElt 0 (Homeomorph.refl _) rfl)

/-- Degenerate witness: `Germ₀(ℝ⁰)`, the trivial simplicial group (`k = 0`: every ball is the
point `ℝ⁰`, so every set of simplices is a point). It is not Lurie's model for `k ≥ 1`.
Catalogue: ht-con-simplicial-group-structure-on-germ-0-r-k. -/
noncomputable def originGroupZero : OriginGroup 0 :=
  haveI : ∀ n, Subsingleton ((atOrigin 0 : SSet).obj n) := fun n =>
    ⟨fun x y => Subtype.ext ((subsingleton_embeddingGerm 0 (𝔼 0) n).elim _ _)⟩
  { group := fun n => pointGroup _ (originSimplexZero n)
    map_mul := fun _ _ _ => Subsingleton.elim _ _
    germ_comp := by intros; exact Subsingleton.elim _ _ }

/-- Degenerate witness: the trivial action of `Germ₀(ℝ⁰)` on `Germ(ℝ⁰)` (a point in every
degree).
Catalogue: ht-con-action-of-germ-0-r-k-on-germ-m-by-composition. -/
noncomputable def originGroupZeroAction : originGroupZero.Action (𝔼 0) :=
  haveI := subsingleton_embeddingGerm 0 (𝔼 0)
  { smul := fun _ x _ => x
    smul_one := fun _ _ => rfl
    smul_mul := fun _ _ _ _ => rfl
    map_smul := fun _ _ _ => rfl
    germ_comp := by intros; exact Subsingleton.elim _ _ }

/-- For `k = 0` every simplicial group structure on `Germ₀(ℝ⁰)` is trivial: every simplex is the
unit.
Catalogue: ht-con-simplicial-group-structure-on-germ-0-r-k. -/
theorem OriginGroup.eq_one_of_zero (G : OriginGroup 0) (n : SimplexCategoryᵒᵖ)
    (g : (atOrigin 0 : SSet).obj n) :
    letI := G.group n
    g = 1 :=
  Subtype.ext ((subsingleton_embeddingGerm 0 (𝔼 0) n).elim _ _)

/-- For `k = 0` every action of `Germ₀(ℝ⁰)` is trivial: `x · g = x`.
Catalogue: ht-con-action-of-germ-0-r-k-on-germ-m-by-composition. -/
theorem OriginGroup.Action.smul_eq_of_zero {G : OriginGroup 0} {M : Type} [TopologicalSpace M]
    (A : G.Action M) (n : SimplexCategoryᵒᵖ) (x : (EmbeddingGerm 0 Unit M).obj n)
    (g : (atOrigin 0 : SSet).obj n) : A.smul n x g = x := by
  let _ := G.group n
  rw [OriginGroup.eq_one_of_zero G n g]
  exact A.smul_one n x

/-- `Germ(∅)` has no vertices (hence every `Germ_x` is vacuous): a vertex would be the germ of an
embedding `B(2⁻ⁿ) × {∗} → ∅`.
Catalogue: ht-not-evaluation-map-fiber-emb-x-r-k-m-and-the-pointed-germ-spaces. -/
theorem isEmpty_embeddingGerm_of_isEmpty (k : ℕ) (M : Type) [TopologicalSpace M] [IsEmpty M] :
    IsEmpty ((EmbeddingGerm k Unit M) _⦋0⦌) :=
  ⟨fun x => by
    obtain ⟨a, σ, -⟩ := exists_germ_eq x
    exact IsEmpty.false ((TopCat.toSSetObjEquiv _ _ σ default).1 (germBall.origin k a, ()))⟩

/-- The halving map `w ↦ w / 2` of `B(1)`. -/
noncomputable def halfBall (k : ℕ) : Metric.ball (0 : 𝔼 k) 1 → Metric.ball (0 : 𝔼 k) 1 :=
  fun w => ⟨(2 : ℝ)⁻¹ • (w : 𝔼 k), by
    have := mem_ball_zero_iff.1 w.2
    rw [mem_ball_zero_iff, norm_smul]
    norm_num
    linarith⟩

/-- The antipodal map `w ↦ -w` of `B(1)`. -/
def negBall (k : ℕ) : Metric.ball (0 : 𝔼 k) 1 → Metric.ball (0 : 𝔼 k) 1 :=
  fun w => ⟨-(w : 𝔼 k), by rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 w.2⟩

/-- The identity of `B(1)` is a projective isometry (`γ = 1`, `λ = 1`, `v₀ = 0`).
Catalogue: ht-def-projective-isometry-of-the-unit-ball. -/
theorem isProjectiveIsometry_id (k : ℕ) :
    EuclideanSpace.IsProjectiveIsometry (id : Metric.ball (0 : 𝔼 k) 1 → _) :=
  ⟨LinearIsometryEquiv.refl ℝ _, 1, ⟨0, Metric.mem_ball_self one_pos⟩, one_pos, fun w => by simp⟩

/-- The halving map is a projective isometry (`λ = 1/2`): scalings are allowed.
Catalogue: ht-def-projective-isometry-of-the-unit-ball. -/
theorem isProjectiveIsometry_half (k : ℕ) : EuclideanSpace.IsProjectiveIsometry (halfBall k) :=
  ⟨LinearIsometryEquiv.refl ℝ _, 2⁻¹, ⟨0, Metric.mem_ball_self one_pos⟩, by norm_num,
    fun w => by simp [halfBall]⟩

/-- The constant map of `B(1) ⊆ ℝ¹` at the origin is not a projective isometry (`λ > 0`).
Catalogue: ht-def-projective-isometry-of-the-unit-ball. -/
theorem not_isProjectiveIsometry_const :
    ¬ EuclideanSpace.IsProjectiveIsometry
      (fun _ => ⟨0, Metric.mem_ball_self one_pos⟩ : Metric.ball (0 : 𝔼 1) 1 → _) := by
  rintro ⟨γ, c, v, hc, hf⟩
  have h0 : (0 : 𝔼 1) = v + c • γ 0 := hf ⟨0, Metric.mem_ball_self one_pos⟩
  rw [map_zero, smul_zero, add_zero] at h0
  have he : EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) ∈ Metric.ball (0 : 𝔼 1) 1 := by
    rw [mem_ball_zero_iff, PiLp.norm_single]; norm_num
  have h1 : (0 : 𝔼 1) = v + c • γ (EuclideanSpace.single 0 (1 / 2)) := hf ⟨_, he⟩
  rw [← h0, zero_add] at h1
  have h2 := (smul_eq_zero.1 h1.symm).resolve_left hc.ne'
  have h3 := γ.toLinearIsometry.norm_map (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))
  rw [LinearIsometryEquiv.coe_toLinearIsometry, h2, norm_zero, PiLp.norm_single] at h3
  norm_num at h3

/-- `-id` of `B(1) ⊆ ℝ¹` is a projective isometry (`γ = -1`) but not an orientation-preserving
one: `det(-1) = -1` on `ℝ¹`.
Catalogue: ht-def-projective-isometry-of-the-unit-ball. -/
theorem negBall_isProjectiveIsometry_not_oriented :
    EuclideanSpace.IsProjectiveIsometry (negBall 1) ∧
      ¬ EuclideanSpace.IsOrientedProjectiveIsometry (negBall 1) := by
  refine ⟨⟨LinearIsometryEquiv.neg ℝ, 1, ⟨0, Metric.mem_ball_self one_pos⟩, one_pos,
    fun w => by simp [negBall]⟩, ?_⟩
  rintro ⟨γ, c, v, hdet, hc, hf⟩
  have h0 : -(0 : 𝔼 1) = v + c • γ 0 := hf ⟨0, Metric.mem_ball_self one_pos⟩
  rw [map_zero, smul_zero, add_zero, neg_zero] at h0
  have hw : ∀ w : Metric.ball (0 : 𝔼 1) 1, γ w = (-c⁻¹) • (w : 𝔼 1) := by
    intro w
    have h : -(w : 𝔼 1) = v + c • γ w := hf w
    rw [← h0, zero_add] at h
    calc γ w = c⁻¹ • (c • γ w) := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      _ = c⁻¹ • (-(w : 𝔼 1)) := by rw [← h]
      _ = (-c⁻¹) • (w : 𝔼 1) := by rw [smul_neg, neg_smul]
  have hγ : (γ.toLinearEquiv : (𝔼 1) →ₗ[ℝ] 𝔼 1) = (-c⁻¹) • LinearMap.id := by
    refine LinearMap.ext fun u => ?_
    show γ u = (-c⁻¹) • u
    have ht : 0 < ‖u‖ + 1 := by positivity
    have hu : (‖u‖ + 1)⁻¹ • u ∈ Metric.ball (0 : 𝔼 1) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht]
      linarith
    have e1 : u = (‖u‖ + 1) • ((‖u‖ + 1)⁻¹ • u) := by
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    calc γ u = γ ((‖u‖ + 1) • ((‖u‖ + 1)⁻¹ • u)) := by rw [← e1]
      _ = (‖u‖ + 1) • γ ((‖u‖ + 1)⁻¹ • u) := map_smul γ _ _
      _ = (‖u‖ + 1) • ((-c⁻¹) • ((‖u‖ + 1)⁻¹ • u)) := congrArg ((‖u‖ + 1) • ·) (hw ⟨_, hu⟩)
      _ = (-c⁻¹) • u := by rw [smul_comm (‖u‖ + 1) (-c⁻¹), ← e1]
  rw [hγ, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, pow_one,
    mul_one] at hdet
  have : 0 < c⁻¹ := inv_pos.2 hc
  linarith

/-- The coordinate `ℝ¹ → ℝ` is injective. -/
theorem proj_injective_one : Function.Injective (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 → ℝ) :=
  fun x y h => by ext i; fin_cases i; exact h

/-- The norm on `ℝ¹` is the absolute value of the coordinate. -/
theorem norm_eq_abs_proj_one (x : 𝔼 1) : ‖x‖ = |EuclideanSpace.proj (0 : Fin 1) x| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rfl

namespace R1

instance (k a : ℕ) : LocallyCompactSpace (germBall k a) := Metric.isOpen_ball.locallyCompactSpace

theorem germRadius_pos (a : ℕ) : 0 < germRadius a := by unfold germRadius; positivity

theorem germRadius_anti {a b : ℕ} (h : a ≤ b) : germRadius b ≤ germRadius a :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem exists_germRadius_lt {ε : ℝ} (hε : 0 < ε) : ∃ d, germRadius d < ε := by
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨d, by rw [germRadius, ← inv_pow, ← one_div]; exact hd⟩

theorem germBall_subset {k a b : ℕ} (h : a ≤ b) : germBall k b ⊆ germBall k a :=
  Metric.ball_subset_ball (germRadius_anti h)

/-- The open embedding `B(2⁻ᵃ) × {∗} → ℝᵏ`. -/
theorem isOpenEmbedding_ballIncl (k a : ℕ) :
    IsOpenEmbedding fun p : germBall k a × Unit => (p.1 : 𝔼 k) :=
  Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp
    (Homeomorph.prodPUnit (germBall k a)).isOpenEmbedding

variable {k : ℕ} {M : Type} [TopologicalSpace M]

/-- `Val σ z v m`: the member `σ z` of a family of embeddings of `B(2⁻ᵃ) × {∗}` is defined at
`v ∈ ℝᵏ` and sends it to `m`. -/
def Val {T : Type*} {a : ℕ} (σ : T → EmbeddingSpace (germBall k a × Unit) M) (z : T) (v : 𝔼 k)
    (m : M) : Prop :=
  ∃ p : germBall k a × Unit, (p.1 : 𝔼 k) = v ∧ (σ z).1 p = m

theorem Val.unique {T : Type*} {a : ℕ} {σ : T → EmbeddingSpace (germBall k a × Unit) M} {z : T}
    {v : 𝔼 k} {m m' : M} (h : Val σ z v m) (h' : Val σ z v m') : m = m' := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨p', hp', rfl⟩ := h'
  have : p = p' := Prod.ext (Subtype.ext (hp.trans hp'.symm)) (Subsingleton.elim _ _)
  rw [this]

theorem Val.mk {T : Type*} {a : ℕ} (σ : T → EmbeddingSpace (germBall k a × Unit) M) (z : T)
    (p : germBall k a × Unit) : Val σ z p.1 ((σ z).1 p) :=
  ⟨p, rfl, rfl⟩

theorem Val.exists {T : Type*} {a : ℕ} (σ : T → EmbeddingSpace (germBall k a × Unit) M) (z : T)
    {v : 𝔼 k} (hv : ‖v‖ < germRadius a) : ∃ m, Val σ z v m :=
  ⟨_, Val.mk σ z (⟨v, mem_ball_zero_iff.2 hv⟩, ())⟩

theorem Val.lt {T : Type*} {a : ℕ} {σ : T → EmbeddingSpace (germBall k a × Unit) M} {z : T}
    {v : 𝔼 k} {m : M} (h : Val σ z v m) : ‖v‖ < germRadius a := by
  obtain ⟨p, rfl, -⟩ := h
  exact mem_ball_zero_iff.1 p.1.2

theorem isComp_val {T : Type*} {a b c : ℕ} {σ : T → EmbeddingSpace (germBall k a × Unit) (𝔼 k)}
    {τ : T → EmbeddingSpace (germBall k b × Unit) M}
    {ρ : T → EmbeddingSpace (germBall k c × Unit) M} (h : IsComp k M σ τ ρ) {z : T} {v : 𝔼 k}
    {m : M} (hm : Val ρ z v m) : ∃ u, Val σ z v u ∧ Val τ z u m := by
  obtain ⟨p, rfl, rfl⟩ := hm
  obtain ⟨x, y, hx, hy, hρ⟩ := h z p
  exact ⟨y.1, ⟨x, hx, hy⟩, ⟨y, rfl, hρ.symm⟩⟩

theorem isComp_val' {T : Type*} {a b c : ℕ} {σ : T → EmbeddingSpace (germBall k a × Unit) (𝔼 k)}
    {τ : T → EmbeddingSpace (germBall k b × Unit) M}
    {ρ : T → EmbeddingSpace (germBall k c × Unit) M} (h : IsComp k M σ τ ρ) {z : T} {v u : 𝔼 k}
    {m : M} (hv : ‖v‖ < germRadius c) (hu : Val σ z v u) (hm : Val τ z u m) : Val ρ z v m := by
  obtain ⟨m', hm'⟩ := Val.exists ρ z hv
  obtain ⟨u', hu', hm''⟩ := isComp_val h hm'
  rw [hu.unique hu'] at hm
  rwa [hm.unique hm'']

/-- An `n`-simplex of a stage, as a family over the topological `n`-simplex. -/
noncomputable abbrev fam {n : SimplexCategoryᵒᵖ} {N : Type} [TopologicalSpace N] {a : ℕ}
    (σ : (TopCat.toSSet.obj (stage k Unit N a)).obj n) :
    stdSimplex ℝ (Fin (n.unop.len + 1)) → EmbeddingSpace (germBall k a × Unit) N :=
  TopCat.toSSetObjEquiv _ n σ

/-- The inclusion `B(2⁻ᵇ) × {∗} → B(2⁻ᵃ) × {∗}` for `a ≤ b`. -/
def incl {a b : ℕ} (h : a ≤ b) : C(germBall k b × Unit, germBall k a × Unit) :=
  ⟨Prod.map (Set.inclusion (germBall_subset h)) id,
    (continuous_inclusion (germBall_subset h)).prodMap continuous_id⟩

theorem isOpenEmbedding_incl {a b : ℕ} (h : a ≤ b) : IsOpenEmbedding (incl (k := k) h) :=
  (IsOpenEmbedding.inclusion (germBall_subset h)
    (Metric.isOpen_ball.preimage continuous_subtype_val)).prodMap IsOpenEmbedding.id

/-- Restriction from stage `a` to stage `b ≥ a`. -/
noncomputable def resHom (M : Type) [TopologicalSpace M] {a b : ℕ} (h : a ≤ b) :
    stage k Unit M a ⟶ stage k Unit M b :=
  TopCat.ofHom (EmbeddingSpace.precomp (incl h) (isOpenEmbedding_incl h))

theorem diagram_map_eq {a b : ℕ} (h : a ≤ b) :
    (diagram k Unit M).map (homOfLE h) = resHom M h := by
  induction b, h using Nat.le_induction with
  | base =>
    exact (congrArg (diagram k Unit M).map (Subsingleton.elim _ (𝟙 a))).trans
      (((diagram k Unit M).map_id a).trans
        (TopCat.ext fun f => Subtype.ext (ContinuousMap.ext fun p => rfl)))
  | succ b hab ih =>
    exact (congrArg (diagram k Unit M).map
      (Subsingleton.elim _ (homOfLE hab ≫ homOfLE (Nat.le_add_right b 1)))).trans
      (((diagram k Unit M).map_comp _ _).trans
        ((congrArg₂ (· ≫ ·) ih (Functor.ofSequence_map_homOfLE_succ _ b)).trans
          (TopCat.ext fun f => Subtype.ext (ContinuousMap.ext fun p => rfl))))

theorem germ_up {n : SimplexCategoryᵒᵖ} {a b : ℕ} (h : a ≤ b)
    (σ : (TopCat.toSSet.obj (stage k Unit M a)).obj n) :
    (germ k Unit M a).app n σ = (germ k Unit M b).app n
      ((TopCat.toSSet.map (resHom M h)).app n σ) := by
  rw [germ, germ, ← colimit.w (diagram k Unit M ⋙ TopCat.toSSet) (homOfLE h), Functor.comp_map,
    diagram_map_eq]
  rfl

theorem Val.mk' {T : Type*} {a : ℕ} (σ : T → EmbeddingSpace (germBall k a × Unit) M) (z : T)
    (p : germBall k a × Unit) (v : 𝔼 k) (hv : (p.1 : 𝔼 k) = v) : Val σ z v ((σ z).1 p) :=
  ⟨p, hv, rfl⟩

theorem germ_eq_of {n : SimplexCategoryᵒᵖ} {a b d : ℕ}
    (σ : (TopCat.toSSet.obj (stage k Unit M a)).obj n)
    (τ : (TopCat.toSSet.obj (stage k Unit M b)).obj n)
    (h : ∀ z v, ‖v‖ < germRadius d → ∀ m, Val (fam σ) z v m → Val (fam τ) z v m) :
    (germ k Unit M a).app n σ = (germ k Unit M b).app n τ := by
  have hac : a ≤ max d (max a b) := (le_max_left _ _).trans (le_max_right _ _)
  have hbc : b ≤ max d (max a b) := (le_max_right _ _).trans (le_max_right _ _)
  rw [germ_up hac, germ_up hbc]
  refine congrArg _ ((TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun z =>
    Subtype.ext (ContinuousMap.ext fun p => ?_)))
  change (fam σ z).1 (incl hac p) = (fam τ z).1 (incl hbc p)
  have hp : ‖(p.1 : 𝔼 k)‖ < germRadius d :=
    (mem_ball_zero_iff.1 p.1.2).trans_le (germRadius_anti (le_max_left _ _))
  exact (h z _ hp _ (Val.mk' _ z _ _ rfl)).unique (Val.mk' _ z _ _ rfl)

theorem exists_of_germ_eq {n : SimplexCategoryᵒᵖ} {a b : ℕ}
    (σ : (TopCat.toSSet.obj (stage k Unit M a)).obj n)
    (τ : (TopCat.toSSet.obj (stage k Unit M b)).obj n)
    (h : (germ k Unit M a).app n σ = (germ k Unit M b).app n τ) :
    ∃ d, ∀ z v, ‖v‖ < germRadius d → ∀ m, Val (fam σ) z v m → Val (fam τ) z v m := by
  have hc := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ Type).obj n)
    (colimit.isColimit (diagram k Unit M ⋙ TopCat.toSSet))
  obtain ⟨c, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc).1 h
  refine ⟨c, fun z v hv m hm => ?_⟩
  have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
  have hg : g = homOfLE (leOfHom g) := Subsingleton.elim _ _
  rw [hf, hg] at hfg
  change (TopCat.toSSet.map ((diagram k Unit M).map (homOfLE (leOfHom f)))).app n σ =
    (TopCat.toSSet.map ((diagram k Unit M).map (homOfLE (leOfHom g)))).app n τ at hfg
  rw [diagram_map_eq, diagram_map_eq] at hfg
  have e := congrArg (fun s : (TopCat.toSSet.obj (stage k Unit M c)).obj n =>
    (fam s z).1 (⟨v, mem_ball_zero_iff.2 hv⟩, ())) hfg
  change (fam σ z).1 (incl _ _) = (fam τ z).1 (incl _ _) at e
  have h1 : Val (fam σ) z v ((fam σ z).1 (incl (leOfHom f) (⟨v, mem_ball_zero_iff.2 hv⟩, ()))) :=
    Val.mk' _ z _ v rfl
  rw [hm.unique h1, e]
  exact Val.mk' _ z _ v rfl

theorem Val.inj {T : Type*} {a : ℕ} {σ : T → EmbeddingSpace (germBall k a × Unit) M} {z : T}
    {v v' : 𝔼 k} {m : M} (h : Val σ z v m) (h' : Val σ z v' m) : v = v' := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨p', rfl, hp'⟩ := h'
  rw [(σ z).2.injective (hp.trans hp'.symm)]

theorem germ_eval' (a : ℕ) :
    germ k Unit M a ≫ eval k M = TopCat.toSSet.map (stageEval k M a) := by
  rw [germ, eval]
  exact colimit.ι_desc _ _

theorem mem_fiber_iff {n : SimplexCategoryᵒᵖ} {a : ℕ}
    (σ : (TopCat.toSSet.obj (stage k Unit M a)).obj n) (x : M) :
    (germ k Unit M a).app n σ ∈ (fiber k M x).obj n ↔ ∀ z, Val (fam σ) z 0 x := by
  have e : (eval k M).app n ((germ k Unit M a).app n σ) =
      (TopCat.toSSet.map (stageEval k M a)).app n σ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (germ_eval' a) n) σ
  change (eval k M).app n _ ∈ (SSet.Subcomplex.ofSimplex _).obj n ↔ _
  rw [e, SSet.Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, hf⟩ z
    have h : x = (fam σ z).1 (germBall.origin k a, ()) :=
      congrArg (fun s => TopCat.toSSetObjEquiv (TopCat.of M) n s z) hf
    exact ⟨(germBall.origin k a, ()), rfl, h.symm⟩
  · intro h
    refine ⟨SimplexCategory.const _ _ 0, (TopCat.toSSetObjEquiv _ n).injective
      (ContinuousMap.ext fun z => ?_)⟩
    exact ((Val.mk' (fam σ) z (germBall.origin k a, ()) 0 rfl).unique (h z)).symm

theorem exists_shrink {T : Type*} [TopologicalSpace T] [CompactSpace T] {a : ℕ}
    (σ : C(T, EmbeddingSpace (germBall k a × Unit) (𝔼 k))) (h0 : ∀ z, Val σ z 0 0) (b : ℕ) :
    ∃ d, ∀ z v u, ‖v‖ < germRadius d → Val σ z v u → ‖u‖ < germRadius b := by
  let o : germBall k a × Unit := (germBall.origin k a, ())
  let F : (germBall k a × Unit) × T → 𝔼 k := fun q => (σ q.2).1 q.1
  have hF : Continuous F := continuous_eval.comp
    ((continuous_subtype_val.comp (σ.continuous.comp continuous_snd)).prodMk continuous_fst)
  have hev : ∀ z ∈ (Set.univ : Set T), ∀ᶠ q in 𝓝 (o, z), ‖F q‖ < germRadius b := by
    intro z _
    refine (continuous_norm.comp hF).continuousAt.eventually_lt continuousAt_const ?_
    have : F (o, z) = 0 := ((Val.mk' σ z o 0 rfl).unique (h0 z))
    simp only [Function.comp_apply, this, norm_zero]
    exact germRadius_pos b
  have hP := isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun p z => ‖F (p, z)‖ < germRadius b) hev
  have hmap := (isOpenEmbedding_ballIncl k a).map_nhds_eq o
  have h2 : ∀ᶠ v in 𝓝 (0 : 𝔼 k), ∀ p : germBall k a × Unit, (p.1 : 𝔼 k) = v →
      ∀ z, ‖F (p, z)‖ < germRadius b := by
    change ∀ᶠ v in 𝓝 ((o.1 : 𝔼 k)), _
    rw [← hmap, Filter.eventually_map]
    filter_upwards [hP] with p hp p' hp' z
    have : p' = p := Prod.ext (Subtype.ext hp') (Subsingleton.elim _ _)
    subst this
    exact hp z trivial
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨d, hd⟩ := exists_germRadius_lt hε
  refine ⟨d, fun z v u hv hu => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hu
  exact hball (by rw [dist_zero_right]; linarith) p hp z

theorem exists_isComp {T : Type*} [TopologicalSpace T] [CompactSpace T] {a b : ℕ}
    (σ : C(T, EmbeddingSpace (germBall k a × Unit) (𝔼 k))) (h0 : ∀ z, Val σ z 0 0)
    (τ : C(T, EmbeddingSpace (germBall k b × Unit) M)) :
    ∃ c, ∃ ρ : C(T, EmbeddingSpace (germBall k c × Unit) M), IsComp k M σ τ ρ := by
  obtain ⟨d, hd⟩ := exists_shrink σ h0 b
  have hac : a ≤ max a d := le_max_left _ _
  have hmem : ∀ z (p : germBall k (max a d) × Unit), (σ z).1 (incl hac p) ∈ germBall k b :=
    fun z p => mem_ball_zero_iff.2 (hd z p.1.1 _
      ((mem_ball_zero_iff.1 p.1.2).trans_le (germRadius_anti (le_max_right _ _)))
      (Val.mk' _ z _ _ rfl))
  let g : T × (germBall k (max a d) × Unit) → germBall k b × Unit :=
    fun q => (⟨(σ q.1).1 (incl hac q.2), hmem q.1 q.2⟩, ())
  have hg : Continuous g := (Continuous.subtype_mk (continuous_eval.comp
    ((continuous_subtype_val.comp (σ.continuous.comp continuous_fst)).prodMk
      ((incl hac).continuous.comp continuous_snd))) _).prodMk continuous_const
  have hgz : ∀ z, IsOpenEmbedding fun p => g (z, p) := fun z =>
    IsOpenEmbedding.of_comp _ (isOpenEmbedding_ballIncl k b)
      ((σ z).2.comp (isOpenEmbedding_incl hac))
  let R : C(T × (germBall k (max a d) × Unit), M) :=
    ⟨fun q => (τ q.1).1 (g q), continuous_eval.comp
      ((continuous_subtype_val.comp (τ.continuous.comp continuous_fst)).prodMk hg)⟩
  refine ⟨max a d, ⟨fun z => ⟨R.curry z, (τ z).2.comp (hgz z)⟩,
    R.curry.continuous.subtype_mk _⟩, fun z w => ⟨incl hac w, g (z, w), rfl, rfl, rfl⟩⟩

variable (k M) in
/-- `y` is the germ of a composite `τ ∘ σ` of representatives of `g` (fixing the origin) and
`x`. -/
def CompRel (n : SimplexCategoryᵒᵖ) (g : (EmbeddingGerm k Unit (𝔼 k)).obj n)
    (x y : (EmbeddingGerm k Unit M).obj n) : Prop :=
  ∃ (a b c : ℕ) (σ : (TopCat.toSSet.obj (stage k Unit (𝔼 k) a)).obj n)
    (τ : (TopCat.toSSet.obj (stage k Unit M b)).obj n)
    (ρ : (TopCat.toSSet.obj (stage k Unit M c)).obj n),
    (germ k Unit (𝔼 k) a).app n σ = g ∧ (germ k Unit M b).app n τ = x ∧
      (germ k Unit M c).app n ρ = y ∧ (∀ z, Val (fam σ) z 0 0) ∧
      IsComp k M (fam σ) (fam τ) (fam ρ)

theorem exists_germ_eq_stage {N : Type} [TopologicalSpace N] {n : SimplexCategoryᵒᵖ}
    (x : (EmbeddingGerm k Unit N).obj n) : ∃ a σ, (germ k Unit N a).app n σ = x := by
  obtain ⟨a, σ, h⟩ := FunctorToTypes.jointly_surjective' (diagram k Unit N ⋙ TopCat.toSSet) n x
  exact ⟨a, σ, h.symm⟩

theorem compRel_unique {n : SimplexCategoryᵒᵖ} {g : (EmbeddingGerm k Unit (𝔼 k)).obj n}
    {x y y' : (EmbeddingGerm k Unit M).obj n} (h : CompRel k M n g x y)
    (h' : CompRel k M n g x y') : y = y' := by
  obtain ⟨a, b, c, σ, τ, ρ, hσ, hτ, rfl, h0, hc⟩ := h
  obtain ⟨a', b', c', σ', τ', ρ', hσ', hτ', rfl, -, hc'⟩ := h'
  obtain ⟨dσ, hdσ⟩ := exists_of_germ_eq σ σ' (hσ.trans hσ'.symm)
  obtain ⟨dτ, hdτ⟩ := exists_of_germ_eq τ τ' (hτ.trans hτ'.symm)
  obtain ⟨d0, hd0⟩ := exists_shrink (TopCat.toSSetObjEquiv _ n σ) h0 dτ
  refine germ_eq_of ρ ρ' (d := max (max dσ d0) c') fun z v hv m hm => ?_
  have h1 : ‖v‖ < germRadius dσ := hv.trans_le (germRadius_anti
    ((le_max_left _ _).trans (le_max_left _ _)))
  have h2 : ‖v‖ < germRadius d0 := hv.trans_le (germRadius_anti
    ((le_max_right _ _).trans (le_max_left _ _)))
  have h3 : ‖v‖ < germRadius c' := hv.trans_le (germRadius_anti (le_max_right _ _))
  obtain ⟨u, hu, hum⟩ := isComp_val hc hm
  exact isComp_val' hc' h3 (hdσ z v h1 u hu) (hdτ z u (hd0 z v u h2 hu) m hum)

theorem exists_compRel {n : SimplexCategoryᵒᵖ} {g : (EmbeddingGerm k Unit (𝔼 k)).obj n}
    (hg : g ∈ (atOrigin k).obj n) (x : (EmbeddingGerm k Unit M).obj n) :
    ∃ y, CompRel k M n g x y := by
  obtain ⟨a, σ, rfl⟩ := exists_germ_eq_stage g
  obtain ⟨b, τ, rfl⟩ := exists_germ_eq_stage x
  have h0 := (mem_fiber_iff σ 0).1 hg
  obtain ⟨c, ρ, hc⟩ := exists_isComp (TopCat.toSSetObjEquiv _ n σ) h0
    (TopCat.toSSetObjEquiv _ n τ)
  exact ⟨_, a, b, c, σ, τ, (TopCat.toSSetObjEquiv _ n).symm ρ, rfl, rfl, rfl, h0,
    by simpa [fam] using hc⟩

variable (M) in
/-- The germ of `x ∘ g`: the right action of `g ∈ Germ₀(ℝᵏ)` on `x ∈ Germ(M)`. -/
noncomputable def smulGerm {n : SimplexCategoryᵒᵖ} (g : (atOrigin k : SSet).obj n)
    (x : (EmbeddingGerm k Unit M).obj n) : (EmbeddingGerm k Unit M).obj n :=
  (exists_compRel g.2 x).choose

theorem compRel_smulGerm {n : SimplexCategoryᵒᵖ} (g : (atOrigin k : SSet).obj n)
    (x : (EmbeddingGerm k Unit M).obj n) : CompRel k M n g.1 x (smulGerm M g x) :=
  (exists_compRel g.2 x).choose_spec

theorem germ_comp_smulGerm {n : SimplexCategoryᵒᵖ} {a b c : ℕ}
    (σ : (TopCat.toSSet.obj (stage k Unit (𝔼 k) a)).obj n)
    (τ : (TopCat.toSSet.obj (stage k Unit M b)).obj n)
    (ρ : (TopCat.toSSet.obj (stage k Unit M c)).obj n) (g : (atOrigin k : SSet).obj n)
    (hg : g.1 = (germ k Unit (𝔼 k) a).app n σ) (h : IsComp k M (fam σ) (fam τ) (fam ρ)) :
    (germ k Unit M c).app n ρ = smulGerm M g ((germ k Unit M b).app n τ) :=
  compRel_unique ⟨a, b, c, σ, τ, ρ, hg.symm, rfl, rfl,
    (mem_fiber_iff σ 0).1 (hg ▸ g.2), h⟩ (compRel_smulGerm g _)

theorem exists_comp_spec {n : SimplexCategoryᵒᵖ} {a b : ℕ}
    (σ : (TopCat.toSSet.obj (stage k Unit (𝔼 k) a)).obj n)
    (τ : (TopCat.toSSet.obj (stage k Unit M b)).obj n) (g : (atOrigin k : SSet).obj n)
    (hg : g.1 = (germ k Unit (𝔼 k) a).app n σ) :
    ∃ c, ∃ ρ : (TopCat.toSSet.obj (stage k Unit M c)).obj n, IsComp k M (fam σ) (fam τ) (fam ρ) ∧
      (germ k Unit M c).app n ρ = smulGerm M g ((germ k Unit M b).app n τ) := by
  obtain ⟨c, ρ, hc⟩ := exists_isComp (TopCat.toSSetObjEquiv _ n σ)
    ((mem_fiber_iff σ 0).1 (hg ▸ g.2)) (TopCat.toSSetObjEquiv _ n τ)
  have hc' : IsComp k M (fam σ) (fam τ) (fam ((TopCat.toSSetObjEquiv _ n).symm ρ)) := by
    simpa [fam] using hc
  exact ⟨c, _, hc', germ_comp_smulGerm σ τ _ g hg hc'⟩

theorem smulGerm_mem_fiber {n : SimplexCategoryᵒᵖ} (g : (atOrigin k : SSet).obj n)
    (x : (EmbeddingGerm k Unit M).obj n) (p : M) (hx : x ∈ (fiber k M p).obj n) :
    smulGerm M g x ∈ (fiber k M p).obj n := by
  obtain ⟨a, b, c, σ, τ, ρ, -, hτ, hρ, h0, hc⟩ := compRel_smulGerm g x
  rw [← hρ, mem_fiber_iff]
  rw [← hτ, mem_fiber_iff] at hx
  intro z
  obtain ⟨m, hm⟩ := Val.exists (fam ρ) z (v := 0) (by simpa using germRadius_pos c)
  obtain ⟨u, hu, hum⟩ := isComp_val hc hm
  rw [hu.unique (h0 z)] at hum
  rwa [hum.unique (hx z)] at hm

variable (k) in
/-- The inclusion `B(2⁻ᶜ) × {∗} → ℝᵏ`, as an embedding. -/
def idEmb (c : ℕ) : EmbeddingSpace (germBall k c × Unit) (𝔼 k) :=
  ⟨⟨fun p => p.1.1, continuous_subtype_val.comp continuous_fst⟩, isOpenEmbedding_ballIncl k c⟩

variable (k) in
/-- The constant family at the identity germ. -/
noncomputable def idFam (n : SimplexCategoryᵒᵖ) (c : ℕ) :
    (TopCat.toSSet.obj (stage k Unit (𝔼 k) c)).obj n :=
  (TopCat.toSSetObjEquiv _ n).symm (ContinuousMap.const _ (idEmb k c))

theorem val_idFam {n : SimplexCategoryᵒᵖ} {c : ℕ} {z : stdSimplex ℝ (Fin (n.unop.len + 1))}
    {v m : 𝔼 k} : Val (fam (idFam k n c)) z v m ↔ ‖v‖ < germRadius c ∧ m = v := by
  have e : fam (idFam k n c) z = idEmb k c := by simp [fam, idFam]
  constructor
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨mem_ball_zero_iff.1 p.1.2, by rw [e]; rfl⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨(⟨_, mem_ball_zero_iff.2 hv⟩, ()), rfl, by rw [e]; rfl⟩

variable (k) in
/-- The unit of `Germ₀(ℝᵏ)` in degree `n`: the germ of the identity. -/
noncomputable def originOne (n : SimplexCategoryᵒᵖ) : (atOrigin k : SSet).obj n :=
  ⟨(germ k Unit (𝔼 k) 0).app n (idFam k n 0),
    (mem_fiber_iff _ 0).2 fun _ => val_idFam.2 ⟨by simpa using germRadius_pos 0, rfl⟩⟩

theorem smulGerm_one {n : SimplexCategoryᵒᵖ} (x : (EmbeddingGerm k Unit M).obj n) :
    smulGerm M (originOne k n) x = x := by
  obtain ⟨b, τ, rfl⟩ := exists_germ_eq_stage x
  obtain ⟨c, ρ, hc, hρ⟩ := exists_comp_spec (idFam k n 0) τ (originOne k n) rfl
  rw [← hρ]
  refine germ_eq_of ρ τ (d := 0) fun z v _ m hm => ?_
  obtain ⟨u, hu, hum⟩ := isComp_val hc hm
  rwa [(val_idFam.1 hu).2] at hum

theorem smulGerm_originOne {n : SimplexCategoryᵒᵖ} (g : (atOrigin k : SSet).obj n) :
    smulGerm (𝔼 k) g (originOne k n).1 = g.1 := by
  obtain ⟨a, σ, hσ⟩ := exists_germ_eq_stage g.1
  obtain ⟨c, ρ, hc, hρ⟩ := exists_comp_spec σ (idFam k n 0) g hσ.symm
  change smulGerm _ g ((germ k Unit (𝔼 k) 0).app n (idFam k n 0)) = g.1
  rw [← hρ, ← hσ]
  refine germ_eq_of ρ σ (d := 0) fun z v _ m hm => ?_
  obtain ⟨u, hu, hum⟩ := isComp_val hc hm
  rwa [(val_idFam.1 hum).2]

/-- The product `g * h` of `Germ₀(ℝᵏ)`: the germ of `g ∘ h`. -/
noncomputable def gmul {n : SimplexCategoryᵒᵖ} (g h : (atOrigin k : SSet).obj n) :
    (atOrigin k : SSet).obj n :=
  ⟨smulGerm (𝔼 k) h g.1, smulGerm_mem_fiber h g.1 0 g.2⟩

theorem smulGerm_gmul {n : SimplexCategoryᵒᵖ} (g h : (atOrigin k : SSet).obj n)
    (x : (EmbeddingGerm k Unit M).obj n) :
    smulGerm M (gmul g h) x = smulGerm M h (smulGerm M g x) := by
  obtain ⟨a, σg, hg⟩ := exists_germ_eq_stage g.1
  obtain ⟨a', σh, hh⟩ := exists_germ_eq_stage h.1
  obtain ⟨b, τ, rfl⟩ := exists_germ_eq_stage x
  obtain ⟨c1, ρ1, hc1, hρ1⟩ := exists_comp_spec σh σg h hh.symm
  obtain ⟨c2, ρ2, hc2, hρ2⟩ := exists_comp_spec σg τ g hg.symm
  obtain ⟨c3, ρ3, hc3, hρ3⟩ := exists_comp_spec ρ1 τ (gmul g h)
    (by change smulGerm _ h g.1 = _; rw [← hg, hρ1])
  obtain ⟨c4, ρ4, hc4, hρ4⟩ := exists_comp_spec σh ρ2 h hh.symm
  rw [← hρ3, ← hρ2, ← hρ4]
  have h0h : ∀ z, Val (fam σh) z 0 0 := (mem_fiber_iff σh 0).1 (hh ▸ h.2)
  obtain ⟨d0, hd0⟩ := exists_shrink (TopCat.toSSetObjEquiv _ n σh) h0h c2
  refine germ_eq_of ρ3 ρ4 (d := max c4 d0) fun z v hv m hm => ?_
  obtain ⟨u1, hu1, hm1⟩ := isComp_val hc3 hm
  obtain ⟨u0, hu0, hu01⟩ := isComp_val hc1 hu1
  exact isComp_val' hc4 (hv.trans_le (germRadius_anti (le_max_left _ _))) hu0
    (isComp_val' hc2 (hd0 z v u0 (hv.trans_le (germRadius_anti (le_max_right _ _))) hu0)
      hu01 hm1)

theorem germ_naturality {N : Type} [TopologicalSpace N] {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m)
    {a : ℕ} (σ : (TopCat.toSSet.obj (stage k Unit N a)).obj n) :
    (EmbeddingGerm k Unit N).map φ ((germ k Unit N a).app n σ) =
      (germ k Unit N a).app m ((TopCat.toSSet.obj (stage k Unit N a)).map φ σ) :=
  (ConcreteCategory.congr_hom ((germ k Unit N a).naturality φ) σ).symm

theorem map_smulGerm {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (g : (atOrigin k : SSet).obj n)
    (x : (EmbeddingGerm k Unit M).obj n) :
    (EmbeddingGerm k Unit M).map φ (smulGerm M g x) =
      smulGerm M ((atOrigin k : SSet).map φ g) ((EmbeddingGerm k Unit M).map φ x) := by
  obtain ⟨a, σ, hσ⟩ := exists_germ_eq_stage g.1
  obtain ⟨b, τ, rfl⟩ := exists_germ_eq_stage x
  obtain ⟨c, ρ, hc, hρ⟩ := exists_comp_spec σ τ g hσ.symm
  rw [← hρ, germ_naturality, germ_naturality]
  refine germ_comp_smulGerm ((TopCat.toSSet.obj (stage k Unit (𝔼 k) a)).map φ σ) _ _ _ ?_
    fun z w => hc (stdSimplex.map φ.unop z) w
  change (EmbeddingGerm k Unit (𝔼 k)).map φ g.1 = _
  rw [← hσ, germ_naturality]

variable (k) in
/-- Every `Δⁿ`-family of embeddings fixing the origin has an inverse family on a smaller ball. -/
def HasInv : Prop :=
  ∀ (n : SimplexCategoryᵒᵖ) (a : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n.unop.len + 1)), EmbeddingSpace (germBall k a × Unit) (𝔼 k))),
    (∀ z, Val σ z 0 0) → ∃ c, ∃ ρ : C(stdSimplex ℝ (Fin (n.unop.len + 1)),
      EmbeddingSpace (germBall k c × Unit) (𝔼 k)), (∀ z, Val ρ z 0 0) ∧
        ∀ z u v, Val ρ z u v → Val σ z v u

theorem exists_invGerm (hk : HasInv k) {n : SimplexCategoryᵒᵖ} (g : (atOrigin k : SSet).obj n) :
    ∃ gi : (atOrigin k : SSet).obj n, ∃ (a c : ℕ)
      (σ : (TopCat.toSSet.obj (stage k Unit (𝔼 k) a)).obj n)
      (ρ : (TopCat.toSSet.obj (stage k Unit (𝔼 k) c)).obj n),
      (germ k Unit (𝔼 k) a).app n σ = g.1 ∧ (germ k Unit (𝔼 k) c).app n ρ = gi.1 ∧
        ∀ z u v, Val (fam ρ) z u v → Val (fam σ) z v u := by
  obtain ⟨a, σ, hσ⟩ := exists_germ_eq_stage g.1
  obtain ⟨c, ρ, h0, hinv⟩ := hk n a (TopCat.toSSetObjEquiv _ n σ)
    ((mem_fiber_iff σ 0).1 (hσ ▸ g.2))
  refine ⟨⟨(germ k Unit (𝔼 k) c).app n ((TopCat.toSSetObjEquiv _ n).symm ρ),
    (mem_fiber_iff _ 0).2 (by simpa [fam] using h0)⟩, a, c, σ, _, hσ, rfl, ?_⟩
  simpa [fam] using hinv

/-- The inverse in `Germ₀(ℝᵏ)`: the germ of an inverse family. -/
noncomputable def invGerm (hk : HasInv k) {n : SimplexCategoryᵒᵖ}
    (g : (atOrigin k : SSet).obj n) : (atOrigin k : SSet).obj n :=
  (exists_invGerm hk g).choose

theorem smulGerm_invGerm (hk : HasInv k) {n : SimplexCategoryᵒᵖ}
    (g : (atOrigin k : SSet).obj n) : smulGerm (𝔼 k) g (invGerm hk g).1 = (originOne k n).1 := by
  obtain ⟨a, c, σ, ρ, hσ, hρ, hinv⟩ := (exists_invGerm hk g).choose_spec
  obtain ⟨c', ρ', hc, hρ'⟩ := exists_comp_spec σ ρ g hσ.symm
  rw [invGerm, ← hρ, ← hρ']
  refine germ_eq_of ρ' (idFam k n 0) (d := 0) fun z v hv m hm => ?_
  obtain ⟨u, hu, hum⟩ := isComp_val hc hm
  exact val_idFam.2 ⟨hv, (hinv z u m hum).inj hu⟩

/-- The simplicial group `Germ₀(ℝᵏ)` in degree `n`. -/
@[instance_reducible]
noncomputable def groupAt (hk : HasInv k) (n : SimplexCategoryᵒᵖ) :
    Group ((atOrigin k : SSet).obj n) where
  mul := gmul
  one := originOne k n
  inv := invGerm hk
  mul_assoc a b c := Subtype.ext (smulGerm_gmul b c a.1).symm
  one_mul g := Subtype.ext (smulGerm_originOne g)
  mul_one g := Subtype.ext (smulGerm_one g.1)
  inv_mul_cancel g := Subtype.ext (smulGerm_invGerm hk g)

/-- `Germ₀(ℝᵏ)` under composition of germs, given inverse families. -/
noncomputable def originGroupOfInv (hk : HasInv k) : OriginGroup k where
  group := groupAt hk
  map_mul φ g h := Subtype.ext (map_smulGerm φ h g.1)
  germ_comp := fun n {a b c} σ τ ρ g h r hg hh hr hc => Subtype.ext (by
    change r.1 = smulGerm (𝔼 k) g h.1
    rw [hr, hh]
    exact germ_comp_smulGerm σ τ ρ g hg hc)

/-- The right action of `Germ₀(ℝᵏ)` on `Germ(M)` by composition, given inverse families. -/
noncomputable def actionOfInv (hk : HasInv k) (M : Type) [TopologicalSpace M] :
    (originGroupOfInv hk).Action M where
  smul _ x g := smulGerm M g x
  smul_one _ x := smulGerm_one x
  smul_mul _ x g h := smulGerm_gmul g h x
  map_smul φ x g := map_smulGerm φ g x
  germ_comp := fun _ {_ _ _} σ τ ρ g hg hc => (germ_comp_smulGerm σ τ ρ g hg hc).symm

/-- The segment `t ↦ t e₀`, `[-s, s] → B(2⁻ᵃ) × {∗}`, for `s < 2⁻ᵃ`. -/
noncomputable def seg {a : ℕ} {s : ℝ} (hs : s < germRadius a) (t : Set.Icc (-s) s) :
    germBall 1 a × Unit :=
  (⟨t.1 • EuclideanSpace.single 0 1, mem_ball_zero_iff.2 (by
    simpa [norm_smul] using (abs_le.2 ⟨t.2.1, t.2.2⟩).trans_lt hs)⟩, ())

theorem continuous_seg {a : ℕ} {s : ℝ} (hs : s < germRadius a) : Continuous (seg hs) :=
  (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const

theorem seg_injective {a : ℕ} {s : ℝ} (hs : s < germRadius a) : Function.Injective (seg hs) :=
  fun t t' h => Subtype.ext (by
    simpa [seg] using
      congrArg (fun p : germBall 1 a × Unit => EuclideanSpace.proj 0 (p.1 : 𝔼 1)) h)

/-- Invariance of domain for compact families of embeddings `B(2⁻ᵃ) → ℝ¹` fixing the origin,
by the intermediate value theorem: an inverse family on a uniform smaller ball. -/
theorem exists_inv_one {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [Nonempty T] {a : ℕ} (σ : C(T, EmbeddingSpace (germBall 1 a × Unit) (𝔼 1)))
    (h0 : ∀ z, Val σ z 0 0) :
    ∃ c, ∃ ρ : C(T, EmbeddingSpace (germBall 1 c × Unit) (𝔼 1)),
      (∀ z, Val ρ z 0 0) ∧ ∀ z u v, Val ρ z u v → Val σ z v u := by
  obtain ⟨s, hs0, hs⟩ : ∃ s, 0 < s ∧ s < germRadius a :=
    ⟨germRadius a / 2, by have := germRadius_pos a; constructor <;> linarith⟩
  have hss : -s ≤ s := by linarith
  let f : T → ℝ → ℝ := fun z t =>
    EuclideanSpace.proj (0 : Fin 1) ((σ z).1 (seg hs (Set.projIcc (-s) s hss t)))
  have hfc : ∀ z, Continuous (f z) := fun z =>
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp ((σ z).1.continuous.comp
      ((continuous_seg hs).comp continuous_projIcc))
  have hmemS : ∀ t (ht : t ∈ Set.Icc (-s) s), Set.projIcc (-s) s hss t = ⟨t, ht⟩ :=
    fun _ ht => Set.projIcc_of_mem hss ht
  have h0S : (0 : ℝ) ∈ Set.Icc (-s) s := ⟨by linarith, hs0.le⟩
  have hf0 : ∀ z, f z 0 = 0 := fun z => by
    obtain ⟨p, hp, hp0⟩ := h0 z
    have : seg hs ⟨0, h0S⟩ = p := Prod.ext (Subtype.ext (by simp [seg, hp])) rfl
    simp only [f, hmemS _ h0S, this, hp0, map_zero]
  have hfinj : ∀ z t t', t ∈ Set.Icc (-s) s → t' ∈ Set.Icc (-s) s → f z t = f z t' → t = t' :=
    fun z t t' ht ht' h => by
      simp only [f, hmemS _ ht, hmemS _ ht'] at h
      exact congrArg Subtype.val (seg_injective hs ((σ z).2.injective (proj_injective_one h)))
  have hsS : s ∈ Set.Icc (-s) s := ⟨hss, le_rfl⟩
  have hnsS : -s ∈ Set.Icc (-s) s := ⟨le_rfl, hss⟩
  have hne : ∀ z t, t ∈ Set.Icc (-s) s → t ≠ 0 → f z t ≠ 0 := fun z t ht ht0 h =>
    ht0 (hfinj z t 0 ht h0S (h.trans (hf0 z).symm))
  have sign : ∀ z, (f z (-s) < 0 ∧ 0 < f z s) ∨ (f z s < 0 ∧ 0 < f z (-s)) := by
    intro z
    have h1 := hne z s hsS hs0.ne'
    have h2 := hne z (-s) hnsS (by linarith)
    have key : ∀ m t1 t2, t1 ∈ Set.Icc 0 s → t2 ∈ Set.Icc (-s) 0 → f z t1 = m → f z t2 = m →
        m ≠ 0 → False := fun m t1 t2 ht1 ht2 e1 e2 hm => by
      have := hfinj z t1 t2 ⟨by linarith [ht1.1], ht1.2⟩ ⟨ht2.1, by linarith [ht2.2]⟩
        (e1.trans e2.symm)
      have ht0 : t1 = 0 := le_antisymm (this ▸ ht2.2) ht1.1
      exact hm (e1 ▸ ht0 ▸ hf0 z)
    rcases h1.lt_or_gt with h1 | h1 <;> rcases h2.lt_or_gt with h2 | h2
    · exfalso
      obtain ⟨t1, ht1, e1⟩ := intermediate_value_Icc' hs0.le (hfc z).continuousOn
        (show max (f z s) (f z (-s)) ∈ Set.Icc (f z s) (f z 0) by
          rw [hf0]; exact ⟨le_max_left _ _, max_le h1.le h2.le⟩)
      obtain ⟨t2, ht2, e2⟩ := intermediate_value_Icc (by linarith) (hfc z).continuousOn
        (show max (f z s) (f z (-s)) ∈ Set.Icc (f z (-s)) (f z 0) by
          rw [hf0]; exact ⟨le_max_right _ _, max_le h1.le h2.le⟩)
      exact key _ t1 t2 ht1 ht2 e1 e2 (max_lt h1 h2).ne
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exfalso
      obtain ⟨t1, ht1, e1⟩ := intermediate_value_Icc hs0.le (hfc z).continuousOn
        (show min (f z s) (f z (-s)) ∈ Set.Icc (f z 0) (f z s) by
          rw [hf0]; exact ⟨le_min h1.le h2.le, min_le_left _ _⟩)
      obtain ⟨t2, ht2, e2⟩ := intermediate_value_Icc' (by linarith) (hfc z).continuousOn
        (show min (f z s) (f z (-s)) ∈ Set.Icc (f z 0) (f z (-s)) by
          rw [hf0]; exact ⟨le_min h1.le h2.le, min_le_right _ _⟩)
      exact key _ t1 t2 ht1 ht2 e1 e2 (lt_min h1 h2).ne'
  let G : T → ℝ := fun z => min |f z s| |f z (-s)|
  have hG : Continuous G := by
    have hc : ∀ t, Continuous fun z => f z t := fun t =>
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
        ((continuous_eval_const _).comp (continuous_subtype_val.comp σ.continuous))
    exact ((hc s).abs).min (hc (-s)).abs
  obtain ⟨z0, -, hz0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hG.continuousOn
  have he : 0 < G z0 := lt_min (abs_pos.2 (hne z0 s hsS hs0.ne'))
    (abs_pos.2 (hne z0 (-s) hnsS (by linarith)))
  have hsurj : ∀ z (y : 𝔼 1), ‖y‖ < G z0 → ∃ t, (σ z).1 (seg hs t) = y := by
    intro z y hy
    have hyz : |EuclideanSpace.proj (0 : Fin 1) y| < G z := by
      rw [← norm_eq_abs_proj_one]; exact hy.trans_le (hz0 (Set.mem_univ z))
    have hG1 : G z ≤ |f z s| := min_le_left _ _
    have hG2 : G z ≤ |f z (-s)| := min_le_right _ _
    obtain ⟨t, ht, e⟩ : ∃ t ∈ Set.Icc (-s) s, f z t = EuclideanSpace.proj (0 : Fin 1) y := by
      rcases sign z with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h2] at hG1
        rw [abs_of_neg h1] at hG2
        exact intermediate_value_Icc hss (hfc z).continuousOn
          ⟨by linarith [neg_abs_le (EuclideanSpace.proj (0 : Fin 1) y)],
            by linarith [le_abs_self (EuclideanSpace.proj (0 : Fin 1) y)]⟩
      · rw [abs_of_neg h1] at hG1
        rw [abs_of_pos h2] at hG2
        exact intermediate_value_Icc' hss (hfc z).continuousOn
          ⟨by linarith [neg_abs_le (EuclideanSpace.proj (0 : Fin 1) y)],
            by linarith [le_abs_self (EuclideanSpace.proj (0 : Fin 1) y)]⟩
    refine ⟨⟨t, ht⟩, proj_injective_one ?_⟩
    rw [← e]
    simp only [f, hmemS _ ht]
  let Φ : T × Set.Icc (-s) s → T × 𝔼 1 := fun q => (q.1, (σ q.1).1 (seg hs q.2))
  have hΦc : Continuous Φ := continuous_fst.prodMk (continuous_eval.comp
    ((continuous_subtype_val.comp (σ.continuous.comp continuous_fst)).prodMk
      ((continuous_seg hs).comp continuous_snd)))
  have hΦi : Function.Injective Φ := fun q q' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change q.1 = q'.1 at h1
    change (σ q.1).1 (seg hs q.2) = (σ q'.1).1 (seg hs q'.2) at h2
    rw [← h1] at h2
    exact Prod.ext h1 (seg_injective hs ((σ q.1).2.injective h2))
  let E := (hΦc.isClosedEmbedding hΦi).isEmbedding.toHomeomorph
  obtain ⟨c, hc⟩ := exists_germRadius_lt he
  have hmem : ∀ q : T × (germBall 1 c × Unit), (q.1, (q.2.1 : 𝔼 1)) ∈ Set.range Φ := fun q => by
    obtain ⟨t, ht⟩ := hsurj q.1 q.2.1.1 ((mem_ball_zero_iff.1 q.2.1.2).trans hc)
    exact ⟨(q.1, t), Prod.ext rfl ht⟩
  let ρ₀ : T × (germBall 1 c × Unit) → Set.Icc (-s) s := fun q => (E.symm ⟨_, hmem q⟩).2
  have hρ₀c : Continuous ρ₀ := continuous_snd.comp (E.symm.continuous.comp
    ((continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))).subtype_mk _))
  have hρ₀ : ∀ q, (σ q.1).1 (seg hs (ρ₀ q)) = q.2.1.1 := fun q => by
    have h := congrArg Subtype.val (E.apply_symm_apply ⟨_, hmem q⟩)
    have h1 : (E.symm ⟨_, hmem q⟩).1 = q.1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change (σ (E.symm ⟨_, hmem q⟩).1).1 (seg hs (E.symm ⟨_, hmem q⟩).2) = _ at h2
    rw [h1] at h2
    exact h2
  let R : C(T × (germBall 1 c × Unit), 𝔼 1) :=
    ⟨fun q => ((seg hs (ρ₀ q)).1 : 𝔼 1), continuous_subtype_val.comp
      (continuous_fst.comp ((continuous_seg hs).comp hρ₀c))⟩
  have hemb : ∀ z, IsOpenEmbedding fun p => R (z, p) := by
    intro z
    refine .of_continuous_injective_isOpenMap (R.continuous.comp (Continuous.prodMk_right z))
      (fun p p' h => ?_) (fun U hU => ?_)
    · have e : seg hs (ρ₀ (z, p)) = seg hs (ρ₀ (z, p')) := Prod.ext (Subtype.ext h) rfl
      have := (hρ₀ (z, p)).symm.trans ((congrArg (σ z).1 e).trans (hρ₀ (z, p')))
      exact Prod.ext (Subtype.ext this) (Subsingleton.elim _ _)
    · have hset : (fun p => R (z, p)) '' U = (fun q : germBall 1 a × Unit => (q.1 : 𝔼 1)) ''
          ((σ z).1 ⁻¹' ((fun p : germBall 1 c × Unit => (p.1 : 𝔼 1)) '' U)) := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨seg hs (ρ₀ (z, p)), ⟨p, hp, (hρ₀ (z, p)).symm⟩, rfl⟩
        · rintro ⟨q, ⟨p, hp, hq⟩, rfl⟩
          refine ⟨p, hp, ?_⟩
          have : seg hs (ρ₀ (z, p)) = q := (σ z).2.injective ((hρ₀ (z, p)).trans hq)
          change ((seg hs (ρ₀ (z, p))).1 : 𝔼 1) = q.1
          rw [this]
      rw [hset]
      exact (isOpenEmbedding_ballIncl 1 a).isOpenMap _ ((σ z).1.continuous.isOpen_preimage _
        ((isOpenEmbedding_ballIncl 1 c).isOpenMap _ hU))
  refine ⟨c, ⟨fun z => ⟨R.curry z, hemb z⟩, R.curry.continuous.subtype_mk _⟩, fun z => ?_,
    fun z u v => ?_⟩
  · obtain ⟨p, hp, hp0⟩ := h0 z
    let o : germBall 1 c × Unit := (germBall.origin 1 c, ())
    have : seg hs (ρ₀ (z, o)) = p := (σ z).2.injective ((hρ₀ (z, o)).trans (by
      rw [hp0]; rfl))
    exact ⟨o, rfl, by change ((seg hs (ρ₀ (z, o))).1 : 𝔼 1) = 0; rw [this, hp]⟩
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨seg hs (ρ₀ (z, p)), rfl, hρ₀ (z, p)⟩

theorem hasInv_one : HasInv 1 := fun _ _ σ h0 => exists_inv_one σ h0

/-- The simplicial group `Germ₀(ℝ¹)` of germs at the origin of embeddings `ℝ¹ → ℝ¹` fixing the
origin, under composition of germs (Lurie, Higher Algebra, p. 925, for `k = 1`): `n`-simplices
are germs of `Δⁿ`-families, the product of the germs of `τ` and `σ` is the germ of `τ ∘ σ`, and
inverses are the germs of the inverse families (`exists_inv_one`). Non-degenerate: its vertices
include the distinct germs of `id` and `-id` (`nontrivial_atOrigin_one`).
Catalogue: ht-con-simplicial-group-structure-on-germ-0-r-k. -/
noncomputable def groupR1_prepWitness : OriginGroup 1 := originGroupOfInv hasInv_one

/-- The right action of `Germ₀(ℝ¹)` on `Germ(ℝ¹)` by composition, `x · g = x ∘ g` (Lurie, Higher
Algebra, Remark 5.4.1.10, for `k = 1` and `M = ℝ¹`). Non-degenerate: the germ of `-id` moves the
germ of the identity (`OriginGroup.Action.smul_germ_id`, `germ_id_ne_germ_neg`).
Catalogue: ht-con-action-of-germ-0-r-k-on-germ-m-by-composition. -/
noncomputable def act_prepWitness : groupR1_prepWitness.Action (𝔼 1) :=
  actionOfInv hasInv_one (𝔼 1)

/-- `-id` restricted to `B(1) × {∗}`. -/
def negEmb : EmbeddingSpace (germBall 1 0 × Unit) (𝔼 1) :=
  ⟨⟨fun p => -(p.1 : 𝔼 1), (continuous_subtype_val.comp continuous_fst).neg⟩,
    (Homeomorph.neg (𝔼 1)).isOpenEmbedding.comp (isOpenEmbedding_ballIncl 1 0)⟩

/-- The vertex of `Sing Emb(B(1) × {∗}, ℝ¹)` at `-id`. -/
noncomputable def negFam : (TopCat.toSSet.obj (stage 1 Unit (𝔼 1) 0)).obj (op ⦋0⦌) :=
  (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ negEmb)

theorem val_negFam {z : stdSimplex ℝ (Fin 1)} {v m : 𝔼 1} (h : Val (fam negFam) z v m) :
    m = -v := by
  have e : fam negFam z = negEmb := by simp [fam, negFam]
  obtain ⟨p, rfl, rfl⟩ := h
  rw [e]
  rfl

/-- The germs of `id` and of `-id` are distinct vertices of `Germ₀(ℝ¹)`.
Catalogue: ht-con-simplicial-group-structure-on-germ-0-r-k. -/
theorem germ_id_ne_germ_neg :
    (germ 1 Unit (𝔼 1) 0).app (op ⦋0⦌) (idFam 1 (op ⦋0⦌) 0) ≠
      (germ 1 Unit (𝔼 1) 0).app (op ⦋0⦌) negFam := by
  intro h
  obtain ⟨d, hd⟩ := exists_of_germ_eq _ _ h
  have hr := germRadius_pos d
  let v : 𝔼 1 := (germRadius d / 2) • EuclideanSpace.single 0 1
  have hv : ‖v‖ = germRadius d / 2 := by simp [v, norm_smul, abs_of_pos hr]
  have hv' : ‖v‖ < germRadius d := by rw [hv]; linarith
  have hv1 : ‖v‖ < germRadius 0 := hv'.trans_le (germRadius_anti (Nat.zero_le d))
  have z : stdSimplex ℝ (Fin 1) := Classical.arbitrary _
  have e := val_negFam (hd z v hv' v (val_idFam.2 ⟨hv1, rfl⟩))
  have : v = 0 := by
    have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [e]; exact neg_add_cancel v
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [this, norm_zero] at hv
  linarith

/-- `Germ₀(ℝ¹)` is not the trivial simplicial group: its vertices include the distinct germs of
`id` and `-id`.
Catalogue: ht-con-simplicial-group-structure-on-germ-0-r-k. -/
theorem nontrivial_atOrigin_one : Nontrivial ((atOrigin 1 : SSet).obj (op ⦋0⦌)) :=
  ⟨⟨originOne 1 _, ⟨_, (mem_fiber_iff negFam 0).2 fun z => by
    obtain ⟨m, hm⟩ := Val.exists (fam negFam) z (v := 0) (by simpa using germRadius_pos 0)
    rwa [val_negFam hm, neg_zero] at hm⟩, fun h => germ_id_ne_germ_neg (congrArg Subtype.val h)⟩⟩

end R1

/-- Agreement (Remark 5.4.1.4): `Map(M, N)` is `ContinuousMap M N` with the topology
`ContinuousMap.compactOpen`, generated by the sets `{f | f(K) ⊆ U}` (`K` compact, `U` open), and
for `M` locally compact a map `X → Map(M, N)` is continuous iff its adjoint `M × X → N` is.
Catalogue: ht-def-mapping-space-2. -/
theorem continuousMap_agreement {M N X : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace X] [LocallyCompactSpace M] (g : X → ContinuousMap M N) :
    (ContinuousMap.compactOpen : TopologicalSpace (ContinuousMap M N)) =
        .generateFrom (Set.image2 (fun K U => {f | Set.MapsTo f K U})
          {K | IsCompact K} {U | IsOpen U}) ∧
      (Continuous g ↔ Continuous fun p : M × X => g p.2 p.1) :=
  ⟨ContinuousMap.compactOpen_eq, fun hg => continuous_eval.comp
    ((hg.comp continuous_snd).prodMk continuous_fst),
    fun h => ContinuousMap.continuous_of_continuous_uncurry g (h.comp continuous_swap)⟩

/-- Agreement (Convention 5.4.0.1): a manifold in Lurie's sense — a paracompact Hausdorff
topological manifold of dimension `k` — is exactly `Topology.IsTopologicalManifold k M` together
with paracompactness, the defining conditions unfolded: Hausdorff, and every point has an open
neighbourhood homeomorphic to `ℝᵏ`.
Catalogue: ht-def-topological-manifold-2. -/
theorem isTopologicalManifold_agreement (k : ℕ) (M : Type*) [TopologicalSpace M] :
    (Topology.IsTopologicalManifold k M ∧ ParacompactSpace M) ↔
      ParacompactSpace M ∧ T2Space M ∧
        ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ 𝔼 k) :=
  ⟨fun ⟨h, hp⟩ => ⟨hp, h.1, h.2⟩, fun ⟨hp, h1, h2⟩ => ⟨⟨h1, h2⟩, hp⟩⟩

end Topology.GermSanity
