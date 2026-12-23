import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.CategoryTheory.Enriched.Singular
import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Canon.Lemmas.InfinityCat.SingularKan
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The tangent classifier of topological manifolds

The group `Top(n)` of the homeomorphisms of `ℝⁿ` acts on the space `Emb(ℝⁿ, M)` of an `n`-manifold
`M` by composition.  The classifying space of the group and the homotopy orbits of the action are
simplicial sets, the diagonals of the bar constructions, and the tangent classifier sends `M` to the
projection from the second to the first, a left fibration.  It is a functor of simplicial
categories: a simplex of a space of embeddings acts by pointwise composition.

## Main definitions

* `TopMfld.eucNerve n`: the classifying space `BTop(n)`.
* `TopMfld.tangentClassifier n`: the simplicial functor `M ↦ (Emb(ℝⁿ, M)//Top(n) → BTop(n))` to the
  spaces over `BTop(n)`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Topology
open TopologicalSpace

noncomputable section

namespace TopMfld

variable {n : ℕ}

/-- A finitary manifold is locally compact. -/
theorem locallyCompactSpace_of_finitary (V : TopMfld n) : LocallyCompactSpace V := by
  obtain ⟨-, ι, _, U, hU, hP⟩ := V.isFinitaryManifold
  refine ⟨fun x s hs ↦ ?_⟩
  have hx : x ∈ (⨆ i, U i : Opens V) := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  have hinf : ({i} : Finset ι).inf U = U i := Finset.inf_singleton
  obtain ⟨e⟩ := hP {i} (Finset.singleton_nonempty i) (by rw [hinf]; exact ⟨x, hi⟩)
  rw [hinf] at e
  have : LocallyCompactSpace (U i) := e.isOpenEmbedding.locallyCompactSpace
  obtain ⟨t, ht, hts, htc⟩ := local_compact_nhds
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hs :
      Subtype.val ⁻¹' s ∈ 𝓝 (⟨x, hi⟩ : U i))
  exact ⟨Subtype.val '' t, (U i).2.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds ht,
    Set.image_subset_iff.2 hts, htc.image continuous_subtype_val⟩

/-- Composition of embeddings is continuous. -/
theorem continuous_comp (M N P : TopMfld n) :
    Continuous fun p : (M ⟶ N) × (N ⟶ P) ↦ p.1 ≫ p.2 :=
  have := N.locallyCompactSpace_of_finitary
  (ContinuousMap.continuous_comp'.comp
    (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _

/-- A `k`-simplex of the classifying space of `Top(n)`: on the topological simplex, a continuous
family of homeomorphisms of `ℝⁿ` between any two places, the one at `i` and `j` from the place `i`
to the place `j`, which compose.  The homeomorphism back from `j` to `i` is the inverse. -/
def EucChain (n : ℕ) (k : SimplexCategory) : Type :=
  {c : Fin (k.len + 1) → Fin (k.len + 1) →
      C(SimplexCategory.toTop₀.obj k, euclidean n ⟶ euclidean n) //
    (∀ i t, c i i t = 𝟙 _) ∧ ∀ i j l t, c i j t ≫ c j l t = c i l t}

namespace EucChain

variable {k : SimplexCategory}

/-- The homeomorphism from the place `i` to the place `j`. -/
abbrev trans (x : EucChain n k) (i j : Fin (k.len + 1)) :
    C(SimplexCategory.toTop₀.obj k, euclidean n ⟶ euclidean n) :=
  x.1 i j

theorem trans_self (x : EucChain n k) : ∀ i t, x.trans i i t = 𝟙 _ :=
  x.2.1

theorem trans_trans (x : EucChain n k) : ∀ i j l t,
    x.trans i j t ≫ x.trans j l t = x.trans i l t :=
  x.2.2

@[ext]
theorem ext' {x y : EucChain n k} (h : ∀ i j t, x.trans i j t = y.trans i j t) : x = y :=
  Subtype.ext (funext fun i ↦ funext fun j ↦ ContinuousMap.ext (h i j))

end EucChain

/-- A `k`-simplex of the homotopy orbits of `Emb(ℝⁿ, M)`: a simplex of the classifying space with a
continuous family of embeddings at each place, which the homeomorphisms take to one another: the
embedding at `i` is the homeomorphism from `i` to `j` followed by the embedding at `j`. -/
def EmbChain (M : TopMfld n) (k : SimplexCategory) : Type :=
  {x : EucChain n k × (Fin (k.len + 1) → C(SimplexCategory.toTop₀.obj k, euclidean n ⟶ M)) //
    ∀ i j t, x.1.trans i j t ≫ x.2 j t = x.2 i t}

namespace EmbChain

variable {M : TopMfld n} {k : SimplexCategory}

/-- The chain of homeomorphisms. -/
abbrev base (x : EmbChain M k) : EucChain n k :=
  x.1.1

/-- The embedding at a place. -/
abbrev emb (x : EmbChain M k) :
    Fin (k.len + 1) → C(SimplexCategory.toTop₀.obj k, euclidean n ⟶ M) :=
  x.1.2

theorem trans_emb (x : EmbChain M k) : ∀ i j t, x.base.trans i j t ≫ x.emb j t = x.emb i t :=
  x.2

@[ext]
theorem ext' {x y : EmbChain M k} (h₁ : x.base = y.base) (h₂ : ∀ i t, x.emb i t = y.emb i t) :
    x = y :=
  Subtype.ext (Prod.ext h₁ (funext fun i ↦ ContinuousMap.ext (h₂ i)))

end EmbChain

/-- Pull a chain back along a map of simplices. -/
def EucChain.pull {k l : SimplexCategory} (θ : l ⟶ k) (x : EucChain n k) : EucChain n l :=
  ⟨fun i j ↦ (x.trans (θ.toOrderHom i) (θ.toOrderHom j)).comp (SimplexCategory.toTop₀.map θ).hom,
    fun _ _ ↦ x.trans_self _ _, fun _ _ _ _ ↦ x.trans_trans _ _ _ _⟩

/-- Pull a chain with embeddings back along a map of simplices. -/
def EmbChain.pull {M : TopMfld n} {k l : SimplexCategory} (θ : l ⟶ k) (x : EmbChain M k) :
    EmbChain M l :=
  ⟨(x.base.pull θ, fun i ↦ (x.emb (θ.toOrderHom i)).comp (SimplexCategory.toTop₀.map θ).hom),
    fun _ _ _ ↦ x.trans_emb _ _ _⟩

theorem toTop₀_map_id_apply (k : SimplexCategory) (t : SimplexCategory.toTop₀.obj k) :
    SimplexCategory.toTop₀.map (𝟙 k) t = t := by
  rw [SimplexCategory.toTop₀.map_id]; rfl

theorem toTop₀_map_comp_apply {k l m : SimplexCategory} (θ : k ⟶ l) (η : l ⟶ m)
    (t : SimplexCategory.toTop₀.obj k) :
    SimplexCategory.toTop₀.map (θ ≫ η) t =
      SimplexCategory.toTop₀.map η (SimplexCategory.toTop₀.map θ t) := by
  rw [SimplexCategory.toTop₀.map_comp]; rfl

/-- The classifying space `BTop(n)`, as the diagonal of the nerve of the group `Top(n)`. -/
def eucNerve (n : ℕ) : SSet.{0} where
  obj k := EucChain n k.unop
  map θ := ↾fun x ↦ x.pull θ.unop
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ EucChain.ext' fun i j t ↦ ?_
    exact congrArg (x.trans i j) (toTop₀_map_id_apply k.unop t)
  map_comp θ η := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ EucChain.ext' fun i j t ↦ ?_
    exact congrArg (x.trans _ _) (toTop₀_map_comp_apply η.unop θ.unop t)

/-- The homotopy orbits of `Emb(ℝⁿ, M)` under `Top(n)`, as the diagonal of the bar construction. -/
def embOrbits (M : TopMfld n) : SSet.{0} where
  obj k := EmbChain M k.unop
  map θ := ↾fun x ↦ x.pull θ.unop
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ EmbChain.ext' (EucChain.ext' fun i j t ↦ ?_)
      fun i t ↦ ?_
    · exact congrArg (x.base.trans i j) (toTop₀_map_id_apply k.unop t)
    · exact congrArg (x.emb i) (toTop₀_map_id_apply k.unop t)
  map_comp θ η := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ EmbChain.ext' (EucChain.ext' fun i j t ↦ ?_)
      fun i t ↦ ?_
    · exact congrArg (x.base.trans _ _) (toTop₀_map_comp_apply η.unop θ.unop t)
    · exact congrArg (x.emb _) (toTop₀_map_comp_apply η.unop θ.unop t)

/-- The projection to the classifying space. -/
def embOrbits.proj (M : TopMfld n) : embOrbits M ⟶ eucNerve n where
  app _ := ↾(EmbChain.base (M := M))
  naturality _ _ _ := rfl

namespace embOrbits

variable (M : TopMfld n)

/-- The projection of the homotopy orbits to the classifying space lifts against all horns: over a
simplex the homotopy orbits are the product with the space of embeddings, which is a Kan complex. -/
theorem hasLiftingProperty_proj {m : ℕ} (i : Fin (m + 2)) :
    HasLiftingProperty (Λ[m + 1, i] : SSet.Subcomplex.{0} Δ[m + 1]).ι (proj M) := by
  refine ⟨fun {h σ} sq ↦ ?_⟩
  let c : EucChain n ⦋m + 1⦌ := SSet.yonedaEquiv σ
  have hσ {k : SimplexCategoryᵒᵖ} (s : (Δ[m + 1] : SSet.{0}).obj k) :
      σ.app k s = c.pull (SSet.stdSimplex.objEquiv s) := by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply σ]
    rfl
  have hc {k : SimplexCategoryᵒᵖ} (s : (Λ[m + 1, i] : SSet.{0}).obj k) :
      (h.app k s).base = c.pull (SSet.stdSimplex.objEquiv s.1) :=
    (congrArg (fun f ↦ f.app k s) sq.w).trans (hσ s.1)
  -- over the simplex `σ` the embeddings are carried to the place `0`
  let g {k : SimplexCategoryᵒᵖ} (s : (Λ[m + 1, i] : SSet.{0}).obj k)
      (j : Fin (k.unop.len + 1)) (t : SimplexCategory.toTop₀.obj k.unop) : euclidean n ⟶ M :=
    c.trans 0 ((SSet.stdSimplex.objEquiv s.1).toOrderHom j)
      (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv s.1) t) ≫ (h.app k s).emb j t
  have hg {k : SimplexCategoryᵒᵖ} (s : (Λ[m + 1, i] : SSet.{0}).obj k) (j t) :
      g s j t = g s 0 t := by
    have h₁ := (h.app k s).trans_emb 0 j t
    rw [hc s] at h₁
    change _ = _ ≫ (h.app k s).emb 0 t
    rw [← h₁, ← Category.assoc]
    exact congrArg (· ≫ (h.app k s).emb j t) (c.trans_trans _ _ _ _).symm
  let F : (Λ[m + 1, i] : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of (euclidean n ⟶ M)) :=
    { app k := ↾fun s ↦ (TopCat.toSSetObjEquiv _ k).symm
        ⟨g s 0, (continuous_comp _ _ _).comp
          (((c.trans _ _).continuous.comp (SimplexCategory.toTop₀.map _).hom.continuous).prodMk
            ((h.app k s).emb 0).continuous)⟩
      naturality k l θ := by
        refine ConcreteCategory.hom_ext _ _ fun s ↦ (TopCat.toSSetObjEquiv _ l).injective ?_
        refine ContinuousMap.ext fun t ↦ ?_
        refine Eq.trans ?_ (hg s (θ.unop.toOrderHom 0) (SimplexCategory.toTop₀.map θ.unop t))
        have h₂ : h.app l ((Λ[m + 1, i] : SSet.{0}).map θ s) = (h.app k s).pull θ.unop :=
          ConcreteCategory.congr_hom (h.naturality θ) s
        exact congrArg₂ (· ≫ ·)
          (congrArg (c.trans 0 _) (toTop₀_map_comp_apply θ.unop (SSet.stdSimplex.objEquiv s.1) t))
          (congrArg (fun z : EmbChain M l.unop ↦ z.emb 0 t) h₂) }
  obtain ⟨τ, hτ⟩ := SSet.KanComplex.hornFilling F
  let T := TopCat.toSSetObjEquiv _ _ (SSet.yonedaEquiv τ)
  let y : EmbChain M ⦋m + 1⦌ := ⟨(c, fun j ↦ ⟨fun t ↦ c.trans j 0 t ≫ T t,
      (continuous_comp _ _ _).comp ((c.trans _ _).continuous.prodMk T.continuous)⟩),
    fun a b t ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T t) (c.trans_trans _ _ _ _))⟩
  exact ⟨⟨{ l := SSet.yonedaEquiv.symm y
            fac_left := by
              ext k s
              refine EmbChain.ext' (hc s).symm fun j t ↦ ?_
              have hT :
                  T (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv s.1) t) = g s j t := by
                refine Eq.trans ?_ (hg s j t).symm
                have h₃ : F.app k s = τ.app k s.1 := congrArg (fun f ↦ f.app k s) hτ
                have h₄ := congrArg (fun z ↦ TopCat.toSSetObjEquiv _ k z t) h₃
                refine Eq.trans ?_ h₄.symm
                conv_rhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
                rfl
              refine (congrArg (c.trans _ 0 _ ≫ ·) hT).trans ((Category.assoc _ _ _).symm.trans ?_)
              exact (congrArg (· ≫ (h.app k s).emb j t)
                ((c.trans_trans _ _ _ _).trans (c.trans_self _ _))).trans (Category.id_comp _)
            fac_right := (SSet.yonedaEquiv_symm_comp _ _).trans
              (SSet.yonedaEquiv.symm_apply_apply σ) }⟩⟩

/-- The projection of the homotopy orbits to the classifying space is a left fibration. -/
theorem leftFibrations_proj : SSet.leftFibrations (proj M) := by
  rintro _ _ _ ⟨i, -⟩
  exact hasLiftingProperty_proj M i

end embOrbits

/-- Manifolds and embeddings are enriched in topological spaces by the compact-open topology. -/
instance instEnrichedCategoryTop : EnrichedCategory TopCat.{0} (TopMfld n) where
  Hom M N := TopCat.of (M ⟶ N)
  id M := TopCat.ofHom (ContinuousMap.const _ (𝟙 M))
  comp M N P := TopCat.ofHom ⟨fun p ↦ p.1 ≫ p.2, continuous_comp M N P⟩
  id_comp _ _ := TopCat.hom_ext (ContinuousMap.ext fun p ↦ Category.id_comp p)
  comp_id _ _ := TopCat.hom_ext (ContinuousMap.ext fun p ↦ Category.comp_id p)
  assoc _ _ _ _ := TopCat.hom_ext (ContinuousMap.ext fun p ↦ Category.assoc p.1 p.2.1 p.2.2)

/-- A simplex of a space of embeddings and a simplex of homotopy orbits give the simplex of
homotopy orbits over the same simplex of the classifying space whose embeddings are composed
pointwise. -/
def embOrbits.act (M N : TopMfld n) :
    TopCat.toSSet.obj (TopCat.of (M ⟶ N)) ⊗ embOrbits M ⟶ embOrbits N where
  app k := ↾fun p ↦
    (⟨(p.2.base, fun i ↦ ⟨fun t ↦ p.2.emb i t ≫ TopCat.toSSetObjEquiv _ k p.1 t,
        (continuous_comp _ M N).comp
          ((p.2.emb i).continuous.prodMk (TopCat.toSSetObjEquiv _ k p.1).continuous)⟩),
      fun i j t ↦ (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ TopCat.toSSetObjEquiv _ k p.1 t) (p.2.trans_emb i j t))⟩ :
      EmbChain N k.unop)
  naturality _ _ _ := rfl

/-- The tangent classifier `τ` of topological `n`-manifolds, a functor of simplicial categories from
manifolds and embeddings to spaces over `BTop(n)`: the restriction to `ℝⁿ` of the Yoneda functor,
read as a functor to spaces over `BTop(n)`.  It sends `M` to the homotopy orbits of the space
`Emb(ℝⁿ, M)` under the group `Top(n)` of the homeomorphisms of `ℝⁿ`, projected to the classifying
space of that group, and a simplex of the space `Emb(M, N)` to composition with it at each point of
the simplex.

See more: ayala-francis-factorization-homology p.7
See more: ayala-francis-factorization-homology p.6
See more: ayala-francis-factorization-homology p.11; ayala-francis-factorization-homology p.7
Convention: Mfld_n is the singular simplicial category of the topological one; spaces over BTop(n), a Kan complex here, are the left fibrations over it, with the strict mapping spaces; by Kister–Mazur a presheaf on Euc_n is one on BTop(n), which becomes a space over BTop(n) by homotopy orbits. -/
def tangentClassifier (n : ℕ) :
    EnrichedFunctor SSet.{0} (SingularSimplicialCategory (TopMfld n)) (SSet.LFib (eucNerve n)) where
  obj M := ⟨Over.mk (embOrbits.proj (show TopMfld n from M)), embOrbits.leftFibrations_proj _⟩
  map M N := Subfunctor.lift ((Functor.functorHomEquiv _ _ _).symm
      ((Functor.homObjEquiv _ _ _).symm ((β_ _ _).hom ≫ embOrbits.act M N))) (by
    rintro k _ ⟨φ, rfl⟩ m θ
    rfl)
  map_id M := by
    ext k u
    apply Subtype.ext
    refine Functor.functorHom_ext fun m θ ↦ ?_
    ext x
    exact EmbChain.ext' rfl fun i t ↦
      Category.comp_id (X := euclidean n) (Y := (show TopMfld n from M)) (x.emb i t)
  map_comp M N P := by
    ext k u
    apply Subtype.ext
    refine Functor.functorHom_ext fun m θ ↦ ?_
    ext x
    refine EmbChain.ext' rfl fun i t ↦ ?_
    have hu := TopCat.toSSet_μ_app_down
      (TopCat.of ((show TopMfld n from M) ⟶ (show TopMfld n from N)))
      (TopCat.of ((show TopMfld n from N) ⟶ (show TopMfld n from P))) k u
    refine (congrArg (fun f ↦ x.emb i t ≫ (show (show TopMfld n from M) ⟶ (show TopMfld n from P)
      from (f ≫ TopCat.ofHom ⟨fun p ↦ p.1 ≫ p.2, continuous_comp _ _ _⟩).hom
        ((SimplexCategory.toTop.map θ.unop).hom ⟨t⟩))) hu).trans ?_
    exact (Category.assoc (W := euclidean n) _ _ _).symm

end TopMfld
