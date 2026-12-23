import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.Lemmas.Bordism.EmbeddedPush
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Embedded bordisms and the `(∞, n)`-categories `Bord_n^V`

Following Lurie, a point of the level `(k₁, …, kₙ)` of `PreBord_n^V` is a closed `n`-dimensional
submanifold of `V × ℝⁿ`, proper over `ℝⁿ`, together with cuts `t^i_0 ≤ ⋯ ≤ t^i_{k_i}` on each
axis at which it can be cut. A further transversality condition over the cuts gives `PBord_n^V`,
whose completion is `Bord_n^V`. Lurie states this condition too weakly, and here it has the form
that Calaque and Scheimbauer give it. The direct limit of the `PreBord_n^V` over the
finite-dimensional subspaces `V` of an infinite-dimensional space is `PreBord_n`.

A family of manifolds parametrised by `U` counts as continuous when it sweeps out a smooth
submanifold of `U × V × ℝⁿ` that is proper over `U × ℝⁿ`. Parts of a manifold may thus run off to
infinity along `ℝⁿ`, but not along `V`.

## Main definitions

* `Bordism.IsProperProjection`, `Bordism.IsCutRegular`: conditions (ii) and (iii).
* `Bordism.ProperFamilySpace`: submanifolds of `V × ℝⁿ` topologised by the proper families.
* `Bordism.preBord`, `Bordism.preBordColim`: `PreBord_n^V` and `PreBord_n`.
* `Bordism.pBord`: `PBord_n^V`.
* `Bordism.IsEmbeddedBord`: `Bord_n^V`, determined up to equivalence.

## See more

* [J. Lurie, *On the classification of topological field theories*][lurie2009]
* [D. Calaque, C. Scheimbauer, *A note on the (∞, n)-category of cobordisms*][calaquescheimbauer2019]
-/

universe u

noncomputable section

namespace Bordism

open CategoryTheory Limits Manifold Opposite Set Topology
open scoped ContDiff

variable {n : ℕ} {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The projection `M → ℝⁿ → ℝ^S` is submersive at `x`: every vector of `ℝ^S` is the image of a
tangent vector of `M` at `x`, tangent vectors being spanned by the velocities of smooth curves
lying in `M`.

See more: lurie-classification-tft-cobordism-hypothesis p.36
See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: lurie-classification-tft-cobordism-hypothesis p.37 -/
def IsSubmersiveAt (M : Set (V × (Fin n → ℝ))) (S : Set (Fin n)) (x : V × (Fin n → ℝ)) : Prop :=
  ∀ v : Fin n → ℝ, ∃ w ∈ tangentPlane 𝓘(ℝ, V × (Fin n → ℝ)) M x,
    ∀ i ∈ S, (w : V × (Fin n → ℝ)).2 i = v i

/-- Condition (iii) at one choice `c` of a cut on every axis: for each set `S` of axes the point
`(cᵢ)_{i ∈ S}` is not a critical value of `M → ℝⁿ → ℝ^S`.

See more: lurie-classification-tft-cobordism-hypothesis p.36
See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: lurie-classification-tft-cobordism-hypothesis p.37 -/
def IsCutRegular (M : Set (V × (Fin n → ℝ))) (c : Fin n → ℝ) : Prop :=
  ∀ S : Set (Fin n), ∀ x ∈ M, (∀ i ∈ S, x.2 i = c i) → IsSubmersiveAt M S x

/-- Condition (ii): the projection `M → ℝⁿ` to the second factor is a proper map. Nothing is
asked of the projection of `M` to `V`.

See more: lurie-classification-tft-cobordism-hypothesis p.36
See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: lurie-classification-tft-cobordism-hypothesis p.37 -/
def IsProperProjection (M : Set (V × (Fin n → ℝ))) : Prop :=
  IsProperMap fun x : M => (x : V × (Fin n → ℝ)).2

/-- Condition (iv), as corrected, at one choice `c` of a cut on every axis: wherever the `i`-th
coordinate of a point of `M` is `cᵢ`, the projection of `M` to the coordinates from the `i`-th on is
submersive. -/
def IsSubmersiveFromCut (M : Set (V × (Fin n → ℝ))) (c : Fin n → ℝ) : Prop :=
  ∀ i, ∀ x ∈ M, x.2 i = c i → IsSubmersiveAt M (Ici i) x

/-! ### The levels and their simplicial structure -/

/-- Lists of cut points on the `n` axes, `k_i + 1` of them on the `i`-th. -/
abbrev CutPoints (k : Fin n → SimplexCategoryᵒᵖ) : Type :=
  ∀ i, Fin ((k i).unop.len + 1) → ℝ

variable (P : Set (V × (Fin n → ℝ)) → (Fin n → ℝ) → Prop)

/-- The plot `p` is proper over `ℝⁿ`: what it sweeps out in `U × V × ℝⁿ` maps properly to
`U × ℝⁿ`, where `U` is the parameter space. -/
def IsProperFamily (p : EmbeddedPlot 𝓘(ℝ, V × (Fin n → ℝ)) (M := V × (Fin n → ℝ)) n) : Prop :=
  IsProperMap fun q : {q : p.Dom × (V × (Fin n → ℝ)) | q.2 ∈ (p.toFun q.1 : Set _)} =>
    (q.1.1, q.1.2.2)

variable (n V) in
/-- The closed `n`-submanifolds of `V × ℝⁿ` with the finest topology for which the families that
are proper over `ℝⁿ` are continuous. It is used only on submanifolds proper over `ℝⁿ`. -/
def ProperFamilySpace : Type u :=
  embeddedSubmanifolds 𝓘(ℝ, V × (Fin n → ℝ)) (V × (Fin n → ℝ)) n

instance : TopologicalSpace (ProperFamilySpace n V) :=
  TopologicalSpace.plotTopology (X := ProperFamilySpace n V)
    fun p : {p : EmbeddedPlot 𝓘(ℝ, V × (Fin n → ℝ)) (M := V × (Fin n → ℝ)) n //
      IsProperFamily p} => p.1.toFun

/-- The pairs of cut points and a closed `n`-submanifold of `V × ℝⁿ`, proper over `ℝⁿ`, such
that the cut points are weakly increasing on each axis and satisfy `P` for every choice of one cut
on each axis; with the subspace topology. -/
abbrev CutSubspace (k : Fin n → SimplexCategoryᵒᵖ) : Type u :=
  {x : CutPoints k × ProperFamilySpace n V //
    (∀ i, Monotone (x.1 i)) ∧ IsProperProjection x.2.1 ∧
      ∀ j : ∀ i, Fin ((k i).unop.len + 1), P x.2.1 fun i => x.1 i (j i)}

/-- A multi-simplicial operator selects cuts and keeps the manifold. -/
def CutSubspace.map {k k' : Fin n → SimplexCategoryᵒᵖ} (f : k ⟶ k') :
    C(CutSubspace P k, CutSubspace P k') where
  toFun x := ⟨(fun i => x.1.1 i ∘ (f i).unop.toOrderHom, x.1.2),
    fun i => (x.2.1 i).comp (f i).unop.toOrderHom.monotone, x.2.2.1,
    fun j => x.2.2.2 fun i => (f i).unop.toOrderHom (j i)⟩
  continuous_toFun := by
    refine ((continuous_pi fun i => continuous_pi fun j => ?_).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    exact (continuous_apply ((f i).unop.toOrderHom j)).comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))

/-- The multi-simplicial space of the `CutSubspace P k`. -/
def cutSpace : NFoldSimplicialObject n TopCat.{u} where
  obj k := TopCat.of (CutSubspace P k)
  map f := TopCat.ofHom (CutSubspace.map P f)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (n) (V)

/-- The `n`-fold simplicial space `PreBord_n^V`. A point of its level `(k₁, …, kₙ)` is a pair of
weakly increasing lists of cuts `t^i_0 ≤ ⋯ ≤ t^i_{k_i}` and an `n`-dimensional submanifold of
`V × ℝⁿ`, closed as a subset and proper over `ℝⁿ`, such that (iii) holds at every choice of cuts.
A level is topologised as a subspace of the product of the space of cut lists and
`ProperFamilySpace n V`.

See more: lurie-classification-tft-cobordism-hypothesis p.36
See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: lurie-classification-tft-cobordism-hypothesis p.36 ; lurie-classification-tft-cobordism-hypothesis p.37
Convention: V has a norm, which gives it its usual topology; the standard topology is the finest one in which smooth families proper over `U × ℝⁿ` are continuous, `U` the parameters; n may be 0. -/
def preBord [FiniteDimensional ℝ V] : NFoldSimplicialObject n TopCat.{u} :=
  cutSpace (n := n) (V := V) IsCutRegular

variable {n V} in
/-- The cut points and the manifold of a point of a level of `PreBord_n^V`. -/
def preBord.datum [FiniteDimensional ℝ V] {k : Fin n → SimplexCategoryᵒᵖ}
    (x : (preBord n V).obj k) :
    CutPoints k × embeddedSubmanifolds 𝓘(ℝ, V × (Fin n → ℝ)) (V × (Fin n → ℝ)) n :=
  x.1

/-- The `n`-fold simplicial space `PBord_n^V`: the points of `PreBord_n^V` that in addition
satisfy (iv), that over a cut on the `i`-th axis the projection to `ℝ^{i,…,n}` is submersive.

See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: calaque-scheimbauer-infinity-n-cobordisms p.48
Convention: as for `preBord`; the axes are indexed from 0; Lurie's (iv) has the projection to `ℝ^{i+1,…,n}`, for which, as we read it, `PBord_n^V` differs from an n-fold Segal space, and (iv) is stated here in the form given by Calaque and Scheimbauer. -/
def pBord [FiniteDimensional ℝ V] : NFoldSimplicialObject n TopCat.{u} :=
  cutSpace (n := n) (V := V) fun M c => IsCutRegular M c ∧ IsSubmersiveFromCut M c

variable {n V} in
/-- The cut points and the manifold of a point of a level of `PBord_n^V`. -/
def pBord.datum [FiniteDimensional ℝ V] {k : Fin n → SimplexCategoryᵒᵖ}
    (x : (pBord n V).obj k) :
    CutPoints k × embeddedSubmanifolds 𝓘(ℝ, V × (Fin n → ℝ)) (V × (Fin n → ℝ)) n :=
  x.1

variable {n} in
/-- The `(∞, n)`-category `B` is the embedded bordism category `Bord_n^V`: it is a completion of
`PBord_n^V`, that is, it has a map `PBord_n^V → B` through which every map from `PBord_n^V` to an
`(∞, n)`-category factors uniquely in the homotopy category.

See more: lurie-classification-tft-cobordism-hypothesis p.36
See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: lurie-classification-tft-cobordism-hypothesis p.37
Convention: as for `pBord`; a completion, and so `Bord_n^V`, is determined up to a unique isomorphism in the homotopy category, and is given by this property; spaces are replaced by their Delta-generated coreflections, which have the same weak homotopy type. -/
def IsEmbeddedBord [FiniteDimensional ℝ V] (B : InftyNCategory.{u} n) : Prop :=
  ∃ C : NFoldSimplicialObject.Completion (pBord n V ⋙ TopCat.toDeltaGenerated), C.obj = B

/-! ### Finite-dimensional subspaces -/

variable (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The finite-dimensional subspaces of `W`, ordered by inclusion. -/
abbrev FinSubspace : Type u := {V : Submodule ℝ W // FiniteDimensional ℝ V}

instance FinSubspace.finiteDimensional (V : FinSubspace W) : FiniteDimensional ℝ V.1 := V.2

variable {W} {n}

/-- The inclusion `V × ℝⁿ → V' × ℝⁿ` of nested subspaces. -/
def FinSubspace.prodInclusion {V V' : FinSubspace W} (h : V ≤ V') :
    V.1 × (Fin n → ℝ) →L[ℝ] V'.1 × (Fin n → ℝ) :=
  (LinearMap.toContinuousLinearMap (Submodule.inclusion h)).prodMap (.id ℝ _)

/-- The inclusion of nested subspaces is injective. -/
theorem FinSubspace.prodInclusion_injective {V V' : FinSubspace W} (h : V ≤ V') :
    Function.Injective (FinSubspace.prodInclusion (n := n) h) :=
  (Submodule.inclusion_injective h).prodMap Function.injective_id

/-- The inclusion keeps the coordinates in `ℝⁿ`. -/
theorem FinSubspace.prodInclusion_snd {V V' : FinSubspace W} (h : V ≤ V')
    (x : V.1 × (Fin n → ℝ)) : (FinSubspace.prodInclusion h x).2 = x.2 := rfl

/-- Submersivity on a set of axes survives enlarging the ambient space. -/
theorem IsSubmersiveAt.image {V V' : FinSubspace W} (h : V ≤ V')
    {M : Set (V.1 × (Fin n → ℝ))} {S : Set (Fin n)} {x : V.1 × (Fin n → ℝ)}
    (hx : IsSubmersiveAt M S x) :
    IsSubmersiveAt (FinSubspace.prodInclusion h '' M) S (FinSubspace.prodInclusion h x) :=
  fun v => by
    obtain ⟨w, hw, hwv⟩ := hx v
    exact ⟨_, LinearPush.map_tangentPlane_le (FinSubspace.prodInclusion h) M x hw, hwv⟩

/-- Condition (iii) survives enlarging the ambient space. -/
theorem IsCutRegular.image {V V' : FinSubspace W} (h : V ≤ V')
    {M : Set (V.1 × (Fin n → ℝ))} {c : Fin n → ℝ} (hM : IsCutRegular M c) :
    IsCutRegular (FinSubspace.prodInclusion h '' M) c := by
  rintro S _ ⟨x, hx, rfl⟩ hc
  exact (hM S x hx hc).image h

/-- Condition (ii) survives enlarging the ambient space. -/
theorem IsProperProjection.image {V V' : FinSubspace W} (h : V ≤ V')
    {M : Set (V.1 × (Fin n → ℝ))} (hM : IsProperProjection M) :
    IsProperProjection (FinSubspace.prodInclusion h '' M) := by
  have he : IsClosedEmbedding (FinSubspace.prodInclusion (n := n) h) :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2
      (FinSubspace.prodInclusion_injective h))
  refine isProperMap_of_comp_of_surj
    (f := fun x : M => (⟨_, mem_image_of_mem (FinSubspace.prodInclusion h) x.2⟩ :
      FinSubspace.prodInclusion h '' M))
    ((he.continuous.comp continuous_subtype_val).subtype_mk _)
    (continuous_snd.comp continuous_subtype_val) hM ?_
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- The image of a proper family under an inclusion of subspaces is a proper family, so taking
images is continuous. -/
def ProperFamilySpace.map {V V' : FinSubspace W} (h : V ≤ V') :
    C(ProperFamilySpace n V.1, ProperFamilySpace n V'.1) where
  toFun := imageMap _ (FinSubspace.prodInclusion_injective h) n
  continuous_toFun := by
    refine continuous_iSup_dom.2 fun p => continuous_coinduced_dom.2 ?_
    let q : EmbeddedPlot 𝓘(ℝ, V'.1 × (Fin n → ℝ)) (M := V'.1 × (Fin n → ℝ)) n :=
      { dim := p.1.dim
        Dom := p.1.Dom
        toFun := fun u => imageMap _ (FinSubspace.prodInclusion_injective h) n (p.1.toFun u)
        isPlot := isEmbeddedPlot_imageMap _ _ p.1 }
    have hq : IsProperFamily q := by
      refine isProperMap_of_comp_of_surj
        (f := fun x : {x : p.1.Dom × (V.1 × (Fin n → ℝ)) | x.2 ∈ (p.1.toFun x.1 : Set _)} =>
          (⟨(x.1.1, FinSubspace.prodInclusion h x.1.2), mem_image_of_mem _ x.2⟩ :
            {x : q.Dom × (V'.1 × (Fin n → ℝ)) | x.2 ∈ (q.toFun x.1 : Set _)}))
        ((continuous_subtype_val.fst.prodMk
          ((FinSubspace.prodInclusion h).continuous.comp continuous_subtype_val.snd)).subtype_mk _)
        (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd) p.2 ?_
      rintro ⟨⟨u, _⟩, x, hx, hxy⟩
      exact ⟨⟨(u, x), hx⟩, Subtype.ext (Prod.ext rfl hxy)⟩
    exact continuous_iSup_rng (i := (⟨q, hq⟩ : {q // IsProperFamily q})) continuous_coinduced_rng

variable (Q : ∀ V : FinSubspace W, Set (V.1 × (Fin n → ℝ)) → (Fin n → ℝ) → Prop)
  (hQ : ∀ (V V' : FinSubspace W) (h : V ≤ V') (M c), Q V M c →
    Q V' (FinSubspace.prodInclusion h '' M) c)

/-- The level-wise map induced by an inclusion of subspaces. -/
def cutSpaceMap {V V' : FinSubspace W} (h : V ≤ V') : cutSpace (Q V) ⟶ cutSpace (Q V') where
  app _ := TopCat.ofHom
    { toFun x := ⟨(x.1.1, ProperFamilySpace.map h x.1.2),
        x.2.1, x.2.2.1.image h, fun j => hQ _ _ h _ _ (x.2.2.2 j)⟩
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
        ((ProperFamilySpace.map h).continuous.comp
          (continuous_snd.comp continuous_subtype_val))).subtype_mk _ }
  naturality _ _ _ := rfl

/-- The directed system of the `cutSpace (Q V)`. -/
def cutSystem : FinSubspace W ⥤ NFoldSimplicialObject n TopCat.{u} where
  obj V := cutSpace (Q V)
  map f := cutSpaceMap Q hQ (leOfHom f)
  map_id V := by
    ext k x
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    exact image_id _
  map_comp f g := by
    ext k x
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    refine Eq.trans ?_ (image_image (FinSubspace.prodInclusion (leOfHom g))
      (FinSubspace.prodInclusion (leOfHom f)) x.1.2.1).symm
    rfl

variable (n W)

/-- The directed system `V ↦ PreBord_n^V` of `n`-fold simplicial spaces over the
finite-dimensional subspaces of `W` ordered by inclusion; `PreBord_n` is its direct limit.

The maps are given by images under the inclusions `V × ℝⁿ ⊆ V' × ℝⁿ`. -/
def preBordSystem : FinSubspace W ⥤ NFoldSimplicialObject n TopCat.{u} :=
  cutSystem (fun _ => IsCutRegular) fun _ _ h _ _ hM => hM.image h

/-- `PreBord_n`: the direct limit (colimit) of the `PreBord_n^V`, where `V` runs over the
finite-dimensional subspaces of the infinite-dimensional space `W`, the source's `ℝ^∞`.

See more: lurie-classification-tft-cobordism-hypothesis p.36
See more: lurie-classification-tft-cobordism-hypothesis p.37
See more: lurie-classification-tft-cobordism-hypothesis p.37
Convention: as for `preBord`; `ℝ^∞` is any infinite-dimensional real vector space, given with a norm that serves only to topologise its finite-dimensional subspaces. -/
def preBordColim (_hW : ¬ FiniteDimensional ℝ W) : NFoldSimplicialObject n TopCat.{u} :=
  colimit (preBordSystem n W)

end Bordism
