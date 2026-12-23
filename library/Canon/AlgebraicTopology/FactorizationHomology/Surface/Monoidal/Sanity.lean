import Canon.AlgebraicTopology.FactorizationHomology.Surface.Monoidal

open CategoryTheory MonoidalCategory Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace SurfaceMonoidalChecks

/-- The corner point `0` of the quadrant. -/
local notation "q₀" => (Subtype.mk 0 (fun _ => le_rfl) : EuclideanQuadrant 2)

/-- The Jacobian sign of the identity chart of the quadrant is `+1`. -/
theorem cornerJacobianSign_refl (z : EuclideanQuadrant 2) :
    cornerJacobianSign (OpenPartialHomeomorph.refl (EuclideanQuadrant 2)) z = 1 := by
  unfold cornerJacobianSign
  erw [mfderiv_id]; exact (congrArg _ LinearMap.det_id).trans sign_one

/-- The quadrant `ℝ²_{≥0}` with orientation sign `+1`, an object of `Mfld_2^{or}`; it is
Hausdorff and paracompact, being closed in `ℝ²`. -/
def quadrant : OrientedMfldCorners where
  carrier := EuclideanQuadrant 2
  t2 := inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // ∀ i, 0 ≤ x i})
  paracompact := (IsClosedEmbedding.subtypeVal (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).paracompactSpace
  sign _ := 1
  sign_ne_zero _ := one_ne_zero
  eventually_eq e he x _ := .of_forall fun y => by
    obtain rfl := chartedSpaceSelf_atlas.1 he
    rw [cornerJacobianSign_refl, cornerJacobianSign_refl]

/-- The tensor product of `Mfld_2^{or}` is the standing disjoint union, its unit the standing
empty surface. -/
theorem tensorObj_eq_disjointUnion (M N : OrientedMfldCorners) :
    M ⊗ N = OrientedMfldCorners.disjointUnion M N ∧
      𝟙_ OrientedMfldCorners = OrientedMfldCorners.empty :=
  ⟨rfl, rfl⟩

/-- The tensor of embeddings restricts, on the first summand, to the standing inclusion `inl`
after `f`: `inl ≫ (f ⊗ g) = f ≫ inl`, and likewise on the second summand. -/
theorem inl_tensorHom {M M' N N' : OrientedMfldCorners} (f : M ⟶ M') (g : N ⟶ N') :
    OrientedMfldCorners.inl M N ≫ (f ⊗ₘ g) = f ≫ OrientedMfldCorners.inl M' N' ∧
      OrientedMfldCorners.inr M N ≫ (f ⊗ₘ g) = g ≫ OrientedMfldCorners.inr M' N' :=
  ⟨OrientedMfldCorners.hom_ext fun _ => rfl, OrientedMfldCorners.hom_ext fun _ => rfl⟩

/-- The braiding of `quadrant ⊔ quadrant` is not the identity: it swaps the two copies (a
symmetric structure with trivial braiding would pass a mis-reading). -/
theorem braiding_quadrant_ne_id : (β_ quadrant quadrant).hom ≠ 𝟙 (quadrant ⊗ quadrant) :=
  fun h => Sum.inr_ne_inl (congrArg (fun f => f.1 (Sum.inl q₀)) h)

/-- The tensor of embeddings remembers both factors: `f ⊗ g = f' ⊗ g'` forces `f = f'` and
`g = g'`. -/
theorem tensorHom_injective {M M' N N' : OrientedMfldCorners} {f f' : M ⟶ M'} {g g' : N ⟶ N'}
    (h : f ⊗ₘ g = f' ⊗ₘ g') : f = f' ∧ g = g' :=
  ⟨OrientedMfldCorners.hom_ext fun x =>
      Sum.inl_injective (congrFun (congrArg Subtype.val h) (Sum.inl x)),
    OrientedMfldCorners.hom_ext fun x =>
      Sum.inr_injective (congrFun (congrArg Subtype.val h) (Sum.inr x))⟩

/-- Near miss refused: the fold map `quadrant ⊔ quadrant → quadrant` (identity on each copy) is
not a morphism, so disjoint union with its inclusions is no coproduct. -/
theorem not_hom_fold :
    ¬ ∃ f : quadrant ⊗ quadrant ⟶ quadrant, f.1 = Sum.elim id id := by
  rintro ⟨f, hf⟩
  have h : f.1 (Sum.inl q₀) = f.1 (Sum.inr q₀) := by rw [hf]; rfl
  exact Sum.inl_ne_inr (f.2.1.injective h)

/-- The associator of `(quadrant ⊔ quadrant) ⊔ quadrant` moves a point `inl (inr p)` of the
middle copy to `inr (inl p)`, and sends no point of the middle copy into the first summand: the
middle copy leaves the first summand. -/
theorem associator_moves_middle :
    (α_ quadrant quadrant quadrant).hom.1
        (Sum.inl (Sum.inr q₀) : ((quadrant ⊗ quadrant) ⊗ quadrant).carrier) =
      (Sum.inr (Sum.inl q₀) : (quadrant ⊗ (quadrant ⊗ quadrant)).carrier) ∧
    ∀ x : quadrant.carrier,
      (α_ quadrant quadrant quadrant).hom.1
        (Sum.inl (Sum.inr x) : ((quadrant ⊗ quadrant) ⊗ quadrant).carrier) ≠
      (Sum.inl x : (quadrant ⊗ (quadrant ⊗ quadrant)).carrier) :=
  ⟨rfl, fun _ h => Sum.inr_ne_inl h⟩

/-- The quadrant with its standard framing, an object of `Mfld_2^{fr}`: the framing is the
trivialisation of the tangent bundle at the corner (the model space has one chart, defined
everywhere, so the trivialisation is global). -/
def framedQuadrant : OrientedMfldCorners.FramedMfldCorners where
  carrier := EuclideanQuadrant 2
  t2 := inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // ∀ i, 0 ≤ x i})
  paracompact := (IsClosedEmbedding.subtypeVal (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).paracompactSpace
  framing := (
    { toTrivialization := trivializationAt (EuclideanSpace ℝ (Fin 2))
        (TangentSpace (modelWithCornersEuclideanQuadrant 2)) q₀
      baseSet_eq_univ := by
        rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]; rfl
      isLinear := inferInstance } :
    Manifold.TangentFraming (modelWithCornersEuclideanQuadrant 2) (EuclideanQuadrant 2))

/-- The comparison of framings along the identity of the framed quadrant, at the corner, is the
identity matrix. -/
theorem framingDefect_framedQuadrant :
    OrientedMfldCorners.FramedMfldCorners.framingDefect (M := framedQuadrant)
        (N := framedQuadrant) id q₀ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
  OrientedMfldCorners.FramedMfldCorners.framingDefect_id framedQuadrant q₀

/-- The identity framed embedding of the framed quadrant. -/
def framedQuadrantId : OrientedMfldCorners.FramedMfldCorners.Emb framedQuadrant framedQuadrant :=
  OrientedMfldCorners.FramedMfldCorners.Emb.id framedQuadrant

/-- A second framed embedding of the framed quadrant over the identity map: the path of framings
`t ↦ (1 + t (1 - t)) · τ`, a loop of framings that leaves `τ` and comes back. -/
def framedQuadrantBump :
    OrientedMfldCorners.FramedMfldCorners.Emb framedQuadrant framedQuadrant where
  toFun := id
  isOpenEmbedding := .id
  isLocalDiffeomorph := (Diffeomorph.refl (modelWithCornersEuclideanQuadrant 2)
    (EuclideanQuadrant 2) ∞).isLocalDiffeomorph
  homotopy := ⟨fun p => (1 + (p.1 : ℝ) * (1 - p.1)) • ContinuousLinearMap.id ℝ _, by fun_prop⟩
  isUnit_homotopy p := by
    have hpos : (0 : ℝ) < 1 + (p.1 : ℝ) * (1 - p.1) := by
      have h0 := p.1.2.1
      have h1 := p.1.2.2
      nlinarith
    have hc := hpos.ne'
    refine ⟨⟨_, (1 + (p.1 : ℝ) * (1 - p.1))⁻¹ • ContinuousLinearMap.id ℝ _, ?_, ?_⟩, rfl⟩ <;>
      · ext1 v
        simp [smul_smul, hc]
  homotopy_zero x := by
    rw [OrientedMfldCorners.FramedMfldCorners.framingDefect_id]
    simp
  homotopy_one x := by simp

/-- A framed embedding is more than its map: the identity map of the framed quadrant carries two
different framed embeddings (the constant path and the bump path), so `Emb^{fr}` is not a set of
framing-preserving maps. -/
theorem framedQuadrantId_ne_bump : framedQuadrantId ≠ framedQuadrantBump := by
  intro h
  have e := congrArg
    (fun e : OrientedMfldCorners.FramedMfldCorners.Emb framedQuadrant framedQuadrant =>
    e.homotopy (⟨1 / 2, by norm_num, by norm_num⟩, q₀)
      (EuclideanSpace.single 0 1) 0) h
  simp [framedQuadrantId, OrientedMfldCorners.FramedMfldCorners.Emb.id, framedQuadrantBump] at e
  norm_num at e

/-- Near miss refused: a path of framings passes through invertible matrices only; no framed
embedding of the framed quadrant has the zero matrix at the corner at `t = 0`. -/
theorem not_emb_zero (e : OrientedMfldCorners.FramedMfldCorners.Emb framedQuadrant framedQuadrant) :
    e.homotopy (0, q₀) ≠ 0 :=
  fun h => not_isUnit_zero (h ▸ e.isUnit_homotopy (0, q₀))

/-- The pair (underlying map, path of framings) of a framed embedding depends continuously on it in
`Emb^{fr}`. -/
theorem continuous_toFun (M N : OrientedMfldCorners.FramedMfldCorners) :
    Continuous fun e : OrientedMfldCorners.FramedMfldCorners.Emb M N =>
      ((⟨e.toFun, e.isOpenEmbedding.continuous⟩ : C(M.carrier, N.carrier)), e.homotopy) :=
  continuous_induced_dom

/-- The space `Emb^{fr}(M, N)` is Hausdorff: a framed embedding is determined by its map and its
path of framings, and both live in Hausdorff compact-open spaces (an indiscrete topology
would fail this). -/
theorem t2Space_emb (M N : OrientedMfldCorners.FramedMfldCorners) :
    T2Space (OrientedMfldCorners.FramedMfldCorners.Emb M N) := by
  refine (⟨⟨rfl⟩, ?_⟩ : Topology.IsEmbedding
    fun e : OrientedMfldCorners.FramedMfldCorners.Emb M N =>
    ((⟨e.toFun, e.isOpenEmbedding.continuous⟩ : C(M.carrier, N.carrier)), e.homotopy)).t2Space
  intro e₁ e₂ h
  cases e₁
  cases e₂
  simp only [Prod.mk.injEq, ContinuousMap.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

end SurfaceMonoidalChecks
