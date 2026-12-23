import Canon.Bordism.Higher.PBord
import Canon.HigherCat.Cell
import Canon.HigherFusion.Ribbon.Tube
import Canon.Lemmas.HigherFusion.Ribbon.TubePreimage
import Canon.Tangle.Higher.Point

/-!
# Oriented framed tangles in space

An oriented framed tangle in a box of `ℝ³` is a curve, cut transversally over the intervals, with
at every point a linear map of `ℝ³` onto `ℝ²` whose kernel is the tangent line: a trivialisation
of the normal bundle.  It orients the curve, so that a normal frame followed by the orientation is
positive in `ℝ³`; the trivialisations that are positive for a given orientation are exactly those
that induce it.

Tangles can be pulled back along tubes: the preimage of the curve, with the trivialisation
composed with the derivative of the tube.  So the spaces of tangles in the boxes of the cells form
a diagram on the category of cells and tubes.

## Main definitions

* `HigherFusion.OrientedTangSimplex k l`: the families of oriented framed tangles.
* `HigherFusion.OrientedTang`: their triple simplicial space.
* `HigherFusion.pointCell`, `HigherFusion.OrientedTangSimplex.point`: the cell and the families of
  the positively oriented framed point.
* `HigherFusion.OrientedTang.onCells`: the diagram of tangles on cells and tubes.
* `HigherFusion.OrientedTang.onCells.point`: the positively oriented framed point in it.
* `HigherFusion.OrientedTang.onCells.reading`: its values at standard cells as levels of the space.
-/

open CategoryTheory Simplicial Opposite HigherBord

open scoped Matrix

noncomputable section

namespace HigherFusion

/-- An `l`-simplex of the level `k` of the space of oriented framed tangles in `ℝ² × ℝ`: a family
over the extended simplex of curves in the boxes of `ℝ³` spanned by intervals, cut transversally
over them, and at each point of the curves a linear map of `ℝ³` onto `ℝ²`, continuous on the
family, with the tangent line of the curve as kernel.  This is a trivialisation of the normal
bundle, the quotient of `ℝ³` by the tangent lines
(`HigherFusion.OrientedTangSimplex.existsUnique_normal_eq_iff`); the curve has the orientation for
which it is positive.  Families that agree over a shared interval are glued in exactly one way
(`HigherFusion.OrientedTangSimplex.existsUnique_glue_direction`).

See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
Convention: tangles fill open boxes cut transversally over intervals, not ℝ² × [0,1]; the horizontal directions deloop; orientation and normal trivialisation are one onto map ℝ³ → ℝ² killing the tangent line, its kernel oriented so that a positive normal frame followed by it is positive; continuous framings. -/
@[ext]
structure OrientedTangSimplex (k : Fin 3 → ℕ) (l : ℕ) extends PBordSimplex 0 1 3 k l where
  /-- The trivialisation of the normal bundle. -/
  normal : Total 0 3 l → (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)
  /-- Away from the curves there is no trivialisation. -/
  normal_eq_zero : ∀ x ∉ M, normal x = 0
  /-- The trivialisation is continuous along the family. -/
  continuousOn_normal : ContinuousOn normal M
  /-- At each point of the curves it is onto. -/
  surjective_normal : ∀ x ∈ M, Function.Surjective (normal x)
  /-- Its kernel is the tangent line of the curve. -/
  normal_eq_zero_iff : ∀ x ∈ M, ∀ v, normal x v = 0 ↔
    ((0, v, 0) : Ambient 0 3 l) ∈ tangentSpace (Total.toAmbient '' M) x.toAmbient

namespace OrientedTangSimplex

variable {k k' k'' : Fin 3 → ℕ} {l m : ℕ}

/-- Two families with the same tangles and the same trivialisations on them are equal. -/
theorem ext_normal {σ τ : OrientedTangSimplex k l} (h : σ.toPBordSimplex = τ.toPBordSimplex)
    (hn : ∀ x ∈ σ.M, σ.normal x = τ.normal x) : σ = τ := by
  have hM : σ.M = τ.M := congrArg PBordSimplex.M h
  refine OrientedTangSimplex.ext (congrArg PBordSimplex.I h) hM (funext fun x => ?_)
  by_cases hx : x ∈ σ.M
  · exact hn x hx
  · rw [σ.normal_eq_zero x hx, τ.normal_eq_zero x (hM ▸ hx)]

/-- The trivialisation pulled back along a map of vertex sets is continuous along the family. -/
theorem continuousOn_spatial_normal (f : Fin (m + 1) → Fin (l + 1))
    (σ : OrientedTangSimplex k l) :
    ContinuousOn ((Total.map f ⁻¹' σ.M).indicator fun x => σ.normal (Total.map f x))
      (Total.map f ⁻¹' σ.M) :=
  (σ.continuousOn_normal.comp (Total.continuous_map f).continuousOn fun _ hx => hx).congr
    fun _ hx => Set.indicator_of_mem hx _

/-- The trivialisation restricted to selected intervals is continuous along the family. -/
theorem continuousOn_reindex_normal (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : OrientedTangSimplex k l) :
    ContinuousOn ((σ.toPBordSimplex.reindex g).M.indicator σ.normal)
      (σ.toPBordSimplex.reindex g).M :=
  (σ.continuousOn_normal.mono fun _ hx => hx.1).congr fun _ hx => Set.indicator_of_mem hx _

/-- The trivialisation composed with the derivative of a tube is continuous on the preimage. -/
theorem continuousOn_preimage_normal {J K : Cell} (f : TubeMap J K) {p : ℕ}
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) (σ : OrientedTangSimplex K.len p) :
    ContinuousOn ((f.preimage θ σ.M).indicator fun x =>
      (σ.normal (TubeMap.imagePoint f θ x)).comp (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (spaceJacobian f.ψ (TubeMap.over θ x))))) (f.preimage θ σ.M) :=
  ((σ.continuousOn_normal.comp ((TubeMap.continuousOn_imagePoint f θ).mono fun _ hx => hx.1)
    fun _ hx => hx.2).clm_comp ((TubeMap.continuousOn_toLin_spaceJacobian f).comp
      (TubeMap.continuous_over θ).continuousOn fun _ hx => hx.1)).congr
    fun _ hx => Set.indicator_of_mem hx _

/-- A constant trivialisation is continuous. -/
theorem continuousOn_constant_normal (M : Set (Total 0 3 l))
    (L : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)) : ContinuousOn (M.indicator fun _ => L) M :=
  continuousOn_const.congr fun _ hx => Set.indicator_of_mem hx _

/-- The pullback along a map of vertex sets. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : OrientedTangSimplex k l) :
    OrientedTangSimplex k m where
  toPBordSimplex := σ.toPBordSimplex.spatial f
  normal := (Total.map f ⁻¹' σ.M).indicator fun x => σ.normal (Total.map f x)
  normal_eq_zero _ hx := Set.indicator_of_notMem hx _
  continuousOn_normal := continuousOn_spatial_normal f σ
  surjective_normal x hx := by
    rw [Set.indicator_of_mem (show x ∈ Total.map f ⁻¹' σ.M from hx)]
    exact σ.surjective_normal _ hx
  normal_eq_zero_iff x hx v := by
    rw [Set.indicator_of_mem (show x ∈ Total.map f ⁻¹' σ.M from hx), σ.normal_eq_zero_iff _ hx]
    obtain ⟨-, c, F, -, hF, -, honto⟩ := σ.submersion _ hx
    have hmem : (Total.map f x).toAmbient ∈ Total.toAmbient '' σ.M := ⟨_, hx, rfl⟩
    change _ ↔ (0, v, 0) ∈ tangentSpace (Total.toAmbient '' (Total.map f ⁻¹' σ.M)) x.toAmbient
    rw [← Ambient.map_preimage_image]
    rw [Total.toAmbient_map] at hF honto hmem ⊢
    have hG := hF.comp_linear (Ambient.map 0 3 f) fun y => by
      obtain ⟨e, rfl⟩ := hF.2.1 y
      obtain ⟨e', k, hk, rfl⟩ := Ambient.exists_map_add f
        (LinearMap.ker (fderiv ℝ F (Ambient.map 0 3 f x.toAmbient)).toLinearMap) honto e
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk
      exact ⟨e', by rw [map_add, hk, add_zero]⟩
    rw [mem_tangentSpace_preimage_iff hF hmem hG hmem
      (D := Ambient.map 0 3 f) fun e => by rw [fderiv_comp_linear hF.1]; rfl]
    simp [Ambient.map_apply]

/-- The restriction to selected intervals. -/
def reindex (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) (σ : OrientedTangSimplex k l) :
    OrientedTangSimplex k' l where
  toPBordSimplex := σ.toPBordSimplex.reindex g
  normal := (σ.toPBordSimplex.reindex g).M.indicator σ.normal
  normal_eq_zero _ hx := Set.indicator_of_notMem hx _
  continuousOn_normal := continuousOn_reindex_normal g σ
  surjective_normal x hx := by
    rw [Set.indicator_of_mem hx]
    exact σ.surjective_normal _ hx.1
  normal_eq_zero_iff x hx v := by
    rw [Set.indicator_of_mem hx, σ.normal_eq_zero_iff _ hx.1]
    obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 0 fun i => (σ.I i).reindex (g i)
    have himage : Total.toAmbient '' (σ.toPBordSimplex.reindex g).M =
        Total.toAmbient '' σ.M ∩ W := by
      ext e
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy.1, rfl⟩, (hWI y).2 hy.2⟩
      · rintro ⟨⟨y, hy, rfl⟩, hyW⟩
        exact ⟨y, ⟨hy, (hWI y).1 hyW⟩, rfl⟩
    change _ ↔ _ ∈ tangentSpace (Total.toAmbient '' (σ.toPBordSimplex.reindex g).M) _
    rw [himage, tangentSpace_inter_of_isOpen hW ((hWI x).2 hx.2)]

/-- The trivialisation of a pullback is that of the family at the image point. -/
theorem spatial_normal (f : Fin (m + 1) → Fin (l + 1)) (σ : OrientedTangSimplex k l)
    {x : Total 0 3 m} (hx : Total.map f x ∈ σ.M) :
    (σ.spatial f).normal x = σ.normal (Total.map f x) :=
  Set.indicator_of_mem (show x ∈ Total.map f ⁻¹' σ.M from hx) fun x => σ.normal (Total.map f x)

/-- The trivialisation of a restriction is that of the family. -/
theorem reindex_normal (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : OrientedTangSimplex k l) {x : Total 0 3 l} (hx : x ∈ (σ.reindex g).M) :
    (σ.reindex g).normal x = σ.normal x :=
  Set.indicator_of_mem (s := (σ.toPBordSimplex.reindex g).M) hx _

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (σ : OrientedTangSimplex k l) : σ.spatial id = σ :=
  ext_normal (PBordSimplex.spatial_id _) fun x hx => by
    rw [spatial_normal _ _ hx, Total.map_id]

/-- Pulling back in two steps is pulling back along the composite. -/
theorem spatial_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l' + 1))
    (σ : OrientedTangSimplex k l') : σ.spatial (g ∘ f) = (σ.spatial g).spatial f :=
  ext_normal (PBordSimplex.spatial_comp f g _) fun x hx => by
    have hx' : Total.map g (Total.map f x) ∈ σ.M := Total.map_comp f g x ▸ hx
    rw [spatial_normal _ _ hx, spatial_normal _ _ (show Total.map f x ∈ (σ.spatial g).M from hx'),
      spatial_normal _ _ hx', Total.map_comp]

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (σ : OrientedTangSimplex k l) : σ.reindex (fun _ => OrderHom.id) = σ :=
  ext_normal (PBordSimplex.reindex_id _) fun _ hx => reindex_normal _ _ hx

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i : Fin 3, Fin (k'' i + 1) →o Fin (k' i + 1)) (σ : OrientedTangSimplex k l) :
    (σ.reindex g).reindex h = σ.reindex fun i => (g i).comp (h i) :=
  ext_normal (PBordSimplex.reindex_comp g h _) fun x hx => by
    rw [reindex_normal _ _ hx, reindex_normal _ _ hx.1, reindex_normal _ _
      ((Set.ext_iff.1 (congrArg PBordSimplex.M
        (PBordSimplex.reindex_comp g h σ.toPBordSimplex)) x).1 hx)]

/-- Restriction of the parameters and selection of intervals commute. -/
theorem spatial_reindex (f : Fin (m + 1) → Fin (l + 1))
    (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) (σ : OrientedTangSimplex k l) :
    (σ.reindex g).spatial f = (σ.spatial f).reindex g :=
  ext_normal (PBordSimplex.spatial_reindex f g _) fun x hx => by
    rw [spatial_normal _ _ hx, reindex_normal _ _ hx,
      reindex_normal g (σ.spatial f) (show x ∈ ((σ.spatial f).reindex g).M from hx),
      spatial_normal _ _ hx.1]

/-- The pullback of a family in the boxes of the cell `K` along a tube from the cell `J`, read over
an operator into the parameters of `J`: the preimage of the curves with the trivialisation
composed with the derivative of the tube. -/
def pullback {J K : Cell} (f : TubeMap J K) {p : ℕ} (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (σ : OrientedTangSimplex K.len p) (hσ : σ.I = fun i => (K.I i).spatial (f.param.comp θ)) :
    OrientedTangSimplex J.len p where
  I i := (J.I i).spatial θ
  M := f.preimage θ σ.M
  subset_box := TubeMap.preimage_subset_box σ.M
  isBounded := (Bornology.isBounded_singleton (x := (0 : Fin 0 → ℝ))).subset
    (by rintro _ ⟨x, -, rfl⟩; exact Subsingleton.elim _ _)
  isClosed := TubeMap.preimage_isClosed hσ
  proper := TubeMap.preimage_proper hσ
  submersion := TubeMap.preimage_submersion hσ
  cut_submersive := TubeMap.preimage_cut_submersive hσ
  normal := (f.preimage θ σ.M).indicator fun x => (σ.normal (TubeMap.imagePoint f θ x)).comp
    (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (spaceJacobian f.ψ (TubeMap.over θ x))))
  normal_eq_zero _ hx := Set.indicator_of_notMem hx _
  continuousOn_normal := continuousOn_preimage_normal f θ σ
  surjective_normal x hx w := by
    rw [Set.indicator_of_mem hx]
    obtain ⟨u, hu⟩ := σ.surjective_normal _ hx.2 w
    rcases eq_or_ne (spaceJacobian f.ψ (TubeMap.over θ x)).det 0 with hdet | hdet
    · obtain ⟨hs, -⟩ := f.singular _ hx.1 hdet
      obtain ⟨j, hj₁, hj₂⟩ := TubeMap.exists_slab hσ hs
      obtain ⟨t, ht, htan⟩ := exists_vertical_tangent σ.toPBordSimplex hx.2 hj₁ hj₂
      obtain ⟨v, hv⟩ := TubeMap.horizontal_of_singular hx.1 hdet (u - u 2 • t) (by simp [ht])
      refine ⟨v, ?_⟩
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, hv, map_sub, map_smul, (σ.normal_eq_zero_iff _ hx.2 t).2 htan,
        smul_zero, sub_zero]
      exact hu
    · obtain ⟨v, hv⟩ := TubeMap.exists_mulVec_eq hdet u
      refine ⟨v, ?_⟩
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, hv]
      exact hu
  normal_eq_zero_iff x hx v := by
    rw [Set.indicator_of_mem hx, TubeMap.mem_tangentSpace_preimage hσ hx]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply]
    exact σ.normal_eq_zero_iff _ hx.2 _

/-- The trivialisation of a preimage is that of the family after the derivative of the tube. -/
theorem pullback_normal {J K : Cell} (f : TubeMap J K) {p : ℕ}
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) (σ : OrientedTangSimplex K.len p)
    (hσ : σ.I = fun i => (K.I i).spatial (f.param.comp θ)) {x : Total 0 3 p}
    (hx : x ∈ f.preimage θ σ.M) :
    (pullback f θ σ hσ).normal x = (σ.normal (TubeMap.imagePoint f θ x)).comp
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (spaceJacobian f.ψ (TubeMap.over θ x)))) :=
  Set.indicator_of_mem (s := f.preimage θ σ.M) hx fun x =>
    (σ.normal (TubeMap.imagePoint f θ x)).comp (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (spaceJacobian f.ψ (TubeMap.over θ x))))

/-- Pulling back along the identity tube changes nothing. -/
theorem pullback_id {J : Cell} {p : ℕ} (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (σ : OrientedTangSimplex J.len p)
    (hσ : σ.I = fun i => (J.I i).spatial ((TubeMap.id J).param.comp θ)) :
    pullback (TubeMap.id J) θ σ hσ = σ := by
  have hmem : ∀ x ∈ σ.M, TubeMap.over θ x ∈ (TubeMap.id J).U := fun x hx =>
    (TubeMap.id_U J).symm ▸ TubeMap.mem_tubeSpace (f := TubeMap.id J) hσ hx
  have himage : ∀ x, TubeMap.over θ x ∈ (TubeMap.id J).U →
      TubeMap.imagePoint (TubeMap.id J) θ x = x := fun x hx =>
    Prod.ext (Subsingleton.elim _ _) (Prod.ext
      (TubeMap.id_ψ J ((TubeMap.id_U J) ▸ hx)) rfl)
  have hM : (pullback (TubeMap.id J) θ σ hσ).M = σ.M := by
    ext x
    refine ⟨fun h => ?_, fun h => ⟨hmem x h, ?_⟩⟩
    · have h2 := h.2
      rwa [himage x h.1] at h2
    · rwa [himage x (hmem x h)]
  refine ext_normal (PBordSimplex.ext hσ.symm hM) fun x hx => ?_
  rw [pullback_normal _ _ _ _ hx]
  have hJ : spaceJacobian (TubeMap.id J).ψ (TubeMap.over θ x) = 1 :=
    TubeMap.spaceJacobian_indicator_fst (TubeMap.id J).isOpen hx.1
  rw [himage x hx.1, hJ, Matrix.toLin'_one]
  exact ContinuousLinearMap.comp_id _

/-- Pulling back along a composite is pulling back in two steps. -/
theorem pullback_comp {J K N : Cell} (f : TubeMap J K) (g : TubeMap K N) {p : ℕ}
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) (σ : OrientedTangSimplex N.len p)
    (hσ : σ.I = fun i => (N.I i).spatial ((f.comp g).param.comp θ))
    (hσ' : σ.I = fun i => (N.I i).spatial (g.param.comp (f.param.comp θ))) :
    pullback (f.comp g) θ σ hσ =
      pullback f θ (pullback g (f.param.comp θ) σ hσ') rfl := by
  have hsrc : ∀ x : Total 0 3 p, TubeMap.over (f.param.comp θ) (TubeMap.imagePoint f θ x) =
      f.toTarget (TubeMap.over θ x) := fun x =>
    Prod.ext rfl (ExtSimplex.map_comp θ f.param x.2.2)
  have himage : ∀ x, TubeMap.over θ x ∈ TubeMap.compSet f g →
      TubeMap.imagePoint (f.comp g) θ x =
        TubeMap.imagePoint g (f.param.comp θ) (TubeMap.imagePoint f θ x) := fun x hx => by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change TubeMap.compMap f g (TubeMap.over θ x) =
      g.ψ (TubeMap.over (f.param.comp θ) (TubeMap.imagePoint f θ x))
    rw [hsrc, TubeMap.compMap_of_mem f g hx]
  have hM : (pullback (f.comp g) θ σ hσ).M =
      (pullback f θ (pullback g (f.param.comp θ) σ hσ') rfl).M := by
    ext x
    constructor
    · rintro ⟨hU, hx⟩
      rw [himage x hU] at hx
      exact ⟨hU.1, by rw [hsrc]; exact hU.2, hx⟩
    · rintro ⟨hU, hU', hx⟩
      rw [hsrc] at hU'
      refine ⟨⟨hU, hU'⟩, ?_⟩
      rwa [himage x ⟨hU, hU'⟩]
  refine ext_normal (PBordSimplex.ext rfl hM) fun x hx => ?_
  have hx' := (Set.ext_iff.1 hM x).1 hx
  have hJ : spaceJacobian (f.comp g).ψ (TubeMap.over θ x) =
      spaceJacobian g.ψ (TubeMap.over (f.param.comp θ) (TubeMap.imagePoint f θ x)) *
        spaceJacobian f.ψ (TubeMap.over θ x) := by
    rw [hsrc]
    exact TubeMap.spaceJacobian_compMap f g hx.1
  have h₁ := pullback_normal (f.comp g) θ σ hσ hx
  have h₂ := pullback_normal f θ (pullback g (f.param.comp θ) σ hσ') rfl hx'
  have h₃ := pullback_normal g (f.param.comp θ) σ hσ' hx'.2
  rw [himage x hx.1, hJ, Matrix.toLin'_mul] at h₁
  rw [h₁, h₂, h₃, ContinuousLinearMap.comp_assoc]
  rfl

/-- Pulling back commutes with the restriction of parameters. -/
theorem spatial_pullback {J K : Cell} (f : TubeMap J K) {p q : ℕ}
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) (α : Fin (q + 1) →o Fin (p + 1))
    (σ : OrientedTangSimplex K.len p) (hσ : σ.I = fun i => (K.I i).spatial (f.param.comp θ))
    (hα : (σ.spatial α).I = fun i => (K.I i).spatial (f.param.comp (θ.comp α))) :
    (pullback f θ σ hσ).spatial α = pullback f (θ.comp α) (σ.spatial α) hα := by
  have hsrc : ∀ x : Total 0 3 q,
      TubeMap.over (J := J) θ (Total.map α x) = TubeMap.over (θ.comp α) x := fun x =>
    Prod.ext rfl (ExtSimplex.map_comp α θ x.2.2).symm
  have himage : ∀ x, TubeMap.imagePoint f θ (Total.map α x) =
      Total.map α (TubeMap.imagePoint f (θ.comp α) x) := fun x => by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change f.ψ (TubeMap.over θ (Total.map α x)) = f.ψ (TubeMap.over (θ.comp α) x)
    rw [hsrc]
  have hM : ((pullback f θ σ hσ).spatial α).M = (pullback f (θ.comp α) (σ.spatial α) hα).M := by
    ext x
    change TubeMap.over θ (Total.map α x) ∈ f.U ∧ TubeMap.imagePoint f θ (Total.map α x) ∈ σ.M ↔ _
    rw [hsrc, himage]
    rfl
  refine ext_normal (PBordSimplex.ext (funext fun i => ?_) hM) fun x hx => ?_
  · exact (IntSimplex.spatial_comp α θ (J.I i)).symm
  have hx' := (Set.ext_iff.1 hM x).1 hx
  rw [spatial_normal _ _ hx, pullback_normal _ _ _ _ hx, pullback_normal _ _ _ _ hx', himage,
    hsrc, spatial_normal _ _ hx'.2]

end OrientedTangSimplex

/-- The triple simplicial space of oriented framed tangles in `ℝ² × ℝ`: two directions in which
tangles are placed side by side and one in which they are stacked.  Its simplices are the families
`HigherFusion.OrientedTangSimplex`; the maps of parameters pull back and the simplicial operators
select intervals.  So the level `(1, 1, 0)` is the space of configurations of oriented framed
points and the level `(1, 1, 1)` that of the tangles between two of them.  In every direction
tangles that agree on the common wall are glued to exactly one:
`HigherFusion.existsUnique_orientedTang_slice_glue`.  A triple Segal space to which it maps by weak
equivalences of all levels, connected in the two delooping directions, has the braided monoidal
category of isotopy classes of framed tangles as its truncation:
`HigherFusion.exists_braided_truncation_orientedTang`.

See more: lurie-classification-tft-cobordism-hypothesis p.110
Convention: presented as a delooping, a triple simplicial space that is connected in the first two directions, as the library's spaces of framed tangles; not completed. -/
def OrientedTang : HigherCat.NUpleSimplicialSpace.{0} 3 where
  obj K :=
    { obj := fun L => OrientedTangSimplex (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (OrientedTangSimplex.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext σ : 3
        exact OrientedTangSimplex.spatial_id σ
      map_comp := fun f g => by
        ext σ : 3
        exact OrientedTangSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom σ }
  map g :=
    { app := fun L => TypeCat.ofHom
        (OrientedTangSimplex.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext σ : 3
        exact (OrientedTangSimplex.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) σ).symm }
  map_id K := by
    ext L σ : 4
    exact OrientedTangSimplex.reindex_id σ
  map_comp g h := by
    ext L σ : 4
    exact (OrientedTangSimplex.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) σ).symm

/-- The cell of the generating object: the intervals `[-3, -1]` and `[1, 3]` in each horizontal
direction, with the square `(-1, 1)²` as the one gap, and the interval `[-3, -1]` of heights.  The
choice of the intervals does not matter: every cell with the same numbers of intervals is joined to
this one by framed pictures that act on the values of every extension to rotated pictures by weak
equivalences (`HigherFusion.RotatedPictureExtension.exists_isWeakEquivalence_pointCell`).

See more: lurie-classification-tft-cobordism-hypothesis p.110
Convention: the single generator of the free ribbon category is read in the box with one gap in each horizontal direction and no morphism direction, at the standard intervals of the library; any other choice of intervals is carried onto it by a framed picture. -/
def pointCell : Cell :=
  Cell.standard ![1, 1, 0]

/-- The constant family of positively oriented framed points: the vertical line over the origin,
with the projection to the horizontal coordinates as trivialisation. -/
def OrientedTangSimplex.point (l : ℕ) : OrientedTangSimplex pointCell.len l where
  toPBordSimplex := (HigherTangle.TangSimplex.point 0 2 1 pointCell.len l).toPBordSimplex
  normal := (HigherTangle.TangSimplex.point 0 2 1 pointCell.len l).M.indicator fun _ =>
    ContinuousLinearMap.pi fun b : Fin 2 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b.castSucc
  normal_eq_zero _ hx := Set.indicator_of_notMem hx _
  continuousOn_normal := continuousOn_constant_normal _ _
  surjective_normal x hx w := by
    rw [Set.indicator_of_mem hx]
    exact ⟨![w 0, w 1, 0], funext fun b => by fin_cases b <;> rfl⟩
  normal_eq_zero_iff x hx v := by
    rw [Set.indicator_of_mem hx]
    set σ := (HigherTangle.TangSimplex.point 0 2 1 pointCell.len l).toPBordSimplex
    obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion x hx
    have hmem : x.toAmbient ∈ Total.toAmbient '' σ.M := ⟨x, hx, rfl⟩
    constructor
    · intro hv
      have hv' : ∀ b : Fin 2, v b.castSucc = 0 := fun b => congrFun hv b
      refine mem_tangentSpace_of_hasDerivAt (hasDerivAt_line x.toAmbient (0, v, 0))
        (by simp) ?_
      have hopen : ∀ᶠ t in nhds (0 : ℝ), ((x.2.1 + t • v, x.2.2) :
          (Fin 3 → ℝ) × ExtSimplex l) ∈ boxFamily σ.I := by
        have hc : Continuous fun t : ℝ => ((x.2.1 + t • v, x.2.2) :
            (Fin 3 → ℝ) × ExtSimplex l) :=
          (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
        obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 0 σ.I
        have h := (hW.preimage ((continuous_const.prodMk (hc.fst.prodMk
          (continuous_subtype_val.comp hc.snd))) : Continuous fun t : ℝ =>
            ((0, x.2.1 + t • v, x.2.2.1) : Ambient 0 3 l))).mem_nhds
          ((hWI (0, x.2.1 + (0 : ℝ) • v, x.2.2)).2 (by rw [zero_smul, add_zero]; exact hx.2.2))
        exact Filter.mem_of_superset h fun t ht => (hWI (0, x.2.1 + t • v, x.2.2)).1 ht
      refine hopen.mono fun t ht => ⟨(0, x.2.1 + t • v, x.2.2), ⟨rfl, fun b => ?_, ht⟩, ?_⟩
      · have h0 : x.2.1 b.castSucc = 0 := hx.2.1 b
        change (x.2.1 + t • v) b.castSucc = 0
        simp [h0, hv' b]
      · exact Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (by simp [Total.toAmbient]))
    · intro hv
      refine funext fun b => ?_
      exact map_eq_zero_of_mem_tangentSpace hF hmem
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b.castSucc).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
        (fun y hy => by
          obtain ⟨y, hy, rfl⟩ := hy
          exact (hy.2.1 b).trans (hx.2.1 b).symm) hv

/-- The families of tangles in the boxes of a cell over the simplices of
`Δ[J.dim] × Δ[n]`, compatible with the maps between these simplices. -/
def TangleFamily (J : Cell) (n : ℕ) : Type :=
  {σ : ∀ p : ℕ, (Fin (p + 1) →o Fin (J.dim + 1)) → (Fin (p + 1) →o Fin (n + 1)) →
      OrientedTangSimplex J.len p //
    (∀ p θ η, (σ p θ η).I = fun i => (J.I i).spatial θ) ∧
      ∀ p q (α : Fin (q + 1) →o Fin (p + 1)) θ η,
        (σ p θ η).spatial α = σ q (θ.comp α) (η.comp α)}

namespace TangleFamily

variable {J K : Cell} {n n' : ℕ}

/-- Two families with the same tangles over each simplex are equal. -/
theorem ext' {σ τ : TangleFamily J n} (h : ∀ p θ η, σ.1 p θ η = τ.1 p θ η) : σ = τ :=
  Subtype.ext (funext fun p => funext fun θ => funext fun η => h p θ η)

/-- The restriction along an operator. -/
def restrict (φ : Fin (n' + 1) →o Fin (n + 1)) (σ : TangleFamily J n) : TangleFamily J n' :=
  ⟨fun p θ η => σ.1 p θ (φ.comp η), fun p θ η => σ.2.1 p θ (φ.comp η),
    fun p q α θ η => σ.2.2 p q α θ (φ.comp η)⟩

/-- The pullback along a tube. -/
def pull (f : TubeMap J K) (σ : TangleFamily K n) : TangleFamily J n :=
  ⟨fun p θ η => OrientedTangSimplex.pullback f θ (σ.1 p (f.param.comp θ) η) (σ.2.1 _ _ _),
    fun _ _ _ => rfl, fun p q α θ η => by
      rw [OrientedTangSimplex.spatial_pullback f θ α _ _
        (by rw [σ.2.2 p q α _ η]; exact σ.2.1 _ _ _)]
      congr 1
      exact σ.2.2 p q α _ η⟩

end TangleFamily

/-- The space of oriented framed tangles on cells, a diagram on cells and tubes.  The value at a
cell has as `n`-simplices the families over `Δ[l] × Δ[n]` of tangles in the boxes of the cell, `l`
being the dimension of its parameters; so at the standard cell of a multi-index they are the part
of that level of `HigherFusion.OrientedTang` with the standard intervals
(`HigherFusion.OrientedTang.onCells.existsUnique_reading_eq_iff`).  This part is the whole level up
to homotopy (`HigherFusion.OrientedTang.onCells.isWeakEquivalence_reading`).  A tube acts by the
preimage of the curves and the composite of the trivialisation with its derivative.  The tangles
carry a trivialised normal bundle and no path from the tangent frame to the frame of space, so this
is not the functor of framed tangles of Ayala and Francis.

See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
Convention: the levels of the space of oriented framed tangles (Example 4.4.14: trivialised normal bundle, no framing path), with the intervals of any cell and families over simplices; functorial in tubes, partial smooth maps of boxes, by preimage of curves and derivative of the trivialisation. -/
def OrientedTang.onCells : Cellᵒᵖ ⥤ SSet.{0} where
  obj J :=
    { obj := fun L => TangleFamily J.unop L.unop.len
      map := fun φ => TypeCat.ofHom (TangleFamily.restrict φ.unop.toOrderHom)
      map_id := fun L => by
        ext σ : 3
        exact TangleFamily.ext' fun _ _ _ => rfl
      map_comp := fun φ ψ => by
        ext σ : 3
        exact TangleFamily.ext' fun _ _ _ => rfl }
  map f :=
    { app := fun L => TypeCat.ofHom (TangleFamily.pull f.unop)
      naturality := fun L L' φ => rfl }
  map_id J := by
    ext L σ : 4
    exact TangleFamily.ext' fun p θ η =>
      (OrientedTangSimplex.pullback_id θ (σ.1 p ((TubeMap.id J.unop).param.comp θ) η)
        (σ.2.1 _ _ _) :)
  map_comp f g := by
    ext L σ : 4
    exact TangleFamily.ext' fun p θ η =>
      (OrientedTangSimplex.pullback_comp g.unop f.unop θ _ (σ.2.1 _ _ _) (σ.2.1 _ _ _) :)

/-- The positively oriented framed point, as a vertex of the diagram of tangles at its cell. On
boxes connected triple Segal spaces invert the map that picks it:
`HigherFusion.isWeakEquivalence_precomp_pointElement`.

See more: lurie-classification-tft-cobordism-hypothesis p.110
Convention: the point is the origin, over the line of heights, with the horizontal coordinates as trivialisation, oriented upwards. -/
def OrientedTang.onCells.point : (OrientedTang.onCells.obj (op pointCell)) _⦋0⦌ :=
  ⟨fun p _ _ => OrientedTangSimplex.point p, fun _ _ _ => rfl, fun p q α _ _ =>
    OrientedTangSimplex.ext_normal (PBordSimplex.ext rfl rfl) fun x hx => by
      rw [OrientedTangSimplex.spatial_normal _ _ hx]
      let proj : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun b : Fin 2 =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b.castSucc
      exact (Set.indicator_of_mem (s := (HigherTangle.TangSimplex.point 0 2 1 pointCell.len p).M)
        hx fun _ => proj).trans (Set.indicator_of_mem
          (s := (HigherTangle.TangSimplex.point 0 2 1 pointCell.len q).M) hx fun _ => proj).symm⟩

/-- The reading of the diagram of tangles in the space of tangles: at the cell with standard
intervals of a multi-index the families over the point are the simplices of that level with these
intervals. It is a bijection onto the simplices with the standard intervals
(`HigherFusion.OrientedTang.onCells.existsUnique_reading_eq_iff`).

See more: lurie-classification-tft-cobordism-hypothesis p.110
Convention: a comparison at each level between the two presentations of the same tangles, the diagram on cells and the triple simplicial space; intervals are the standard ones, a contractible choice. -/
def OrientedTang.onCells.reading (k : Fin 3 → SimplexCategory) :
    OrientedTang.onCells.obj (op (Cell.standard fun i => (k i).len)) ⟶ OrientedTang.obj (op k) where
  app L := TypeCat.ofHom fun σ => σ.1 L.unop.len (OrderHom.const _ 0) OrderHom.id
  naturality L L' φ := by
    ext σ : 3
    exact (σ.2.2 L.unop.len L'.unop.len φ.unop.toOrderHom (OrderHom.const _ 0) OrderHom.id).symm

end HigherFusion
