import Canon.AlgebraicTopology.Bordism.GMTW.Cobordism.Sanity
import Canon.CobordismProgram.CobordismCategory.CollaredLifts.Sanity
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.ArrowSpace
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Embeddings
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Graphs
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.StrictCategory

/-!
# The spaces of the cobordism category and those of `GMTW.nerve`

The objects of `GMTW.nerve θ` are those of the cobordism category `C_θ`, and its morphisms are the
cobordisms whose `θ`-structure is constant near the walls. There too the topology comes from
embeddings of manifolds, those of cobordisms being scaled to `[0, 1]`.

## Main results

* `ComparisonTheorems.CobordismCategory.isOpenEmbedding_objectArrow`: the space of objects is the same.
* `ComparisonTheorems.CobordismCategory.continuous_morphismArrow`: the morphisms of `GMTW.nerve` depend
  continuously on their parameters in `C_θ`.
* `ComparisonTheorems.CobordismCategory.isHomeomorph_sumElim`: if the fibres of `θ` are totally
  disconnected, the two spaces of morphisms are the same.
-/

open CategoryTheory Manifold Set TopologicalSpace Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

/-! ### Objects -/

section Tangent

variable {E H M M' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M'] {N N' : ℕ}

/-- If two embeddings differ by a diffeomorphism, the tangent spaces of the first in `ℝ^∞` lie in
those of the second. -/
theorem map_range_mfderiv_le_of_diffeomorph (j : Emb (EuclideanSpace ℝ (Fin N)) I M)
    (j' : Emb (EuclideanSpace ℝ (Fin N')) I M') (Φ : M ≃ₘ⟮I, I⟯ M')
    (hΦ : ∀ m, TopCat.finiteCoordinates N' (j'.1 (Φ m)) = TopCat.finiteCoordinates N (j.1 m))
    (m : M) :
    Submodule.map (TopCat.finiteCoordinates N)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) j.1 m : E →L[ℝ] EuclideanSpace ℝ (Fin N)).range ≤
    Submodule.map (TopCat.finiteCoordinates N') (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N')) j'.1
      (Φ m) : E →L[ℝ] EuclideanSpace ℝ (Fin N')).range := by
  obtain ⟨A, hA⟩ := exists_inclusion (le_max_left N N')
  obtain ⟨A', hA'⟩ := exists_inclusion (le_max_right N N')
  have h : A ∘ j.1 = (A' ∘ j'.1) ∘ Φ := funext fun m ↦ TopCat.finiteCoordinates_injective _ <| by
    rw [Function.comp_apply, hA, Function.comp_apply, Function.comp_apply, hA', hΦ]
  have h₁ := A.hasMFDerivAt.comp m (j.1.contMDiff.mdifferentiable (by simp) m).hasMFDerivAt
  have h₂ := (A'.hasMFDerivAt.comp (Φ m)
    (j'.1.contMDiff.mdifferentiable (by simp) (Φ m)).hasMFDerivAt).comp m
      (Φ.contMDiff.mdifferentiable (by simp) m).hasMFDerivAt
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  have h₃ := congrArg (TopCat.finiteCoordinates _)
    (DFunLike.congr_fun (hasMFDerivAt_unique h₁ (h ▸ h₂)) v)
  exact ⟨_, ⟨_, rfl⟩, (hA' _).symm.trans (h₃.symm.trans (hA _))⟩

/-- Two embeddings that differ by a diffeomorphism have the same tangent spaces in `ℝ^∞`. -/
theorem map_range_mfderiv_eq_of_diffeomorph (j : Emb (EuclideanSpace ℝ (Fin N)) I M)
    (j' : Emb (EuclideanSpace ℝ (Fin N')) I M') (Φ : M ≃ₘ⟮I, I⟯ M')
    (hΦ : ∀ m, TopCat.finiteCoordinates N' (j'.1 (Φ m)) = TopCat.finiteCoordinates N (j.1 m))
    (m : M) :
    Submodule.map (TopCat.finiteCoordinates N)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) j.1 m : E →L[ℝ] EuclideanSpace ℝ (Fin N)).range =
    Submodule.map (TopCat.finiteCoordinates N') (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N')) j'.1
      (Φ m) : E →L[ℝ] EuclideanSpace ℝ (Fin N')).range := by
  refine (map_range_mfderiv_le_of_diffeomorph j j' Φ hΦ m).antisymm ?_
  have h := map_range_mfderiv_le_of_diffeomorph j' j Φ.symm (fun m' ↦ by
    rw [← hΦ, Φ.apply_symm_apply]) (Φ m)
  rwa [Φ.symm_apply_apply] at h

end Tangent

section Objects

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

variable (θ) in
/-- The objects of `C_θ` are those of `GMTW.nerve`. -/
def objectEquiv : Obj θ ≃ GMTW.ObjectSpace θ where
  toFun x := ⟨(x.time, x.graph), isObject_iff.2 ⟨x, rfl, rfl⟩⟩
  invFun o := (isObject_iff.1 o.2).choose
  left_inv x := Obj.ext (isObject_iff.1 (isObject_iff.2 ⟨x, rfl, rfl⟩)).choose_spec.1
    (isObject_iff.1 (isObject_iff.2 ⟨x, rfl, rfl⟩)).choose_spec.2
  right_inv o := Subtype.ext (Prod.ext (isObject_iff.1 o.2).choose_spec.1
    (isObject_iff.1 o.2).choose_spec.2)

/-- The identities of the objects of `GMTW.nerve`. -/
def objectArrow (o : GMTW.ObjectSpace θ) : Arrow (Obj θ) :=
  Arrow.mk (𝟙 ((objectEquiv θ).symm o))

variable {N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M]
  [IsManifold (𝓡 (d - 1)) ∞ M] [CompactSpace M]

/-- An embedding in `ℝ^N`, moved to the time `t`. -/
def raise (t : ℝ) (f : Emb (EuclideanSpace ℝ (Fin N)) (𝓡 (d - 1)) M) :
    Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡 (d - 1)) M :=
  have hi := Function.LeftInverse.injective (forgetTime_atZero (N := N))
  ⟨⟨fun m ↦ atZero N (f.1 m) + t • EuclideanSpace.single 0 1, contMDiff_affine f _ _⟩,
    isSmoothEmbedding_of_injective_mfderiv (by simp) (contMDiff_affine f _ _)
      (fun m m' h ↦ f.2.isEmbedding.injective (hi (add_right_cancel h)))
      fun m ↦ injective_mfderiv_affine f hi _ m⟩

/-- In `ℝ^∞` the embedding moved to the time `t` is the one of `GMTW.ambient`. -/
theorem finiteCoordinates_raise (t : ℝ) (f : Emb (EuclideanSpace ℝ (Fin N)) (𝓡 (d - 1)) M) (m : M) :
    TopCat.finiteCoordinates (N + 1) ((raise t f).1 m) = GMTW.ambient N (f.1 m, t) := by
  have h₀ : (raise t f).1 m = atZero N (f.1 m) + t • EuclideanSpace.single 0 1 := rfl
  rw [ambient_eq, ← atTime_forgetTime (t := t) (by simp [h₀, atZero])]
  refine congrArg (fun v ↦ atTime t (TopCat.finiteCoordinates N v)) ?_
  rw [h₀, map_add, forgetTime_atZero]
  ext i
  simp [forgetTime_apply]

/-- The identity of an object depends continuously on the object. -/
theorem continuous_objectArrow : Continuous[_, arrowTopology θ] (objectArrow (θ := θ)) := by
  let _ := arrowTopology θ
  refine continuous_iSup_dom.2 fun N ↦ continuous_iSup_dom.2 fun M ↦ continuous_iSup_dom.2 fun _ ↦
    continuous_iSup_dom.2 fun _ ↦ continuous_iSup_dom.2 fun _ ↦ continuous_iSup_dom.2 fun _ ↦
      continuous_coinduced_dom.2 ?_
  let o (q : GMTW.ObjectParam θ N M) : GMTW.ObjectSpace θ := ⟨q.graph, N, M, _, _, _, ‹_›, q, rfl⟩
  have ho (q) : (((objectEquiv θ).symm (o q)).time, ((objectEquiv θ).symm (o q)).graph) = q.graph :=
    congrArg Subtype.val ((objectEquiv θ).apply_symm_apply (o q))
  let g (q : GMTW.ObjectParam θ N M) : ObjectParam θ N M :=
    ⟨(objectEquiv θ).symm (o q), raise q.1.1 q.1.2.1, q.1.2.2, by
      refine Eq.trans ?_ (Prod.ext_iff.1 (ho q)).2.symm
      exact congrArg range (funext fun m ↦ Prod.ext (finiteCoordinates_raise _ _ _) rfl)⟩
  have h : Continuous fun q : GMTW.ObjectParam θ N M ↦ q.1 := continuous_subtype_val
  have hg : Continuous g := continuous_induced_rng.2 ((h.fst.congr fun q ↦
    (congrArg Prod.fst (ho q)).symm).prodMk ((continuous_emb_affine h.snd.fst
      (A := fun _ ↦ atZero N) continuous_const (h.fst.smul continuous_const)
        fun _ _ ↦ rfl).prodMk h.snd.snd))
  exact (continuous_mk_id (θ := θ)).comp hg

omit [CompactSpace M] in
/-- The embedding of a parameter lies at the time of its object. -/
theorem embedding_time (q : ObjectParam θ N M) (m : M) : q.embedding.1 m 0 = q.object.time :=
  (finiteCoordinates_succ_zero _).symm.trans (q.object.time_eq (q.range_eq.le ⟨m, rfl⟩))

omit [CompactSpace M] in
/-- The embedding of a parameter is still an immersion when the time is forgotten. -/
theorem injective_mfderiv_lower (q : ObjectParam θ N M) (m : M) :
    Function.Injective (mfderiv (𝓡 (d - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (fun m ↦ forgetTime N (q.embedding.1 m) + 0) m) := by
  have h := mfderiv_affine q.embedding (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (N + 1))) 0 m
  have h' : (fun m ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (N + 1)) (q.embedding.1 m) + 0) =
      fun _ ↦ q.object.time := funext fun m ↦ (add_zero _).trans (embedding_time q m)
  rw [h', mfderiv_const] at h
  rw [mfderiv_affine]
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  refine (injective_iff_map_eq_zero _).1 (injective_mfderiv_emb q.embedding m) v ?_
  exact ext_forgetTime (p := (mfderiv (𝓡 (d - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
    q.embedding.1 m v : EuclideanSpace ℝ (Fin (N + 1)))) (q := 0) (DFunLike.congr_fun h v).symm
      (hv.trans (map_zero _).symm)

/-- The embedding of a parameter without the time. -/
def lower (q : ObjectParam θ N M) : Emb (EuclideanSpace ℝ (Fin N)) (𝓡 (d - 1)) M :=
  ⟨⟨fun m ↦ forgetTime N (q.embedding.1 m) + 0, contMDiff_affine q.embedding _ _⟩,
    isSmoothEmbedding_of_injective_mfderiv (by simp) (contMDiff_affine q.embedding _ _)
      (fun m m' h ↦ q.embedding.2.isEmbedding.injective (ext_forgetTime
        ((embedding_time q m).trans (embedding_time q m').symm) (add_right_cancel h)))
      (injective_mfderiv_lower q)⟩

/-- The embedding without the time depends continuously on the parameter. -/
theorem continuous_lower : Continuous (lower (θ := θ) (N := N) (M := M)) :=
  continuous_emb_affine continuous_objectParam.snd.fst (A := fun _ ↦ forgetTime N) continuous_const
    (c := fun _ ↦ 0) continuous_const fun _ _ ↦ rfl

/-- With the time of the object, the embedding without the time is again that of the parameter. -/
theorem ambient_lower (q : ObjectParam θ N M) (m : M) :
    GMTW.ambient N ((lower q).1 m, q.object.time) =
      TopCat.finiteCoordinates (N + 1) (q.embedding.1 m) := by
  rw [ambient_eq, ← atTime_forgetTime (embedding_time q m)]
  exact congrArg (fun v ↦ atTime _ (TopCat.finiteCoordinates N v)) (add_zero _)

/-- The structure of an object lifts its tangent planes in each embedding. -/
theorem plane_lower (q : ObjectParam θ N M) (m : M) : GMTW.plane θ (q.lift m) =
    Submodule.span ℝ {Finsupp.single 0 1} ⊔
      Submodule.map ((GMTW.ambient N).comp (LinearMap.inl ℝ _ ℝ))
        (mfderiv (𝓡 (d - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (lower q).1 m :
          EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin N)).range := by
  obtain ⟨N', M', _, _, _, _, q', hq'⟩ := isObject_iff.2 ⟨q.object, rfl, rfl⟩
  obtain ⟨ht, hG⟩ : q'.1.1 = q.object.time ∧ q'.graph.2 = q.object.graph := Prod.ext_iff.1 hq'
  have hq (m) : TopCat.finiteCoordinates (N + 1) (q.embedding.1 m) =
      atTime q.object.time (TopCat.finiteCoordinates N ((lower q).1 m)) :=
    (ambient_lower q m).symm.trans (ambient_eq _ _ _)
  have hq' (m) : GMTW.ambient N' (q'.1.2.1.1 m, q'.1.1) =
      atTime q.object.time (TopCat.finiteCoordinates N' (q'.1.2.1.1 m)) := by
    rw [ambient_eq, ht]
  have hr : (range fun m ↦ TopCat.finiteCoordinates N ((lower q).1 m)) =
      range fun m ↦ TopCat.finiteCoordinates N' (q'.1.2.1.1 m) := by
    refine (atTime_injective q.object.time).image_injective ?_
    rw [← range_comp, ← range_comp]
    refine (congrArg range (funext hq)).symm.trans (Eq.trans ?_ (congrArg range (funext hq')))
    have h : Prod.fst '' _ = Prod.fst '' range _ := congrArg _ (q.range_eq.trans hG.symm)
    rwa [← range_comp, ← range_comp] at h
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_range_eq (lower q) q'.1.2.1 hr
  have hl : q.lift m = q'.1.2.2 (Φ m) := q.object.eq_of_mem (q.range_eq.le ⟨m, rfl⟩)
    (hG.le ⟨Φ m, Prod.ext ((hq' _).trans ((congrArg _ (hΦ m)).trans (hq m).symm)) rfl⟩)
  have hamb (n) (R : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
      R.map ((GMTW.ambient n).comp (LinearMap.inl ℝ _ ℝ)) =
        (R.map (TopCat.finiteCoordinates n)).map (Finsupp.lmapDomain ℝ ℝ Nat.succ) := by
    rw [← Submodule.map_comp]
    exact congrArg (R.map ·) (LinearMap.coprod_inl _ _)
  rw [hl, q'.2 (Φ m)]
  refine congrArg (_ ⊔ ·) ((hamb _ _).trans (Eq.trans ?_ (hamb _ _).symm))
  exact congrArg _ (map_range_mfderiv_eq_of_diffeomorph (lower q) q'.1.2.1 Φ hΦ m).symm

/-- The identities of an open set of objects form an open set of arrows. -/
theorem isOpen_image_objectArrow {U : Set (GMTW.ObjectSpace θ)} (hU : IsOpen U) :
    IsOpen[arrowTopology θ] (objectArrow '' U) := by
  refine isOpen_arrow_iff.2 ⟨fun N M _ _ _ _ ↦ ?_, fun N ε _ M _ _ _ _ ↦ ?_⟩
  · let g (q : ObjectParam θ N M) : GMTW.ObjectParam θ N M :=
      ⟨(q.object.time, lower q, q.lift), plane_lower q⟩
    have hg : Continuous g := (continuous_objectParam.fst.prodMk
      (continuous_lower.prodMk continuous_objectParam.snd.snd)).subtype_mk _
    have h (q : ObjectParam θ N M) : (g q).graph = (q.object.time, q.object.graph) := by
      rw [← q.range_eq]
      exact Prod.ext rfl (congrArg range (funext fun m ↦ Prod.ext (ambient_lower q m) rfl))
    convert hU.preimage ((GMTW.CobordismSanity.continuous_objectMk θ N M).comp hg) using 1
    ext q
    have h' : objectEquiv θ q.object = ⟨(g q).graph, N, M, _, _, _, ‹_›, g q, rfl⟩ :=
      Subtype.ext (h q).symm
    constructor
    · rintro ⟨o, ho, hoq⟩
      exact (congrArg (· ∈ U) h').mp
        ((objectEquiv θ).symm_apply_eq.1 (congrArg Arrow.left hoq) ▸ ho)
    · exact fun hq ↦ ⟨_, (congrArg (· ∈ U) h').mpr hq,
        congrArg (fun x ↦ Arrow.mk (𝟙 x)) ((objectEquiv θ).symm_apply_apply q.object)⟩
  · convert isOpen_empty
    refine eq_empty_of_forall_notMem ?_
    rintro q ⟨o, -, ho⟩
    exact q.cobordism.time_lt.ne ((congrArg (fun f : Arrow (Obj θ) ↦ f.left.time) ho).symm.trans
      (congrArg (fun f : Arrow (Obj θ) ↦ f.right.time) ho))

/-- **The space of objects is that of `GMTW.nerve`**: it is the summand of the identities. -/
theorem isOpenEmbedding_objectArrow :
    @IsOpenEmbedding _ _ _ (arrowTopology θ) (objectArrow (θ := θ)) :=
  let _ := arrowTopology θ
  .of_continuous_injective_isOpenMap continuous_objectArrow
    (fun _ _ h ↦ (objectEquiv θ).symm.injective (congrArg Arrow.left h))
    fun _ ↦ isOpen_image_objectArrow

end Objects

/-! ### Morphisms -/

section Stretch

variable {d : ℕ} [NeZero d] {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
  [CompactSpace M]

/-- An embedding followed by an injective affine map. -/
def affineEmb (f : Emb E (𝓡∂ d) M) {A : E →L[ℝ] E'} (hA : Function.Injective A) (c : E') :
    Emb E' (𝓡∂ d) M := by
  refine ⟨⟨fun m ↦ A (f.1 m) + c, contMDiff_affine f A c⟩, ?_,
    ((contMDiff_affine f A c).continuous.isClosedEmbedding fun m m' h ↦
      f.2.isEmbedding.injective (hA (add_right_cancel h))).isEmbedding⟩
  rcases isEmpty_or_nonempty M with h | ⟨⟨m⟩⟩
  · exact (show IsImmersionOfComplement E' (𝓡∂ d) 𝓘(ℝ, E') ∞ fun m ↦ A (f.1 m) + c from
      fun m ↦ isEmptyElim m).isImmersion
  · refine HalfSpace.isImmersion_of_injective_mfderiv ?_ (contMDiff_affine f A c)
      (injective_mfderiv_affine f hA c)
    let D : EuclideanSpace ℝ (Fin d) →L[ℝ] E' :=
      mfderiv (𝓡∂ d) 𝓘(ℝ, E') (fun m ↦ A (f.1 m) + c) m
    have h := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap)
      (injective_mfderiv_affine f hA c m)
    rwa [finrank_euclideanSpace_fin] at h

/-- Stretching the time by a factor other than `0` is injective. -/
theorem stretch_injective {N : ℕ} {h : ℝ} (hh : h ≠ 0) : Function.Injective (stretch N h) :=
  fun v w e ↦ Prod.ext (by rw [← forgetTime_stretch N h v, e, forgetTime_stretch])
    (mul_left_cancel₀ hh (congrArg (· 0) e))

/-- Stretching the time depends continuously on the factor. -/
theorem continuous_stretch (N : ℕ) : Continuous (stretch N) :=
  continuous_clm_apply.2 fun v ↦ by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    cases i using Fin.cases with
    | zero => exact continuous_id.mul continuous_const
    | succ i => exact continuous_const

end Stretch

section Morphisms

variable {n : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian (n + 1))}

/-- The morphisms of `GMTW.nerve` that are no identities, as cobordisms. -/
def morphismArrow (f : GMTW.MorphismSpace θ) : Arrow (Obj θ) :=
  Arrow.mk (Hom.cobordism (isMorphism_iff.1 f.2).choose_spec.choose_spec.choose :
    (isMorphism_iff.1 f.2).choose ⟶ (isMorphism_iff.1 f.2).choose_spec.choose)

/-- A morphism of `GMTW.nerve` is a given cobordism if and only if its two times and its graph are
those of the cobordism. -/
theorem morphismArrow_eq_iff {f : GMTW.MorphismSpace θ} {x y : Obj θ} {g : Cobordism x y} :
    morphismArrow f = Arrow.mk (Hom.cobordism g : x ⟶ y) ↔ f.1 = ((x.time, y.time), g.graph) := by
  have h := (isMorphism_iff.1 f.2).choose_spec.choose_spec.choose_spec.2
  constructor
  · intro e
    refine Prod.ext (Prod.ext (h.1.symm.trans ?_) (h.2.1.symm.trans ?_)) (h.2.2.symm.trans ?_)
    · exact congrArg (fun f : Arrow (Obj θ) ↦ f.left.time) e
    · exact congrArg (fun f : Arrow (Obj θ) ↦ f.right.time) e
    · exact congrArg (fun f : Arrow (Obj θ) ↦ Hom.graph f.hom) e
  · intro e
    refine arrow_ext (h.1.trans ?_) (h.2.1.trans ?_) (h.2.2.trans ?_)
    · exact congrArg (fun z ↦ z.1.1) e
    · exact congrArg (fun z ↦ z.1.2) e
    · exact congrArg Prod.snd e

/-- A morphism that is no identity begins before it ends. -/
theorem time_lt_morphismArrow (f : GMTW.MorphismSpace θ) :
    (morphismArrow f).left.time < (morphismArrow f).right.time :=
  (isMorphism_iff.1 f.2).choose_spec.choose_spec.choose.time_lt

/-- Different morphisms of `GMTW.nerve` are different cobordisms. -/
theorem injective_morphismArrow : Function.Injective (morphismArrow (θ := θ)) := fun _ g h ↦
  Subtype.ext ((morphismArrow_eq_iff.1 h).trans (morphismArrow_eq_iff (f := g).1 rfl).symm)

variable {N : ℕ} {ε : ℝ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- A point of `ℝ^N × ℝ` whose time is stretched by `h` and then moved by `a`, in `ℝ^∞`. -/
theorem stretch_add_single (a h : ℝ) (p : EuclideanSpace ℝ (Fin N) × ℝ) :
    TopCat.finiteCoordinates (N + 1) (stretch N h p + a • EuclideanSpace.single 0 1) =
      GMTW.ambient N (p.1, a + h * p.2) := by
  rw [ambient_eq, ← atTime_forgetTime (t := a + h * p.2) (by simp [stretch_zero, add_comm]),
    map_add, forgetTime_stretch]
  refine congrArg (fun v ↦ atTime _ (TopCat.finiteCoordinates N v)) ?_
  ext i
  simp [forgetTime_apply]

/-- A morphism of `GMTW.nerve` contains a point at the time `t` if and only if its manifold in
`ℝ^N × [0, 1]` contains the point at the scaled time. -/
theorem atTime_mem_image_graph_iff (q : GMTW.MorphismParam θ N ε M) (t : ℝ) (v : ℕ →₀ ℝ) :
    atTime t v ∈ Prod.fst '' q.graph.2 ↔ ∃ p, TopCat.finiteCoordinates N p = v ∧ ∃ z,
      ((p, (t - q.1.1.1) / (q.1.1.2 - q.1.1.1)), z) ∈ range fun m ↦ (q.1.2.1.1 m, q.1.2.2 m) := by
  have h : q.1.1.2 - q.1.1.1 ≠ 0 := (sub_pos.2 q.2.1).ne'
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, hm⟩
    dsimp only at hm
    rw [ambient_eq] at hm
    obtain rfl : q.1.1.1 + (q.1.1.2 - q.1.1.1) * (q.1.2.1.1 m).2 = t := by
      simpa only [atTime_zero] using DFunLike.congr_fun hm 0
    exact ⟨_, atTime_injective _ hm, _, m, Prod.ext (Prod.ext rfl (by field_simp; ring)) rfl⟩
  · rintro ⟨p, rfl, z, m, hm⟩
    have hj : q.1.2.1.1 m = (p, (t - q.1.1.1) / (q.1.1.2 - q.1.1.1)) := congrArg Prod.fst hm
    have h' : GMTW.ambient N ((q.1.2.1.1 m).1, q.1.1.1 + (q.1.1.2 - q.1.1.1) *
        (q.1.2.1.1 m).2) = atTime t (TopCat.finiteCoordinates N p) := by
      rw [hj, ambient_eq, mul_div_cancel₀ _ h, add_sub_cancel]
    exact ⟨_, ⟨m, rfl⟩, h'⟩

/-- The collars of a morphism of `GMTW.nerve`. -/
theorem hasCollars_graph (q : GMTW.MorphismParam θ N ε M) {δ : ℝ}
    (hδ : δ ≤ ε * (q.1.1.2 - q.1.1.1)) :
    HasCollars q.1.1.1 q.1.1.2 δ (Prod.fst '' q.graph.2) := by
  have h : 0 < q.1.1.2 - q.1.1.1 := sub_pos.2 q.2.1
  refine fun v ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [atTime_mem_image_graph_iff, atTime_mem_image_graph_iff, sub_self, zero_div]
    refine exists_congr fun p ↦ and_congr_right fun _ ↦ exists_congr fun z ↦
      (q.2.2.2.2.1 p z _ (div_nonneg (sub_nonneg.2 ht.1) h.le) ?_).1
    rw [div_lt_iff₀ h]
    linarith [ht.2]
  · rw [atTime_mem_image_graph_iff, atTime_mem_image_graph_iff, div_self h.ne',
      show (t - q.1.1.1) / (q.1.1.2 - q.1.1.1) = 1 - (q.1.1.2 - t) / (q.1.1.2 - q.1.1.1) by
        field_simp; ring]
    refine exists_congr fun p ↦ and_congr_right fun _ ↦ exists_congr fun z ↦
      (q.2.2.2.2.1 p z _ (div_nonneg (sub_nonneg.2 ht.2) h.le) ?_).2
    rw [div_lt_iff₀ h]
    linarith [ht.1]

variable [CompactSpace M]

/-- The embedding of a morphism of `GMTW.nerve` in `[a, b] × ℝ^N`. -/
def stretchEmb (q : GMTW.MorphismParam θ N ε M) :
    Emb (EuclideanSpace ℝ (Fin (N + 1))) (𝓡∂ (n + 1)) M :=
  affineEmb q.1.2.1 (stretch_injective (sub_pos.2 q.2.1).ne') (q.1.1.1 • EuclideanSpace.single 0 1)

/-- The embedding in `[a, b] × ℝ^N` depends continuously on the parameter. -/
theorem continuous_stretchEmb : Continuous (stretchEmb (θ := θ) (N := N) (ε := ε) (M := M)) := by
  have h : Continuous fun q : GMTW.MorphismParam θ N ε M ↦ q.1 := continuous_subtype_val
  exact continuous_emb_affine h.snd.fst ((continuous_stretch N).comp (h.fst.snd.sub h.fst.fst))
    (h.fst.fst.smul continuous_const) fun _ _ ↦ rfl

/-- The morphism of a parameter. -/
def strictMorphism (hε : 0 < ε) (q : GMTW.MorphismParam θ N ε M) : GMTW.MorphismSpace θ :=
  ⟨q.graph, N, ⟨ε, hε⟩, M, _, _, ‹_›, ‹_›, q, rfl⟩

local instance : ChartedSpace (BoundaryModel (n + 1)) M :=
  ‹ChartedSpace (EuclideanHalfSpace (n + 1)) M›

local instance : IsManifold (boundaryModel (n + 1)) ∞ M :=
  ‹IsManifold (𝓡∂ (n + 1)) ∞ M›

/-- A parameter of a morphism of `GMTW.nerve` is one of a cobordism. -/
theorem exists_cobordismParam_eq (hε : 0 < ε) (q : GMTW.MorphismParam θ N ε M) {δ : ℝ}
    (hδ : δ ≤ ε * (q.1.1.2 - q.1.1.1)) :
    ∃ p : CobordismParam θ N δ M,
      Arrow.mk (Hom.cobordism p.cobordism : p.source ⟶ p.target) =
        morphismArrow (strictMorphism hε q) ∧ p.embedding = stretchEmb q ∧ p.lift = q.1.2.2 := by
  obtain ⟨x, y, f, -, hx, hy, hf⟩ := isMorphism_iff.1 (strictMorphism hε q).2
  refine ⟨⟨x, y, f, stretchEmb q, q.1.2.2, ?_, ?_⟩, (morphismArrow_eq_iff.2 ?_).symm, rfl, rfl⟩
  · rw [hf]
    exact congrArg range (funext fun m ↦ Prod.ext (stretch_add_single _ _ _) rfl)
  · rw [hx, hy, hf]
    exact hasCollars_graph q hδ
  · exact Prod.ext (Prod.ext hx.symm hy.symm) hf.symm

/-- The cobordism of a morphism depends continuously on a parameter with collars of length `ε`. -/
theorem continuous_morphismArrow_strictMorphism (hε : 0 < ε) : Continuous[_, arrowTopology θ]
    fun q : GMTW.MorphismParam θ N ε M ↦ morphismArrow (strictMorphism hε q) := by
  let _ := arrowTopology θ
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  have h₀ := mul_pos hε (sub_pos.2 q₀.2.1)
  let δ := ε * (q₀.1.1.2 - q₀.1.1.1) / 2
  let U : Set (GMTW.MorphismParam θ N ε M) := {q | δ < ε * (q.1.1.2 - q.1.1.1)}
  have hc : Continuous fun q : GMTW.MorphismParam θ N ε M ↦ q.1 := continuous_subtype_val
  have hU : IsOpen U :=
    isOpen_lt continuous_const (continuous_const.mul (hc.fst.snd.sub hc.fst.fst))
  choose g hg hg₁ hg₂ using fun q : U ↦ exists_cobordismParam_eq hε q.1 (show δ < _ from q.2).le
  have hc' := hc.comp (continuous_subtype_val (p := (· ∈ U)))
  have ht : Continuous fun q ↦ ((g q).source.time, (g q).target.time) :=
    hc'.fst.congr fun q ↦ congrArg Prod.fst (morphismArrow_eq_iff.1 (hg q).symm)
  have hg' : Continuous g := continuous_induced_rng.2 (ht.prodMk
    (((continuous_stretchEmb.comp continuous_subtype_val).congr fun q ↦ (hg₁ q).symm).prodMk
      (hc'.snd.snd.congr fun q ↦ (hg₂ q).symm)))
  exact (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨q₀, half_lt_self h₀⟩)).1
    (((continuous_mk_cobordism (half_pos h₀)).comp hg').congr hg).continuousAt

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [CompactSpace M] in
/-- **The morphisms of `GMTW.nerve` are cobordisms, continuously.** -/
theorem continuous_morphismArrow : Continuous[_, arrowTopology θ] (morphismArrow (θ := θ)) :=
  let _ := arrowTopology θ
  continuous_iSup_dom.2 fun _ ↦ continuous_iSup_dom.2 fun ε ↦ continuous_iSup_dom.2 fun _ ↦
    continuous_iSup_dom.2 fun _ ↦ continuous_iSup_dom.2 fun _ ↦ continuous_iSup_dom.2 fun _ ↦
      continuous_iSup_dom.2 fun _ ↦ continuous_coinduced_dom.2
        (continuous_morphismArrow_strictMorphism ε.2)

end Morphisms

section Open

variable {n : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian (n + 1))}
  {N : ℕ} {ε : ℝ} {M : Type} [TopologicalSpace M] [ChartedSpace (BoundaryModel (n + 1)) M]
  [IsManifold (boundaryModel (n + 1)) ∞ M] [CompactSpace M]

local instance : ChartedSpace (EuclideanHalfSpace (n + 1)) M :=
  ‹ChartedSpace (BoundaryModel (n + 1)) M›

local instance : IsManifold (𝓡∂ (n + 1)) ∞ M :=
  ‹IsManifold (boundaryModel (n + 1)) ∞ M›

/-- If the fibres of `θ` are totally disconnected, a parameter of a cobordism that is not too long
is one of a morphism of `GMTW.nerve`. -/
theorem exists_morphismParam_eq (hθ : ∀ P, IsTotallyDisconnected (θ ⁻¹' {P})) (hε : 0 < ε)
    (q : CobordismParam θ N ε M) {δ : ℝ} (hδ : δ ≤ 1)
    (hδ' : (q.target.time - q.source.time) * δ ≤ ε) :
    ∃ p : GMTW.MorphismParam θ N δ M,
      p.graph = ((q.source.time, q.target.time), q.cobordism.graph) ∧ p.1.2.2 = q.lift ∧
      ∀ m, p.1.2.1.1 m = unstretch N (q.target.time - q.source.time)
        (q.embedding.1 m - EuclideanSpace.single 0 q.source.time) := by
  have h := sub_pos.2 q.cobordism.time_lt
  have hc : HasCollars q.source.time q.target.time ε (Prod.fst '' q.cobordism.graph) :=
    q.2.2.2.2.2.2
  exact exists_morphismParam q.cobordism (lt_min hε h) (le_min hδ' (mul_le_of_le_one_right h.le hδ))
    (CollaredSanity.mem_graph_iff_of_hasCollars _ (lt_min hε h) (min_le_right _ _)
      (HasCollars.anti hc (min_le_left _ _)) hθ) q.embedding q.lift q.range_eq (mem_boundary_iff q)

/-- The inverse of stretching the time depends continuously on a factor that is never `0`. -/
theorem continuous_unstretch {T : Type} [TopologicalSpace T] {h : T → ℝ} (hh : Continuous h)
    (h₀ : ∀ t, h t ≠ 0) : Continuous fun t ↦ unstretch N (h t) :=
  continuous_clm_apply.2 fun _ ↦ continuous_const.prodMk ((hh.inv₀ h₀).mul continuous_const)

/-- If the fibres of `θ` are totally disconnected, the parameters whose cobordism belongs to an open
set of morphisms of `GMTW.nerve` form an open set. -/
theorem isOpen_setOf_mem_image (hθ : ∀ P, IsTotallyDisconnected (θ ⁻¹' {P})) (hε : 0 < ε)
    {U : Set (GMTW.MorphismSpace θ)} (hU : IsOpen U) : IsOpen {q : CobordismParam θ N ε M |
      Arrow.mk (Hom.cobordism q.cobordism : q.source ⟶ q.target) ∈ morphismArrow '' U} := by
  refine isOpen_iff_mem_nhds.2 fun q₀ hq₀ ↦ ?_
  let T := q₀.target.time - q₀.source.time + 1
  have hT : 0 < T := add_pos (sub_pos.2 q₀.cobordism.time_lt) one_pos
  let V : Set (CobordismParam θ N ε M) := {q | q.target.time - q.source.time < T}
  have hc := continuous_cobordismParam (θ := θ) (N := N) (ε := ε) (M := M)
  have hV : IsOpen V := isOpen_lt (hc.fst.snd.sub hc.fst.fst) continuous_const
  let δ := min (ε / T) 1
  have hδ : 0 < δ := lt_min (div_pos hε hT) one_pos
  choose g hg hg₁ hg₂ using fun q : V ↦ exists_morphismParam_eq hθ hε q.1 (min_le_right (ε / T) 1)
    ((mul_le_mul (show _ < T from q.2).le (min_le_left _ _) hδ.le hT.le).trans
      (mul_div_cancel₀ _ hT.ne').le)
  have hc' := hc.comp (continuous_subtype_val (p := (· ∈ V)))
  let A (q : V) := unstretch N (q.1.target.time - q.1.source.time)
  have hA : Continuous A := continuous_unstretch (hc'.fst.snd.sub hc'.fst.fst) fun q ↦
    (sub_pos.2 q.1.cobordism.time_lt).ne'
  have hs : Continuous fun q : V ↦ -A q (EuclideanSpace.single 0 q.1.source.time) :=
    (hA.clm_apply ((PiLp.continuous_toLp 2 _).comp ((continuous_single 0).comp hc'.fst.fst))).neg
  have h₁ : Continuous fun q ↦ (g q).1.1 :=
    hc'.fst.congr fun q ↦ (congrArg Prod.fst (hg q)).symm
  have h₂ : Continuous fun q ↦ (g q).1.2.1 := continuous_emb_affine hc'.snd.fst hA hs fun q m ↦
    (hg₂ q m).trans ((map_sub (A q) _ _).trans (sub_eq_add_neg _ _))
  have hg' : Continuous g := continuous_induced_rng.2
    (h₁.prodMk (h₂.prodMk (hc'.snd.snd.congr fun q ↦ (hg₁ q).symm)))
  have key (q : V) : morphismArrow (strictMorphism hδ (g q)) = _ := morphismArrow_eq_iff.2 (hg q)
  have hO : IsOpen {q : V | strictMorphism hδ (g q) ∈ U} :=
    hU.preimage ((GMTW.CobordismSanity.continuous_morphismMk θ N ⟨δ, hδ⟩ M).comp hg')
  refine Filter.mem_of_superset
    ((hV.isOpenMap_subtype_val _ hO).mem_nhds ⟨⟨q₀, show _ < T from lt_add_one _⟩, ?_, rfl⟩) ?_
  · obtain ⟨f, hf, hfq⟩ := hq₀
    exact (congrArg (· ∈ U) (injective_morphismArrow ((key _).trans hfq.symm))).mpr hf
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, hq, key q⟩

omit [TopologicalSpace M] [ChartedSpace (BoundaryModel (n + 1)) M]
  [IsManifold (boundaryModel (n + 1)) ∞ M] [CompactSpace M]

/-- If the fibres of `θ` are totally disconnected, an open set of morphisms of `GMTW.nerve` is an
open set of arrows. -/
theorem isOpen_image_morphismArrow (hθ : ∀ P, IsTotallyDisconnected (θ ⁻¹' {P}))
    {U : Set (GMTW.MorphismSpace θ)} (hU : IsOpen U) :
    IsOpen[arrowTopology θ] (morphismArrow '' U) := by
  refine isOpen_arrow_iff.2
    ⟨fun N M _ _ _ _ ↦ ?_, fun N ε hε M _ _ _ _ ↦ isOpen_setOf_mem_image hθ hε hU⟩
  convert isOpen_empty
  refine eq_empty_of_forall_notMem ?_
  rintro q ⟨f, -, hf⟩
  exact (time_lt_morphismArrow f).ne ((congrArg (fun f : Arrow (Obj θ) ↦ f.left.time) hf).trans
    (congrArg (fun f : Arrow (Obj θ) ↦ f.right.time) hf).symm)

/-- **If the fibres of `θ` are totally disconnected, the space of morphisms is that of
`GMTW.nerve`** with the identities of its objects as a summand. So it is for `θ = id` and for
oriented manifolds. -/
theorem isHomeomorph_sumElim (hθ : ∀ P, IsTotallyDisconnected (θ ⁻¹' {P})) :
    @IsHomeomorph _ _ _ (arrowTopology θ) (Sum.elim (objectArrow (θ := θ)) morphismArrow) := by
  let _ := arrowTopology θ
  have h := isOpenEmbedding_objectArrow (θ := θ)
  refine ⟨h.continuous.sumElim continuous_morphismArrow,
    h.isOpenMap.sumElim fun U ↦ isOpen_image_morphismArrow hθ,
    h.injective.sumElim injective_morphismArrow fun o f h ↦ (time_lt_morphismArrow f).ne (h ▸ rfl),
    fun f ↦ ?_⟩
  rcases eq_or_ne f.left.time f.right.time with ht | ht
  · exact ⟨.inl (objectEquiv θ f.left), (congrArg (fun x ↦ Arrow.mk (𝟙 x))
      ((objectEquiv θ).symm_apply_apply f.left)).trans (eq_mk_id f ht).symm⟩
  · obtain ⟨g, hg⟩ := exists_eq_mk_cobordism f ht
    have hg' : collaredLifts θ (Hom.cobordism g : f.left ⟶ f.right) :=
      CollaredSanity.collaredLifts_eq_top hθ ▸ trivial
    let m : GMTW.MorphismSpace θ :=
      ⟨_, isMorphism_of_isCollared (collaredLifts_cobordism_iff.1 hg')⟩
    exact ⟨.inr m, (morphismArrow_eq_iff (f := m).2 rfl).trans hg.symm⟩

end Open

end ComparisonTheorems.CobordismCategory
