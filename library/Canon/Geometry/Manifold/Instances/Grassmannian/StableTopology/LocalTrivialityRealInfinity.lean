import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.RealInfinityVectorSpace


open Bundle Topology

noncomputable section

namespace BO

open scoped RealInfinity

variable {n : ℕ}

theorem finiteDimensional (X : BO n) : FiniteDimensional ℝ X.1 :=
  Module.finite_of_rank_eq_nat X.2

attribute [local instance] finiteDimensional

theorem finrank_eq (X : BO n) : Module.finrank ℝ X.1 = n :=
  Module.finrank_eq_of_rank_eq X.2

theorem span_surjective :
    Function.Surjective (StiefelManifold.span (K := ℝ) (V := RealInfinity) (n := n)) := by
  intro Y
  let b := Module.finBasisOfFinrankEq ℝ Y.1 (finrank_eq Y)
  refine ⟨⟨Y.1.subtype ∘ b, b.linearIndependent.map' Y.1.subtype (Submodule.ker_subtype _)⟩,
    Subtype.ext ?_⟩
  show Submodule.span ℝ (Set.range (Y.1.subtype ∘ b)) = Y.1
  rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

def chartEquiv (X : BO n) : X.1 ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((Module.finBasisOfFinrankEq ℝ X.1 (finrank_eq X)).equivFun.trans
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

theorem mem_ker_orthProj_iff (X : BO n) (v : RealInfinity) :
    v ∈ LinearMap.ker (RealInfinity.orthProj X.1 : RealInfinity →ₗ[ℝ] X.1) ↔
      ∀ w ∈ X.1, RealInfinity.form v w = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h w hw
    rw [← RealInfinity.form_orthProj X.1 v hw]
    have h' : (RealInfinity.orthProj X.1 v : RealInfinity) = 0 := by
      rw [show (RealInfinity.orthProj X.1 v) = 0 from h]
      rfl
    rw [h', map_zero, LinearMap.zero_apply]
  · intro h
    apply Subtype.ext
    exact RealInfinity.orthProj_eq_of_forall X.1 v X.1.zero_mem fun w hw ↦ by
      rw [h w hw, Submodule.coe_zero, map_zero, LinearMap.zero_apply]

def chartBase (X : BO n) : Set (BO n) :=
  {Y | Y.1 ⊓ LinearMap.ker (RealInfinity.orthProj X.1 : RealInfinity →ₗ[ℝ] X.1) = ⊥}

theorem span_mem_chartBase_iff (X : BO n) (v : StiefelManifold ℝ RealInfinity n) :
    StiefelManifold.span v ∈ chartBase X ↔
      LinearIndependent ℝ fun i ↦ RealInfinity.orthProj X.1 (v.1 i) := by
  constructor
  · intro h
    rw [Fintype.linearIndependent_iff]
    intro t ht
    have hX : ∑ i, t i • v.1 i ∈
        LinearMap.ker (RealInfinity.orthProj X.1 : RealInfinity →ₗ[ℝ] X.1) := by
      rw [LinearMap.mem_ker]
      simp only [map_sum, map_smul]
      exact ht
    have hmem : ∑ i, t i • v.1 i ∈ (StiefelManifold.span v).1 ⊓
        LinearMap.ker (RealInfinity.orthProj X.1 : RealInfinity →ₗ[ℝ] X.1) :=
      Submodule.mem_inf.2 ⟨Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), hX⟩
    rw [show (StiefelManifold.span v).1 ⊓ _ = ⊥ from h, Submodule.mem_bot] at hmem
    exact (Fintype.linearIndependent_iff.1 v.2) t hmem
  · intro h
    refine eq_bot_iff.2 fun y hy ↦ ?_
    obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
    obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy1
    rw [LinearMap.mem_ker] at hy2
    simp only [map_sum, map_smul] at hy2
    have h0 := (Fintype.linearIndependent_iff.1 h) t hy2
    simp [h0]

theorem isOpen_chartBase (X : BO n) : IsOpen (chartBase X) := by
  refine isOpen_coinduced.2 ?_
  have key : StiefelManifold.span ⁻¹' chartBase X =
      (fun v : StiefelManifold ℝ RealInfinity n ↦
        fun i ↦ chartEquiv X (RealInfinity.orthProj X.1 (v.1 i))) ⁻¹'
        {u | LinearIndependent ℝ u} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [span_mem_chartBase_iff]
    constructor
    · intro h
      exact h.map' (chartEquiv X).toLinearEquiv.toLinearMap (LinearEquiv.ker _)
    · intro h
      exact LinearIndependent.of_comp (chartEquiv X).toLinearEquiv.toLinearMap h
  rw [key]
  exact isOpen_setOfPred_linearIndependent.preimage (continuous_pi fun i ↦
    (chartEquiv X).continuous.comp ((RealInfinity.orthProj X.1).continuous.comp
      ((continuous_apply i).comp continuous_subtype_val)))

theorem bijective_orthProj (X Y : BO n) (hY : Y ∈ chartBase X) :
    Function.Bijective fun y : Y.1 ↦ RealInfinity.orthProj X.1 (y : RealInfinity) := by
  have hinj : Function.Injective fun y : Y.1 ↦ RealInfinity.orthProj X.1 (y : RealInfinity) := by
    intro a b hab
    have h : (a : RealInfinity) - b ∈ Y.1 ⊓
        LinearMap.ker (RealInfinity.orthProj X.1 : RealInfinity →ₗ[ℝ] X.1) :=
      Submodule.mem_inf.2 ⟨Y.1.sub_mem a.2 b.2, by
        rw [LinearMap.mem_ker]
        show RealInfinity.orthProj X.1 ((a : RealInfinity) - b) = 0
        rw [map_sub]
        exact sub_eq_zero.2 hab⟩
    rw [show Y.1 ⊓ _ = ⊥ from hY, Submodule.mem_bot, sub_eq_zero] at h
    exact Subtype.ext h
  refine ⟨hinj, ?_⟩
  let f : Y.1 →ₗ[ℝ] X.1 := (RealInfinity.orthProj X.1 : RealInfinity →ₗ[ℝ] X.1) ∘ₗ Y.1.subtype
  have hdim : Module.finrank ℝ Y.1 = Module.finrank ℝ X.1 := by
    rw [finrank_eq Y, finrank_eq X]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) hdim).1 hinj

theorem mem_chartBase_iff_surjective (X Y : BO n) :
    Y ∈ chartBase X ↔
      Function.Surjective fun y : Y.1 ↦ RealInfinity.orthProj X.1 (y : RealInfinity) := by
  refine ⟨fun h ↦ (bijective_orthProj X Y h).2, fun h ↦ ?_⟩
  let f : Y.1 →ₗ[ℝ] X.1 := (RealInfinity.orthProj X.1 : RealInfinity →ₗ[ℝ] X.1) ∘ₗ Y.1.subtype
  have hdim : Module.finrank ℝ Y.1 = Module.finrank ℝ X.1 := by
    rw [finrank_eq Y, finrank_eq X]
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) hdim).2 h
  refine eq_bot_iff.2 fun y hy ↦ ?_
  obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
  rw [LinearMap.mem_ker] at hy2
  have h0 : f ⟨y, hy1⟩ = f 0 := by
    rw [map_zero]
    exact hy2
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val (hinj h0)

def chartInvFun (X : BO n) (q : BO n × EuclideanSpace ℝ (Fin n)) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) (universalBundle n) :=
  haveI := Classical.propDecidable (q.1 ∈ chartBase X)
  if h : q.1 ∈ chartBase X then
    ⟨q.1, (LinearEquiv.ofBijective
      ((RealInfinity.orthProj X.1 : RealInfinity →ₗ[ℝ] X.1) ∘ₗ q.1.1.subtype)
      (bijective_orthProj X q.1 h)).symm ((chartEquiv X).symm q.2)⟩
  else ⟨q.1, 0⟩

theorem chartInvFun_proj (X : BO n) (q : BO n × EuclideanSpace ℝ (Fin n)) :
    (chartInvFun X q).proj = q.1 := by
  unfold chartInvFun
  split <;> rfl

theorem orthProj_chartInvFun (X : BO n) (q : BO n × EuclideanSpace ℝ (Fin n))
    (h : q.1 ∈ chartBase X) :
    RealInfinity.orthProj X.1 ((chartInvFun X q).2 : RealInfinity) = (chartEquiv X).symm q.2 := by
  unfold chartInvFun
  rw [dif_pos h]
  exact (LinearEquiv.ofBijective
    ((RealInfinity.orthProj X.1 : RealInfinity →ₗ[ℝ] X.1) ∘ₗ q.1.1.subtype)
    (bijective_orthProj X q.1 h)).apply_symm_apply _

theorem chartInvFun_eq_of_mem (X : BO n) (q : BO n × EuclideanSpace ℝ (Fin n))
    (h : q.1 ∈ chartBase X) (y : RealInfinity) (hy : y ∈ q.1.1)
    (hPy : RealInfinity.orthProj X.1 y = (chartEquiv X).symm q.2) :
    ((chartInvFun X q).2 : RealInfinity) = y := by
  have hmem : ((chartInvFun X q).2 : RealInfinity) ∈ q.1.1 := by
    unfold chartInvFun
    rw [dif_pos h]
    exact Subtype.mem _
  have := (bijective_orthProj X q.1 h).1 (a₁ := ⟨_, hmem⟩) (a₂ := ⟨y, hy⟩)
    ((orthProj_chartInvFun X q h).trans hPy.symm)
  exact congrArg Subtype.val this

def frameMatrix (X : BO n) (v : Fin n → RealInfinity) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k i ↦ chartEquiv X (RealInfinity.orthProj X.1 (v i)) k

theorem chartEquiv_sum (X : BO n) (v : Fin n → RealInfinity) (c : Fin n → ℝ) (k : Fin n) :
    chartEquiv X (RealInfinity.orthProj X.1 (∑ i, c i • v i)) k =
      Matrix.mulVec (frameMatrix X v) c k := by
  simp [frameMatrix, Matrix.mulVec, dotProduct, mul_comm]

theorem frameMatrix_det_ne_zero (X : BO n) (v : StiefelManifold ℝ RealInfinity n)
    (h : StiefelManifold.span v ∈ chartBase X) : (frameMatrix X v.1).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hc
  have h0 : chartEquiv X (RealInfinity.orthProj X.1 (∑ i, c i • v.1 i)) = 0 := by
    ext k
    rw [chartEquiv_sum, hMc]
    rfl
  rw [ContinuousLinearEquiv.map_eq_zero_iff] at h0
  simp only [map_sum, map_smul] at h0
  exact funext ((Fintype.linearIndependent_iff.1 ((span_mem_chartBase_iff X v).1 h)) c h0)

theorem chartInvFun_span_eq (X : BO n) (v : StiefelManifold ℝ RealInfinity n)
    (x : EuclideanSpace ℝ (Fin n)) (h : StiefelManifold.span v ∈ chartBase X) :
    ((chartInvFun X (StiefelManifold.span v, x)).2 : RealInfinity) =
      ∑ i, Matrix.mulVec (frameMatrix X v.1)⁻¹ (WithLp.ofLp x) i • v.1 i := by
  apply chartInvFun_eq_of_mem X _ h
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply (chartEquiv X).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    ext k
    rw [chartEquiv_sum, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (frameMatrix_det_ne_zero X v h)),
      Matrix.one_mulVec]

theorem continuousOn_chartInvFun_formula (X : BO n) :
    ContinuousOn (fun p : StiefelManifold ℝ RealInfinity n × EuclideanSpace ℝ (Fin n) ↦
      ∑ i, Matrix.mulVec (frameMatrix X p.1.1)⁻¹ (WithLp.ofLp p.2) i • p.1.1 i)
      {p | StiefelManifold.span p.1 ∈ chartBase X} := by
  have hM : Continuous fun p : StiefelManifold ℝ RealInfinity n × EuclideanSpace ℝ (Fin n) ↦
      frameMatrix X p.1.1 :=
    continuous_matrix fun k i ↦ (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp
      ((chartEquiv X).continuous.comp ((RealInfinity.orthProj X.1).continuous.comp
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))))
  have hΦ : Continuous fun r : Matrix (Fin n) (Fin n) ℝ ×
      (StiefelManifold ℝ RealInfinity n × EuclideanSpace ℝ (Fin n)) ↦
        ∑ i, Matrix.mulVec r.1 (WithLp.ofLp r.2.2) i • r.2.1.1 i :=
    continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp (Continuous.matrix_mulVec
      continuous_fst ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp continuous_snd)))).smul
        ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_fst.comp
          continuous_snd)))
  intro p hp
  have hdet : (frameMatrix X p.1.1).det ≠ 0 := frameMatrix_det_ne_zero X p.1 hp
  have hinv : ContinuousAt (fun q : StiefelManifold ℝ RealInfinity n × EuclideanSpace ℝ (Fin n) ↦
      (frameMatrix X q.1.1)⁻¹) p :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)).comp
      hM.continuousAt
  exact (hΦ.continuousAt.comp (hinv.prodMk continuousAt_id)).continuousWithinAt

theorem continuousOn_chartInvFun_snd (X : BO n) :
    ContinuousOn (fun q ↦ ((chartInvFun X q).2 : RealInfinity)) (chartBase X ×ˢ Set.univ) := by
  refine LocalTriviality.continuousOn_of_isOpenMap (pr := Prod.map StiefelManifold.span id)
    (Grassmannian.isOpenMap_span.prodMap IsOpenMap.id)
    (continuous_coinduced_rng.prodMap continuous_id)
    (span_surjective.prodMap Function.surjective_id)
    ((isOpen_chartBase X).prod isOpen_univ) ?_
  exact ((continuousOn_chartInvFun_formula X).mono fun p hp ↦ hp.1).congr fun p hp ↦
    chartInvFun_span_eq X p.1 p.2 hp.1

def chart (X : BO n) :
    Trivialization (EuclideanSpace ℝ (Fin n))
      (TotalSpace.proj : TotalSpace (EuclideanSpace ℝ (Fin n)) (universalBundle n) → BO n) where
  toFun p := (p.proj, chartEquiv X (RealInfinity.orthProj X.1 (p.2 : RealInfinity)))
  invFun := chartInvFun X
  source := TotalSpace.proj ⁻¹' chartBase X
  target := chartBase X ×ˢ Set.univ
  map_source' _ hp := ⟨hp, trivial⟩
  map_target' q hq := by
    show (chartInvFun X q).proj ∈ chartBase X
    rw [chartInvFun_proj]
    exact hq.1
  left_inv' := by
    rintro ⟨Y, y⟩ hp
    have h : Y ∈ chartBase X := hp
    show chartInvFun X (Y, chartEquiv X (RealInfinity.orthProj X.1 (y : RealInfinity))) = ⟨Y, y⟩
    unfold chartInvFun
    rw [dif_pos h]
    congr 1
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (LinearEquiv.ofBijective
      ((RealInfinity.orthProj X.1 : RealInfinity →ₗ[ℝ] X.1) ∘ₗ Y.1.subtype)
      (bijective_orthProj X Y h)).symm_apply_apply y
  right_inv' := by
    rintro ⟨Y, x⟩ hq
    refine Prod.ext (chartInvFun_proj X _) ?_
    show chartEquiv X (RealInfinity.orthProj X.1 ((chartInvFun X (Y, x)).2 : RealInfinity)) = x
    rw [orthProj_chartInvFun X _ hq.1, ContinuousLinearEquiv.apply_symm_apply]
  open_source := (isOpen_chartBase X).preimage Grassmannian.Tautological.continuous_proj
  open_target := (isOpen_chartBase X).prod isOpen_univ
  continuousOn_toFun := by
    have h : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin n)) (universalBundle n) ↦
        (p.proj, (p.2 : RealInfinity)) := continuous_induced_dom
    exact (Grassmannian.Tautological.continuous_proj.prodMk ((chartEquiv X).continuous.comp
      ((RealInfinity.orthProj X.1).continuous.comp h.snd))).continuousOn
  continuousOn_invFun := by
    have hι : IsInducing fun p : TotalSpace (EuclideanSpace ℝ (Fin n)) (universalBundle n) ↦
        (p.proj, (p.2 : RealInfinity)) := ⟨rfl⟩
    refine hι.continuousOn_iff.2 ?_
    exact (continuousOn_fst.congr fun q _ ↦ chartInvFun_proj X q).prodMk
      (continuousOn_chartInvFun_snd X)
  baseSet := chartBase X
  open_baseSet := isOpen_chartBase X
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

theorem mem_chartBase_self (X : BO n) : X ∈ chartBase X := by
  refine eq_bot_iff.2 fun y hy ↦ ?_
  obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
  rw [LinearMap.mem_ker] at hy2
  have h := RealInfinity.orthProj_of_mem X.1 hy1
  rw [show RealInfinity.orthProj X.1 y = 0 from hy2] at h
  rw [Submodule.mem_bot, ← h]
  rfl

theorem chart_isLinear (X : BO n) : (chart X).IsLinear ℝ where
  linear _ _ :=
    { map_add := fun y z ↦ by
        show chartEquiv X (RealInfinity.orthProj X.1 ((y + z : _) : RealInfinity)) =
          chartEquiv X (RealInfinity.orthProj X.1 (y : RealInfinity)) +
            chartEquiv X (RealInfinity.orthProj X.1 (z : RealInfinity))
        rw [Submodule.coe_add, map_add, map_add]
      map_smul := fun c y ↦ by
        show chartEquiv X (RealInfinity.orthProj X.1 ((c • y : _) : RealInfinity)) =
          c • chartEquiv X (RealInfinity.orthProj X.1 (y : RealInfinity))
        rw [Submodule.coe_smul, map_smul, map_smul] }

end BO

namespace BO.universalBundle

open BO

variable {n : ℕ}

scoped instance fiberBundle :
    FiberBundle (EuclideanSpace ℝ (Fin n)) (Grassmannian.Tautological ℝ RealInfinity n) where
  totalSpaceMk_isInducing' Y := by
    have hι : IsInducing fun p : TotalSpace (EuclideanSpace ℝ (Fin n)) (universalBundle n) ↦
        (p.proj, (p.2 : RealInfinity)) := ⟨rfl⟩
    refine IsInducing.of_comp (continuous_induced_rng.2
      (continuous_const.prodMk continuous_subtype_val)) hι.continuous ?_
    exact isInducing_const_prod.2 IsInducing.subtypeVal
  trivializationAtlas' := Set.range chart
  trivializationAt' := chart
  mem_baseSet_trivializationAt' X := mem_chartBase_self X
  trivialization_mem_atlas' X := ⟨X, rfl⟩

scoped instance vectorBundle :
    VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) (Grassmannian.Tautological ℝ RealInfinity n) where
  trivialization_linear' e he := by
    obtain ⟨X, rfl⟩ := he.out
    exact chart_isLinear X
  continuousOn_coordChange' e e' he he' := by
    obtain ⟨X, rfl⟩ := he.out
    obtain ⟨X', rfl⟩ := he'.out
    have := chart_isLinear X
    have := chart_isLinear X'
    refine continuousOn_clm_apply.2 fun y ↦ ?_
    refine ContinuousOn.congr (f := fun b ↦
      ((chart X') ((chart X).toOpenPartialHomeomorph.symm (b, y))).2) ?_
      fun b hb ↦ Trivialization.coordChangeL_apply' _ _ hb y
    refine continuous_snd.comp_continuousOn ((chart X').continuousOn.comp
      ((chart X).toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuousOn_id.prodMk continuousOn_const)
        fun b (hb : b ∈ (chart X).baseSet ∩ (chart X').baseSet) ↦ ⟨hb.1, trivial⟩)
      fun b (hb : b ∈ (chart X).baseSet ∩ (chart X').baseSet) ↦ ?_)
    exact (chart X').mem_source.2 (by
      rw [(chart X).proj_symm_apply' hb.1]
      exact hb.2)

end BO.universalBundle
