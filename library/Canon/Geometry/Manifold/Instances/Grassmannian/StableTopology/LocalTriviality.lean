import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology


open Bundle Topology

noncomputable section

namespace OrientedGrassmannian

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {n : ℕ}

theorem continuous_proj : Continuous (OrientedGrassmannian.proj (V := V) (n := n)) :=
  continuous_quot_lift _ continuous_coinduced_rng

variable {F : Type*} [TopologicalSpace F]

scoped instance Tautological.fiberBundle [FiberBundle F (Grassmannian.Tautological ℝ V n)] :
    FiberBundle F (Tautological V n) :=
  FiberBundle.pullback (⟨OrientedGrassmannian.proj, continuous_proj⟩ : C(_, _))

scoped instance Tautological.vectorBundle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiberBundle F (Grassmannian.Tautological ℝ V n)]
    [VectorBundle ℝ F (Grassmannian.Tautological ℝ V n)] :
    VectorBundle ℝ F (Tautological V n) :=
  VectorBundle.pullback (𝕜 := ℝ) (f := (⟨OrientedGrassmannian.proj, continuous_proj⟩ : C(_, _)))

end OrientedGrassmannian

namespace Grassmannian

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

theorem frameChange_frameChange (a b : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → V) :
    (fun j => ∑ i, a i j • ∑ l, b l i • v l) = fun j => ∑ l, (b * a) l j • v l := by
  funext j
  simp only [Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem frameChange_one (v : Fin n → V) (j : Fin n) :
    ∑ i, (1 : Matrix (Fin n) (Fin n) ℝ) i j • v i = v j := by
  simp [Matrix.one_apply, ite_smul]

theorem linearIndependent_frameChange (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    {v : Fin n → V} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (fun j => ∑ i, (g : Matrix (Fin n) (Fin n) ℝ) i j • v i) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro t ht
  have h1 : ∀ i, Matrix.mulVec (g : Matrix (Fin n) (Fin n) ℝ) t i = 0 := by
    apply hv
    rw [← ht]
    simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have h3 : t = Matrix.mulVec (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ)
      (Matrix.mulVec (g : Matrix (Fin n) (Fin n) ℝ) t) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  intro j
  rw [h3, funext h1]
  exact congrFun (Matrix.mulVec_zero _) j

theorem span_frameChange (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (v : Fin n → V) :
    Submodule.span ℝ (Set.range fun j => ∑ i, (g : Matrix (Fin n) (Fin n) ℝ) i j • v i) =
      Submodule.span ℝ (Set.range v) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨j, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    have h := congrFun (frameChange_frameChange (↑g⁻¹ : Matrix (Fin n) (Fin n) ℝ)
      (g : Matrix (Fin n) (Fin n) ℝ) v) j
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, frameChange_one] at h
    rw [← h]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_frameChange {v w : Fin n → V} (hw : LinearIndependent ℝ w)
    (h : Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range v)) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) ℝ,
      v = fun j => ∑ i, (g : Matrix (Fin n) (Fin n) ℝ) i j • w i := by
  classical
  have hc : ∀ j, ∃ c : Fin n → ℝ, ∑ i, c i • w i = v j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h ▸ Submodule.subset_span ⟨j, rfl⟩)
  have hd : ∀ j, ∃ d : Fin n → ℝ, ∑ i, d i • v i = w j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h.symm ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose c hc using hc
  choose d hd using hd
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => c j i
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => d j i
  have hvC : v = fun j => ∑ i, C i j • w i := funext fun j => (hc j).symm
  have hwD : w = fun j => ∑ i, D i j • v i := funext fun j => (hd j).symm
  have hCD : C * D = 1 := by
    have hw' : w = fun j => ∑ l, (C * D) l j • w l := by
      conv_lhs => rw [hwD, hvC]
      exact frameChange_frameChange D C w
    ext i j
    have h0 := (Fintype.linearIndependent_iff.1 hw)
      (fun l => (C * D) l j - (1 : Matrix (Fin n) (Fin n) ℝ) l j) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [← congrFun hw' j, frameChange_one w j, sub_self]) i
    exact sub_eq_zero.1 h0
  exact ⟨⟨C, D, hCD, mul_eq_one_comm.1 hCD⟩, hvC⟩

theorem isOpenMap_span [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] :
    IsOpenMap (StiefelManifold.span (K := ℝ) (V := V) (n := n)) := by
  intro U hU
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  refine isOpen_coinduced.2 ?_
  have key : StiefelManifold.span ⁻¹' (StiefelManifold.span '' (Subtype.val ⁻¹' O)) =
      ⋃ g : Matrix.GeneralLinearGroup (Fin n) ℝ,
        (fun w : StiefelManifold ℝ V n =>
          fun j => ∑ i, (g : Matrix (Fin n) (Fin n) ℝ) i j • w.1 i) ⁻¹' O := by
    ext w
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨v, hv, hvw⟩
      obtain ⟨g, hg⟩ := exists_frameChange w.2 (congrArg Subtype.val hvw).symm
      exact ⟨g, hg ▸ hv⟩
    · rintro ⟨g, hg⟩
      exact ⟨⟨_, linearIndependent_frameChange g w.2⟩, hg, Subtype.ext (span_frameChange g w.1)⟩
  rw [key]
  exact isOpen_iUnion fun g => hO.preimage (continuous_pi fun j =>
    continuous_finsetSum _ fun i _ =>
      continuous_const.smul ((continuous_apply i).comp continuous_subtype_val))

end Grassmannian

theorem Grassmannian.isOpen_setOf_inf_orthogonal_eq_bot {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (X : Grassmannian ℝ V n) :
    IsOpen {Y : Grassmannian ℝ V n | Y.1 ⊓ X.1ᗮ = ⊥} := by
  refine isOpen_coinduced.2 ?_
  have key : StiefelManifold.span ⁻¹' {Y : Grassmannian ℝ V n | Y.1 ⊓ X.1ᗮ = ⊥} =
      (fun v : StiefelManifold ℝ V n => fun i => X.1.orthogonalProjectionOnto (v.1 i)) ⁻¹'
        {u | LinearIndependent ℝ u} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [Fintype.linearIndependent_iff]
      intro t ht
      have hX : ∑ i, t i • v.1 i ∈ X.1ᗮ :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.1 (by
          simp only [map_sum, map_smul]
          exact ht)
      have hmem : ∑ i, t i • v.1 i ∈ (StiefelManifold.span v).1 ⊓ X.1ᗮ :=
        Submodule.mem_inf.2 ⟨Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), hX⟩
      rw [h, Submodule.mem_bot] at hmem
      exact (Fintype.linearIndependent_iff.1 v.2) t hmem
    · intro h
      refine eq_bot_iff.2 fun y hy => ?_
      obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
      obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy1
      have h1 := Submodule.orthogonalProjectionOnto_eq_zero_iff.2 hy2
      simp only [map_sum, map_smul] at h1
      have h0 := (Fintype.linearIndependent_iff.1 h) t h1
      simp [h0]
  rw [key]
  exact isOpen_setOfPred_linearIndependent.preimage (continuous_pi fun i =>
    X.1.orthogonalProjectionOnto.continuous.comp ((continuous_apply i).comp continuous_subtype_val))

theorem Grassmannian.bijective_orthogonalProjectionOnto {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (X Y : Grassmannian ℝ V n)
    (hY : Y.1 ⊓ X.1ᗮ = ⊥) :
    Function.Bijective fun y : Y.1 => X.1.orthogonalProjectionOnto (y : V) := by
  have hinj : Function.Injective fun y : Y.1 => X.1.orthogonalProjectionOnto (y : V) := by
    intro a b hab
    have h : (a : V) - b ∈ Y.1 ⊓ X.1ᗮ := Submodule.mem_inf.2 ⟨Y.1.sub_mem a.2 b.2,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.1 (by rw [map_sub]; exact sub_eq_zero.2 hab)⟩
    rw [hY, Submodule.mem_bot, sub_eq_zero] at h
    exact Subtype.ext h
  refine ⟨hinj, ?_⟩
  let f : Y.1 →ₗ[ℝ] X.1 := X.1.orthogonalProjectionOnto.toLinearMap ∘ₗ Y.1.subtype
  have hdim : Module.finrank ℝ Y.1 = Module.finrank ℝ X.1 := by
    rw [Module.finrank_eq_of_rank_eq Y.2, Module.finrank_eq_of_rank_eq X.2]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) hdim).1 hinj

theorem Grassmannian.continuous_orthogonalProjectionOnto_snd {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} {F : Type*}
    (X : Grassmannian ℝ V n) :
    Continuous fun p : TotalSpace F (Grassmannian.Tautological ℝ V n) =>
      X.1.orthogonalProjectionOnto (p.2 : V) := by
  have h : Continuous fun p : TotalSpace F (Grassmannian.Tautological ℝ V n) =>
      (p.proj, (p.2 : V)) := continuous_induced_dom
  exact X.1.orthogonalProjectionOnto.continuous.comp h.snd

theorem Grassmannian.Tautological.continuous_proj {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {m : ℕ} {F : Type*} :
    Continuous (TotalSpace.proj : TotalSpace F (Grassmannian.Tautological ℝ W m) →
      Grassmannian ℝ W m) := by
  have h : Continuous fun p : TotalSpace F (Grassmannian.Tautological ℝ W m) =>
      (p.proj, (p.2 : W)) := continuous_induced_dom
  exact h.fst

theorem LocalTriviality.continuousOn_of_isOpenMap {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {pr : A → B} (hpr : IsOpenMap pr)
    (hc : Continuous pr) (hs : Function.Surjective pr) {S : Set B} (hS : IsOpen S) {f : B → C}
    (hf : ContinuousOn (f ∘ pr) (pr ⁻¹' S)) : ContinuousOn f S := by
  refine (continuousOn_open_iff hS).2 fun W hW => ?_
  have h := (continuousOn_open_iff (hS.preimage hc)).1 hf W hW
  rw [Set.preimage_comp, ← Set.preimage_inter] at h
  have := hpr _ h
  rwa [Set.image_preimage_eq _ hs] at this

namespace Grassmannian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ}

theorem span_surjective :
    Function.Surjective (StiefelManifold.span (K := ℝ) (V := V) (n := n)) := by
  intro Y
  have hY : Module.finrank ℝ Y.1 = n := Module.finrank_eq_of_rank_eq Y.2
  let b := Module.finBasisOfFinrankEq ℝ Y.1 hY
  refine ⟨⟨Y.1.subtype ∘ b, b.linearIndependent.map' Y.1.subtype (Submodule.ker_subtype _)⟩,
    Subtype.ext ?_⟩
  show Submodule.span ℝ (Set.range (Y.1.subtype ∘ b)) = Y.1
  rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem linearIndependent_orthogonalProjectionOnto (X : Grassmannian ℝ V n)
    (v : StiefelManifold ℝ V n) (h : (StiefelManifold.span v).1 ⊓ X.1ᗮ = ⊥) :
    LinearIndependent ℝ fun i => X.1.orthogonalProjectionOnto (v.1 i) := by
  rw [Fintype.linearIndependent_iff]
  intro t ht
  have hX : ∑ i, t i • v.1 i ∈ X.1ᗮ :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.1 (by
      simp only [map_sum, map_smul]
      exact ht)
  have hmem : ∑ i, t i • v.1 i ∈ (StiefelManifold.span v).1 ⊓ X.1ᗮ :=
    Submodule.mem_inf.2 ⟨Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), hX⟩
  rw [h, Submodule.mem_bot] at hmem
  exact (Fintype.linearIndependent_iff.1 v.2) t hmem

namespace Tautological

def chartEquiv (X : Grassmannian ℝ V n) : X.1 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((stdOrthonormalBasis ℝ X.1).reindex (finCongr (Module.finrank_eq_of_rank_eq X.2))).repr

def chartInvFun (X : Grassmannian ℝ V n) (q : Grassmannian ℝ V n × EuclideanSpace ℝ (Fin n)) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) (Tautological ℝ V n) :=
  if h : q.1.1 ⊓ X.1ᗮ = ⊥ then
    ⟨q.1, (LinearEquiv.ofBijective
      ((X.1.orthogonalProjectionOnto : V →L[ℝ] X.1).toLinearMap ∘ₗ q.1.1.subtype)
      (bijective_orthogonalProjectionOnto X q.1 h)).symm ((chartEquiv X).symm q.2)⟩
  else ⟨q.1, 0⟩

theorem chartInvFun_proj (X : Grassmannian ℝ V n)
    (q : Grassmannian ℝ V n × EuclideanSpace ℝ (Fin n)) : (chartInvFun X q).proj = q.1 := by
  unfold chartInvFun
  split <;> rfl

theorem orthogonalProjectionOnto_chartInvFun (X : Grassmannian ℝ V n)
    (q : Grassmannian ℝ V n × EuclideanSpace ℝ (Fin n)) (h : q.1.1 ⊓ X.1ᗮ = ⊥) :
    X.1.orthogonalProjectionOnto ((chartInvFun X q).2 : V) = (chartEquiv X).symm q.2 := by
  unfold chartInvFun
  rw [dif_pos h]
  exact (LinearEquiv.ofBijective
    ((X.1.orthogonalProjectionOnto : V →L[ℝ] X.1).toLinearMap ∘ₗ q.1.1.subtype)
    (bijective_orthogonalProjectionOnto X q.1 h)).apply_symm_apply _

theorem chartInvFun_eq_of_mem (X : Grassmannian ℝ V n)
    (q : Grassmannian ℝ V n × EuclideanSpace ℝ (Fin n)) (h : q.1.1 ⊓ X.1ᗮ = ⊥) (y : V)
    (hy : y ∈ q.1.1) (hPy : X.1.orthogonalProjectionOnto y = (chartEquiv X).symm q.2) :
    ((chartInvFun X q).2 : V) = y := by
  have hmem : ((chartInvFun X q).2 : V) ∈ q.1.1 := by
    unfold chartInvFun
    rw [dif_pos h]
    exact Subtype.mem _
  have := (bijective_orthogonalProjectionOnto X q.1 h).1
    (a₁ := ⟨_, hmem⟩) (a₂ := ⟨y, hy⟩)
    ((orthogonalProjectionOnto_chartInvFun X q h).trans hPy.symm)
  exact congrArg Subtype.val this

def frameMatrix (X : Grassmannian ℝ V n) (v : Fin n → V) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k i => chartEquiv X (X.1.orthogonalProjectionOnto (v i)) k

theorem chartEquiv_sum (X : Grassmannian ℝ V n) (v : Fin n → V) (c : Fin n → ℝ) (k : Fin n) :
    chartEquiv X (X.1.orthogonalProjectionOnto (∑ i, c i • v i)) k =
      Matrix.mulVec (frameMatrix X v) c k := by
  simp [frameMatrix, Matrix.mulVec, dotProduct, mul_comm]

theorem frameMatrix_det_ne_zero (X : Grassmannian ℝ V n) (v : StiefelManifold ℝ V n)
    (h : (StiefelManifold.span v).1 ⊓ X.1ᗮ = ⊥) : (frameMatrix X v.1).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hc
  have h0 : chartEquiv X (X.1.orthogonalProjectionOnto (∑ i, c i • v.1 i)) = 0 := by
    ext k
    rw [chartEquiv_sum, hMc]
    rfl
  rw [LinearIsometryEquiv.map_eq_zero_iff] at h0
  simp only [map_sum, map_smul] at h0
  exact funext ((Fintype.linearIndependent_iff.1
    (linearIndependent_orthogonalProjectionOnto X v h)) c h0)

theorem chartInvFun_span_eq (X : Grassmannian ℝ V n) (v : StiefelManifold ℝ V n)
    (x : EuclideanSpace ℝ (Fin n)) (h : (StiefelManifold.span v).1 ⊓ X.1ᗮ = ⊥) :
    ((chartInvFun X (StiefelManifold.span v, x)).2 : V) =
      ∑ i, Matrix.mulVec (frameMatrix X v.1)⁻¹ (WithLp.ofLp x) i • v.1 i := by
  apply chartInvFun_eq_of_mem X _ h
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply (chartEquiv X).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext k
    rw [chartEquiv_sum, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (frameMatrix_det_ne_zero X v h)),
      Matrix.one_mulVec]

theorem continuousOn_chartInvFun_formula (X : Grassmannian ℝ V n) :
    ContinuousOn (fun p : StiefelManifold ℝ V n × EuclideanSpace ℝ (Fin n) =>
      ∑ i, Matrix.mulVec (frameMatrix X p.1.1)⁻¹ (WithLp.ofLp p.2) i • p.1.1 i)
      {p | (StiefelManifold.span p.1).1 ⊓ X.1ᗮ = ⊥} := by
  have hM : Continuous fun p : StiefelManifold ℝ V n × EuclideanSpace ℝ (Fin n) =>
      frameMatrix X p.1.1 :=
    continuous_matrix fun k i => (continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp
      ((chartEquiv X).continuous.comp (X.1.orthogonalProjectionOnto.continuous.comp
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))))
  have hΦ : Continuous fun r : Matrix (Fin n) (Fin n) ℝ ×
      (StiefelManifold ℝ V n × EuclideanSpace ℝ (Fin n)) =>
        ∑ i, Matrix.mulVec r.1 (WithLp.ofLp r.2.2) i • r.2.1.1 i :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (Continuous.matrix_mulVec
      continuous_fst ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp continuous_snd)))).smul
        ((continuous_apply i).comp (continuous_subtype_val.comp (continuous_fst.comp
          continuous_snd)))
  intro p hp
  have hdet : (frameMatrix X p.1.1).det ≠ 0 := frameMatrix_det_ne_zero X p.1 hp
  have hinv : ContinuousAt (fun q : StiefelManifold ℝ V n × EuclideanSpace ℝ (Fin n) =>
      (frameMatrix X q.1.1)⁻¹) p :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)).comp
      hM.continuousAt
  exact (hΦ.continuousAt.comp (hinv.prodMk continuousAt_id)).continuousWithinAt

theorem continuousOn_chartInvFun_snd (X : Grassmannian ℝ V n) :
    ContinuousOn (fun q => ((chartInvFun X q).2 : V))
      ({Y : Grassmannian ℝ V n | Y.1 ⊓ X.1ᗮ = ⊥} ×ˢ Set.univ) := by
  refine LocalTriviality.continuousOn_of_isOpenMap (pr := Prod.map StiefelManifold.span id)
    (isOpenMap_span.prodMap IsOpenMap.id) (continuous_coinduced_rng.prodMap continuous_id)
    (span_surjective.prodMap Function.surjective_id)
    ((isOpen_setOf_inf_orthogonal_eq_bot X).prod isOpen_univ) ?_
  exact ((continuousOn_chartInvFun_formula X).mono fun p hp => hp.1).congr fun p hp =>
    chartInvFun_span_eq X p.1 p.2 hp.1

def chart (X : Grassmannian ℝ V n) :
    Trivialization (EuclideanSpace ℝ (Fin n))
      (TotalSpace.proj : TotalSpace (EuclideanSpace ℝ (Fin n)) (Tautological ℝ V n) →
        Grassmannian ℝ V n) where
  toFun p := (p.proj, chartEquiv X (X.1.orthogonalProjectionOnto (p.2 : V)))
  invFun := chartInvFun X
  source := TotalSpace.proj ⁻¹' {Y : Grassmannian ℝ V n | Y.1 ⊓ X.1ᗮ = ⊥}
  target := {Y : Grassmannian ℝ V n | Y.1 ⊓ X.1ᗮ = ⊥} ×ˢ Set.univ
  map_source' _ hp := ⟨hp, trivial⟩
  map_target' q hq := by
    show (chartInvFun X q).proj ∈ {Y : Grassmannian ℝ V n | Y.1 ⊓ X.1ᗮ = ⊥}
    rw [chartInvFun_proj]
    exact hq.1
  left_inv' := by
    rintro ⟨Y, y⟩ hp
    have h : Y.1 ⊓ X.1ᗮ = ⊥ := hp
    show chartInvFun X (Y, chartEquiv X (X.1.orthogonalProjectionOnto (y : V))) = ⟨Y, y⟩
    unfold chartInvFun
    rw [dif_pos h]
    congr 1
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact (LinearEquiv.ofBijective
      ((X.1.orthogonalProjectionOnto : V →L[ℝ] X.1).toLinearMap ∘ₗ Y.1.subtype)
      (bijective_orthogonalProjectionOnto X Y h)).symm_apply_apply y
  right_inv' := by
    rintro ⟨Y, x⟩ hq
    refine Prod.ext (chartInvFun_proj X _) ?_
    show chartEquiv X (X.1.orthogonalProjectionOnto ((chartInvFun X (Y, x)).2 : V)) = x
    rw [orthogonalProjectionOnto_chartInvFun X _ hq.1, LinearIsometryEquiv.apply_symm_apply]
  open_source := (isOpen_setOf_inf_orthogonal_eq_bot X).preimage Tautological.continuous_proj
  open_target := (isOpen_setOf_inf_orthogonal_eq_bot X).prod isOpen_univ
  continuousOn_toFun := (Tautological.continuous_proj.prodMk ((chartEquiv X).continuous.comp
    (continuous_orthogonalProjectionOnto_snd X))).continuousOn
  continuousOn_invFun := by
    have hι : IsInducing fun p : TotalSpace (EuclideanSpace ℝ (Fin n)) (Tautological ℝ V n) =>
        (p.proj, (p.2 : V)) := ⟨rfl⟩
    refine hι.continuousOn_iff.2 ?_
    exact (continuousOn_fst.congr fun q _ => chartInvFun_proj X q).prodMk
      (continuousOn_chartInvFun_snd X)
  baseSet := {Y : Grassmannian ℝ V n | Y.1 ⊓ X.1ᗮ = ⊥}
  open_baseSet := isOpen_setOf_inf_orthogonal_eq_bot X
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

scoped instance fiberBundle :
    FiberBundle (EuclideanSpace ℝ (Fin n)) (Tautological ℝ V n) where
  totalSpaceMk_isInducing' Y := by
    have hι : IsInducing fun p : TotalSpace (EuclideanSpace ℝ (Fin n)) (Tautological ℝ V n) =>
        (p.proj, (p.2 : V)) := ⟨rfl⟩
    refine IsInducing.of_comp (continuous_induced_rng.2
      (continuous_const.prodMk continuous_subtype_val)) hι.continuous ?_
    exact isInducing_const_prod.2 IsInducing.subtypeVal
  trivializationAtlas' := Set.range chart
  trivializationAt' := chart
  mem_baseSet_trivializationAt' X := Submodule.inf_orthogonal_eq_bot X.1
  trivialization_mem_atlas' X := ⟨X, rfl⟩

theorem chart_isLinear (X : Grassmannian ℝ V n) : (chart X).IsLinear ℝ where
  linear _ _ :=
    { map_add := fun y z => by
        show chartEquiv X (X.1.orthogonalProjectionOnto ((y + z : _) : V)) =
          chartEquiv X (X.1.orthogonalProjectionOnto (y : V)) +
            chartEquiv X (X.1.orthogonalProjectionOnto (z : V))
        rw [Submodule.coe_add, map_add, map_add]
      map_smul := fun c y => by
        show chartEquiv X (X.1.orthogonalProjectionOnto ((c • y : _) : V)) =
          c • chartEquiv X (X.1.orthogonalProjectionOnto (y : V))
        rw [Submodule.coe_smul, map_smul, map_smul] }

scoped instance vectorBundle :
    VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) (Tautological ℝ V n) where
  trivialization_linear' e he := by
    obtain ⟨X, rfl⟩ := he.out
    exact chart_isLinear X
  continuousOn_coordChange' e e' he he' := by
    obtain ⟨X, rfl⟩ := he.out
    obtain ⟨X', rfl⟩ := he'.out
    have := chart_isLinear X
    have := chart_isLinear X'
    refine continuousOn_clm_apply.2 fun y => ?_
    refine ContinuousOn.congr (f := fun b =>
      ((chart X') ((chart X).toOpenPartialHomeomorph.symm (b, y))).2) ?_
      fun b hb => Trivialization.coordChangeL_apply' _ _ hb y
    refine continuous_snd.comp_continuousOn ((chart X').continuousOn.comp
      ((chart X).toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuousOn_id.prodMk continuousOn_const)
        fun b (hb : b ∈ (chart X).baseSet ∩ (chart X').baseSet) => ⟨hb.1, trivial⟩)
      fun b (hb : b ∈ (chart X).baseSet ∩ (chart X').baseSet) => ?_)
    exact (chart X').mem_source.2 (by
      rw [(chart X).proj_symm_apply' hb.1]
      exact hb.2)

end Tautological

end Grassmannian

namespace LocalTriviality

variable {B : Type*} (F : Type*) (E : B → Type*) [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

theorem thomSpace_isOpenEmbedding_some :
    IsOpenEmbedding (Y := ThomSpace F E) some :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_def.2 fun U hU => ((ThomSpace.isOpen_iff F E U).1 hU).1)
    (Option.some_injective _)
    (fun O hO => (ThomSpace.isOpen_iff F E _).2
      ⟨by
        convert hO using 1
        exact Set.preimage_image_eq O (Option.some_injective _), fun h => by
        obtain ⟨x, -, hx⟩ := h
        exact absurd hx (Option.some_ne_none x)⟩)

theorem thomSpace_discreteTopology [Subsingleton F] [Subsingleton (TotalSpace F E)] :
    DiscreteTopology (ThomSpace F E) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  rw [ThomSpace.isOpen_iff]
  rcases x with _ | y
  · refine ⟨?_, fun _ b => ⟨Set.univ, Filter.univ_mem, Set.univ,
      Set.subsingleton_univ.isCompact, fun _ _ _ => trivial⟩⟩
    convert isOpen_empty using 1
    exact Set.subset_empty_iff.1 fun y h =>
      Option.some_ne_none y (Set.mem_singleton_iff.1 (Set.mem_preimage.1 h))
  · refine ⟨?_, fun h => (Option.some_ne_none y (Set.mem_singleton_iff.1 h).symm).elim⟩
    convert isOpen_univ using 1
    exact Set.eq_univ_of_forall fun z =>
      Set.mem_preimage.2 (Set.mem_singleton_iff.2 (congrArg some (Subsingleton.elim z y)))

theorem thomSpace_not_isOpen_singleton_none [NoncompactSpace F] (b : B) :
    ¬ IsOpen ({none} : Set (ThomSpace F E)) := by
  intro h
  obtain ⟨W, hW, K, hK, hC⟩ := ((ThomSpace.isOpen_iff F E _).1 h).2 (Set.mem_singleton _) b
  refine noncompact_univ F (hK.of_isClosed_subset isClosed_univ fun y _ => ?_)
  have hb : b ∈ (trivializationAt F E b).baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  have h1 := hC ((trivializationAt F E b).toOpenPartialHomeomorph.symm (b, y))
    (fun h => Option.some_ne_none _ (Set.mem_singleton_iff.1 h))
    (by rw [(trivializationAt F E b).proj_symm_apply' hb]; exact mem_of_mem_nhds hW)
  rwa [(trivializationAt F E b).apply_symm_apply' hb] at h1

end LocalTriviality

open LocalTriviality

theorem Grassmannian.subsingleton_totalSpace_zero (V : Type*) [AddCommGroup V] [Module ℝ V]
    (F : Type*) : Subsingleton (TotalSpace F (Grassmannian.Tautological ℝ V 0)) :=
  ⟨fun p q => by
    obtain ⟨a, x⟩ := p
    obtain ⟨b, y⟩ := q
    obtain rfl : a = b := Subtype.ext
      ((Submodule.rank_eq_zero.1 (a.2.trans Nat.cast_zero)).trans
        (Submodule.rank_eq_zero.1 (b.2.trans Nat.cast_zero)).symm)
    rw [@Subsingleton.elim _ (rank_zero_iff.1 (a.2.trans Nat.cast_zero)) x y]⟩

theorem OrientedGrassmannian.subsingleton_totalSpace_zero (V : Type*) [AddCommGroup V]
    [Module ℝ V] (F : Type*) :
    Subsingleton (TotalSpace F (OrientedGrassmannian.Tautological V 0)) :=
  ⟨fun p q => by
    obtain ⟨a, x⟩ := p
    obtain ⟨b, y⟩ := q
    obtain rfl : a = b := by
      induction a using Quot.ind with
      | mk a =>
        induction b using Quot.ind with
        | mk b => exact congrArg _ (Subsingleton.elim a b)
    rw [@Subsingleton.elim _
      (rank_zero_iff.1 ((OrientedGrassmannian.proj a).2.trans Nat.cast_zero)) x y]⟩

theorem BO.nonempty_one : Nonempty (BO 1) :=
  ⟨⟨ℝ ∙ RealInfinity.unitVector 0, by
    rw [← Module.finrank_eq_rank, finrank_span_singleton (Finsupp.single_ne_zero.2 one_ne_zero)]⟩⟩

theorem OrientedGrassmannian.nonempty_one : Nonempty (OrientedGrassmannian RealInfinity 1) :=
  ⟨Quot.mk _ ⟨fun _ => RealInfinity.unitVector 0,
    linearIndependent_unique_iff.2 (Finsupp.single_ne_zero.2 one_ne_zero)⟩⟩
