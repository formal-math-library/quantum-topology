/-
The structure which an oriented manifold of dimension one carries.
-/
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Direction
import Canon.Lemmas.Manifold.InducedMetric
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The structure of an oriented line

A compact oriented manifold of dimension one, possibly with boundary, carries a structure for every
group with one element whose chosen vectors are positive: a Riemannian metric comes from an
embedding in a vector space, and the vectors are those of a positive vector field, divided by their
length.

## Main definitions

* `ComplementaryLemmas.LineBordism.unitFrames`: for a field of unit vectors the frames are the points with
  a sign.
* `ComplementaryLemmas.LineBordism.unitStructure`: the structure given by a field of unit vectors.

## Main results

* `ComplementaryLemmas.LineBordism.exists_structure`: every orientation comes from a structure.
-/

open Bundle Set Function Topology Manifold MulOpposite Module
open scoped ContDiff HnManifold

noncomputable section

namespace ComplementaryLemmas.LineBordism

section Basis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v w : V}

/-- A unit vector of a line, as an orthonormal basis. -/
def unitBasis (hv : ‖v‖ = 1) (h : ∀ w : V, ∃ c : ℝ, c • v = w) : OrthonormalBasis (Fin 1) ℝ V :=
  .mk (v := fun _ ↦ v) ⟨fun _ ↦ hv, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩ fun w _ ↦ by
    obtain ⟨c, rfl⟩ := h w
    rw [range_const]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)

@[simp] theorem unitBasis_apply (hv : ‖v‖ = 1) (h : ∀ w : V, ∃ c : ℝ, c • v = w) (i : Fin 1) :
    unitBasis hv h i = v :=
  congrFun (OrthonormalBasis.coe_mk _ _) i

/-- A vector of a line is given by its product with a unit vector. -/
theorem inner_smul_eq (hv : ‖v‖ = 1) (h : ∀ w : V, ∃ c : ℝ, c • v = w) (w : V) :
    inner ℝ v w • v = w := by
  obtain ⟨c, rfl⟩ := h w
  rw [inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]

/-- Unit vectors of a line differ by a sign. -/
theorem inner_mul_self (hv : ‖v‖ = 1) (h : ∀ w : V, ∃ c : ℝ, c • v = w) (hw : ‖w‖ = 1) :
    inner ℝ v w * inner ℝ v w = 1 := by
  have h' := congrArg norm (inner_smul_eq hv h w)
  rw [norm_smul, hv, hw, mul_one] at h'
  rw [← abs_mul_abs_self, ← Real.norm_eq_abs, h', one_mul]

/-- A number with square one, as an orthogonal matrix. -/
def signMatrix (c : ℝ) (hc : c * c = 1) : Matrix.orthogonalGroup (Fin 1) ℝ :=
  ⟨Matrix.of fun _ _ ↦ c, (Matrix.mem_orthogonalGroup_iff (Fin 1) ℝ).2 (by
    ext i j
    rw [Subsingleton.elim i j]
    simp [Matrix.mul_apply, hc])⟩

/-- The entry of an orthogonal matrix of size one is a sign. -/
theorem mul_self_entry (k : Matrix.orthogonalGroup (Fin 1) ℝ) :
    (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 1) ℝ).1 k.2) 0) 0
  simpa [Matrix.mul_apply] using h

/-- The entries of orthogonal matrices of size one are multiplied. -/
theorem mul_entry (k k' : Matrix.orthogonalGroup (Fin 1) ℝ) :
    ((k * k' : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
      (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (k' : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
  simp [Matrix.mul_apply]

/-- An orthogonal matrix of size one is given by its entry. -/
theorem ext_entry {k k' : Matrix.orthogonalGroup (Fin 1) ℝ}
    (h : (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (k' : Matrix (Fin 1) (Fin 1) ℝ) 0 0) : k = k' :=
  Subtype.ext (Matrix.ext fun i j ↦ by rwa [Subsingleton.elim i 0, Subsingleton.elim j 0])

end Basis

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Frames

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) (fun x : M ↦ TangentSpace I x)]
  {v : (x : M) → TangentSpace I x}

omit [IsManifold I ∞ M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) (fun x : M ↦ TangentSpace I x)] in
/-- A unit vector spans the tangent line. -/
theorem exists_smul_eq (hv : ∀ x, ‖v x‖ = 1) (x : M) (w : TangentSpace I x) :
    ∃ c : ℝ, c • v x = w :=
  exists_smul_eq_of_finrank_eq_one (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
    (show v x ≠ 0 from norm_ne_zero_iff.1 ((hv x).symm ▸ one_ne_zero)) w

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) (fun x : M ↦ TangentSpace I x)] in
/-- The multiples of a continuous vector field depend continuously on the point and the factor. -/
theorem continuous_smul (hc : Continuous fun x : M ↦ (⟨x, v x⟩ : TangentBundle I M)) :
    Continuous fun p : M × ℝ ↦ (⟨p.1, p.2 • v p.1⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun ⟨x, c⟩ ↦
    (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuous_fst.continuousAt, ?_⟩
  have hv := ((FiberBundle.continuousAt_totalSpace _ _).1 (hc.continuousAt (x := x))).2
  refine ContinuousAt.congr (f := fun p : M × ℝ ↦ p.2 • (trivializationAt (EuclideanSpace ℝ (Fin 1))
    (TangentSpace I) x ⟨p.1, v p.1⟩).2) (continuous_snd.continuousAt.smul
      (ContinuousAt.comp (f := Prod.fst) (x := (x, c)) hv continuous_fst.continuousAt)) ?_
  filter_upwards [continuous_fst.continuousAt.eventually ((trivializationAt
    (EuclideanSpace ℝ (Fin 1)) (TangentSpace I) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x))] with p hp
  exact ((trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace I) x).linear ℝ hp).map_smul
    p.2 (v p.1) |>.symm

/-- The frame of a unit vector. -/
def unitFrame (hv : ∀ x, ‖v x‖ = 1) (x : M) : OrthonormalFrameBundle I M :=
  ⟨x, unitBasis (hv x) (exists_smul_eq hv x)⟩

omit [IsManifold I ∞ M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) (fun x : M ↦ TangentSpace I x)] in
/-- The vector of that frame, turned by a matrix. -/
theorem unitFrame_smul_apply (hv : ∀ x, ‖v x‖ = 1) (x : M)
    (k : Matrix.orthogonalGroup (Fin 1) ℝ) :
    ((unitFrame hv x).smul k).frame 0 = (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • v x :=
  (smul_frame_apply (unitFrame hv x) k).trans
    (congrArg (fun w : TangentSpace I x ↦ (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • w)
      (unitBasis_apply (hv x) (exists_smul_eq hv x) 0))

/-- For a field of unit vectors the frames are the pairs of a point and a sign. -/
def unitFrames (hv : ∀ x, ‖v x‖ = 1)
    (hc : Continuous fun x : M ↦ (⟨x, v x⟩ : TangentBundle I M)) :
    OrthonormalFrameBundle I M ≃ₜ M × Matrix.orthogonalGroup (Fin 1) ℝ where
  toFun b := (b.proj, signMatrix (inner ℝ (v b.proj) (b.frame 0))
    (inner_mul_self (hv b.proj) (exists_smul_eq hv b.proj) (b.frame.norm_eq_one 0)))
  invFun p := (unitFrame hv p.1).smul p.2
  left_inv b := congrArg (OrthonormalFrameBundle.mk b.proj) (DFunLike.ext _ _ fun i ↦ by
    rw [Subsingleton.elim i 0]
    exact (unitFrame_smul_apply hv b.proj _).trans
      (inner_smul_eq (hv b.proj) (exists_smul_eq hv b.proj) (b.frame 0)))
  right_inv p := Prod.ext rfl (ext_entry (by
    change inner ℝ (v p.1) (((unitFrame hv p.1).smul p.2).frame 0) = _
    rw [unitFrame_smul_apply, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]))
  continuous_toFun := by
    have h : Continuous fun b : OrthonormalFrameBundle I M ↦
        (b.proj, fun i ↦ (⟨b.proj, b.frame i⟩ : TangentBundle I M)) := continuous_induced_dom
    have h1 := continuous_fst.comp h
    refine h1.prodMk (Continuous.subtype_mk (continuous_matrix fun _ _ ↦ ?_) _)
    exact (hc.comp h1).inner_bundle ((continuous_apply 0).comp (continuous_snd.comp h))
  continuous_invFun := by
    refine continuous_induced_rng.2 (continuous_fst.prodMk (continuous_pi fun i ↦ ?_))
    refine ((continuous_smul hc).comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).matrix_elem 0 0))).congr fun p ↦ ?_
    rw [Subsingleton.elim i 0]
    exact congrArg (fun w ↦ (⟨p.1, w⟩ : TangentBundle I M)) (unitFrame_smul_apply hv p.1 p.2).symm

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]

/-- The structure given by a field of unit vectors. -/
def unitStructure (hv : ∀ x, ‖v x‖ = 1)
    (hc : Continuous fun x : M ↦ (⟨x, v x⟩ : TangentBundle I M))
    (ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ) : HnStructure.{0} I M ρ :=
  haveI : ContinuousMul G := ⟨continuous_of_const fun _ _ ↦ Subsingleton.elim _ _⟩
  { bundle := PrincipalBundle.trivial M G
    θ := (unitFrames hv hc).trans (PrincipalBundle.trivialExtendGroupHomeomorph ρ).symm
    proj_θ := fun _ ↦ rfl
    θ_smul := fun b A ↦ congrArg (PrincipalBundle.trivialExtendGroupHomeomorph ρ).symm
      (show unitFrames hv hc (b.smul A) = ((unitFrames hv hc b).1, (unitFrames hv hc b).2 * A) from
        Prod.ext rfl (ext_entry (by
          rw [mul_entry]
          change inner ℝ (v b.proj) ((b.smul A).frame 0) = inner ℝ (v b.proj) (b.frame 0) * _
          rw [smul_frame_apply]
          exact (inner_smul_right _ _ _).trans (mul_comm _ _)))) }

/-- Its chosen vectors are those of the field. -/
theorem direction_unitStructure
    [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin 1)) (fun x : M ↦ TangentSpace I x)]
    (hv : ∀ x, ‖v x‖ = 1) (hc : Continuous fun x : M ↦ (⟨x, v x⟩ : TangentBundle I M))
    (ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ) (x : M) :
    direction { carrier := M, hnStructure := unitStructure hv hc ρ } x = v x := by
  have : ContinuousMul G := ⟨continuous_of_const fun _ _ ↦ Subsingleton.elim _ _⟩
  let X : HnManifold.{0} I ρ := { carrier := M, hnStructure := unitStructure hv hc ρ }
  have h1 : unitFrames hv hc (unitFrame hv x) = (x, 1) := Prod.ext rfl (ext_entry (by
    change inner ℝ (v x) ((unitBasis (hv x) (exists_smul_eq hv x)) 0) = _
    rw [unitBasis_apply, real_inner_self_eq_norm_sq, hv, one_pow]
    rfl))
  have h2 : X.hnStructure.θ ⟨x, (unitFrame hv x).frame⟩ =
      PrincipalBundle.extendGroup.mk (P := PrincipalBundle.trivial M G) ρ ((x, 1), 1) :=
    congrArg (PrincipalBundle.trivialExtendGroupHomeomorph ρ).symm h1
  have h3 := ((θ_eq_iff X).1 h2).2
  rw [OneMemClass.coe_one, Matrix.one_apply_eq, one_smul] at h3
  exact h3.symm.trans (unitBasis_apply (hv x) (exists_smul_eq hv x) 0)

end Frames

/-- Positive multiples of a vector of a line have the same orientation. -/
theorem orientation_eq_of_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ} (h : m = 1)
    (b b' : Basis (Fin 1) ℝ V) {c : ℝ} (hc : 0 < c) (hb : b' 0 = c • b 0) :
    (b.reindex (finCongr h.symm)).orientation = (b'.reindex (finCongr h.symm)).orientation := by
  subst h
  rw [finCongr_refl, Basis.reindex_refl, Basis.reindex_refl, Basis.orientation_eq_iff_det_pos,
    Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply, hb]
  simpa using hc

omit [IsManifold I ∞ M] in
/-- Orientations with the same values are equal. -/
theorem orientation_ext [IsManifold I 1 M] {o o' : Manifold.Orientation I M}
    (h : ∀ x, o.toFun x = o'.toFun x) : o = o' := by
  obtain ⟨r, hr⟩ := o
  obtain ⟨r', hr'⟩ := o'
  obtain rfl : r = r' := funext h
  rfl

/-- A compact oriented manifold of dimension one carries a structure whose chosen vectors are
positive. -/
theorem exists_structure [T2Space M] [CompactSpace M] (o : Manifold.Orientation I M) {G : Type}
    [Group G] [TopologicalSpace G] [Subsingleton G] (ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ) :
    ∃ (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace I x))
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1)) (fun x : M ↦ TangentSpace I x))
      (S : HnStructure.{0} I M ρ), orientation { carrier := M, hnStructure := S } = o := by
  obtain ⟨N, f, hf, -, hi⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨g, -⟩ := exists_inducedMetric (β := innerSL ℝ) (fun v w ↦ real_inner_comm w v)
    (fun v hv ↦ real_inner_self_pos.2 hv) hf hi
  obtain ⟨v, hv, hpos⟩ := o.exists_contMDiff_positive_vectorField
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
  let rb : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have h1 : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin 1))
    (fun x : M ↦ TangentSpace I x) := ⟨⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩⟩
  have h2 : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
    (fun x : M ↦ TangentSpace I x) := ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  have hv0 : ∀ x, v x ≠ 0 := fun x ↦ by
    obtain ⟨b, hb, -⟩ := hpos x
    exact hb ▸ b.ne_zero 0
  have hu : ∀ x, ‖‖v x‖⁻¹ • v x‖ = 1 := fun x ↦ norm_smul_inv_norm (𝕜 := ℝ) (hv0 x)
  have hc : Continuous fun x : M ↦ (⟨x, ‖v x‖⁻¹ • v x⟩ : TangentBundle I M) := by
    refine (continuous_smul hv.continuous).comp (continuous_id.prodMk (.inv₀ ?_ fun x ↦
      norm_ne_zero_iff.2 (hv0 x)))
    exact (Real.continuous_sqrt.comp (hv.continuous.inner_bundle hv.continuous)).congr fun x ↦
      (norm_eq_sqrt_real_inner (v x)).symm
  refine ⟨rb, h1, h2, unitStructure hu hc ρ, ?_⟩
  refine orientation_ext fun x ↦ ?_
  obtain ⟨b, hb, hbo⟩ := hpos x
  refine Eq.trans ?_ hbo.symm
  refine (orientation_eq_of_smul (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) b _
    (inv_pos.2 (norm_pos_iff.2 (hv0 x))) ?_).symm
  rw [OrthonormalBasis.coe_toBasis, hb]
  exact direction_unitStructure hu hc ρ x

end ComplementaryLemmas.LineBordism
