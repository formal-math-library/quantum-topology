/-
Structures for a group with one element on manifolds of dimension one.
-/
import Canon.Lemmas.Bordism.FlatDevelopmentMaps
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Directed lines

On a manifold of dimension one a structure for a group with one element is a choice of a unit vector
at every point, depending continuously on the point: an orientation.  A map respects two such
structures exactly when it carries the chosen vectors to positive multiples of the chosen vectors.

## Main definitions

* `ComplementaryLemmas.LineBordism.lift X x`: the point of the principal bundle over `x`.
* `ComplementaryLemmas.LineBordism.frame X x`, `direction X x`: the frame at `x` and its vector.
* `ComplementaryLemmas.LineBordism.orientation X`: the orientation.
-/

open Bundle Set Function Topology Manifold MulOpposite Module
open scoped ContDiff HnManifold

noncomputable section

namespace ComplementaryLemmas.LineBordism

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ} {H H' : Type*} [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1)) H'} (X : HnManifold.{0} I ρ)
  {X' : HnManifold.{0} I' ρ}

/-- Turning a frame of a line multiplies its vector by a sign. -/
theorem smul_frame_apply {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (b : OrthonormalFrameBundle I M)
    (A : Matrix.orthogonalGroup (Fin 1) ℝ) :
    (b.smul A).frame 0 = (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • b.frame 0 := by
  have h : Matrix.orthogonalGroup.toLinearIsometryEquiv 1 A (EuclideanSpace.single 0 1) =
      (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext i
    rw [Subsingleton.elim i 0]
    exact (FlatFrame.toEuclideanCLM_single_apply _ 0 0).trans (by simp)
  have h' : b.frame 0 = b.frame.repr.symm (EuclideanSpace.single 0 1) :=
    (b.frame.repr_symm_single 0).symm
  rw [h', ← map_smul, ← h]
  exact (OrthonormalBasis.repr_symm_single _ 0).symm

/-- Over every point of the manifold lies exactly one point of the bundle. -/
theorem bijective_proj : Bijective X.hnStructure.bundle.proj := by
  refine ⟨fun p q h ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨e, he, -⟩ := X.hnStructure.bundle.exists_trivialization (X.hnStructure.bundle.proj p)
    have hp : p ∈ e.source := e.mem_source.2 he
    have hq : q ∈ e.source := e.mem_source.2 (h ▸ he)
    exact e.injOn hp hq (Prod.ext ((e.coe_fst hp).trans (h.trans (e.coe_fst hq).symm))
      (Subsingleton.elim _ _))
  · obtain ⟨e, he, -⟩ := X.hnStructure.bundle.exists_trivialization x
    exact ⟨_, e.proj_symm_apply' (x := (1 : G)) he⟩

omit [Subsingleton G] in
/-- The projection of the bundle is continuous. -/
theorem continuous_proj : Continuous X.hnStructure.bundle.proj :=
  continuous_iff_continuousAt.2 fun p ↦ by
    obtain ⟨e, hb, -⟩ := X.hnStructure.bundle.exists_trivialization (X.hnStructure.bundle.proj p)
    exact e.continuousAt_proj (e.mem_source.2 hb)

/-- The point of the bundle over a point of the manifold. -/
def lift (x : X.carrier) : X.hnStructure.bundle.E :=
  (Equiv.ofBijective _ (bijective_proj X)).symm x

@[simp] theorem proj_lift (x : X.carrier) : X.hnStructure.bundle.proj (lift X x) = x :=
  (Equiv.ofBijective _ (bijective_proj X)).apply_symm_apply x

@[simp] theorem lift_proj (p : X.hnStructure.bundle.E) : lift X (X.hnStructure.bundle.proj p) = p :=
  (Equiv.ofBijective _ (bijective_proj X)).symm_apply_apply p

/-- It depends continuously on the point. -/
theorem continuous_lift : Continuous (lift X) := continuous_iff_continuousAt.2 fun x ↦ by
  obtain ⟨e, he, -⟩ := X.hnStructure.bundle.exists_trivialization x
  have h : ContinuousOn (fun y ↦ e.toOpenPartialHomeomorph.symm (y, (1 : G))) e.baseSet :=
    e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ e.mem_target.2 hy
  refine (h.continuousAt (e.open_baseSet.mem_nhds he)).congr ?_
  filter_upwards [e.open_baseSet.mem_nhds he] with y hy
  exact (bijective_proj X).injective ((e.proj_symm_apply' hy).trans (proj_lift X y).symm)

/-- The structure picks one frame at every point. -/
theorem exists_frame (x : X.carrier) : ∃ e : OrthonormalBasis (Fin 1) ℝ (TangentSpace I x),
    X.hnStructure.θ ⟨x, e⟩ = PrincipalBundle.extendGroup.mk ρ (lift X x, 1) := by
  obtain ⟨⟨y, e⟩, he⟩ := X.hnStructure.θ.surjective
    (PrincipalBundle.extendGroup.mk ρ (lift X x, 1))
  obtain rfl : x = y := by
    have h := (X.hnStructure.proj_θ ⟨y, e⟩).symm.trans (congrArg _ he)
    exact (proj_lift X x).symm.trans h.symm
  exact ⟨e, he⟩

/-- The frame which belongs to the structure. -/
def frame (x : X.carrier) : OrthonormalBasis (Fin 1) ℝ (TangentSpace I x) :=
  (exists_frame X x).choose

theorem θ_frame (x : X.carrier) :
    X.hnStructure.θ ⟨x, frame X x⟩ = PrincipalBundle.extendGroup.mk ρ (lift X x, 1) :=
  (exists_frame X x).choose_spec

/-- The unit vector which belongs to the structure. -/
def direction (x : X.carrier) : TangentSpace I x := frame X x 0

theorem direction_ne_zero (x : X.carrier) : direction X x ≠ 0 :=
  (frame X x).toBasis.ne_zero 0

/-- The structure picks the frames continuously. -/
theorem continuous_direction :
    Continuous fun x : X.carrier ↦ (⟨x, direction X x⟩ : TangentBundle I X.carrier) := by
  have h : Continuous fun b : OrthonormalFrameBundle I X.carrier ↦
      (b.proj, fun i ↦ (⟨b.proj, b.frame i⟩ : TangentBundle I X.carrier)) := continuous_induced_dom
  have h' : Continuous fun x : X.carrier ↦ X.hnStructure.θ.symm
      (PrincipalBundle.extendGroup.mk ρ (lift X x, 1)) :=
    X.hnStructure.θ.symm.continuous.comp
      (continuous_quot_mk.comp ((continuous_lift X).prodMk continuous_const))
  refine (((continuous_apply 0).comp (continuous_snd.comp h)).comp h').congr fun x ↦ ?_
  have hx := (X.hnStructure.θ.symm_apply_eq.2 (θ_frame X x).symm)
  exact congrArg (fun b : OrthonormalFrameBundle I X.carrier ↦
    (⟨b.proj, b.frame 0⟩ : TangentBundle I X.carrier)) hx

/-- A frame is the one of the structure, turned by a matrix, exactly if it belongs to the class of
the matrix. -/
theorem θ_eq_iff {x : X.carrier} {e : OrthonormalBasis (Fin 1) ℝ (TangentSpace I x)}
    {p : X.hnStructure.bundle.E} {k : Matrix.orthogonalGroup (Fin 1) ℝ} :
    X.hnStructure.θ ⟨x, e⟩ = PrincipalBundle.extendGroup.mk ρ (p, k) ↔
      X.hnStructure.bundle.proj p = x ∧
        e 0 = (k : Matrix (Fin 1) (Fin 1) ℝ) 0 0 • direction X x := by
  have key : ∀ k' : Matrix.orthogonalGroup (Fin 1) ℝ,
      X.hnStructure.θ ((⟨x, frame X x⟩ : OrthonormalFrameBundle I X.carrier).smul k') =
        PrincipalBundle.extendGroup.mk ρ (lift X x, k') := fun k' ↦ by
    rw [X.hnStructure.θ_smul, θ_frame]
    exact congrArg (fun a ↦ PrincipalBundle.extendGroup.mk ρ (lift X x, a)) (one_mul k')
  constructor
  · intro h
    have hp : X.hnStructure.bundle.proj p = x :=
      (congrArg PrincipalBundle.extendGroup.proj h).symm.trans (X.hnStructure.proj_θ _)
    refine ⟨hp, ?_⟩
    obtain rfl : lift X x = p := by rw [← hp, lift_proj]
    have h' : (⟨x, e⟩ : OrthonormalFrameBundle I X.carrier) =
        ⟨x, ((⟨x, frame X x⟩ : OrthonormalFrameBundle I X.carrier).smul k).frame⟩ :=
      X.hnStructure.θ.injective (h.trans (key k).symm)
    rw [eq_of_heq (OrthonormalFrameBundle.mk.inj h').2]
    exact smul_frame_apply _ k
  · rintro ⟨hp, h⟩
    obtain rfl : lift X x = p := by rw [← hp, lift_proj]
    rw [← key k]
    refine congrArg _ (congrArg (OrthonormalFrameBundle.mk _) (DFunLike.ext _ _ fun i ↦ ?_))
    rw [Subsingleton.elim i 0, h]
    exact (smul_frame_apply ⟨_, frame X _⟩ k).symm

/-- The orientation in which the chosen vectors are positive. -/
def orientation : Manifold.Orientation I X.carrier where
  toFun x := ((frame X x).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation
  locally_const := Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin
    (fun x ↦ (frame X x).toBasis) fun i ↦ (continuous_direction X).congr fun x ↦ by
      rw [Subsingleton.elim i 0, OrthonormalBasis.coe_toBasis]
      rfl

/-- A map preserves these orientations at a point exactly if it carries the chosen vector to a
positive multiple of the chosen vector. -/
theorem preservesAt_iff {f : X.carrier → X'.carrier} {x : X.carrier} :
    (orientation X).PreservesAt (orientation X') f x ↔
      ∃ c : ℝ, 0 < c ∧ mfderiv I I' f x (direction X x) = c • direction X' (f x) := by
  have hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
  have hdet : ∀ v : Fin 1 → TangentSpace I' (f x),
      (frame X' (f x)).toBasis.det v • direction X' (f x) = v 0 := fun v ↦ by
    have hs := (frame X' (f x)).toBasis.sum_toMatrix_smul_self v 0
    rw [Fin.sum_univ_one, OrthonormalBasis.coe_toBasis] at hs
    rw [Basis.det_apply, Matrix.det_fin_one]
    exact hs
  constructor
  · rintro ⟨A, hA, h⟩
    have h' := (reindex_map_orientation_eq_iff hn hn _ (frame X x).toBasis (frame X' (f x)).toBasis
      A).1 h
    refine ⟨_, h', ?_⟩
    rw [hdet, hA, OrthonormalBasis.coe_toBasis]
    rfl
  · rintro ⟨c, hc, h⟩
    refine Orientation.preservesAt_of_basis_det_pos hn hn (frame X x).toBasis
      (frame X' (f x)).toBasis rfl rfl ?_
    have h' := (hdet fun i ↦ mfderiv I I' f x ((frame X x).toBasis i)).trans
      ((congrArg (mfderiv I I' f x) (by rw [OrthonormalBasis.coe_toBasis]; rfl)).trans h)
    rwa [smul_left_injective ℝ (direction_ne_zero X' (f x)) h']

end ComplementaryLemmas.LineBordism
