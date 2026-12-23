/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Topology.EquivariantMap
import Canon.Topology.OrthonormalFrameBundle
import Canon.Topology.RotationGroup

/-!
# Orientations are reductions of the structure group of the tangent bundle

For a manifold of dimension `n ≥ 1` with a Riemannian metric the orthonormal frames of the tangent
spaces form a principal `O(n)`-bundle.  A reduction of its structure group to `SO(n)` is a principal
`SO(n)`-bundle with an equivariant map over the manifold to the orthonormal frames.  This file
proves that the orientations of the manifold, in the sense of `Manifold.Orientation`, are these
reductions up to isomorphism: this is the definition of an orientation by Davis and Kirk, Section
10.7 with Definition 4.9.

## Main definitions

* `Checks.TangentReduction I M`: the reductions of the structure group from `O(n)` to `SO(n)`.
* `Checks.TangentReduction.Iso`: isomorphism of reductions.

## Main results

* `Checks.exists_bijective_tangentReduction`: the bijection, in which the frames of a reduction are
  positively oriented.
* `Checks.isOrientableB_iff_nonempty_tangentReduction`: the orientable manifolds.
-/

open Module Bundle Topology Filter Manifold
open scoped Manifold

noncomputable section

universe u

namespace Checks

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The orientations of a family of bases of the tangent spaces that is continuous at `x₀` are
constant near `x₀` in the preferred chart at `x₀`. -/
theorem eventually_map_orientation_of_continuousAt {n : ℕ} (hn : finrank ℝ E = n)
    (b : ∀ x : M, Basis (Fin n) ℝ (TangentSpace I x)) {x₀ : M}
    (hb : ∀ i, ContinuousAt (fun x : M => (⟨x, b x i⟩ : TangentBundle I M)) x₀) :
    ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E)) A
          ((b x).reindex (finCongr hn.symm)).orientation =
          ((b x₀).reindex (finCongr hn.symm)).orientation := by
  let e₀ : Basis (Fin n) ℝ E := b x₀
  let f : M → Fin n → E := fun x i => tangentCoordChange I x x₀ x (b x i)
  have hf : ContinuousAt f x₀ := continuousAt_pi.2 fun i =>
    ((FiberBundle.continuousAt_totalSpace (F := E)
      (fun x : M => (⟨x, b x i⟩ : TangentBundle I M)) (x₀ := x₀)).1 (hb i)).2
  have hfx₀ : f x₀ = fun i => e₀ i :=
    funext fun i => tangentCoordChange_self (mem_extChartAt_source x₀)
  have hpos : 0 < e₀.det (f x₀) := by
    rw [hfx₀, e₀.det_self]
    exact zero_lt_one
  have hdet : ∀ᶠ x in 𝓝 x₀, 0 < e₀.det (f x) :=
    ((continuous_basis_det e₀).continuousAt.comp hf).eventually (lt_mem_nhds hpos)
  have hsrc : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  filter_upwards [hsrc, hdet] with x hx hx'
  refine ⟨tangentCoordChangeEquiv hx, fun v => rfl, ?_⟩
  rw [← Basis.orientation_map, eq_comm, Basis.orientation_eq_iff_det_pos]
  have : ((b x₀).reindex (finCongr hn.symm)).det
      (((b x).reindex (finCongr hn.symm)).map (tangentCoordChangeEquiv hx)) = e₀.det (f x) := by
    rw [Basis.det_reindex]
    congr 1
    funext i
    simp only [Function.comp_apply, Basis.map_apply, Basis.reindex_apply, finCongr_symm,
      finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rfl
  rw [this]
  exact hx'

end Frames

section Orthonormal

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A rotated orthonormal basis has the same orientation exactly when the matrix has determinant
one. -/
theorem orientation_rotateBasis_eq_iff {m : ℕ} (hm : n = m)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (b : OrthonormalBasis (Fin n) ℝ V) :
    ((rotateBasis g b).toBasis.reindex (finCongr hm)).orientation =
      (b.toBasis.reindex (finCongr hm)).orientation ↔ g ∈ Matrix.rotationGroup n := by
  subst hm
  have hdet : b.toBasis.det (rotateBasis g b) = (g : Matrix (Fin n) (Fin n) ℝ).det := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext j i
    rw [Matrix.transpose_apply, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, ← frameMatrix_apply, frameMatrix_rotateBasis]
  have hsq : (g : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (g : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 g.2)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact mul_self_eq_one_iff.1 h
  simp only [finCongr_refl, Basis.reindex_refl]
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, OrthonormalBasis.coe_toBasis, hdet]
  constructor
  · intro h
    refine MonoidHom.mem_ker.2 (hsq.resolve_right fun h' => ?_)
    rw [h'] at h
    norm_num at h
  · intro h
    have h' : (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := MonoidHom.mem_ker.1 h
    rw [h']
    exact one_pos

/-- The reflection of the first coordinate of `ℝⁿ`. -/
def firstReflection (n : ℕ) [NeZero n] : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal fun i => if i = 0 then -1 else 1, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    by_cases h : i = 0 <;> simp [h]⟩

/-- Of an orthonormal basis and its image under the reflection of the first vector, one has a given
orientation. -/
theorem orientation_rotateBasis_firstReflection [NeZero n] {m : ℕ} (hm : n = m)
    {w : _root_.Orientation ℝ V (Fin m)} {b : OrthonormalBasis (Fin n) ℝ V}
    (hb : (b.toBasis.reindex (finCongr hm)).orientation ≠ w) :
    ((rotateBasis (firstReflection n) b).toBasis.reindex (finCongr hm)).orientation = w := by
  have hne : ((rotateBasis (firstReflection n) b).toBasis.reindex (finCongr hm)).orientation ≠
      (b.toBasis.reindex (finCongr hm)).orientation := fun h => by
    have h1 : (Matrix.diagonal fun i : Fin n => if i = 0 then (-1 : ℝ) else 1).det = 1 :=
      MonoidHom.mem_ker.1 ((orientation_rotateBasis_eq_iff hm (firstReflection n) b).1 h)
    rw [Matrix.det_diagonal, Finset.prod_ite_eq'] at h1
    norm_num at h1
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b.toBasis
  have hcard : Fintype.card (Fin m) = finrank ℝ V := by
    rw [finrank_eq_card_basis (b.toBasis.reindex (finCongr hm))]
  rcases _root_.Orientation.eq_or_eq_neg _ (b.toBasis.reindex (finCongr hm)).orientation hcard
    with h | h
  · exact absurd h hne
  · rcases _root_.Orientation.eq_or_eq_neg w (b.toBasis.reindex (finCongr hm)).orientation hcard
      with h' | h'
    · exact absurd h'.symm hb
    · rw [h, h']

end Orthonormal

section Reduction

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
  (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : M ↦ TangentSpace I x)]

/-- A reduction of the structure group of the tangent bundle of a Riemannian manifold from `O(n)`
to `SO(n)`: a principal `SO(n)`-bundle `Q` with a continuous map over the manifold to the principal
`O(n)`-bundle of orthonormal frames that is equivariant for `SO(n)`.  Such a map is the same as an
`O(n)`-equivariant map of `Q ×_{SO(n)} O(n)` to the frames. -/
structure TangentReduction where
  /-- The principal `SO(n)`-bundle. -/
  bundle : PrincipalBundleB.{0, u, u} (Matrix.rotationGroup n) M
  /-- The map to the bundle of orthonormal frames. -/
  toFrame : C(bundle.TotalSpace,
    (orthonormalFrameBundle n (fun x : M ↦ TangentSpace I x)).TotalSpace)
  /-- The map is over the manifold. -/
  proj_toFrame : ∀ q,
    (orthonormalFrameBundle n (fun x : M ↦ TangentSpace I x)).proj (toFrame q) = bundle.proj q
  /-- The map is equivariant. -/
  toFrame_smul : ∀ (g : Matrix.rotationGroup n) q,
    toFrame (g • q) = Matrix.rotationGroup.inclusion n g • toFrame q

variable {I M}

/-- The orthonormal frame `p` is positively oriented for the orientation `o`. -/
def IsPositiveFrame (o : Orientation I M)
    (p : OrthonormalFrameB n (fun x : M ↦ TangentSpace I x)) : Prop :=
  (p.basis.toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
    o.toFun p.proj

namespace TangentReduction

variable (R : TangentReduction I M)

/-- A reduction has a frame at every point. -/
theorem exists_frame (x : M) : ∃ (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) (q : _),
    R.bundle.proj q = x ∧ R.toFrame q = .mk x b := by
  obtain ⟨q, rfl⟩ := R.bundle.isPrincipalBundle.surjective x
  obtain ⟨⟨y, b⟩, hp⟩ : ∃ p, R.toFrame q = p := ⟨_, rfl⟩
  have hy : y = R.bundle.proj q :=
    (congrArg OrthonormalFrameB.proj hp).symm.trans (R.proj_toFrame q)
  subst hy
  exact ⟨b, q, rfl, hp⟩

/-- Two frames of a reduction at one point have the same orientation. -/
theorem orientation_eq_of_toFrame_eq {x : M} {b b' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)}
    {q q' : R.bundle.TotalSpace} (h : R.toFrame q = .mk x b) (h' : R.toFrame q' = .mk x b') {m : ℕ}
    (hm : n = m) : (b.toBasis.reindex (finCongr hm)).orientation =
      (b'.toBasis.reindex (finCongr hm)).orientation := by
  have hq : R.bundle.proj q' = R.bundle.proj q := by
    rw [← R.proj_toFrame, ← R.proj_toFrame, h, h']
    rfl
  obtain ⟨g, rfl⟩ := R.bundle.isPrincipalBundle.exists_smul_eq hq
  rw [R.toFrame_smul, h'] at h
  have hb : rotateBasis (g : Matrix.orthogonalGroup (Fin n) ℝ) b' = b :=
    eq_of_heq (TotalSpace.mk.inj h).2
  rw [← hb]
  exact (orientation_rotateBasis_eq_iff hm _ b').2 g.2

/-- Near every point a reduction has a continuous family of frames. -/
theorem exists_continuousAt_frames (x₀ : M) :
    ∃ b : ∀ x : M, OrthonormalBasis (Fin n) ℝ (TangentSpace I x),
      (∀ᶠ x in 𝓝 x₀, ∃ q, R.toFrame q = .mk x (b x)) ∧
      ∀ i, ContinuousAt (fun x : M => (⟨x, b x i⟩ : TangentBundle I M)) x₀ := by
  obtain ⟨e, hx₀, -⟩ := R.bundle.isPrincipalBundle x₀
  have hU : e.baseSet ∈ 𝓝 x₀ := e.open_baseSet.mem_nhds hx₀
  let s : M → R.bundle.TotalSpace := fun x => e.toOpenPartialHomeomorph.symm (x, 1)
  have hs : ∀ x ∈ e.baseSet, R.bundle.proj (s x) = x := fun x hx => e.proj_symm_apply' hx
  have hb : ∀ x, ∃ b : OrthonormalBasis (Fin n) ℝ (TangentSpace I x),
      x ∈ e.baseSet → R.toFrame (s x) = .mk x b := fun x => by
    by_cases hx : x ∈ e.baseSet
    · obtain ⟨⟨y, b⟩, hp⟩ : ∃ p, R.toFrame (s x) = p := ⟨_, rfl⟩
      have hy : y = x := by
        rw [← hs x hx, ← R.proj_toFrame, hp]
        rfl
      subst hy
      exact ⟨b, fun _ => hp⟩
    · obtain ⟨b, -⟩ := R.exists_frame x
      exact ⟨b, fun h => absurd h hx⟩
  choose b hb using hb
  refine ⟨b, Filter.mem_of_superset hU fun x hx => ⟨s x, hb x hx⟩, fun i => ?_⟩
  have hsc : ContinuousAt s x₀ :=
    (e.toOpenPartialHomeomorph.symm.continuousAt (by
      rw [OpenPartialHomeomorph.symm_source]
      exact e.mem_target.2 hx₀)).comp (continuousAt_id.prodMk continuousAt_const)
  refine (((OrthonormalFrameB.continuous_basis_apply i).comp R.toFrame.continuous).continuousAt.comp
    hsc).congr ?_
  filter_upwards [hU] with x hx
  change (⟨(R.toFrame (s x)).proj, (R.toFrame (s x)).basis i⟩ : TangentBundle I M) = ⟨x, b x i⟩
  rw [hb x hx]
  rfl

/-- There is exactly one orientation for which the frames of a reduction are positive. -/
theorem existsUnique_orientation :
    ∃! o : Orientation I M, ∀ q, IsPositiveFrame o (R.toFrame q) := by
  choose b q _ hb using R.exists_frame
  let w : ∀ x : M, _root_.Orientation ℝ (TangentSpace I x)
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := fun x =>
    ((b x).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation
  have hw : ∀ x₀ : M, ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A (w x) = w x₀ := by
    intro x₀
    obtain ⟨c, hc, hcont⟩ := R.exists_continuousAt_frames x₀
    have hcw : ∀ᶠ x in 𝓝 x₀,
        ((c x).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = w x := by
      filter_upwards [hc] with x hx
      obtain ⟨q', hq'⟩ := hx
      exact R.orientation_eq_of_toFrame_eq hq' (hb x) _
    filter_upwards [hcw, eventually_map_orientation_of_continuousAt finrank_euclideanSpace_fin
      (fun x => (c x).toBasis) fun i => by simpa using hcont i] with x hx h
    rw [← hx, ← hcw.self_of_nhds]
    exact h
  refine ⟨⟨w, hw⟩, fun p => ?_, fun o ho => Orientation.ext fun x => ?_⟩
  · obtain ⟨⟨x, c⟩, hp⟩ : ∃ p', R.toFrame p = p' := ⟨_, rfl⟩
    rw [hp]
    exact R.orientation_eq_of_toFrame_eq hp (hb x) _
  · have h := ho (q x)
    rw [hb x] at h
    exact h.symm

end TangentReduction

variable (o : Orientation I M)

/-- Near every point of an oriented Riemannian manifold of positive dimension there is a continuous
family of positively oriented orthonormal frames. -/
theorem exists_positive_frames [NeZero n] (x₀ : M) : ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
    ∃ S : ∀ x : M, OrthonormalBasis (Fin n) ℝ (TangentSpace I x),
      (∀ x, IsPositiveFrame o (.mk x (S x))) ∧
      ∀ i, ContinuousOn (fun x : M => (⟨x, S x i⟩ : TangentBundle I M)) U := by
  classical
  obtain ⟨U₀, hU₀, hx₀, S₀, hS₀⟩ := OrthonormalFrameB.exists_continuousOn_frames (n := n)
    (E := fun x : M ↦ TangentSpace I x) x₀
  let P : M → Prop := fun x =>
    ((S₀ x).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x
  have hP : ∀ y ∈ U₀, ∀ᶠ x in 𝓝 y, (P x ↔ P y) := fun y hy => by
    filter_upwards [o.locally_const y,
      eventually_map_orientation_of_continuousAt finrank_euclideanSpace_fin
        (fun x => (S₀ x).toBasis) fun i => by
          simpa using (hS₀ i).continuousAt (hU₀.mem_nhds hy)] with x hx hx'
    obtain ⟨A, hA, h⟩ := hx
    obtain ⟨A', hA', h'⟩ := hx'
    obtain rfl : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
    simp only [P]
    rw [← h, ← h']
    exact (_root_.Orientation.map _ A).injective.eq_iff.symm
  let S : ∀ x : M, OrthonormalBasis (Fin n) ℝ (TangentSpace I x) := fun x =>
    if P x then S₀ x else rotateBasis (firstReflection n) (S₀ x)
  refine ⟨{x | x ∈ U₀ ∧ (P x ↔ P x₀)}, isOpen_iff_mem_nhds.2 fun y hy => ?_, ⟨hx₀, Iff.rfl⟩, S,
    fun x => ?_, fun i => ?_⟩
  · filter_upwards [hU₀.mem_nhds hy.1, hP y hy.1] with x hx hx'
    exact ⟨hx, hx'.trans hy.2⟩
  · by_cases h : P x
    · simp only [S, if_pos h]
      exact h
    · simp only [S, if_neg h]
      exact orientation_rotateBasis_firstReflection _ h
  · by_cases h : P x₀
    · refine ((hS₀ i).mono fun x hx => hx.1).congr fun x hx => ?_
      simp only [S, if_pos (hx.2.2 h)]
    · refine ((continuousOn_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n))
        (E := fun x : M ↦ TangentSpace I x) (Finset.univ : Finset (Fin n)) (U := U₀)
        (c := fun j _ => (firstReflection n : Matrix (Fin n) (Fin n) ℝ) i j)
        (v := fun j x => S₀ x j) (fun j _ => continuousOn_const) (fun j _ => hS₀ j)).mono
          fun x hx => hx.1).congr fun x hx => ?_
      simp only [S, if_neg (mt hx.2.1 h), rotateBasis_apply]

/-- The action of the rotations on the positively oriented orthonormal frames. -/
@[reducible] def positiveAction : MulAction (Matrix.rotationGroup n)
    {p : OrthonormalFrameB n (fun x : M ↦ TangentSpace I x) // IsPositiveFrame o p} where
  smul g p := ⟨.mk p.1.proj (rotateBasis g.1 p.1.basis),
    ((orientation_rotateBasis_eq_iff finrank_euclideanSpace_fin.symm g.1 p.1.basis).2 g.2).trans
      p.2⟩
  one_smul p := Subtype.ext (congrArg (OrthonormalFrameB.mk p.1.proj) (rotateBasis_one p.1.basis))
  mul_smul g h p := Subtype.ext
    (congrArg (OrthonormalFrameB.mk p.1.proj) (rotateBasis_mul g.1 h.1 p.1.basis))

/-- The local trivialisation of the bundle of positively oriented orthonormal frames given by a
continuous family of them. -/
def positiveTrivialization {U : Set M} (hU : IsOpen U)
    (S : ∀ x : M, OrthonormalBasis (Fin n) ℝ (TangentSpace I x))
    (hpos : ∀ x, IsPositiveFrame o (.mk x (S x)))
    (hS : ∀ i, ContinuousOn (fun x : M => (⟨x, S x i⟩ : TangentBundle I M)) U) :
    Trivialization (Matrix.rotationGroup n)
      (fun p : {p : OrthonormalFrameB n (fun x : M ↦ TangentSpace I x) // IsPositiveFrame o p} =>
        p.1.proj) where
  toFun p := (p.1.proj, ⟨frameMatrix (S p.1.proj) p.1.basis,
    (orientation_rotateBasis_eq_iff finrank_euclideanSpace_fin.symm _ (S p.1.proj)).1 (by
      rw [rotateBasis_frameMatrix]
      exact p.2.trans (hpos p.1.proj).symm)⟩)
  invFun q := ⟨.mk q.1 (rotateBasis q.2.1 (S q.1)),
    ((orientation_rotateBasis_eq_iff finrank_euclideanSpace_fin.symm _ (S q.1)).2 q.2.2).trans
      (hpos q.1)⟩
  source := {p | p.1.proj ∈ U}
  target := U ×ˢ Set.univ
  map_source' p hp := ⟨hp, Set.mem_univ _⟩
  map_target' q hq := hq.1
  left_inv' p hp := Subtype.ext ((OrthonormalFrameB.trivializationOfFrames U hU S hS).left_inv hp)
  right_inv' q hq := Prod.ext rfl (Subtype.ext (frameMatrix_rotateBasis q.2.1 (S q.1)))
  open_source := hU.preimage (OrthonormalFrameB.continuous_proj.comp continuous_subtype_val)
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := by
    have h := (OrthonormalFrameB.trivializationOfFrames U hU S hS).continuousOn_toFun.comp
      (continuous_subtype_val (p := IsPositiveFrame o)).continuousOn fun p hp => hp
    exact (continuous_fst.comp_continuousOn h).prodMk
      (IsInducing.subtypeVal.continuousOn_iff.2 (continuous_snd.comp_continuousOn h))
  continuousOn_invFun := by
    have h := (OrthonormalFrameB.trivializationOfFrames U hU S hS).continuousOn_invFun.comp
      ((continuous_id (X := M)).prodMap
        (continuous_subtype_val (p := (· ∈ Matrix.rotationGroup n)))).continuousOn
      fun q (hq : q ∈ U ×ˢ Set.univ) => ⟨hq.1, Set.mem_univ _⟩
    exact IsInducing.subtypeVal.continuousOn_iff.2 h
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The reduction given by an orientation: the positively oriented orthonormal frames. -/
def positiveReduction [NeZero n] : TangentReduction I M where
  bundle :=
    { TotalSpace :=
        {p : OrthonormalFrameB n (fun x : M ↦ TangentSpace I x) // IsPositiveFrame o p}
      mulAction := positiveAction o
      proj := fun p => p.1.proj
      isPrincipalBundle := by
        let := positiveAction o
        refine IsPrincipalBundle.of_leftChart fun x₀ => ?_
        obtain ⟨U, hU, hx₀, S, hpos, hS⟩ := exists_positive_frames o x₀
        refine ⟨positiveTrivialization o hU S hpos hS, hx₀, fun p hp g => ⟨hp, ?_⟩⟩
        exact Prod.ext rfl
          (Subtype.ext (frameMatrix_rotateBasis_right g.1 (S p.1.proj) p.1.basis)) }
  toFrame := ⟨Subtype.val, continuous_subtype_val⟩
  proj_toFrame _ := rfl
  toFrame_smul _ _ := rfl

/-- Two reductions are the same when an isomorphism of their principal `SO(n)`-bundles respects the
maps to the frames. -/
def TangentReduction.Iso (R R' : TangentReduction I M) : Prop :=
  ∃ Φ : R.bundle.TotalSpace ≃ₜ R'.bundle.TotalSpace,
    (∀ (g : Matrix.rotationGroup n) q, Φ (g • q) = g • Φ q) ∧ ∀ q, R'.toFrame (Φ q) = R.toFrame q

variable {o}

/-- Reductions whose frames are positively oriented for one orientation are the same. -/
theorem TangentReduction.iso_of_isPositiveFrame [NeZero n] {R R' : TangentReduction I M}
    (h : ∀ q, IsPositiveFrame o (R.toFrame q)) (h' : ∀ q, IsPositiveFrame o (R'.toFrame q)) :
    R.Iso R' := by
  let := positiveAction o
  let P := (positiveReduction o).bundle
  have hf : ∀ (T : TangentReduction I M) (hT : ∀ q, IsPositiveFrame o (T.toFrame q))
      (g : Matrix.rotationGroup n) q,
      (⟨T.toFrame (g • q), hT _⟩ : P.TotalSpace) = g • (⟨T.toFrame q, hT q⟩ : P.TotalSpace) :=
    fun T hT g q => Subtype.ext (T.toFrame_smul g q)
  obtain ⟨Φ, -, hΦ, hg⟩ := R.bundle.isPrincipalBundle.exists_homeomorph_of_apply_proj_eq
    R'.bundle.isPrincipalBundle P.isPrincipalBundle
    (⟨fun q => ⟨R.toFrame q, h q⟩, R.toFrame.continuous.subtype_mk h⟩ : C(_, P.TotalSpace))
    (⟨fun q => ⟨R'.toFrame q, h' q⟩, R'.toFrame.continuous.subtype_mk h'⟩ : C(_, P.TotalSpace))
    (hf R h) (hf R' h') (γ := id) R.proj_toFrame R'.proj_toFrame
  exact ⟨Φ, hg, fun q => congrArg Subtype.val (hΦ q)⟩

variable (I M) in
/-- **Orientations are reductions of the structure group of the tangent bundle.**  On a Riemannian
manifold of positive dimension, orientations correspond to the reductions of the structure group of
the tangent bundle from `O(n)` to `SO(n)`, up to isomorphism: to a reduction belongs the orientation
for which its frames are positive. -/
theorem exists_bijective_tangentReduction [NeZero n] :
    ∃ Φ : Quot (TangentReduction.Iso (I := I) (M := M)) → Orientation I M,
      Function.Bijective Φ ∧
        ∀ (R : TangentReduction I M) q, IsPositiveFrame (Φ (Quot.mk _ R)) (R.toFrame q) := by
  choose w hw hw' using fun R : TangentReduction I M => R.existsUnique_orientation
  refine ⟨Quot.lift w fun R R' ⟨Φ, _, hΦ⟩ => hw' R' _ fun q => ?_, ⟨?_, fun o => ?_⟩, hw⟩
  · obtain ⟨q, rfl⟩ := Φ.surjective q
    rw [hΦ]
    exact hw R q
  · rintro ⟨R⟩ ⟨R'⟩ h
    exact Quot.sound (TangentReduction.iso_of_isPositiveFrame (hw R)
      (by rw [show w R = w R' from h]; exact hw R'))
  · exact ⟨Quot.mk _ (positiveReduction o), (hw' (positiveReduction o) o fun q => q.2).symm⟩

variable (I M) in
/-- A Riemannian manifold of positive dimension is orientable exactly when the structure group of
its tangent bundle can be reduced from `O(n)` to `SO(n)`. -/
theorem isOrientableB_iff_nonempty_tangentReduction [NeZero n] :
    IsOrientableB I M ↔ Nonempty (TangentReduction I M) :=
  ⟨fun ⟨o⟩ => ⟨positiveReduction o⟩, fun ⟨R⟩ => ⟨R.existsUnique_orientation.choose⟩⟩

end Reduction

end Checks
