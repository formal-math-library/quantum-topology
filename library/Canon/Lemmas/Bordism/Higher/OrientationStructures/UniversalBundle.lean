/-
The orientation of the universal bundle of the rotation group.
-/
import Canon.Lemmas.Bordism.Higher.OrientationStructures.OrientedFrames
import Canon.Lemmas.Checks.FrameBundle.Isometry
import Canon.Lemmas.FusionFieldTheory.Closed.PositiveFrames
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Manifold.Orientation.Euclidean

/-!
# The orientation of the universal bundle of the rotation group

The bundle of a classifying pair of `SO(n)` is oriented by the frames of the pair, and the space of
its oriented frames has trivial homotopy groups.

## Main definitions and results

* `HigherBord.euclideanOrientation n`: the standard orientation of `ℝⁿ`.
* `HigherBord.exists_universalOrientation`: the orientation of the universal bundle.
-/

open Bundle Module Set Topology

noncomputable section

namespace HigherBord

variable {n : ℕ}

/-- The orientation of `ℝⁿ` for which the standard basis is positive. -/
def euclideanOrientation (n : ℕ) : Orientation ℝ (EuclideanSpace ℝ (Fin n))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
  (Manifold.Orientation.euclidean n).toFun 0

/-- An isomorphism with `ℝⁿ` has the orientation of an orthonormal basis exactly when the matrix of
its coordinates in that basis has positive determinant. -/
theorem congr_eq_congr_repr_symm_iff {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (c : OrthonormalBasis (Fin n) ℝ W) (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] W)
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    Orientation.congr T o₀ = Orientation.congr c.repr.symm.toLinearEquiv o₀ ↔
      0 < (Matrix.of fun i j => inner ℝ (c j) (T (EuclideanSpace.single i 1)) :
        Matrix (Fin n) (Fin n) ℝ).det := by
  let A := T.trans c.repr.toLinearEquiv
  have h1 : Orientation.congr T o₀ = Orientation.congr c.repr.symm.toLinearEquiv o₀ ↔
      0 < LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
    rw [← Orientation.map_eq_iff_det_pos o₀ A (Fintype.card_fin _), ← Orientation.congr_self,
      Orientation.congr_trans_apply]
    have h2 : c.repr.symm.toLinearEquiv = c.repr.toLinearEquiv.symm := rfl
    rw [h2, ← Orientation.congr_symm, Equiv.eq_symm_apply]
  rw [h1, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    ← Matrix.det_transpose]
  refine iff_of_eq (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => 0 < M.det) ?_)
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  exact c.repr_apply_apply _ _

variable {X Q : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q] {pr : Q → X}
  {φ : Q → OrthonormalFrameB n E}

/-- The frames of a classifying pair of the rotation group orient its bundle. -/
theorem exists_orientation_eq_congr (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    ∃ u : ∀ x, Orientation ℝ (E x) (Fin (finrank ℝ (E x))),
      ∀ q x (b : OrthonormalBasis (Fin n) ℝ (E x)), φ q = OrthonormalFrameB.mk x b →
        Orientation.congr b.repr.symm.toLinearEquiv o₀ = u x := by
  obtain ⟨hpr, -, -, hφpr, hφg⟩ := hφ
  choose s hs using hpr.surjective
  choose c hc using fun x => Checks.FrameBundle.exists_eq_mk (φ (s x)) ((hφpr _).trans (hs x))
  refine ⟨fun x => Orientation.congr (c x).repr.symm.toLinearEquiv o₀, fun q x b hq => ?_⟩
  have hx : pr q = x := by
    rw [← hφpr, hq]
    rfl
  obtain ⟨g, hg⟩ := hpr.exists_smul_eq ((hs x).trans hx.symm)
  have hb : rotateBasis (g : Matrix.orthogonalGroup (Fin n) ℝ) (c x) = b := by
    have h1 := (congrArg φ hg).symm.trans ((hφg g (s x)).trans (congrArg _ (hc x)))
    exact eq_of_heq (TotalSpace.mk.inj (h1.symm.trans hq)).2
  rw [congr_eq_congr_repr_symm_iff]
  have hM : (Matrix.of fun i j => inner ℝ (c x j) (b.repr.symm.toLinearEquiv
      (EuclideanSpace.single i 1)) : Matrix (Fin n) (Fin n) ℝ) = g.1.1 := by
    ext i j
    have h1 : b.repr.symm.toLinearEquiv (EuclideanSpace.single i 1) = b i := b.repr_symm_single i
    rw [Matrix.of_apply, h1, ← hb, rotateBasis_apply]
    exact (c x).orthonormal.inner_right_fintype _ j
  rw [hM]
  have : g.1.1.det = 1 := MonoidHom.mem_ker.1 g.2
  rw [this]
  exact one_pos

/-- The frames of a classifying pair are continuous oriented frames of its bundle. -/
theorem hasOrientedFrames_of_isClassifyingReduction
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    {u : ∀ x, Orientation ℝ (E x) (Fin (finrank ℝ (E x)))}
    (hu : ∀ q x (b : OrthonormalBasis (Fin n) ℝ (E x)), φ q = OrthonormalFrameB.mk x b →
      Orientation.congr b.repr.symm.toLinearEquiv o₀ = u x) :
    HasOrientedFrames (EuclideanSpace ℝ (Fin n)) o₀ u := by
  obtain ⟨hpr, -, hφc, hφpr, hφg⟩ := hφ
  refine HasOrientedFrames.of_local fun x₀ => ?_
  obtain ⟨e, hx₀, -⟩ := hpr x₀
  choose s₀ hs₀ using hpr.surjective
  classical
  let s : X → Q := fun x => if x ∈ e.baseSet then e.toOpenPartialHomeomorph.symm (x, 1) else s₀ x
  have hs : ∀ x, pr (s x) = x := fun x => by
    simp only [s]
    split_ifs with hx
    exacts [e.proj_symm_apply' hx, hs₀ x]
  have hsc : ContinuousOn s e.baseSet :=
    (e.toOpenPartialHomeomorph.symm.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx => e.mem_target.2 hx).congr fun x hx => if_pos hx
  choose b hb using fun x => Checks.FrameBundle.exists_eq_mk (φ (s x)) ((hφpr _).trans (hs x))
  refine ⟨e.baseSet, fun x => (b x).repr.symm.toLinearEquiv, e.open_baseSet, hx₀,
    fun x _ => hu _ _ _ (hb x), fun v => ?_⟩
  refine (continuousOn_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
    (Finset.univ : Finset (Fin n)) (U := e.baseSet) (c := fun i _ => v i) (v := fun i x => b x i)
    (fun i _ => continuousOn_const) fun i _ => ?_).congr fun x _ => congrArg (TotalSpace.mk x) ?_
  · refine ((OrthonormalFrameB.continuous_basis_apply i).comp_continuousOn
      (hφc.comp_continuousOn hsc)).congr fun x _ => ?_
    change _ = (⟨OrthonormalFrameB.proj (φ (s x)), OrthonormalFrameB.basis (φ (s x)) i⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E)
    rw [hb x]
    rfl
  · exact ((b x).sum_repr_symm v).symm

open FusionFieldTheory in
/-- The oriented frames of the bundle of a classifying pair are its positive frames. -/
theorem nonempty_homeomorph_positiveFrame [NeZero n]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    {o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))}
    {u : ∀ x, Orientation ℝ (E x) (Fin (finrank ℝ (E x)))}
    (hu : ∀ q x (b : OrthonormalBasis (Fin n) ℝ (E x)), φ q = OrthonormalFrameB.mk x b →
      Orientation.congr b.repr.symm.toLinearEquiv o₀ = u x) :
    Nonempty (OrientedFrame (EuclideanSpace ℝ (Fin n)) o₀ u ≃ₜ PositiveFrame φ) := by
  have h1 : ∀ T : OrientedFrame (EuclideanSpace ℝ (Fin n)) o₀ u, ∃ y : PositiveFrame φ,
      (∀ i, (⟨y.proj, y.vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨T.proj, T.equiv (EuclideanSpace.single i 1)⟩) ∧ ∀ v : EuclideanSpace ℝ (Fin n),
        (⟨y.proj, ∑ i, v i • y.vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨T.proj, T.equiv v⟩ := fun T => by
    obtain ⟨q, hq⟩ := hφ.1.surjective T.proj
    obtain ⟨b, hb⟩ := Checks.FrameBundle.exists_eq_mk (φ q) ((hφ.2.2.2.1 q).trans hq)
    refine ⟨⟨T.proj, fun i => T.equiv (EuclideanSpace.single i 1), q, _,
      (congr_eq_congr_repr_symm_iff b T.equiv o₀).1 (T.congr_eq.trans (hu q _ b hb).symm),
      fun i => ?_⟩, fun i => rfl, fun v => congrArg (TotalSpace.mk T.proj) ?_⟩
    · rw [hb]
      exact congrArg (TotalSpace.mk T.proj) (b.sum_repr' _).symm
    · conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v, map_sum]
      simp
  have h2 : ∀ y : PositiveFrame φ, ∃ T : OrientedFrame (EuclideanSpace ℝ (Fin n)) o₀ u,
      ∀ v : EuclideanSpace ℝ (Fin n),
        (⟨T.proj, T.equiv v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨y.proj, ∑ i, v i • y.vec i⟩ := fun y => by
    have hli := y.linearIndependent_vec
    obtain ⟨x, b, q, C, hC, hb⟩ := y
    obtain rfl : x = (φ q).proj := congrArg TotalSpace.proj (hb 0)
    let c := (φ q).basis
    have : FiniteDimensional ℝ (E (φ q).proj) := Module.Finite.of_basis c.toBasis
    let β : Basis (Fin n) ℝ (E (φ q).proj) := basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin, finrank_eq_card_basis c.toBasis, Fintype.card_fin])
    let T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E (φ q).proj :=
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.equiv β (Equiv.refl _)
    have hT : ∀ i, T (EuclideanSpace.single i 1) = b i := fun i => by
      rw [← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.coe_toBasis]
      exact (Basis.equiv_apply ..).trans (by simp [β])
    refine ⟨⟨_, T, ((congr_eq_congr_repr_symm_iff c T o₀).2 ?_).trans (hu q _ c rfl)⟩,
      fun v => congrArg (TotalSpace.mk _) ?_⟩
    · convert hC using 2
      ext i j
      rw [Matrix.of_apply, hT, TotalSpace.mk_inj.1 (hb i)]
      exact c.orthonormal.inner_right_fintype _ j
    · conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v, map_sum]
      simp [hT]
  choose f hf hf' using h1
  choose g hg using h2
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := fun T => OrientedFrame.ext_totalSpace fun v => (hg _ v).trans (hf' T v)
    right_inv := fun y => PositiveFrame.ext_totalSpace
      ((congrArg TotalSpace.proj (hf (g y) 0)).trans (congrArg TotalSpace.proj (hg y 0)))
      fun i => (hf _ i).trans ((hg y _).trans (congrArg (TotalSpace.mk y.proj) ?_))
    continuous_toFun := PositiveFrame.isInducing_toProd.continuous_iff.2 (Continuous.prodMk
      (OrientedFrame.continuous_proj.congr fun T => (congrArg TotalSpace.proj (hf T 0)).symm)
      (continuous_pi fun i => (OrientedFrame.continuous_iff.1 continuous_id
        (EuclideanSpace.single i 1)).congr fun T => (hf T i).symm))
    continuous_invFun := OrientedFrame.continuous_iff.2 fun v => ?_ }⟩
  · simp
  · refine (continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E) Finset.univ
      (f := fun y : PositiveFrame φ => y.proj) PositiveFrame.continuous_proj (c := fun i _ => v i)
      (v := fun i y => y.vec i) (fun i _ => continuous_const)
      fun i _ => PositiveFrame.continuous_vec i).congr fun y => (hg y v).symm

/-- **The universal bundle of the rotation group is oriented, and the space of its oriented frames
has trivial homotopy groups.** -/
theorem exists_universalOrientation [NeZero n]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    ∃ u : ∀ x, Orientation ℝ (E x) (Fin (finrank ℝ (E x))),
      HasOrientedFrames (EuclideanSpace ℝ (Fin n)) o₀ u ∧
      Nonempty (OrientedFrame (EuclideanSpace ℝ (Fin n)) o₀ u) ∧
      ∀ (k : ℕ) (T : OrientedFrame (EuclideanSpace ℝ (Fin n)) o₀ u),
        Subsingleton (HomotopyGroup.Pi k _ T) := by
  obtain ⟨u, hu⟩ := exists_orientation_eq_congr hφ o₀
  obtain ⟨e⟩ := nonempty_homeomorph_positiveFrame hφ hu
  obtain ⟨q⟩ := hφ.2.1.1
  refine ⟨u, hasOrientedFrames_of_isClassifyingReduction hφ hu,
    ⟨e.symm (FusionFieldTheory.PositiveFrame.ofPoint q)⟩, fun k T => ?_⟩
  have h := HomotopyGroup.subsingleton_of_homeomorph e.symm
    (FusionFieldTheory.PositiveFrame.subsingleton_homotopyGroup hφ k (e T))
  rwa [e.symm_apply_apply] at h

end HigherBord
