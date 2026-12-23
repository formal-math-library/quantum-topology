import Canon.Geometry.Manifold.Bordism.HnStructure
import Canon.AlgebraicTopology.OrthogonalSpace.Clifford
import Canon.AlgebraicTopology.HQFT.XManifold

open Bundle MulOpposite

universe u

namespace Manifold

section OrientedFrames

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- `P_SO(g)`, the oriented orthonormal frames of `(M, g)` for the orientation `o`: the frames `b`
at `x` with `sign_o(x) · det b > 0`, where `det b` is the determinant of the frame read in the
preferred chart at `x` (the bridge from `o` to orientations of the tangent frames). The metric
`g` is the `RiemannianBundle` instance on the tangent spaces; `g` and `o` are parameters, and
`P_SO` is a subset of `BO(M)`, not a bundle parameter. The field `SpincStructure.oriented` says
that `ξ^c` lands in this set.
Not claimed: local triviality, continuity of the action.
See more: bohn-intro-sw-3-manifolds, Appendix D, §2, prose before Definition (D, 2.1) (pdf p. 159,
printed p. 154).
Catalogue: qt-def-spin-c-structure-on-an-oriented-riemannian-manifold. -/
def orientedFrames [IsManifold I 1 M] (o : HQFT.ManifoldOrientation I M) :
    Set (OrthonormalFrameBundle I M) :=
  {b | 0 < (((o.sign b.proj : ℤˣ) : ℤ) : ℝ) *
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun i ↦ (b.frame i : EuclideanSpace ℝ (Fin n)))}

end OrientedFrames

section OrientedFrames

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The frame `b·A` is `(∑ₖ Aₖⱼ bₖ)ⱼ`, read in the preferred chart.
See more: bohn-intro-sw-3-manifolds, Appendix D, §2 (pdf p. 159, printed p. 154) (auxiliary; the
printed notion is `P_SO(g)`, `orientedFrames`).
Catalogue: qt-def-spin-c-structure-on-an-oriented-riemannian-manifold. -/
theorem frame_smul_apply (b : OrthonormalFrameBundle I M)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (j : Fin n) :
    ((b.smul A).frame j : EuclideanSpace ℝ (Fin n)) =
      ∑ k, (A : Matrix (Fin n) (Fin n) ℝ) k j • (b.frame k : EuclideanSpace ℝ (Fin n)) := by
  rw [← (b.smul A).frame.repr_symm_single]
  change ((b.frame.repr.trans _).symm (EuclideanSpace.single j 1)) = _
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, ← OrthonormalBasis.sum_repr_symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  change Matrix.mulVec (A : Matrix (Fin n) (Fin n) ℝ) (Pi.single j 1) k = _
  rw [Matrix.mulVec_single_one]
  rfl

/-- `det (∑ₖ Aₖⱼ vₖ)ⱼ = det v · det A` in the standard basis of `ℝⁿ`.
See more: bohn-intro-sw-3-manifolds, Appendix D, §2 (pdf p. 159, printed p. 154) (auxiliary; the
printed notion is `P_SO(g)`, `orientedFrames`).
Catalogue: qt-def-spin-c-structure-on-an-oriented-riemannian-manifold. -/
theorem basisFun_det_sum_smul (v : Fin n → EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (fun j ↦ ∑ k, A k j • v k) =
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v * A.det := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Module.Basis.toMatrix_apply, map_sum, Matrix.mul_apply]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.toMatrix_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- `det (b·A) = det b · det A`, frames read in the preferred chart.
See more: bohn-intro-sw-3-manifolds, Appendix D, §2 (pdf p. 159, printed p. 154) (auxiliary; the
printed notion is `P_SO(g)`, `orientedFrames`).
Catalogue: qt-def-spin-c-structure-on-an-oriented-riemannian-manifold. -/
theorem det_frame_smul (b : OrthonormalFrameBundle I M) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun i ↦ ((b.smul A).frame i : EuclideanSpace ℝ (Fin n))) =
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun i ↦ (b.frame i : EuclideanSpace ℝ (Fin n))) * (A : Matrix (Fin n) (Fin n) ℝ).det :=
  (congrArg (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
    (funext (frame_smul_apply b A))).trans (basisFun_det_sum_smul _ _)

/-- An orthogonal matrix has determinant `1` or `-1`.
See more: bohn-intro-sw-3-manifolds, Appendix D, §2 (pdf p. 159, printed p. 154) (auxiliary; the
printed notion is `P_SO(g)`, `orientedFrames`).
Catalogue: qt-def-spin-c-structure-on-an-oriented-riemannian-manifold. -/
theorem det_orthogonal_eq_one_or (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (A : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 A.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- Every linear isometry of `ℝⁿ` is the action of a matrix of `O_n`.
See more: bohn-intro-sw-3-manifolds, Appendix D, §2 (pdf p. 159, printed p. 154) (auxiliary; the
printed notion is `P_SO(g)`, `orientedFrames`).
Catalogue: qt-def-spin-c-structure-on-an-oriented-riemannian-manifold. -/
theorem exists_toLinearIsometryEquiv_eq
    (φ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ A : Matrix.orthogonalGroup (Fin n) ℝ,
      Matrix.orthogonalGroup.toLinearIsometryEquiv n A = φ := by
  let u := LinearIsometryEquiv.toContinuousLinearEquiv φ
  have hu : (u : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∈
      unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Unitary.linearIsometryEquiv.symm φ).2
  let A : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm u
  have hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 hu
    have hs : star A = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (star u) :=
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm.map_star' _).symm
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩
    · rw [hs, ← map_mul, h1, map_one]
    · rw [hs, ← map_mul, h2, map_one]
  refine ⟨⟨A, hA⟩, LinearIsometryEquiv.ext fun v => ?_⟩
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A v = φ v
  rw [StarAlgEquiv.apply_symm_apply]
  rfl

/-- Two orthonormal frames at the same point differ by a matrix of `O_n`.
See more: bohn-intro-sw-3-manifolds, Appendix D, §2 (pdf p. 159, printed p. 154) (auxiliary; the
printed notion is `P_SO(g)`, `orientedFrames`).
Catalogue: qt-def-spin-c-structure-on-an-oriented-riemannian-manifold. -/
theorem exists_frame_smul_eq (x : M) (f f' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) :
    ∃ A : Matrix.orthogonalGroup (Fin n) ℝ,
      (OrthonormalFrameBundle.mk x f).smul A = OrthonormalFrameBundle.mk x f' := by
  obtain ⟨A, hA⟩ := exists_toLinearIsometryEquiv_eq (n := n) (f'.repr.symm.trans f.repr)
  refine ⟨A, congrArg (OrthonormalFrameBundle.mk x) ?_⟩
  change OrthonormalBasis.ofRepr
    (f.repr.trans (Matrix.orthogonalGroup.toLinearIsometryEquiv n A).symm) = f'
  rw [hA]
  refine OrthonormalBasis.repr_injective (LinearIsometryEquiv.ext fun v => ?_)
  change (f'.repr.symm.trans f.repr).symm (f.repr v) = f'.repr v
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_symm]

/-- Fibrewise only: for `b ∈ P_SO` and `A ∈ O_n`, `b·A ∈ P_SO`
exactly when `det A = 1`.
See more: bohn-intro-sw-3-manifolds, Appendix D, §2, prose before Definition (D, 2.1) (pdf p. 159,
printed p. 154).
Catalogue: qt-def-spin-c-structure-on-an-oriented-riemannian-manifold. -/
theorem smul_mem_orientedFrames_iff [IsManifold I 1 M] {o : HQFT.ManifoldOrientation I M}
    {b : OrthonormalFrameBundle I M} (hb : b ∈ orientedFrames o)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    b.smul A ∈ orientedFrames o ↔ (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  change 0 < _ * (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
    (fun i ↦ ((b.smul A).frame i : EuclideanSpace ℝ (Fin n))) ↔ _
  rw [det_frame_smul, ← mul_assoc]
  rcases det_orthogonal_eq_one_or A with h | h <;> rw [h]
  · exact ⟨fun _ => rfl, fun _ => by rwa [mul_one]⟩
  · exact ⟨fun h' => absurd h' (by rw [mul_neg_one]; exact not_lt.2 (neg_nonpos.2 (le_of_lt hb))),
      fun h' => absurd h' (by norm_num)⟩

/-- `SO_n` acts transitively on each fibre of `P_SO`: two frames of `P_SO` at one point differ
by a matrix `A` with `det A = 1`.
See more: bohn-intro-sw-3-manifolds, Appendix D, §2, prose before Definition (D, 2.1) (pdf p. 159,
printed p. 154).
Catalogue: qt-def-spin-c-structure-on-an-oriented-riemannian-manifold. -/
theorem exists_smul_eq_of_mem_orientedFrames [IsManifold I 1 M] {o : HQFT.ManifoldOrientation I M}
    {b b' : OrthonormalFrameBundle I M} (hb : b ∈ orientedFrames o) (hb' : b' ∈ orientedFrames o)
    (h : b.proj = b'.proj) :
    ∃ A : Matrix.orthogonalGroup (Fin n) ℝ,
      (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧ b.smul A = b' := by
  obtain ⟨x, f⟩ := b
  obtain ⟨x', f'⟩ := b'
  obtain rfl : x = x' := h
  obtain ⟨A, hA⟩ := exists_frame_smul_eq x f f'
  exact ⟨A, (smul_mem_orientedFrames_iff hb A).1 (hA ▸ hb'), hA⟩

/-- The right action of `O_n` on frames is free: `b·A = b` only for `A = 1`.
See more: bohn-intro-sw-3-manifolds, Appendix D, §2, prose before Definition (D, 2.1) (pdf p. 159,
printed p. 154).
Catalogue: qt-def-spin-c-structure-on-an-oriented-riemannian-manifold. -/
theorem frame_smul_eq_self_iff (b : OrthonormalFrameBundle I M)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) : b.smul A = b ↔ A = 1 := by
  constructor
  · intro h
    have hf : ∀ j, ((b.smul A).frame j : EuclideanSpace ℝ (Fin n)) = b.frame j := by
      intro j; rw [h]
    apply Subtype.ext
    ext k j
    have h1 := congrArg (fun v => b.frame.repr v k) (hf j)
    simp only [frame_smul_apply, map_sum, map_smul, OrthonormalBasis.repr_self,
      WithLp.ofLp_sum] at h1
    simp only [WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, PiLp.single_apply, OneMemClass.coe_one,
      Matrix.one_apply] at h1 ⊢
    exact h1
  · rintro rfl
    obtain ⟨x, f⟩ := b
    refine congrArg (OrthonormalFrameBundle.mk x) ?_
    change OrthonormalBasis.ofRepr
      (f.repr.trans (Matrix.orthogonalGroup.toLinearIsometryEquiv n 1).symm) = f
    rw [map_one]
    exact OrthonormalBasis.repr_injective (LinearIsometryEquiv.ext fun v => rfl)

end OrientedFrames

end Manifold
