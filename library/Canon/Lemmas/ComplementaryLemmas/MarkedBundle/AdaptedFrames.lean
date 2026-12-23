import Canon.AlgebraicTopology.InstantonFloer.Singular.SurfaceData
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Frames adapted to a plane

An isometric copy of a plane in Euclidean three-space is orthogonal to the first axis after a
rotation, and the rotations that keep it so are those of the subgroup `O(2)` of `SO(3)`.  In a frame
of singular bundle data that is turned by a rotation, the plane is turned by the inverse rotation.
-/

open Module MulOpposite Bundle Manifold InstantonFloer
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.AdaptedFrames

/-- The subgroup `O(2)` consists of the rotations whose first column is a multiple of the first
axis. -/
theorem mem_lineStabilizer_iff (k : SO3) : k ∈ lineStabilizer ↔ k.1 1 0 = 0 ∧ k.1 2 0 = 0 := by
  have ho := (Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 k.2).1)
  have ho' := (Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 k.2).1)
  have h1 := congrFun (congrFun ho 0) 0
  have h2 := congrFun (congrFun ho' 0) 0
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Fin.sum_univ_three,
    Matrix.one_apply_eq] at h1 h2
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h3 := congrArg (fun g : SO3 => g.1 1 0) h
    have h4 := congrArg (fun g : SO3 => g.1 2 0) h
    simp [rotationPi] at h3 h4
    constructor <;> linarith
  · rintro ⟨h3, h4⟩
    have h5 : k.1 0 1 = 0 := by nlinarith
    have h6 : k.1 0 2 = 0 := by nlinarith
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [rotationPi, h3, h4, h5, h6]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The rotations that keep a plane orthogonal to the first axis are those in `O(2)`. -/
theorem forall_transpose_mulVec_eq_zero_iff (hV : finrank ℝ V = 2)
    (f : V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (hf : ∀ w, f w 0 = 0) (k : SO3) :
    (∀ w, k.1.transpose.mulVec (f w).ofLp 0 = 0) ↔ k ∈ lineStabilizer := by
  have hr (i : Fin 3) (hi : i ≠ 0) : ∃ w, f w = EuclideanSpace.single i 1 := by
    have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
    let p : Module.Dual ℝ (EuclideanSpace ℝ (Fin 3)) := (EuclideanSpace.proj 0).toLinearMap
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := p) fun h => by
      simpa [p] using DFunLike.congr_fun h (EuclideanSpace.single 0 1)
    have h2 : f.toLinearMap.range = p.ker :=
      Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨w, rfl⟩; exact hf w) (by
        rw [LinearMap.finrank_range_of_inj f.injective, hV]
        simp at h1
        omega)
    exact h2.ge (show (EuclideanSpace.single i (1 : ℝ)) 0 = 0 by simp [hi.symm])
  rw [mem_lineStabilizer_iff]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three, hf, mul_zero,
    zero_add]
  refine ⟨fun h => ?_, fun h w => by simp [h]⟩
  obtain ⟨w, hw⟩ := hr 1 (by decide)
  obtain ⟨w', hw'⟩ := hr 2 (by decide)
  exact ⟨by simpa [hw] using h w, by simpa [hw'] using h w'⟩

/-- A plane is orthogonal to the first axis after a rotation. -/
theorem exists_transpose_mulVec_eq_zero (hV : finrank ℝ V = 2)
    (f : V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ∃ k : SO3, ∀ w, k.1.transpose.mulVec (f w).ofLp 0 = 0 := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  have h1 : (f.toLinearMap.range)ᗮ ≠ ⊥ := fun h => by
    have h2 := f.toLinearMap.range.finrank_add_finrank_orthogonal
    rw [h, finrank_bot, LinearMap.finrank_range_of_inj f.injective, hV, finrank_euclideanSpace_fin]
      at h2
    omega
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  have h2 : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => ‖n‖⁻¹ • n) :=
    ⟨fun _ => by simp [norm_smul, hn0], fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := h2.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let a := EuclideanSpace.basisFun (Fin 3) ℝ
  let b' := b.adjustToOrientation a.toBasis.orientation
  have hdet := a.det_to_matrix_orthonormalBasis_of_same_orientation b'
    (b.orientation_adjustToOrientation _).symm
  refine ⟨⟨a.toBasis.toMatrix b', Matrix.mem_specialUnitaryGroup_iff.2
    ⟨a.toMatrix_orthonormalBasis_mem_unitary b', hdet⟩⟩, fun w => ?_⟩
  have h3 : inner ℝ (b' 0) (f w) = 0 := by
    have h4 : inner ℝ (b 0) (f w) = 0 := by
      have h5 : inner ℝ (f w) n = 0 := hn _ ⟨w, rfl⟩
      rw [hb 0 rfl, real_inner_smul_left, real_inner_comm, h5, mul_zero]
    rcases b.adjustToOrientation_apply_eq_or_eq_neg a.toBasis.orientation 0 with h | h <;>
      simp only [b', h, inner_neg_left, h4, neg_zero]
  simpa [Matrix.mulVec, dotProduct, PiLp.inner_apply, Module.Basis.toMatrix_apply, a, mul_comm]
    using h3

attribute [local instance] SurfaceBundleData.topE SurfaceBundleData.normedPlane
  SurfaceBundleData.innerPlane SurfaceBundleData.topPlane SurfaceBundleData.fiberBundle
  SurfaceBundleData.vectorBundle

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {F : Type} [TopologicalSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  [RiemannianBundle (fun x : X => TangentSpace (𝓡 4) x)] {o : TangentOrientation (𝓡 4) X 4}
  {i : C^∞⟮𝓡 2, F; 𝓡 4, X⟯}
  {t : quotientNormalBundle.Space (𝓡 4) i (quotientNormalBundle (𝓡 2) (𝓡 4) i).1 → X}
  {ht : IsNormalTube i t} {P : SurfaceBundleData o ht}

theorem finrank_plane (e : P.E) : finrank ℝ (P.plane e) = 2 :=
  ((trivializationAt (EuclideanSpace ℝ (Fin 2)) P.plane e).continuousLinearEquivAt ℝ e
    (mem_baseSet_trivializationAt _ _ _)).toLinearEquiv.finrank_eq.trans (by simp)

/-- The zero vector at a point `e` of the double cover stands for this point of the doubled
space. -/
theorem toSum_ofSection {x : F} (e : P.cover ⁻¹' {x}) :
    (NonHausdorffDouble.ofSection (p := Set.rangeFactorization i ∘ P.cover) (fun _ => e.1)
      (t (quotientNormalBundle.mk (𝓡 4) i _ x (0 : normalSpace (𝓡 2) (𝓡 4) i x).1))).toSum =
      .inr e.1 := by
  rw [NonHausdorffDouble.ofSection, dif_pos ⟨x, (ht.2.1.map_zero x).symm⟩]

/-- In the frame turned by a rotation the plane is turned by the inverse. -/
theorem embed_op_smul {x : F} (e : P.cover ⁻¹' {x}) {v} (hv : ‖v‖ < 1) {r : P.bundle.E} (hr)
    (k : SO3) (w) :
    (P.embed e v hv (op k • r) ((P.bundle.proj_smul _ _).trans hr) w).ofLp =
      k.1.transpose.mulVec (P.embed e v hv r hr w).ofLp := by
  have h : k.1.transpose * k.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 k.2).1
  rw [P.embed_smul e v hv r hr k w, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

end ComplementaryLemmas.AdaptedFrames
