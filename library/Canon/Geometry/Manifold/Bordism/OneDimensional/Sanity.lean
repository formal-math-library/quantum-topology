import Canon.Geometry.Manifold.Bordism.Cubical.Sanity
import Canon.Geometry.Manifold.Bordism.OneDimensional

/-!
# Tests for oriented cubical bordisms

An object is a finite set, and every finite set of points with signs is one. The unit cube with its
standard orientation is a `k`-morphism. Reversing a morphism exchanges its two ends and changes its
orientation, and reversing it twice gives it back.
-/

noncomputable section

open Set Topology Manifold Module
open scoped Manifold ContDiff

universe u

namespace OrientedCubicalBordism

/-! ### Objects -/

local instance : Unique (EuclideanQuadrant 0) where
  default := ⟨0, fun i => i.elim0⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

/-- An object is a finite set. -/
theorem finite_carrier (B : OrientedCubicalBordism.{u} 0) : Finite B.carrier := by
  have := ChartedSpace.discreteTopology (EuclideanQuadrant 0) B.carrier
  exact finite_of_compact_of_discrete

section SignedPoints

variable (S : Type u) [Finite S]

attribute [local instance] ChartedSpace.ofDiscreteTopology

/-- A finite set as a cubical `0`-bordism. -/
def points : CubicalBordism.{u} 0 0 :=
  letI : TopologicalSpace S := ⊥
  haveI : DiscreteTopology S := ⟨rfl⟩
  haveI : (modelWithCornersEuclideanQuadrant 0).Boundaryless :=
    ⟨eq_univ_of_forall fun x => ⟨default, Subsingleton.elim _ _⟩⟩
  haveI : IsManifold (modelWithCornersEuclideanQuadrant 0) ∞ S :=
    isManifold_of_contDiffOn _ _ _ fun _ _ _ _ => contDiff_of_subsingleton.contDiffOn
  have h0 : ∀ x : S, ChartedSpace.cornerIndex (m := 0) x = 0 := fun _ => rfl
  { carrier := S
    faces :=
      { face := fun i => i.elim0
        encard_connectedFaces := fun x => by
          rw [h0, Nat.cast_zero, encard_eq_zero]
          refine eq_empty_of_forall_notMem fun F hF => ?_
          obtain ⟨y, hy, -⟩ := hF.1
          exact absurd ((h0 y).symm.trans hy) zero_ne_one
        isFace := fun i => i.elim0
        iUnion_face := by
          rw [iUnion_of_empty, ModelWithCorners.Boundaryless.boundary_eq_empty]
        isFaceOfFace_inter := fun i => i.elim0 }
    faceIn := fun i => i.elim0
    faceOut := fun i => i.elim0
    isClosed_faceIn := fun i => i.elim0
    isClosed_faceOut := fun i => i.elim0
    union_eq := fun i => i.elim0
    disjoint := fun i => i.elim0 }

variable {S}

/-- A finite set of points with signs is an object. -/
def signedPoints (s : S → Bool) : OrientedCubicalBordism.{u} 0 where
  toCubicalBordism := points S
  isKBordism := ComplementaryLemmas.isKBordism_zero _
  orientation :=
    { toFun := fun x => cond (s x) positiveOrientation (-positiveOrientation)
      exists_frame := fun x₀ => by
        have := ChartedSpace.discreteTopology (EuclideanQuadrant 0) (points S).carrier
        refine ⟨{x₀}, (isOpen_discrete _).mem_nhds rfl, Fin.elim0, fun i => i.elim0, s x₀, ?_⟩
        rintro x rfl
        have : Subsingleton (TangentSpace (modelWithCornersEuclideanQuadrant 0) x) :=
          inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
        refine ⟨Basis.empty _, fun i => i.elim0, ?_⟩
        cases s x <;> simp [Basis.orientation_isEmpty, Module.Ray.ne_neg_self] }

/-- Reversing an object changes the signs of its points. -/
theorem reverse_signedPoints (s : S → Bool) :
    (signedPoints s).reverse.orientation.toFun =
      (signedPoints fun x => !s x).orientation.toFun := by
  funext x
  show -cond (s x) positiveOrientation (-positiveOrientation) =
    cond (!s x) positiveOrientation (-positiveOrientation)
  cases s x
  exacts [neg_neg (positiveOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)), rfl]

end SignedPoints

/-! ### The unit cube -/

section Coordinates

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {m : ℕ}

/-- A map to `ℝᵐ` with invertible differential orients its source. -/
def coordinateOrientation (f : M → Fin m → ℝ) (hf : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ f)
    (hb : ∀ x, Function.Bijective (mfderiv I 𝓘(ℝ, Fin m → ℝ) f x)) : TangentOrientation I M m where
  toFun x := ((Pi.basisFun ℝ (Fin m)).map
    (LinearEquiv.ofBijective (mfderiv I 𝓘(ℝ, Fin m → ℝ) f x).toLinearMap (hb x)).symm).orientation
  exists_frame x₀ := by
    set T := trivializationAt E (TangentSpace I (M := M)) x₀
    let D : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (Fin m → ℝ) := fun x =>
      LinearEquiv.ofBijective (mfderiv I 𝓘(ℝ, Fin m → ℝ) f x).toLinearMap (hb x)
    let b₀ : Basis (Fin m) ℝ E := (Pi.basisFun ℝ (Fin m)).map (D x₀).symm
    let P : M → E →L[ℝ] (Fin m → ℝ) := inTangentCoordinates I 𝓘(ℝ, Fin m → ℝ) id f
      (fun x => mfderiv I 𝓘(ℝ, Fin m → ℝ) f x) x₀
    let δ : M → ℝ := fun x => Matrix.det fun i => P x (b₀ i)
    have hδ : ContinuousAt δ x₀ := by
      have hP : ContinuousAt P x₀ :=
        ((hf x₀).mfderiv_const (m := ∞) ENat.coe_top_add_one.le).continuousAt
      have hdet : Continuous fun A : Matrix (Fin m) (Fin m) ℝ => A.det :=
        Continuous.matrix_det continuous_id
      refine hdet.continuousAt.comp (continuousAt_pi.2 fun i => ?_)
      exact hP.clm_apply continuousAt_const
    have hval : ∀ x (hx : x ∈ T.baseSet) c,
        P x c = D x ((T.continuousLinearEquivAt ℝ x hx).symm c) := by
      intro x hx c
      have hy : f x ∈ (trivializationAt (Fin m → ℝ)
          (TangentSpace 𝓘(ℝ, Fin m → ℝ) (M := Fin m → ℝ)) (f x₀)).baseSet := trivial
      have h := ContinuousLinearMap.inCoordinates_eq (ϕ := mfderiv I 𝓘(ℝ, Fin m → ℝ) f x) hx hy
      refine (DFunLike.congr_fun h c).trans ?_
      exact (congrFun (Bundle.Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ) _ hy) _).trans
        (DFunLike.congr_fun
          (TangentBundle.continuousLinearMapAt_model_space (𝕜 := ℝ) (f x₀) (f x)) _)
    have hsign : ∀ x (hx : x ∈ T.baseSet),
        (b₀.map (T.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv).orientation =
          ((Pi.basisFun ℝ (Fin m)).map (D x).symm).orientation ↔ 0 < δ x := by
      intro x hx
      rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_map, Pi.basisFun_det]
      refine iff_of_eq (congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => 0 < A.det)
        (funext fun i => ?_))
      exact (hval x hx (b₀ i)).symm
    have hδ0 : δ x₀ ≠ 0 := by
      have hx₀ : x₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
      let b := (b₀.map (T.continuousLinearEquivAt ℝ x₀ hx₀).symm.toLinearEquiv).map (D x₀)
      have h := (Pi.basisFun ℝ (Fin m)).isUnit_det b
      rw [Pi.basisFun_det] at h
      refine (congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A.det) (funext fun i => ?_)).trans_ne
        h.ne_zero
      exact hval x₀ hx₀ (b₀ i)
    have hev : ∀ᶠ x in 𝓝 x₀, 0 < δ x ↔ 0 < δ x₀ := by
      rcases hδ0.lt_or_gt with h | h
      · filter_upwards [hδ.eventually (gt_mem_nhds h)] with x hx
        exact iff_of_false hx.not_gt h.not_gt
      · filter_upwards [hδ.eventually (lt_mem_nhds h)] with x hx
        exact iff_of_true hx h
    refine ⟨T.baseSet ∩ {x | 0 < δ x ↔ 0 < δ x₀}, Filter.inter_mem
      (T.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)) hev,
      fun i x => ⟨x, T.symm x (b₀ i)⟩, fun i => ?_, decide (0 < δ x₀), fun x hx =>
      ⟨b₀.map (T.continuousLinearEquivAt ℝ x hx.1).symm.toLinearEquiv, fun i => ⟨rfl, ?_⟩, ?_⟩⟩
    · refine (T.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn fun x hx => T.mem_target.2 hx.1).congr
        fun x hx => T.mk_symm hx.1 (b₀ i)
    · exact (congrFun (T.symm_continuousLinearEquivAt_eq (R := ℝ) hx.1) (b₀ i)).trans
        (T.symmL_apply hx.1 _)
    · have h : 0 < δ x ↔ 0 < δ x₀ := hx.2
      exact (hsign x hx.1).trans (h.trans decide_eq_true_iff.symm)

end Coordinates

/-- The standard orientation of the unit cube. -/
def cubeOrientation (k : ℕ) :
    TangentOrientation (modelWithCornersEuclideanQuadrant k) (ComplementaryLemmas.UnitCube k) k := by
  have hf : ContMDiff (modelWithCornersEuclideanQuadrant k) 𝓘(ℝ, Fin k → ℝ) ∞
      fun x : ComplementaryLemmas.UnitCube k => x.coord :=
    contDiff_snd.contMDiff.comp (ComplementaryLemmas.UnitCube.isSmoothEmbedding_inSpace k 0).contMDiff
  refine coordinateOrientation _ hf fun x => ?_
  let L : (Fin k → ℝ) →L[ℝ] ({j : Fin k // True} → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.1
  have hL := (L.hasMFDerivAt.comp x (hf.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv
  have h : Function.Surjective (mfderiv (modelWithCornersEuclideanQuadrant k) 𝓘(ℝ, Fin k → ℝ)
      (fun x : ComplementaryLemmas.UnitCube k => x.coord) x) := fun w => by
    obtain ⟨v, hv⟩ := ComplementaryLemmas.UnitCube.surjective_mfderiv_coord (fun _ => True) x (L w)
    exact ⟨v, funext fun j => congrFun ((DFunLike.congr_fun hL v).symm.trans hv) ⟨j, trivial⟩⟩
  refine ⟨?_, h⟩
  have : FiniteDimensional ℝ (TangentSpace (modelWithCornersEuclideanQuadrant k) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin k)))
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Fin k → ℝ) x.coord) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin k → ℝ))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (modelWithCornersEuclideanQuadrant k) 𝓘(ℝ, Fin k → ℝ)
      (fun x : ComplementaryLemmas.UnitCube k => x.coord) x).toLinearMap)
    (finrank_euclideanSpace_fin.trans (finrank_fin_fun ℝ).symm)).2 h

/-- The unit cube with its standard orientation is a `k`-morphism, which in each direction goes
from its side `x = 0` to its side `x = 1`. -/
def unitCube (k : ℕ) : OrientedCubicalBordism k where
  toCubicalBordism := ComplementaryLemmas.UnitCube.bordism k
  isKBordism := ComplementaryLemmas.isKBordism_unitCube k
  orientation := cubeOrientation k

/-! ### The reversed bordism -/

/-- The reverse of a `1`-morphism goes from its target to its source. -/
theorem reverse_ends (B : OrientedCubicalBordism.{u} 1) :
    B.reverse.faceIn 0 = B.faceOut 0 ∧ B.reverse.faceOut 0 = B.faceIn 0 := ⟨rfl, rfl⟩

/-- Reversing twice gives the same incoming and outgoing parts, and the same orientation. -/
theorem reverse_reverse {k : ℕ} (B : OrientedCubicalBordism.{u} k) :
    B.reverse.reverse.faceIn = B.faceIn ∧ B.reverse.reverse.faceOut = B.faceOut ∧
      B.reverse.reverse.orientation.toFun = B.orientation.toFun := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun x => ?_⟩
  · show (if (i : ℕ) + 1 = k then if (i : ℕ) + 1 = k then B.faceIn i else B.faceOut i
      else if (i : ℕ) + 1 = k then B.faceOut i else B.faceIn i) = B.faceIn i
    split_ifs <;> rfl
  · show (if (i : ℕ) + 1 = k then if (i : ℕ) + 1 = k then B.faceOut i else B.faceIn i
      else if (i : ℕ) + 1 = k then B.faceIn i else B.faceOut i) = B.faceOut i
    split_ifs <;> rfl
  · exact neg_neg (B.orientation.toFun x)

end OrientedCubicalBordism

end
