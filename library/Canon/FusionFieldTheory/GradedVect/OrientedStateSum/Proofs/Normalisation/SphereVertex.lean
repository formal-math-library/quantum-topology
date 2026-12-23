import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SphereMember
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceObject
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The sphere of the plane as an oriented embedded surface

Maps classifying the tangent planes of the round sphere, sheared into two positions and two
times, make it a vertex of the bordisms of the plane in one square. Where its points complete a
positive orthonormal tangent frame to a rotation, the sign of that frame is the positive one.

## Main results

* `FusionFieldTheory.Normalisation.sphereMember_spec`: the points and values of the square of the
  sphere.
* `FusionFieldTheory.Normalisation.exists_sphereVertex`: a vertex of the plane with the square of
  the sphere as its image under the signs of frames, whose stabilisation is the oriented sphere.
-/

open Bundle Module Set Function Simplicial HigherBord CategoryTheory Opposite Matrix
open Canon.Bordism (StructuredFamily fieldStructure structureClassType inclLinear)
open CobordismGeneral.Values CobordismGeneral.Slices
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Normalisation

open Extension (Signs signValue signMap sphereMember slicedSphere)
open CobordismLow (strToFields classAt classAt_eq_of_isRepAt)
open CobordismLow.Opens (value mapValue fieldBord)
open Stabilise

/-- Space has dimension three. -/
local instance (n : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The position of a point of the sphere in space. -/
abbrev spherePoint (x : (BordismB.ClosedOrientedManifold.sphere 2).carrier) :
    EuclideanSpace ℝ (Fin (2 + 1)) :=
  (show Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 from x).1

/-- The coordinates of space as positions and times, sheared as the sphere of the plane. -/
def sphereShear : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  ((EuclideanSpace.proj 0).smulRight (![1, 0], ![1 / 2, 0]) +
    (EuclideanSpace.proj 1).smulRight (![0, 1], ![0, 0])) +
    (EuclideanSpace.proj 2).smulRight (![0, 0], ![0, 1])

/-- The coordinates of a sheared vector. -/
theorem sphereShear_apply (v : EuclideanSpace ℝ (Fin 3)) :
    sphereShear v = (![v 0, v 1], ![v 0 / 2, v 2]) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [sphereShear]; ring

/-- A left inverse of the shear. -/
def sphereUnshear : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _),
      (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ _ _),
      (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _)])

/-- The coordinates are recovered from the sheared ones. -/
theorem sphereUnshear_sphereShear (v : EuclideanSpace ℝ (Fin 3)) :
    sphereUnshear (sphereShear v) = v := by
  ext i
  fin_cases i <;> simp [sphereUnshear, sphereShear_apply, EuclideanSpace.equiv]

/-- The sheared point, among all positions, is the lift of the point of space at half a unit of
time for each unit of the first coordinate. -/
theorem extendZeroProd_sphereShear (v : EuclideanSpace ℝ (Fin 3)) :
    extendZeroProd 2 2 (sphereShear v) =
      liftTime (cutDir 0) (1 / 2) (sphereIncl 1 v.ofLp) := by
  rw [sphereShear_apply]
  refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
  · rw [liftTime_fst]
    rcases j with _ | _ | j <;> simp [extendZeroProd, extendZero, sphereIncl_apply, inclLinear]
  · rw [liftTime_snd]
    fin_cases i <;> simp [extendZeroProd, sphereIncl_apply, inclLinear, cutDir]; ring

/-- The sphere as a surface over the plane. -/
def sphereEmbedding (x : (BordismB.ClosedOrientedManifold.sphere 2).carrier) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  sphereShear (spherePoint x)

/-- The differential of the inclusion of the sphere. -/
abbrev sphereDeriv (x : (BordismB.ClosedOrientedManifold.sphere 2).carrier) :
    TangentSpace (𝓡 2) x →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 → _) x

/-- The sheared sphere is smooth. -/
theorem contMDiff_sphereEmbedding :
    ContMDiff (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∞ sphereEmbedding :=
  sphereShear.contMDiff.comp contMDiff_coe_sphere

/-- The differential of the sheared sphere is the sheared differential of the inclusion. -/
theorem mfderiv_sphereEmbedding (x : (BordismB.ClosedOrientedManifold.sphere 2).carrier)
    (v : TangentSpace (𝓡 2) x) :
    mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v =
      sphereShear (sphereDeriv x v) := by
  have h := Manifold.mvfderiv_clm_comp (I := 𝓡 2) sphereShear
    ((contMDiff_coe_sphere (m := ∞) x).mdifferentiableAt (by simp))
  exact congrArg (fun L => L v) h

/-- The sheared sphere is injective. -/
theorem injective_sphereEmbedding : Function.Injective sphereEmbedding := fun x y h => by
  have h' := congrArg sphereUnshear h
  rw [sphereEmbedding, sphereEmbedding, sphereUnshear_sphereShear,
    sphereUnshear_sphereShear] at h'
  exact Subtype.val_injective h'

/-- The sheared sphere is immersed. -/
theorem injective_mfderiv_sphereEmbedding
    (x : (BordismB.ClosedOrientedManifold.sphere 2).carrier) :
    Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x) :=
  fun v w h => by
    rw [mfderiv_sphereEmbedding, mfderiv_sphereEmbedding] at h
    refine injective_mvfderiv_subtypeVal_sphere x ?_
    have h' := congrArg sphereUnshear h
    rwa [sphereUnshear_sphereShear, sphereUnshear_sphereShear] at h'

/-- **Frames of the sphere.** A map classifying the tangent planes of the sphere, at whose
points a positive orthonormal basis goes to a frame of the pair and, followed by the point, is a
rotation. -/
theorem exists_sphereFrames {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
    [MulAction (Matrix.rotationGroup 2) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    {pr : Q → X} {φ : Q → OrthonormalFrameB 2 E}
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ) :
    ∃ (g : (BordismB.ClosedOrientedManifold.sphere 2).carrier → X)
      (A : ∀ x, ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x)),
      Continuous g ∧
      Continuous (fun z : (BordismB.ClosedOrientedManifold.sphere 2).carrier ×
          ((Fin 2 → ℝ) × (Fin 2 → ℝ)) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2)) ∧
      ∀ x, ∃ (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) (q : Q) (A₃ : StableFrames 2),
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (BordismB.ClosedOrientedManifold.sphere 2).orientation.toFun x ∧
        (∀ i : Fin 2, A₃.matrix i.castSucc = (sphereDeriv x (b i)).ofLp) ∧
        A₃.matrix (Fin.last 2) = (spherePoint x).ofLp ∧
        A₃.matrix.det = 1 ∧
        ∀ i, (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x (b i))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
          ⟨(φ q).proj, (φ q).basis i⟩ := by
  let S := (BordismB.ClosedOrientedManifold.sphere 2).carrier
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have hinj : ∀ x : S, Injective (sphereDeriv x) := fun x => injective_mvfderiv_subtypeVal_sphere x
  have hcont : Continuous fun ξ : TangentBundle (𝓡 2) S => sphereDeriv ξ.1 ξ.2 :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).continuous).comp
        ((contMDiff_coe_sphere (m := ∞) (n := 2)).continuous_tangentMap (by simp))
  obtain ⟨g, A₀, hg, hA₀, hfr⟩ := exists_classifyingMap_orthonormal
    (o := (BordismB.ClosedOrientedManifold.sphere 2).orientation)
    (L := fun x => (sphereDeriv x).toLinearMap) hφ hinj hcont
  refine ⟨g, fun x => (A₀ x).comp sphereUnshear.toLinearMap, hg,
    hA₀.comp (continuous_fst.prodMk (sphereUnshear.continuous.comp continuous_snd)), fun x => ?_⟩
  obtain ⟨b, q, hb, ho, hq⟩ := hfr x
  let v : EuclideanSpace ℝ (Fin 3) := spherePoint x
  let rows : Fin 3 → EuclideanSpace ℝ (Fin 3) := Fin.snoc (fun i => sphereDeriv x (b i)) v
  have hperp : ∀ w : TangentSpace (𝓡 2) x, inner ℝ v (sphereDeriv x w) = (0 : ℝ) := fun w => by
    have h : sphereDeriv x w ∈ (ℝ ∙ v)ᗮ :=
      (range_mvfderiv_subtypeVal x).le ⟨w, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1
    (show Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 from x).2
  have hrows : Orthonormal ℝ rows := by
    refine ⟨Fin.lastCases (by simp only [rows, Fin.snoc_last]; exact hv) fun i => by
      simp only [rows, Fin.snoc_castSucc]; exact ho.1 i, ?_⟩
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simp only [rows, Fin.snoc_last, Fin.snoc_castSucc]; exact hperp (b j)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [rows, Fin.snoc_last, Fin.snoc_castSucc]
        exact (real_inner_comm _ _).trans (hperp (b i))
      | cast j =>
        simp only [rows, Fin.snoc_castSucc]
        exact ho.2 (fun h => hij (congrArg Fin.castSucc h))
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => rows i j
  have hM : M * Mᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.1 hrows i j]
    simp [M, PiLp.inner_apply, mul_comm]
  have hdet : M.det = 1 := by
    have h2 : M.det * M.det = 1 := by simpa using congrArg Matrix.det hM
    have hpos := (Manifold.basis_orientation_eq_sphereOrientation_iff_snoc 2 x _).1 hb
    have he : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det rows = M.det := by
      rw [Basis.det_apply, ← Matrix.det_transpose]
      congr 1
    have hb' : ∀ j : Fin 2, (b.reindex (finCongr finrank_euclideanSpace_fin.symm))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm j) = b j := fun j => by
      simp [Basis.reindex_apply]
    have hpos' : 0 < M.det := by
      rw [← he]
      rw [neg_one_sq, one_mul] at hpos
      refine lt_of_lt_of_eq hpos (congrArg _ (congrArg (Fin.snoc · _) (funext fun j => ?_)))
      exact congrArg (sphereDeriv x) (hb' j)
    rcases mul_self_eq_one_iff.1 h2 with h | h <;> linarith
  refine ⟨b, q, ⟨M, (Matrix.mem_orthogonalGroup_iff _ _).2 hM⟩, hb, fun i => ?_, ?_, hdet,
    fun i => ?_⟩
  · funext j
    change rows i.castSucc j = _
    simp only [rows, Fin.snoc_castSucc]
  · funext j
    change rows (Fin.last 2) j = _
    simp only [rows, v, Fin.snoc_last]
  · rw [mfderiv_sphereEmbedding]
    refine Eq.trans ?_ (hq i)
    refine congrArg (TotalSpace.mk _) (congrArg (A₀ x) ?_)
    exact sphereUnshear_sphereShear _

/-- The sign of the frame at a point of the sphere member. -/
theorem signValue_map_sphereValue (A₃ : StableFrames 2) (b : Fin 3 → ℝ) (hb : b ⬝ᵥ b = 1)
    (hA : A₃.matrix (Fin.last 2) = b) (hdet : A₃.matrix.det = 1)
    (L : Canon.Bordism.Ambient 2 →ₗ[ℝ] Canon.Bordism.Ambient 2) :
    signValue (n := 1) ((slicedType 2).map L (sphereValue b hb)) =
      Quotient.mk _ ((QuotientGroup.mk 1 : Signs 2),
        fun i : Fin 2 => L (sphereIncl 1 (A₃.matrix i.castSucc))) := by
  have hd : StableFrames.direction A₃ =
      LastTimes.toDirections ((slicedType 2).map L (sphereValue b hb)).2 := by
    refine Subtype.ext ?_
    change A₃.matrix (Fin.last 2) = (Real.sqrt (b ⬝ᵥ b))⁻¹ • b
    rw [hA, hb, Real.sqrt_one, inv_one, one_smul]
  change CobordismLow.mapPoint Extension.frameSign Extension.frameSign_smul (classFun _) = _
  rw [classFun_eq _ A₃ hd]
  refine congrArg (Quotient.mk _) (Prod.ext ?_ ?_)
  · refine Extension.mk_eq_mk_of_det_eq ?_
    rw [Extension.det_signMatrix]
    exact hdet.trans Matrix.det_one.symm
  · funext i
    change ∑ j, A₃.matrix i.castSucc j • L (sphereTuple b j) = _
    simp only [← map_smul, ← map_sum]
    refine congrArg L ?_
    simp only [sphereTuple, ← map_smul, ← map_sum]
    refine congrArg _ (funext fun m => ?_)
    have horth : A₃.matrix i.castSucc ⬝ᵥ b = 0 := by
      have h := congrFun (congrFun A₃.matrix_mul_transpose i.castSucc) (Fin.last 2)
      rw [Matrix.one_apply_ne (Fin.castSucc_ne_last i)] at h
      rw [← hA]
      exact h
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
      mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm, ← Finset.sum_mul]
    exact (congrArg (fun t => A₃.matrix i.castSucc m - t * b m) horth).trans (by ring)

/-- The points of the sheared sphere are the sheared points of the sphere. -/
theorem mem_total_shearedSphere_iff {p : Canon.Bordism.Point 2 0} :
    p ∈ (shearedSphere (j := 0) (a := SimplexCategory.mk 0) (halfShear 0)
        (abs_halfShear_lt 0)).family.total ↔
      ∃ b : Fin 3 → ℝ, b ⬝ᵥ b = 1 ∧
        p.1 = liftTime (cutDir 0) (1 / 2) (sphereIncl 1 b) := by
  have e : sphereOver 0 (SimplexCategory.mk 0) = sphereEdge 1 := by
    rw [sphereOver, Subsingleton.elim (SimplexCategory.const (SimplexCategory.mk 0)
      (SimplexCategory.mk 0) 0) (𝟙 _)]
    exact StructuredFamily.reindex_id _
  refine ⟨fun hp => ?_, ?_⟩
  · obtain ⟨b, hb, he⟩ := exists_of_mem_total_sphereOver ((mem_total_liftFamily
      (isLiftable_sphereOver (j := 0) (abs_halfShear_lt 0))).1 hp).1
    refine ⟨b, hb, ?_⟩
    rw [← he]
    exact (liftTime_neg' (cutDir 0) (1 / 2) p.1).symm
  rintro ⟨b, hb, he⟩
  refine (mem_total_liftFamily (isLiftable_sphereOver (j := 0) (abs_halfShear_lt 0))).2 ⟨?_, ?_⟩
  · rw [e]
    refine mem_total_sphereEdge.2 ⟨b, hb, ?_⟩
    change liftTime (cutDir 0) (-(1 / 2)) p.1 = _
    rw [he]
    exact liftTime_neg _ _ _
  · intro i
    have h := mem_Icc_of_mem_sphere hb
    have ht : p.1.2 = fun i : Fin 2 => ![b 0 / 2, b 2] i := by
      rw [he]
      funext i
      rw [liftTime_snd]
      fin_cases i <;> simp [sphereIncl_apply, inclLinear, cutDir]; ring
    change p.1.2 i ∈ Ioo (collarLo 1 i.castSucc 0)
      (collarHi 1 i.castSucc (Fin.last (collarLen 1 i.castSucc)).val)
    rw [ht]
    obtain ⟨h₀, h₀'⟩ := h 0
    obtain ⟨h₂, h₂'⟩ := h 2
    match i with
    | 0 =>
      change b 0 / 2 ∈ Ioo (3 * ((0 : ℕ) : ℝ) - 2) (3 * ((1 : ℕ) : ℝ) - 1)
      norm_num
      constructor <;> linarith
    | 1 =>
      change b 2 ∈ Ioo (1 - 4 + ((0 : ℕ) : ℝ) * (3 - 1 / 2)) (-2 + ((2 : ℕ) : ℝ) * (3 - 1 / 2))
      norm_num
      constructor <;> linarith

/-- **The square of the sphere**: its points are the sheared points of the sphere, with the
positive sign at the tangent frames which a point completes to a rotation. -/
theorem sphereMember_spec :
    (∀ p, p ∈ (sphereMember : StructuredFamily _ _ _ _).family.total ↔
      ∃ b : Fin 3 → ℝ, b ⬝ᵥ b = 1 ∧
        p.1 = liftTime (cutDir 0) (1 / 2) (sphereIncl 1 b)) ∧
    ∀ (p : (sphereMember : StructuredFamily _ _ _ _).family.total) (A₃ : StableFrames 2),
      A₃.matrix.det = 1 →
      p.1.1 = liftTime (cutDir 0) (1 / 2) (sphereIncl 1 (A₃.matrix (Fin.last 2))) →
      value sphereMember p = Quotient.mk _ ((QuotientGroup.mk 1 : Signs 2),
        fun i : Fin 2 => (liftTime (cutDir 0) (1 / 2))
          (sphereIncl 1 (A₃.matrix i.castSucc))) := by
  have e : sphereMember = ((signMap 1).app _).app (op ⦋0⦌) _ :=
    (Extension.map_signMap_app _ slicedSphere).trans (congrArg _
      ((CobordismLow.Opens.fieldBord_map_apply _ _).trans
        (StructuredFamily.reindex_reindex _ _ _ _ _ _ _)))
  rw [e]
  refine ⟨fun p => ⟨fun hp => ?_, ?_⟩, fun p A₃ hdet hp => ?_⟩
  · obtain ⟨β, -, δ, -, hq⟩ := mem_iUnion.1 hp
    have := mem_total_shearedSphere_iff.1 (mem_iUnion.2 ⟨δ, hq⟩)
    exact this
  · rintro ⟨b, hb, he⟩
    have hq := mem_total_shearedSphere_iff.2 ⟨b, hb, he⟩
    obtain ⟨δ, hδ⟩ := mem_iUnion.1 hq
    refine mem_iUnion.2 ⟨δ, ?_, δ, rfl, ?_⟩
    · intro i
      have := ((shearedSphere (j := 0) (a := SimplexCategory.mk 0) (halfShear 0)
        (abs_halfShear_lt 0)).family.isBordismFamily δ).mem_box p hδ i
      fin_cases i <;> exact this
    · convert hδ using 1
      exact Prod.ext rfl (Subsingleton.elim _ _)
  · obtain ⟨b, hb, he⟩ := mem_total_shearedSphere_iff.1
      (CobordismLow.Opens.basePoint _ _ _ _ p).2
    set c := CobordismLow.Opens.basePoint _ _ _ _ p
    have hq := ((mem_total_liftFamily (isLiftable_sphereOver (j := 0) (abs_halfShear_lt 0))).1
      c.2).1
    change signValue ((slicedType 2).map (liftTime (cutDir 0) (1 / 2) : _ →ₗ[ℝ] _)
      (value (sphereEdge 1) (CobordismLow.Opens.basePoint (sphereEdge 1) _ _ _ ⟨_, hq⟩))) = _
    have hc : c.1.1 = p.1.1 := rfl
    have hb' : A₃.matrix (Fin.last 2) = b := by
      have h := injective_liftTime (cutDir 0) (1 / 2) (he.symm.trans (hc.trans hp))
      have h' := congrArg sphereCoords h
      rw [sphereCoords_sphereIncl, sphereCoords_sphereIncl] at h'
      exact h'.symm
    refine (congrArg (fun v => signValue ((slicedType 2).map _ v)) (value_sphereEdge _ hb ?_)).trans
      (signValue_map_sphereValue A₃ b hb hb' hdet _)
    change liftTime (cutDir 0) (-(1 / 2)) c.1.1 = _
    rw [he]
    exact liftTime_neg _ _ _

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 2 E}

/-- The intervals of the square of the sphere, as smooth families. -/
def memberIntervals (i : Fin 2) :
    IntSimplex (CobordismLow.DimensionTwo.DualPart.cellIndex 1 1 i).len 0 where
  a j _ := ((sphereMember : StructuredFamily _ _ _ _).family.intervals i).lo j default
  b j _ := ((sphereMember : StructuredFamily _ _ _ _).family.intervals i).hi j default
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := ((sphereMember : StructuredFamily _ _ _ _).family.intervals i).lo_lt_hi j default
  a_mono _ _ h _ :=
    ((sphereMember : StructuredFamily _ _ _ _).family.intervals i).monotone_lo default h
  b_mono _ _ h _ :=
    ((sphereMember : StructuredFamily _ _ _ _).family.intervals i).monotone_hi default h

/-- The points of the sphere are unit vectors. -/
theorem spherePoint_dotProduct (x : (BordismB.ClosedOrientedManifold.sphere 2).carrier) :
    spherePoint x ⬝ᵥ spherePoint x = 1 := by
  have h := mem_sphere_zero_iff_norm.1
    (show Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 from x).2
  have h2 : inner ℝ (spherePoint x) (spherePoint x) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, h, one_pow]
  rw [← h2, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [sq]

omit [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] in
/-- The sphere lies between the intervals of its square. -/
theorem sphereEmbedding_mem_gap (x : (BordismB.ClosedOrientedManifold.sphere 2).carrier)
    (i : Fin 2) :
    (memberIntervals i).b 0 (ExtSimplex.vertex 0) < (sphereEmbedding x).2 i ∧
      (sphereEmbedding x).2 i < (memberIntervals i).a (Fin.last _) (ExtSimplex.vertex 0) := by
  have hv := spherePoint_dotProduct x
  obtain ⟨h₀, h₀'⟩ := mem_Icc_of_mem_sphere hv 0
  obtain ⟨h₂, h₂'⟩ := mem_Icc_of_mem_sphere hv 2
  rw [sphereEmbedding, sphereShear_apply]
  match i with
  | 0 =>
    change 3 * ((0 : ℕ) : ℝ) - 1 < spherePoint x 0 / 2 ∧
      spherePoint x 0 / 2 < 3 * ((1 : ℕ) : ℝ) - 2
    norm_num
    constructor <;> linarith
  | 1 =>
    change -2 + ((0 : ℕ) : ℝ) * (3 - 1 / 2) < spherePoint x 2 ∧
      spherePoint x 2 < 1 - 4 + ((2 : ℕ) : ℝ) * (3 - 1 / 2)
    norm_num
    constructor <;> linarith

omit [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] in
/-- A linear map sending a positive basis to a frame of the pair sends every positive basis to a
positive frame. -/
theorem exists_positiveFrame_of_basis {o : Manifold.Orientation (𝓡 2)
      (BordismB.ClosedOrientedManifold.sphere 2).carrier}
    {x : (BordismB.ClosedOrientedManifold.sphere 2).carrier} {y : X}
    (R : TangentSpace (𝓡 2) x →ₗ[ℝ] E y) {b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x)} {q : Q}
    (hb : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hq : ∀ i, (⟨y, R (b i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
      ⟨(φ q).proj, (φ q).basis i⟩)
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x))
    (hc : c.orientation = o.toFun x) :
    ∃ z : PositiveFrame φ, ∀ i, (⟨y, R (c (Fin.cast finrank_euclideanSpace_fin.symm i))⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨z.proj, z.vec i⟩ := by
  let c₂ := c.reindex (finCongr finrank_euclideanSpace_fin)
  have hco : (c₂.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := by
    rw [← hc]
    congr 1
    ext i
    simp [c₂]
  refine ⟨.ofCoord q (b.toMatrix c₂).transpose ?_, fun i => ?_⟩
  · rw [Matrix.det_transpose, ← Basis.det_apply]
    exact EmbeddedFrames.det_pos_of_orientation_eq hb hco
  have hi : c (Fin.cast finrank_euclideanSpace_fin.symm i) = c₂ i := by simp [c₂]
  change (⟨y, R (c (Fin.cast finrank_euclideanSpace_fin.symm i))⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
    ⟨(φ q).proj, ∑ j, b.toMatrix c₂ j i • (φ q).basis j⟩
  rw [hi, ← b.sum_repr (c₂ i), map_sum]
  simp only [map_smul, Basis.toMatrix_apply]
  revert hq
  generalize φ q = F
  obtain ⟨y', d⟩ := F
  intro hq
  obtain rfl : y = y' := congrArg TotalSpace.proj (hq 0)
  exact congrArg (TotalSpace.mk _) (Finset.sum_congr rfl fun j _ =>
    congrArg (b.repr (c₂ i) j • ·) (TotalSpace.mk_injective _ (hq j)))

/-- **The sphere as a vertex of the plane**, with the tangent frames which its points complete
to rotations. -/
theorem exists_sphereTuple
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    {k : Fin 2 → ℕ} (hk : k = fun _ => 1) (I : ∀ i, IntSimplex (k i) 0)
    (hbtw : ∀ x i, (I i).b 0 (ExtSimplex.vertex 0) < (sphereEmbedding x).2 i ∧
      (sphereEmbedding x).2 i < (I i).a (Fin.last _) (ExtSimplex.vertex 0)) :
    ∃ (p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k 0)
      (g : (BordismB.ClosedOrientedManifold.sphere 2).carrier → X)
      (A : ∀ x, ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x)),
      p.1.1 = I ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (fun x =>
        Total.toInf ((sphereEmbedding x).1, (sphereEmbedding x).2,
          ExtSimplex.vertex (0 : Fin 1))) ∧
      Continuous g ∧
      Continuous (fun z : (BordismB.ClosedOrientedManifold.sphere 2).carrier ×
          ((Fin 2 → ℝ) × (Fin 2 → ℝ)) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2)) ∧
      (∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
        b.orientation = (BordismB.ClosedOrientedManifold.sphere 2).orientation.toFun x →
        ∃ y : PositiveFrame φ, ∀ i, (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
          sphereEmbedding x (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩) ∧
      (∀ x v, ((Total.toInf ((sphereEmbedding x).1, (sphereEmbedding x).2,
          ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd 2 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v)),
        (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p.1.2 0) ∧
      ∀ q : p.forget.toFamily.total, ∃ (A₃ : StableFrames 2) (u : Q),
        A₃.matrix.det = 1 ∧
        q.1.1 = liftTime (cutDir 0) (1 / 2) (sphereIncl 1 (A₃.matrix (Fin.last 2))) ∧
        CobordismLow.classAt p q = Quotient.mk _ (φ u, fun i : Fin 2 =>
          (liftTime (cutDir 0) (1 / 2)) (sphereIncl 1 (A₃.matrix i.castSucc))) := by
  subst hk
  let S := (BordismB.ClosedOrientedManifold.sphere 2).carrier
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have hinj := injective_sphereEmbedding
  have hd := injective_mfderiv_sphereEmbedding
  obtain ⟨g, A, hg, hAc, hfr⟩ := exists_sphereFrames hφ
  obtain ⟨τ, hτI, hτM⟩ := exists_pBordSimplex_range_of_cuts contMDiff_sphereEmbedding hinj hd I
    (fun x i => ⟨((I i).lt 0 _).trans (hbtw x i).1,
      (hbtw x i).2.trans ((I i).lt (Fin.last 1) _)⟩) fun x i t h1 h2 => by
    exfalso
    fin_cases t
    · exact not_le.2 (hbtw x i).1 h2
    · exact not_le.2 (hbtw x i).2 h1
  obtain ⟨σ, hσI, hσS, hσG⟩ := exists_strSimplex_of_linearMaps contMDiff_sphereEmbedding hinj hd τ
    hτM A hg hAc fun x v hv => by
      obtain ⟨b, q, _, -, -, -, -, hb⟩ := hfr x
      exact eq_zero_of_map_eq_zero b ((A x).comp
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x).toLinearMap)
        (OrthonormalFrameB.basis (φ q)).toBasis (fun i => hb i) hv
  let p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 (fun _ => 1) 0 :=
    ⟨(I, fun _ => σ.graphInf), ⟨2, fun _ => ⟨σ, hσI.trans hτI, rfl⟩⟩,
      fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩
  refine ⟨p, g, A, rfl, hσS, hg, hAc, fun x c hc => ?_, hσG, fun q => ?_⟩
  · obtain ⟨b, u, _, hb, -, -, -, hbu⟩ := hfr x
    exact exists_positiveFrame_of_basis ((A x).comp
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x).toLinearMap) hb hbu c hc
  obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
  have hq : FramedTuple.pointInf q.1 ∈
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E σ.graphInf := hβ
  obtain ⟨x, hx⟩ := hσS.le hq
  obtain ⟨b, u, A₃, -, hrow, hlast, hdet, hbu⟩ := hfr x
  have he : ∀ v : EuclideanSpace ℝ (Fin 3), extendZeroProd 2 2 (sphereShear v) =
      liftTime (cutDir 0) (1 / 2) (sphereIncl 1 v.ofLp) := extendZeroProd_sphereShear
  refine ⟨A₃, u, hdet, ?_, CobordismLow.classAt_eq_of_isRepAt q ⟨β, fun c => ?_⟩⟩
  · rw [hlast, ← he]
    exact Prod.ext (congrArg Prod.fst hx).symm (congrArg (fun z => z.2.1) hx).symm
  · let v := ∑ j, c j • b j
    have hv : (⟨(φ u).proj, ∑ j, c j • (φ u).basis j⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) =
        ⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v)⟩ := by
      revert hbu
      generalize φ u = F
      obtain ⟨y', d⟩ := F
      intro hbu
      obtain rfl : g x = y' := congrArg TotalSpace.proj (hbu 0)
      refine congrArg (TotalSpace.mk _) ?_
      let R := (A x).comp
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x).toLinearMap
      change _ = R (∑ j, c j • b j)
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => (congrArg (c j • ·)
        (TotalSpace.mk_injective _ (hbu j)).symm).trans (R.map_smul _ _).symm
    have hw : ∑ j, c j • (liftTime (cutDir 0) (1 / 2) : Canon.Bordism.Ambient 2 →L[ℝ] _)
          (sphereIncl 1 (A₃.matrix j.castSucc)) =
        extendZeroProd 2 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v) := by
      let L : TangentSpace (𝓡 2) x →ₗ[ℝ] Canon.Bordism.Ambient 2 :=
        (liftTime (cutDir 0) (1 / 2) : Canon.Bordism.Ambient 2 →L[ℝ] _).toLinearMap.comp
          ((sphereIncl 1).comp ((EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap.comp
            (sphereDeriv x).toLinearMap))
      rw [mfderiv_sphereEmbedding, he]
      change _ = L (∑ j, c j • b j)
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ =>
        (congrArg (fun w => c j • liftTime (cutDir 0) (1 / 2) (sphereIncl 1 w)) (hrow j)).trans
          (L.map_smul _ _).symm
    have h := hσG x v
    convert h using 2
    exact Prod.ext hx.symm hw

section Member

variable {X' Q' : Type} [TopologicalSpace X'] {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {φ' : Q' → OrthonormalFrameB 3 E'} {v : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}

/-- The lengths of the square are those of the levels of surfaces. -/
theorem len_cellIndex_eq_surfaceSteps :
    (fun i : Fin 2 => (CobordismLow.DimensionTwo.DualPart.cellIndex 1 1 i).len) =
      fun i : Fin 2 => surfaceSteps i.castSucc :=
  funext fun i => by fin_cases i <;> rfl

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] in
/-- **The square of the sphere from its vertex.** A vertex of the plane on the intervals and the
points of the square of the sphere, with frames of the pair that the points complete to rotations,
has that square as image under any signs positive at the frames of the pair. -/
theorem mapValue_eq_sphereMember (c : C(OrthonormalFrameB 2 E, Signs 2))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin 2) ℝ) b, c (g • b) = g • c b)
    (hcq : ∀ q, c (φ q) = QuotientGroup.mk 1)
    {p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1
      (fun i : Fin 2 => (CobordismLow.DimensionTwo.DualPart.cellIndex 1 1 i).len) 0}
    (hI : p.1.1 = memberIntervals)
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) = range (fun x =>
      Total.toInf ((sphereEmbedding x).1, (sphereEmbedding x).2,
        ExtSimplex.vertex (0 : Fin 1))))
    (hclass : ∀ q : p.forget.toFamily.total, ∃ (A₃ : StableFrames 2) (u : Q),
      A₃.matrix.det = 1 ∧
      q.1.1 = liftTime (cutDir 0) (1 / 2) (sphereIncl 1 (A₃.matrix (Fin.last 2))) ∧
      CobordismLow.classAt p q = Quotient.mk _ (φ u, fun i : Fin 2 =>
        (liftTime (cutDir 0) (1 / 2)) (sphereIncl 1 (A₃.matrix i.castSucc)))) :
    mapValue (CobordismLow.mapPoint c hc)
        (CobordismLow.strToFields (a := SimplexCategory.mk 0) p)
        (fun q => CobordismLow.isAdmissible_mapPoint c hc _ _
          ((CobordismLow.strToFields (a := SimplexCategory.mk 0) p).2.isAdmissible q)) =
      sphereMember := by
  have hmem : ∀ b : Fin 3 → ℝ, b ⬝ᵥ b = 1 → ∃ x,
      spherePoint x = (EuclideanSpace.equiv (Fin 3) ℝ).symm b := fun b hb =>
    ⟨⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm b, mem_sphere_zero_iff_norm.2 (by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, ← hb]
      exact Finset.sum_congr rfl fun j _ => by simp [sq, EuclideanSpace.equiv])⟩, rfl⟩
  refine StructuredFamily.eq_of_value_eq
    (Canon.Bordism.BordismFamily.ext ?_ (funext fun β => Set.ext fun q => ?_))
    fun q hq hq' => ?_
  · refine funext fun i => Canon.Bordism.IntervalFamily.ext (funext₂ fun j s => ?_)
      (funext₂ fun j s => ?_)
    · change (p.1.1 i).a j _ = _
      rw [hI, Subsingleton.elim s default]
      rfl
    · change (p.1.1 i).b j _ = _
      rw [hI, Subsingleton.elim s default]
      rfl
  · have hpart : ∀ q, q ∈ (sphereMember : StructuredFamily _ _ _ _).family.part β ↔
        ∃ b : Fin 3 → ℝ, b ⬝ᵥ b = 1 ∧
          q.1 = liftTime (cutDir 0) (1 / 2) (sphereIncl 1 b) := fun q =>
      ⟨fun h => (sphereMember_spec.1 q).1 (mem_iUnion.2 ⟨β, h⟩), fun h => by
        obtain ⟨γ, hγ⟩ := mem_iUnion.1 ((sphereMember_spec.1 q).2 h)
        obtain rfl : γ = β := Subsingleton.elim (α := Fin 1) _ _
        exact hγ⟩
    rw [hpart q]
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    constructor
    · intro h
      have h' : FramedTuple.pointInf (q.1, stdToExt q.2) ∈
          GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0) := h
      rw [hsupp] at h'
      obtain ⟨x, hx⟩ := h'
      refine ⟨(spherePoint x).ofLp, ?_, ?_⟩
      · exact spherePoint_dotProduct x
      · refine Eq.trans ?_ (extendZeroProd_sphereShear (spherePoint x))
        exact Prod.ext (congrArg Prod.fst hx).symm (congrArg (fun z => z.2.1) hx).symm
    · rintro ⟨b, hb, he⟩
      obtain ⟨x, hx⟩ := hmem b hb
      change FramedTuple.pointInf (q.1, stdToExt q.2) ∈
        GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0)
      rw [hsupp]
      refine ⟨x, ?_⟩
      have he' : extendZeroProd 2 2 (sphereEmbedding x) = q.1 := by
        rw [sphereEmbedding, extendZeroProd_sphereShear, he, hx]
        rfl
      refine Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))
      · exact (congrArg Prod.fst he' :)
      · exact (congrArg Prod.snd he' :)
  · obtain ⟨A₃, u, hdet, hpt, hcl⟩ := hclass
      ⟨(q.1, stdToExt q.2), HigherBord.FramedParamFamily.mem_total_of_mem_pull
        (g := stdIncl 0) hq⟩
    refine Eq.trans ?_ (sphereMember_spec.2 ⟨q, hq'⟩ A₃ hdet hpt).symm
    change CobordismLow.mapPoint c hc (CobordismLow.classAt p _) = _
    rw [hcl]
    exact congrArg (Quotient.mk _) (Prod.ext (hcq u) rfl)

/-- **The square of the sphere is a stabilisable surface.** A vertex of the plane has, with the
signs of the frames, the square of the sphere as image, and its stabilisation is the sphere. -/
theorem exists_sphereVertex
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ q, IsStabilisedFrame Φ (φ q) (φ' (v q)))
    (c : C(OrthonormalFrameB 2 E, Signs 2))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin 2) ℝ) b, c (g • b) = g • c b)
    (hcq : ∀ q, c (φ q) = QuotientGroup.mk 1) :
    ∃ (p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1
        (fun i : Fin 2 => (CobordismLow.DimensionTwo.DualPart.cellIndex 1 1 i).len) 0)
      (p' : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1
        (fun i : Fin 2 => surfaceSteps i.castSucc) 0),
      p ≍ p' ∧
      IsSurface φ' (stabiliseTuple (k := surfaceSteps) Φ hΦ p')
        (BordismB.ClosedOrientedManifold.sphere 2).orientation sphereEmbedding ∧
      mapValue (CobordismLow.mapPoint c hc)
          (CobordismLow.strToFields (a := SimplexCategory.mk 0) p)
          (fun q => CobordismLow.isAdmissible_mapPoint c hc _ _
            ((CobordismLow.strToFields (a := SimplexCategory.mk 0) p).2.isAdmissible q)) =
        sphereMember := by
  obtain ⟨p, g, A, hI, hsupp, hg, hAc, hpos, hA, hclass⟩ := exists_sphereTuple hφ
    (funext fun i => by fin_cases i <;> rfl) memberIntervals sphereEmbedding_mem_gap
  suffices hrec : ∀ (k : Fin 2 → ℕ) (_ : k = fun i : Fin 2 => surfaceSteps i.castSucc)
      (t : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k 0),
      (∀ x i, (t.1.1 i).b 0 (ExtSimplex.vertex 0) < (sphereEmbedding x).2 i ∧
        (sphereEmbedding x).2 i < (t.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) →
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (t.1.2 0) = range (fun x =>
        Total.toInf ((sphereEmbedding x).1, (sphereEmbedding x).2,
          ExtSimplex.vertex (0 : Fin 1))) →
      (∀ x v, ((Total.toInf ((sphereEmbedding x).1, (sphereEmbedding x).2,
          ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd 2 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v)),
        (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) sphereEmbedding x v)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ t.1.2 0) →
      ∃ p' : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1
          (fun i : Fin 2 => surfaceSteps i.castSucc) 0,
        t ≍ p' ∧ IsSurface φ' (stabiliseTuple (k := surfaceSteps) Φ hΦ p')
          (BordismB.ClosedOrientedManifold.sphere 2).orientation sphereEmbedding by
    obtain ⟨p', hp', hsurf⟩ := hrec _ len_cellIndex_eq_surfaceSteps p
      (hI ▸ sphereEmbedding_mem_gap) hsupp hA
    exact ⟨p, p', hp', hsurf, mapValue_eq_sphereMember c hc hcq hI hsupp hclass⟩
  rintro k rfl t hbtw hs hA'
  exact ⟨t, HEq.rfl, Stabilise.isSurface_stabiliseTuple hΦ hframe contMDiff_sphereEmbedding
    injective_sphereEmbedding injective_mfderiv_sphereEmbedding t hbtw hs hg A hAc hpos hA'⟩

end Member

end FusionFieldTheory.Normalisation
