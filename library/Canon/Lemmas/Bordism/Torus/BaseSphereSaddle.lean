/-
The saddle over a point for spherophilic structures.
-/
import Canon.Bordism.Higher.Spherophilic
import Canon.Lemmas.Bordism.Torus.BaseHyperbolicSaddle
import Canon.Lemmas.Bordism.Torus.BaseSphereHyperboloid
import Canon.Lemmas.Topology.LocalDegree
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The saddle over a point for spherophilic structures

A frame of the bundle of a spherophilic structure can be joined to the frame of a structure on the
sphere at a pole: frames continue along paths, and two of one orientation are joined in the
linear group, while a reflection changes the orientation.  So every structure on the plane is
either half of the hyperboloid with a structure from the sphere, and the saddles are invertible.

## Main results

* `HigherBord.Torus.exists_sphereStructure_of_isSpherophilic`: structures on the sphere.
* `HigherBord.Torus.exists_isHalf_sphereHyperStr`: either half.
* `HigherBord.Torus.saddleInvertible_of_isSpherophilic`: the saddles.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold Matrix
open scoped ContDiff unitInterval RealInnerProductSpace

namespace HigherBord.Torus

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}

/-- A spherophilic structure has a structure on the sphere in every component. -/
theorem exists_sphereStructure_of_isSpherophilic (hX : IsSpherophilic F E) (hn : n = 2) (x : X) :
    ∃ S : StructuredSubset F E n (EuclideanSpace ℝ (Fin 3)), S.carrier = Metric.sphere 0 1 ∧
      ∀ v, Joined x (S.base v) := by
  subst hn
  obtain ⟨f, triv, hf, hj, hc⟩ := hX x
  exact ⟨{ carrier := Metric.sphere 0 1
           isSubmanifold := isSubmanifold_unitSphere
           base := f
           continuous_base := hf
           triv := triv
           continuous_triv := hc.comp (f := fun q :
               {w : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) // w.1 ∈ Metric.sphere 0 1 ∧
                 w.2 ∈ tangentSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) w.1} =>
               (⟨(⟨q.1.1, q.2.1⟩, q.1.2), q.2.2⟩ :
                 {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 3) //
                   p.2 ∈ tangentSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
                     (p.1 : EuclideanSpace ℝ (Fin 3))}))
             ((((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
               (continuous_snd.comp continuous_subtype_val)).subtype_mk _) }, rfl, hj⟩

section Pole

/-- The pole of sign `ε`. -/
def spherePole (ε : ℝ) : EuclideanSpace ℝ (Fin 3) := solidVec ![0, 0, ε]

/-- The inclusion of the plane of `(x, y)`. -/
def poleVector : (Fin (1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := solidVec ![p 0, p 1, 0]
  map_add' p q := by rw [← map_add]; simp
  map_smul' c p := by rw [RingHom.id_apply, ← map_smul]; simp

/-- The poles are on the sphere. -/
theorem spherePole_mem {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    spherePole ε ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rcases hε with rfl | rfl <;> simp [spherePole, solidVec]

/-- The inner product with a pole. -/
theorem inner_spherePole (ε : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ⟪spherePole ε, w⟫ = ε * w 2 := by
  simp [spherePole, solidVec, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The plane of `(x, y)` is tangent at the poles. -/
theorem poleVector_mem {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (p : (Fin (1 + 1) → ℝ)) :
    poleVector p ∈ tangentSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (spherePole ε) :=
  (mem_tangentSpace_unitSphere (spherePole_mem hε)).2 (by
    rw [inner_spherePole]
    simp [poleVector, solidVec])

/-- The plane of `(x, y)` as the tangent plane at a pole. -/
def poleEquiv {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (Fin (1 + 1) → ℝ) ≃ₗ[ℝ]
      tangentSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (spherePole ε) :=
  LinearEquiv.ofBijective (poleVector.codRestrict _ (poleVector_mem hε)) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun p h => ?_, fun w => ⟨![w.1 0, w.1 1], ?_⟩⟩
    · have h' : (![p 0, p 1, 0] : Fin 3 → ℝ) = 0 :=
        solidVec.injective ((congrArg Subtype.val h).trans (map_zero _).symm)
      exact funext (Fin.forall_fin_two.2 ⟨congrFun h' 0, congrFun h' 1⟩)
    · have h := (mem_tangentSpace_unitSphere (spherePole_mem hε)).1 w.2
      rw [inner_spherePole] at h
      have h2 : w.1 2 = 0 :=
        (mul_eq_zero.1 h).resolve_left (by rcases hε with rfl | rfl <;> norm_num)
      refine Subtype.ext (PiLp.ext fun j => ?_)
      fin_cases j <;> simp [poleVector, solidVec, h2]

/-- The reflection `x ↦ -x` of space. -/
def axisFlip : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).trans (ContinuousLinearEquiv.piCongrRight fun j =>
    if j = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ)).trans
      (EuclideanSpace.equiv (Fin 3) ℝ).symm

/-- The reflection in coordinates. -/
theorem axisFlip_apply (w : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    axisFlip w j = if j = 0 then -w j else w j := by
  by_cases h : j = 0 <;> simp [axisFlip, h]

/-- The reflection keeps the sphere and its tangent planes. -/
theorem inner_axisFlip (v w : EuclideanSpace ℝ (Fin 3)) : ⟪axisFlip v, axisFlip w⟫ = ⟪v, w⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, axisFlip_apply]

/-- A structure on the sphere reflected by `x ↦ -x`. -/
def flipStr (S : StructuredSubset F E n (EuclideanSpace ℝ (Fin 3)))
    (hS : S.carrier = Metric.sphere 0 1) :
    StructuredSubset F E n (EuclideanSpace ℝ (Fin 3)) :=
  have hmem : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, axisFlip v ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun v hv => by
      rw [mem_sphere_zero_iff_norm] at hv ⊢
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, inner_axisFlip,
        real_inner_self_eq_norm_sq, hv]
  S.comap (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hS ▸ S.isSubmanifold) (g := axisFlip)
    (L := fun _ => (axisFlip : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (fun v hv => hS.symm ▸ hmem v hv)
    (fun v hv u hu => by
      rw [hS]
      exact (mem_tangentSpace_unitSphere (hmem v hv)).2
        ((inner_axisFlip v u).trans ((mem_tangentSpace_unitSphere hv).1 hu)))
    (fun _ _ u _ h => axisFlip.injective (h.trans (map_zero _).symm))
    axisFlip.continuous.continuousOn continuousOn_const

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- At the poles the reflection is the one of the plane. -/
theorem total_flipStr (S : StructuredSubset F E n (EuclideanSpace ℝ (Fin 3)))
    (hS : S.carrier = Metric.sphere 0 1)
    {ε : ℝ} (p : (Fin (1 + 1) → ℝ)) (hv : spherePole ε ∈ (flipStr S hS).carrier)
    (hu : poleVector p ∈ tangentSpace (flipStr S hS).carrier (spherePole ε))
    (hv' : spherePole ε ∈ S.carrier)
    (hu' : poleVector (Matrix.mulVec (diagonal ![-1, 1]) p) ∈
      tangentSpace S.carrier (spherePole ε)) :
    (flipStr S hS).total ⟨_, hv⟩ ⟨_, hu⟩ = S.total ⟨_, hv'⟩ ⟨_, hu'⟩ := by
  refine S.total_congr (PiLp.ext fun j => ?_) (PiLp.ext fun j => ?_)
  · show axisFlip (spherePole ε) j = spherePole ε j
    rw [axisFlip_apply]
    fin_cases j <;> simp [spherePole, solidVec]
  · show axisFlip (poleVector p) j = poleVector (Matrix.mulVec (diagonal ![-1, 1]) p) j
    rw [axisFlip_apply]
    fin_cases j <;> simp [poleVector, solidVec]

end Pole

omit [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- Two frames over equal points differ by an invertible matrix. -/
theorem exists_matrix_of_frames {b b' : X} (h : b' = b) (l : (Fin (1 + 1) → ℝ) ≃ₗ[ℝ] E b)
    (m : (Fin (1 + 1) → ℝ) ≃ₗ[ℝ] E b') :
    ∃ A : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ, A.det ≠ 0 ∧
      ∀ p, TotalSpace.mk' F b' (m p) = TotalSpace.mk' F b (l (A *ᵥ p)) := by
  subst h
  refine ⟨LinearMap.toMatrix' (m.trans l.symm).toLinearMap, ?_, fun p => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' _).ne_zero
  · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    simp

variable {κ : Type} [Fintype κ] [IsEmpty κ] {a : κ → ℕ}

/-- The coordinates of the plane changed by `Φ`. -/
def planeCoords (Φ : PlaneSpace a ≃L[ℝ] PlaneSpace a) : PlaneSpace a ≃ₗ[ℝ] (Fin (1 + 1) → ℝ) :=
  LinearEquiv.ofBijective ((LinearMap.snd ℝ _ (Fin (1 + 1) → ℝ)).comp
    (Φ.symm : PlaneSpace a →ₗ[ℝ] PlaneSpace a))
    ⟨fun _ _ h => Φ.symm.injective (Prod.ext (Subsingleton.elim _ _) h),
      fun p => ⟨Φ ((0 : (i : κ) → Fin (a i + 1) → ℝ), p), by simp⟩⟩

/-- A structure on the plane is a half of the hyperboloid with the structure from the sphere, if
its frame is joined to the one at the pole up to a matrix of positive determinant. -/
theorem isHalf_sphereHyperStr_of_matrix (S : StructuredSubset F E n (EuclideanSpace ℝ (Fin 3)))
    (hS : S.carrier = Metric.sphere 0 1) (hn : n = ∑ i, a i + 2)
    {M : StructuredSubset F E n (PlaneSpace a)} (hM : M.carrier = univ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (Φ : PlaneSpace a ≃L[ℝ] PlaneSpace a) {γ : I → X} (hγ : Continuous γ)
    (ℓ : ∀ s, (Fin (1 + 1) → ℝ) ≃ₗ[ℝ] E (γ s))
    (hℓ : Continuous fun q : I × (Fin (1 + 1) → ℝ) => TotalSpace.mk' F (γ q.1) (ℓ q.1 q.2))
    (h0 : ∀ u, M.total ⟨0, StructuredSubset.mem_carrier hM 0⟩
      ⟨u, StructuredSubset.mem_tangentSpace_carrier hM 0 u⟩ =
        TotalSpace.mk' F (γ 0) (ℓ 0 (Φ.symm u).2))
    {A : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ} (hA : 0 < A.det)
    (h1 : ∀ p (hv : spherePole ε ∈ S.carrier)
      (hu : poleVector p ∈ tangentSpace S.carrier (spherePole ε)),
      S.total ⟨_, hv⟩ ⟨_, hu⟩ = TotalSpace.mk' F (γ 1) (ℓ 1 (A *ᵥ p))) :
    IsHalf (sphereHyperStr (a := a) S hS hn) M ε Φ := by
  obtain ⟨Γ, hΓ, hΓ0, hΓ1, hΓd⟩ := Matrix.isJoinedOne_of_det_pos hA
  let T : I → ((Fin (1 + 1) → ℝ) ≃ₗ[ℝ] (Fin (1 + 1) → ℝ)) := fun s => LinearEquiv.ofInjectiveEndo
    (Matrix.toLin' (Γ (1 - (s : ℝ))))
    (fun p q h => mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (hΓd _).isUnit) h)
  have hT : ∀ s p, T s p = Γ (1 - (s : ℝ)) *ᵥ p := fun s p => rfl
  let Cw : PlaneSpace a ≃ₗ[ℝ] (Fin (1 + 1) → ℝ) := planeCoords Φ
  have hCw : ∀ u, Cw u = (Φ.symm u).2 := fun u => rfl
  refine isHalf_of_frames rfl hM hε Φ hγ (fun s => Cw.trans ((T s).trans (ℓ s))) ?_ (fun u => ?_)
    fun u hv hu => ?_
  · refine hℓ.comp (f := fun q : I × PlaneSpace a => (q.1, T q.1 (Cw q.2)))
      (continuous_fst.prodMk ?_)
    simp only [hT, hCw]
    exact (hΓ.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).matrix_mulVec
      (continuous_snd.comp (Φ.symm.continuous.comp continuous_snd))
  · rw [h0]
    show _ = TotalSpace.mk' F (γ 0) (ℓ 0 (T 0 (Cw u)))
    rw [hT, hCw]
    simp [hΓ1]
  · have hp : spherePole ε ∈ S.carrier := hS ▸ spherePole_mem hε
    have hp' : poleVector (Φ.symm u).2 ∈ tangentSpace S.carrier (spherePole ε) :=
      hS ▸ poleVector_mem hε _
    show _ = TotalSpace.mk' F (γ 1) (ℓ 1 (T 1 (Cw u)))
    rw [hT, hCw, show Γ (1 - ((1 : I) : ℝ)) = A by simp [hΓ0], ← h1 _ hp hp']
    have hn1 : ‖spherePole ε‖ = 1 := mem_sphere_zero_iff_norm.1 (spherePole_mem hε)
    refine S.total_congr ?_ ?_
    · show ‖spherePole ε‖⁻¹ • spherePole ε = spherePole ε
      rw [hn1, inv_one, one_smul]
    · show radialLift (spherePole ε) (poleVector (Φ.symm u).2) = poleVector (Φ.symm u).2
      rw [radialLift_apply, hn1,
        (mem_tangentSpace_unitSphere (spherePole_mem hε)).1 (poleVector_mem hε _)]
      simp

/-- **Every structure on the plane is either half** of the hyperboloid with a structure from the
sphere, if the bundle is spherophilic. -/
theorem exists_isHalf_sphereHyperStr (hX : IsSpherophilic F E) (hn : n = ∑ i, a i + 2)
    (M : StructuredSubset F E n (PlaneSpace a)) (hM : M.carrier = univ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (Φ : PlaneSpace a ≃L[ℝ] PlaneSpace a) :
    ∃ (S : StructuredSubset F E n (EuclideanSpace ℝ (Fin 3))) (hS : S.carrier = Metric.sphere 0 1),
      IsHalf (sphereHyperStr (a := a) S hS hn) M ε Φ := by
  let z : M.carrier := ⟨0, StructuredSubset.mem_carrier hM 0⟩
  obtain ⟨S, hS, hj⟩ := exists_sphereStructure_of_isSpherophilic hX
    (show n = 2 by simp [hn]) (M.base z)
  have hq : spherePole ε ∈ S.carrier := hS ▸ spherePole_mem hε
  obtain ⟨γ⟩ := hj ⟨_, hq⟩
  let l₀ : (Fin (1 + 1) → ℝ) ≃ₗ[ℝ] E (M.base z) :=
    (planeCoords Φ).symm.trans ((LinearEquiv.ofTop _
        (StructuredSubset.tangentSpace_carrier_eq_top hM 0)).symm.trans (M.triv z))
  obtain ⟨l, hl⟩ : ∃ l : (Fin (1 + 1) → ℝ) ≃ₗ[ℝ] E (γ 0), ∀ p,
      TotalSpace.mk' F (γ 0) (l p) = TotalSpace.mk' F (M.base z) (l₀ p) := by
    rw [γ.source]
    exact ⟨l₀, fun _ => rfl⟩
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_frames_of_path (F := F) γ.continuous l
  have h0 : ∀ u, M.total z ⟨u, StructuredSubset.mem_tangentSpace_carrier hM 0 u⟩ =
      TotalSpace.mk' F (γ 0) (ℓ 0 (Φ.symm u).2) := fun u => by
    rw [hℓ0, hl]
    exact M.total_congr rfl ((planeCoords Φ).symm_apply_apply u).symm
  let m : (Fin (1 + 1) → ℝ) ≃ₗ[ℝ] E (S.base ⟨_, hq⟩) :=
    ((poleEquiv hε).trans (LinearEquiv.ofEq _ _
      (show _ = tangentSpace S.carrier (spherePole ε) by rw [hS]))).trans (S.triv ⟨_, hq⟩)
  obtain ⟨A, hA, hAm⟩ := exists_matrix_of_frames γ.target.symm (ℓ 1) m
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · refine ⟨flipStr S hS, rfl, isHalf_sphereHyperStr_of_matrix _ rfl hn hM hε Φ γ.continuous ℓ hℓ h0
      (A := A * diagonal ![-1, 1]) ?_ fun p hv hu => ?_⟩
    · rw [det_mul, det_diagonal, Fin.prod_univ_two]
      simpa using hneg
    · rw [← mulVec_mulVec, total_flipStr S hS p hv hu hq (hS ▸ poleVector_mem hε _)]
      exact hAm _
  · exact ⟨S, hS, isHalf_sphereHyperStr_of_matrix S hS hn hM hε Φ γ.continuous ℓ hℓ h0 hpos
      fun p _ _ => hAm p⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **The saddles over a point are invertible** when the circles are and the tangential structure
is spherophilic. -/
theorem saddleInvertible_of_isSpherophilic (hC : IsSymmetricMonoidalComplete C)
    (hX : IsSpherophilic F E) (hn : n = ∑ i, a i + 2)
    (hP : ClosedInvertible Z (sphereDims a 1)) : SaddleInvertible Z a := by
  refine saddleInvertible_of_hyperboloids hC hn hP fun M hM => ?_
  have hM' : M.carrier = univ :=
    hM.trans (eq_univ_of_forall fun v => ⟨isEmptyElim, mem_univ _⟩)
  obtain ⟨R, hR, hRh⟩ := exists_isHalf_sphereHyperStr hX hn M hM' (ε := -1) (Or.inr rfl)
    (ContinuousLinearEquiv.refl ℝ _)
  obtain ⟨W, hW, hWh⟩ := exists_isHalf_sphereHyperStr hX hn M hM' (ε := 1) (Or.inl rfl)
    (planeSwap a)
  exact ⟨⟨_, rfl, hasPlaneSheets_sphereHyperStr R hR hn, hRh⟩,
    _, rfl, hasPlaneSheets_sphereHyperStr W hW hn, hWh⟩

end HigherBord.Torus
