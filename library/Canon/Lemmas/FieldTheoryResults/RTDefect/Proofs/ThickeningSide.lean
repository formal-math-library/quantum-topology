/-
The side of a thickened surface on which a tetrahedron over one of its triangles lies.
-/
import Canon.DefectTQFT.Proofs.RTDefect.RealisedOrientation.Realisations
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.TriangleChart
import Canon.Lemmas.DefectTQFT.RTDefect.FlatGraph.Thickened
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The side of a tetrahedron over a thickened triangle

A surface thickened in an oriented three-manifold is triangulated compatibly with the manifold
when a triangle of the surface is a face of a tetrahedron.  Then the sign of the tetrahedron, the
sign of the triangle and the place of the further vertex tell on which side of the surface the
tetrahedron leaves the middle of the triangle: the sign of the normal coordinate is their product.

## Main results

* `FieldTheoryResults.RTDefect.eventually_normal_pos_thickening`
-/

open Set Filter Topology Module Function DefectTQFT.RTDefect AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- A plane with a line in space. -/
def spaceSplit : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  (((EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +
      (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).prod
    (EuclideanSpace.proj (2 : Fin 3))

/-- The coordinates of the plane and the line. -/
theorem spaceSplit_apply (u : EuclideanSpace ℝ (Fin 3)) :
    spaceSplit u = (!₂[u 0, u 1], u 2) := by
  refine Prod.ext ?_ rfl
  ext l
  fin_cases l <;> simp [spaceSplit]

/-- Space is the plane followed by the line, with orientations. -/
theorem preservesAt_spaceSplit (u : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      ((Manifold.Orientation.euclidean 2).prod
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)) spaceSplit u ∧
    HasMFDerivAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) spaceSplit u spaceSplit := by
  have hd : HasMFDerivAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) spaceSplit u spaceSplit :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp spaceSplit).hasFDerivAt
      |>.hasMFDerivAt.prodMk
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp spaceSplit
          ).hasFDerivAt.hasMFDerivAt
  refine ⟨?_, hd⟩
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 2 + 1 := by simp [finrank_prod]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 2 + 1)
    finrank_euclideanSpace_fin h3 (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod (Basis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv) (Basis.orientation_reindex _ _).symm ?_ ?_
  · have he : (Manifold.Orientation.euclidean 2).toFun (spaceSplit u).1 =
        (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation :=
      (Basis.orientation_reindex _ _).symm
    refine Eq.trans ?_ (Orientation.prod_reindex_orientation (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ)
      finrank_euclideanSpace_fin (finrank_self ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (Basis.singleton (Fin 1) ℝ) h3.symm)
    exact congrArg (fun x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) => Orientation.prod (R := ℝ) (F := ℝ) x
        (show _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) from lineOrientation)) he
  · have h0 : finSumFinEquiv.symm (0 : Fin (2 + 1)) = (Sum.inl 0 : Fin 2 ⊕ Fin 1) := by decide
    have h1 : finSumFinEquiv.symm (1 : Fin (2 + 1)) = (Sum.inl 1 : Fin 2 ⊕ Fin 1) := by decide
    have h2 : finSumFinEquiv.symm (2 : Fin (2 + 1)) = (Sum.inr 0 : Fin 2 ⊕ Fin 1) := by decide
    have key : 0 < (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod
        (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv).det
          fun i => spaceSplit ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp [Basis.toMatrix_apply, spaceSplit_apply, h0, h1, h2]
    exact key.trans_eq (congrArg _ (funext fun i => (DFunLike.congr_fun hd.mfderiv _).symm))

/-- The weights at the vertices of a tetrahedron in coordinates over the face opposite its `k`th
vertex: two of that face and that of this vertex. -/
private def sideWeight (k : Fin 4) (u : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  k.insertNth (u 2) ![1 - u 0 - u 1 - u 2, u 0, u 1]

/-- The differential of the weights. -/
private def sideLinear (k : Fin 4) : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 4 → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => k.insertNth (u 2) ![-u 0 - u 1 - u 2, u 0, u 1]
      map_add' := fun u u' => funext fun i => by
        refine k.succAboveCases ?_ (fun j => ?_) i <;> simp
        fin_cases j <;> simp
        ring
      map_smul' := fun r u => funext fun i => by
        refine k.succAboveCases ?_ (fun j => ?_) i <;> simp
        fin_cases j <;> simp
        ring }

private theorem sideLinear_apply (k : Fin 4) (u : EuclideanSpace ℝ (Fin 3)) :
    sideLinear k u = k.insertNth (u 2) ![-u 0 - u 1 - u 2, u 0, u 1] :=
  rfl

private theorem sideWeight_eq (k : Fin 4) :
    sideWeight k = fun u => sideWeight k 0 + sideLinear k u := by
  funext u i
  refine k.succAboveCases ?_ (fun j => ?_) i
  · simp [sideWeight, sideLinear_apply]
  · simp [sideWeight, sideLinear_apply]
    fin_cases j <;> simp
    ring

private theorem sum_sideWeight (k : Fin 4) (u : EuclideanSpace ℝ (Fin 3)) :
    ∑ i, sideWeight k u i = 1 := by
  rw [Fin.sum_univ_succAbove _ k]
  simp [sideWeight, Fin.sum_univ_three]
  ring

/-- The affine coordinates of the tetrahedron in those over the face. -/
private def sideChange (k : Fin 4) (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => sideWeight k u j.succ

private theorem coords_sideChange (k : Fin 4) (u : EuclideanSpace ℝ (Fin 3)) :
    coords (sideChange k u) = sideWeight k u := by
  have h := sum_sideWeight k u
  rw [Fin.sum_univ_succ] at h
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [coords, Fin.cons_zero, sideChange]
    linarith
  · simp [coords, sideChange]

/-- The differential of the change of coordinates. -/
private def sideChangeDeriv (k : Fin 4) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun j => sideLinear k u j.succ
      map_add' := fun u u' => by ext j; simp
      map_smul' := fun r u => by ext j; simp }

private theorem hasFDerivAt_sideChange (k : Fin 4) (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (sideChange k) (sideChangeDeriv k) u := by
  have h : sideChange k = fun u => sideChange k 0 + sideChangeDeriv k u := by
    funext u
    ext j
    simp [sideChange, sideChangeDeriv, congrFun (congrFun (sideWeight_eq k) u) j.succ]
  rw [h]
  exact (sideChangeDeriv k).hasFDerivAt.const_add _

private theorem det_sideChangeDeriv (k : Fin 4) :
    LinearMap.det (sideChangeDeriv k : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (((-1) ^ (3 - (k : ℕ)) : ℤˣ) : ℤ) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  have e : ∀ j l, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (sideChangeDeriv k : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) j l =
        sideLinear k (EuclideanSpace.single l 1) j.succ := fun j l => by
    simp [LinearMap.toMatrix_apply, sideChangeDeriv]
  simp only [e, sideLinear_apply]
  fin_cases k <;> simp [Fin.insertNth, Fin.succAboveCases, Fin.castPred, Fin.castLT]

/-- A point with given weights of sum one at the vertices of a listing has no others. -/
private theorem eq_linearCombination {n : ℕ} {v : Fin 4 → Fin n} (hv : Injective v)
    {z : Fin n → ℝ} (hz : z ∈ stdSimplex ℝ (Fin n)) {w : Fin 4 → ℝ} (hw : ∑ i, w i = 1)
    (h : ∀ i, z (v i) = w i) :
    z = ∑ i, w i • (Pi.single (v i) 1 : Fin n → ℝ) := by
  funext p
  by_cases hp : p ∈ Finset.univ.image v
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    simp [h, Pi.single_apply, hv.eq_iff]
  · have hs : ∑ q ∈ Finset.univ.image v, z q = 1 := by
      rw [Finset.sum_image fun _ _ _ _ e => hv e]
      simp only [h, hw]
    have h1 := hz.2
    rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image v)), hs, add_eq_right] at h1
    rw [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => hz.1 i).1 h1 p
      (Finset.mem_sdiff.2 ⟨Finset.mem_univ p, hp⟩), Finset.sum_apply]
    exact (Finset.sum_eq_zero fun i _ => by
      rw [Pi.smul_apply, Pi.single_eq_of_ne fun e => hp (Finset.mem_image.2 ⟨i, by simp, e.symm⟩),
        smul_zero]).symm

/-- The vertices `v` weighted. -/
private def weightedVertices {n : ℕ} (v : Fin 4 → Fin n) :
    (Fin 4 → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    (Fintype.linearCombination ℝ fun i => (Pi.single (v i) 1 : Fin n → ℝ))

private theorem weightedVertices_eq {n : ℕ} (v : Fin 4 → Fin n) (w : Fin 4 → ℝ) :
    weightedVertices v w = ∑ i, w i • (Pi.single (v i) 1 : Fin n → ℝ) := by
  simp [weightedVertices, Fintype.linearCombination_apply]

private theorem weightedVertices_apply {n : ℕ} {v : Fin 4 → Fin n} (hv : Injective v)
    (w : Fin 4 → ℝ) (i : Fin 4) : weightedVertices v w (v i) = w i := by
  simp [weightedVertices_eq, Pi.single_apply, hv.eq_iff]

private theorem weightedVertices_of_notMem {n : ℕ} (v : Fin 4 → Fin n) (w : Fin 4 → ℝ) {p : Fin n}
    (hp : p ∉ Finset.univ.image v) : weightedVertices v w p = 0 := by
  rw [weightedVertices_eq, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Pi.smul_apply, Pi.single_eq_of_ne fun e => hp (Finset.mem_image.2 ⟨i, by simp, e.symm⟩),
      smul_zero]

private theorem sum_weightedVertices {n : ℕ} {v : Fin 4 → Fin n} (hv : Injective v)
    (w : Fin 4 → ℝ) : ∑ p, weightedVertices v w p = ∑ i, w i := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image v))
      fun p _ hp => weightedVertices_of_notMem v w hp,
    Finset.sum_image fun _ _ _ _ e => hv e]
  simp only [weightedVertices_apply hv]

private theorem hasFDerivAt_weightedVertices {n : ℕ} (v : Fin 4 → Fin n) (k : Fin 4)
    (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun u => weightedVertices v (sideWeight k u))
      ((weightedVertices v).comp (sideLinear k)) u := by
  rw [sideWeight_eq k]
  exact (weightedVertices v).hasFDerivAt.comp u ((sideLinear k).hasFDerivAt.const_add _)

private theorem mem_closedFace_weightedVertices {n : ℕ} {v : Fin 4 → Fin n} (hv : Injective v)
    {k : Fin 4} {u : EuclideanSpace ℝ (Fin 3)} (hu : ∀ i, 0 ≤ sideWeight k u i) :
    weightedVertices v (sideWeight k u) ∈ closedFace (Finset.univ.image v) :=
  ⟨⟨fun p => by
    by_cases hp : p ∈ Finset.univ.image v
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      simpa [weightedVertices_apply hv] using hu i
    · exact (weightedVertices_of_notMem v _ hp).ge,
    (sum_weightedVertices hv _).trans (sum_sideWeight k u)⟩,
    fun p hp => weightedVertices_of_notMem v _ hp⟩

private theorem eventually_sideWeight_pos (k : Fin 4) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ i, 0 < sideWeight k u i) : ∀ᶠ p in 𝓝 u, ∀ i, 0 < sideWeight k p i := by
  refine eventually_all.2 fun i => ?_
  have hc : Continuous fun p => sideWeight k p i := by
    rw [sideWeight_eq k]
    exact (continuous_apply i).comp (continuous_const.add (sideLinear k).continuous)
  exact hc.continuousAt.eventually (lt_mem_nhds (hu i))

/-- The plane of the face in space. -/
private def faceInclusion : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

private theorem faceInclusion_apply (q : EuclideanSpace ℝ (Fin 2)) :
    faceInclusion q = !₂[q 0, q 1, 0] := by
  ext j
  fin_cases j <;> simp [faceInclusion]

variable {F : BordismB.ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {Φ : F.carrier × ℝ → X}

/-- A positive chart of the surface thickened is one of the manifold. -/
private theorem exists_thickenedChart (hΦ : IsThickening o Φ)
    {χ₂ : OpenPartialHomeomorph F.carrier (EuclideanSpace ℝ (Fin 2))} {x₀ : F.carrier}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ χ₂.target) (hmid : χ₂.symm 0 = x₀)
    (hχ₂s : ContMDiffOn (𝓡 2) (𝓡 2) ∞ χ₂.symm χ₂.target)
    (hχ₂o : ∀ y ∈ χ₂.target,
      (Manifold.Orientation.euclidean 2).PreservesAt F.orientation χ₂.symm y) :
    ∃ χ : X → EuclideanSpace ℝ (Fin 3),
      ContinuousAt (Prod.map χ₂.symm id ∘ spaceSplit) 0 ∧
      (Prod.map χ₂.symm id ∘ spaceSplit) 0 = (x₀, (0 : ℝ)) ∧
      (∀ᶠ u in 𝓝 0, χ (Φ ((Prod.map χ₂.symm id ∘ spaceSplit) u)) = u) ∧
      ∀ᶠ x in 𝓝 (Φ (x₀, 0)), ContMDiffAt (𝓡∂ (2 + 1)) (𝓡 3) 1 χ x ∧
        o.PreservesAt (Manifold.Orientation.euclidean 3) χ x ∧
        Φ ((Prod.map χ₂.symm id ∘ spaceSplit) (χ x)) = x := by
  have hsplit0 : spaceSplit 0 = ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) := map_zero _
  -- the thickened chart
  set e : EuclideanSpace ℝ (Fin 3) → F.carrier × ℝ := Prod.map χ₂.symm id ∘ spaceSplit with he
  have he0 : e 0 = (x₀, 0) := by rw [he, comp_apply, hsplit0, Prod.map_apply, hmid]; rfl
  have hes : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ e u := by
    have hev : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), (spaceSplit u).1 ∈ χ₂.target :=
      (continuous_fst.comp spaceSplit.continuous).continuousAt.preimage_mem_nhds
        (χ₂.open_target.mem_nhds (by rw [comp_apply, hsplit0]; exact h0))
    filter_upwards [hev] with u hu
    refine ((hχ₂s.contMDiffAt (χ₂.open_target.mem_nhds hu)).comp u ?_).prodMk
      (((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp spaceSplit).contDiff
        |>.contMDiff.contMDiffAt)
    exact ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp spaceSplit).contDiff
      |>.contMDiff.contMDiffAt
  set Ψ : EuclideanSpace ℝ (Fin 3) → X := Φ ∘ e with hΨ
  have hΨo : (Manifold.Orientation.euclidean 3).PreservesAt o Ψ 0 := by
    obtain ⟨hs, hsd⟩ := preservesAt_spaceSplit 0
    have hκ : MDifferentiableAt (𝓡 2) (𝓡 2) χ₂.symm (0 : EuclideanSpace ℝ (Fin 2)) :=
      (hχ₂s.contMDiffAt (χ₂.open_target.mem_nhds h0)).mdifferentiableAt (by simp)
    have hm : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map χ₂.symm id)
        (spaceSplit 0) := by
      rw [hsplit0]; exact hκ.prodMap mdifferentiableAt_id
    refine Manifold.Orientation.PreservesAt.comp (o' := F.orientation.prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)) (he0 ▸ hΦ.2.2 x₀) ?_
      (hΦ.1.mdifferentiableAt (by simp)) (hm.comp 0 hsd.mdifferentiableAt)
    refine Manifold.Orientation.PreservesAt.comp ?_ hs hm hsd.mdifferentiableAt
    rw [hsplit0]
    exact (hχ₂o 0 h0).prodMap (Manifold.Orientation.preservesAt_id _ _) hκ mdifferentiableAt_id
  have hΨbij : Bijective (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) Ψ 0) := by
    obtain ⟨A, hA, -⟩ := hΨo
    exact ⟨fun p q h => A.injective ((hA p).trans (h.trans (hA q).symm)),
      fun q => ⟨A.symm q, (hA _).symm.trans (A.apply_symm_apply q)⟩⟩
  have hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ Ψ 0 :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (hes.mono fun u hu => hΦ.1.contMDiffAt.comp u hu) hΨbij
  set χ := hloc.localInverse with hχdef
  have hleft : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), χ (Ψ u) = u :=
    hloc.localInverse_eventuallyEq_left
  have hright : ∀ᶠ x in 𝓝 (Ψ 0), Ψ (χ x) = x := hloc.localInverse_eventuallyEq_right
  have hχ0 : χ (Ψ 0) = 0 := hleft.self_of_nhds
  have hχs : ContMDiffAt (𝓡∂ (2 + 1)) (𝓡 3) 1 χ (Ψ 0) :=
    hloc.localInverse_contMDiffAt.of_le (by simp)
  have hΨd : MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) Ψ 0 := hloc.mdifferentiableAt (by simp)
  have hχo : o.PreservesAt (Manifold.Orientation.euclidean 3) χ (Ψ 0) :=
    hΨo.of_comp_right (((Manifold.Orientation.euclidean 3).preservesAt_id 0).congr_of_eventuallyEq
      (hleft.mono fun u hu => hu.symm)) (hχs.mdifferentiableAt one_ne_zero) hΨd
  have hgood : ∀ᶠ x in 𝓝 (Ψ 0), ContMDiffAt (𝓡∂ (2 + 1)) (𝓡 3) 1 χ x ∧
      o.PreservesAt (Manifold.Orientation.euclidean 3) χ x ∧ Ψ (χ x) = x :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hχs).and ((hχo.eventually hχs).and hright)
  exact ⟨χ, hes.self_of_nhds.continuousAt, he0, hleft, he0 ▸ hgood⟩

/-- Inside a tetrahedron the frame of the coordinates over a face has the sign of the tetrahedron
times that of the change of coordinates. -/
private theorem det_pos_of_mem {T : TriangulationB X} (hcard : ∀ s ∈ T.faces, s.card ≤ 4)
    {v : Fin 4 → Fin T.numVertices} {ε : ℤˣ} (hε : HasSimplexSign T o v ε) (k : Fin 4)
    {g : (Fin T.numVertices → ℝ) → X}
    (hg : ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈
      closedFace (Finset.univ.image v) → g y = T.toHomeomorph y)
    {χ : X → EuclideanSpace ℝ (Fin 3)} {u : EuclideanSpace ℝ (Fin 3)}
    (hpos : ∀ i, 0 < sideWeight k u i)
    (hχd : ContMDiffAt (𝓡∂ (2 + 1)) (𝓡 3) 1 χ (g (weightedVertices v (sideWeight k u))))
    (hχp : o.PreservesAt (Manifold.Orientation.euclidean 3) χ
      (g (weightedVertices v (sideWeight k u))))
    {D' : Set (EuclideanSpace ℝ (Fin 3))} (hD'u : D' ∈ 𝓝 u) :
    0 < (((ε * (-1) ^ (3 - (k : ℕ)) : ℤˣ) : ℤ) : ℝ) *
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
        fderivWithin ℝ (χ ∘ g ∘ fun u => weightedVertices v (sideWeight k u)) D' u
          (EuclideanSpace.single j (1 : ℝ)) := by
  set P := fun u => weightedVertices v (sideWeight k u) with hP
  set f := χ ∘ g ∘ P with hf
  obtain ⟨hinj, hs, -⟩ := id hε
  obtain ⟨Fp, Gp, hFp⟩ := exists_parametrisation_inverse T hcard hε
  have hc : ∀ i, 0 < coords (sideChange k u) i := by rw [coords_sideChange]; exact hpos
  obtain ⟨hval, -, hFd, hFo, -⟩ := hFp _ hc
  have hgF : ∀ p, (∀ i, 0 < sideWeight k p i) → g (P p) = Fp (sideChange k p) := fun p hp => by
    have hp' : ∀ i, 0 < coords (sideChange k p) i := by rw [coords_sideChange]; exact hp
    have hmem := mem_closedFace_weightedVertices (v := v) hinj fun i => (hp i).le
    rw [hg ⟨P p, mem_iUnion₂.2 ⟨_, hs, hmem⟩⟩ hmem]
    refine ((hFp _ hp').1 _ fun i => ?_).symm
    show P p (v i) = _
    simp [P, weightedVertices_apply hinj, coords_sideChange]
  have hEq : f =ᶠ[𝓝 u] (χ ∘ Fp) ∘ sideChange k :=
    (eventually_sideWeight_pos k hpos).mono fun p hp => congrArg χ (hgF p hp)
  have hpt : g (P u) = Fp (sideChange k u) := hgF u hpos
  rw [hpt] at hχd hχp
  have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) (χ ∘ Fp) (sideChange k u) :=
    (hχd.mdifferentiableAt one_ne_zero).comp _ hFd
  set L := fderiv ℝ (χ ∘ Fp) (sideChange k u)
  have hcomp : HasFDerivAt f (L.comp (sideChangeDeriv k)) u :=
    ((mdifferentiableAt_iff_differentiableAt.1 hψd).hasFDerivAt.comp u
      (hasFDerivAt_sideChange k u)).congr_of_eventuallyEq hEq
  have hψ : 0 < ((ε : ℤ) : ℝ) * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => L (EuclideanSpace.single j (1 : ℝ))) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [if_pos rfl] at hFo
      simpa using Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1
        (hχp.comp hFo (hχd.mdifferentiableAt one_ne_zero) hFd)
    · rw [if_neg (by decide)] at hFo
      have h1 : (Manifold.Orientation.euclidean 3).PreservesAt
          (-Manifold.Orientation.euclidean 3) (χ ∘ Fp) (sideChange k u) :=
        (Manifold.Orientation.preservesAt_neg_neg_iff.2 hχp).comp hFo
          (hχd.mdifferentiableAt one_ne_zero) hFd
      have hne : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          (fun j => L (EuclideanSpace.single j (1 : ℝ))) ≠ 0 := by
        obtain ⟨B, hB, -⟩ := id h1
        have hinjL : Injective L := fun p q h => B.injective ((hB p).trans (Eq.trans
          (by rw [mfderiv_eq_fderiv]; exact h) (hB q).symm))
        rw [show (fun j => L (EuclideanSpace.single j (1 : ℝ))) =
            fun j => (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) (EuclideanSpace.single j (1 : ℝ))
            from rfl, Manifold.Orientation.basisFun_det_apply_single]
        exact (LinearMap.bot_lt_ker_of_det_eq_zero.mt
          (by rw [LinearMap.ker_eq_bot.2 hinjL]; exact lt_irrefl _))
      have hneg := lt_of_le_of_ne (not_lt.1 fun hp => h1.not_neg (by
        rw [Manifold.Orientation.neg_neg]
        exact Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 hp)) hne
      push_cast
      linarith
  have hΔu : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun j =>
      fderivWithin ℝ f D' u (EuclideanSpace.single j (1 : ℝ))) = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => L (EuclideanSpace.single j (1 : ℝ))) * (((-1) ^ (3 - (k : ℕ)) : ℤˣ) : ℤ) := by
    rw [← det_sideChangeDeriv k]
    rw [fderivWithin_of_mem_nhds hD'u, hcomp.fderiv]
    simp only [ContinuousLinearMap.coe_comp]
    rw [show (fun j => (L ∘ sideChangeDeriv k) (EuclideanSpace.single j (1 : ℝ))) =
        fun j => ((L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
          (sideChangeDeriv k : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
            (EuclideanSpace.single j (1 : ℝ)) from rfl,
      show (fun j => L (EuclideanSpace.single j (1 : ℝ))) =
        fun j => (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) (EuclideanSpace.single j (1 : ℝ))
        from rfl, Manifold.Orientation.basisFun_det_apply_single,
      Manifold.Orientation.basisFun_det_apply_single, LinearMap.det_comp]
  rw [hΔu]
  push_cast
  rcases neg_one_pow_eq_or ℝ (3 - (k : ℕ)) with h | h <;> rw [h] <;> linarith

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
/-- Along the face the frame is that of the chart of the surface. -/
private theorem fderivWithin_faceInclusion {T₀ : TriangulationB F.carrier}
    (hT₀ : T₀.IsOfClass (𝓡 2) 1) {a b c : Fin T₀.numVertices} (ht : T₀.IsTriangle a b c)
    {χ₂ : OpenPartialHomeomorph F.carrier (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ χ₂.target)
    (hmid : χ₂.symm 0 = T₀.triangleMap a b c !₂[1 / 3, 1 / 3])
    {Λ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hframe : HasFDerivAt (χ₂ ∘ T₀.triangleMap a b c) Λ !₂[1 / 3, 1 / 3])
    {χ : X → EuclideanSpace ℝ (Fin 3)}
    (hleft : ∀ᶠ u in 𝓝 0, χ (Φ ((Prod.map χ₂.symm id ∘ spaceSplit) u)) = u)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ q ∈ TriangulationB.cornerTriangle,
      f (faceInclusion q) = χ (Φ (T₀.triangleMap a b c q, 0)))
    {D' : Set (EuclideanSpace ℝ (Fin 3))}
    (hmaps : faceInclusion ⁻¹' D' ∈ 𝓝 (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)))
    {L₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL₀ : HasFDerivWithinAt f L₀ D' (faceInclusion !₂[1 / 3, 1 / 3]))
    (q : EuclideanSpace ℝ (Fin 2)) :
    L₀ (faceInclusion q) = faceInclusion (Λ q) := by
  set ι := faceInclusion with hι
  set x₀ := T₀.triangleMap a b c !₂[1 / 3, 1 / 3]
  have hnh : TriangulationB.cornerTriangle ∈ 𝓝 (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) :=
    TriangulationB.cornerTriangle_mem_nhds (by simp) (by simp) (by norm_num)
  have h1 : HasFDerivAt (f ∘ ι) (L₀.comp ι) !₂[1 / 3, 1 / 3] :=
    (hL₀.comp _ ι.hasFDerivAt.hasFDerivWithinAt (mapsTo_preimage ι D')).hasFDerivAt hmaps
  have hx₀s : x₀ ∈ χ₂.source := hmid ▸ χ₂.map_target h0
  have hxc : ContinuousAt (T₀.triangleMap a b c) !₂[1 / 3, 1 / 3] :=
    ((TriangulationB.contMDiffOn_triangleMap hT₀ ht).continuousOn _
      TriangulationB.mem_cornerTriangle_third).continuousAt hnh
  have hκ0 : χ₂ x₀ = 0 := by rw [← hmid, χ₂.right_inv h0]
  have hto : Tendsto (fun q => ι (χ₂ (T₀.triangleMap a b c q))) (𝓝 !₂[1 / 3, 1 / 3]) (𝓝 0) := by
    have h := (ι.continuous.tendsto (χ₂ x₀)).comp ((χ₂.continuousAt hx₀s).tendsto.comp hxc.tendsto)
    rw [hκ0, map_zero] at h
    exact h
  have h2 : f ∘ ι =ᶠ[𝓝 !₂[1 / 3, 1 / 3]] ι ∘ (χ₂ ∘ T₀.triangleMap a b c) := by
    filter_upwards [hnh, hxc.preimage_mem_nhds (χ₂.open_source.mem_nhds hx₀s),
      hto.eventually hleft] with q hq hqs hql
    refine (hf q hq).trans (Eq.trans (congrArg χ ?_) hql)
    simp only [comp_apply, Prod.map_apply, spaceSplit_apply]
    have hpl : (!₂[ι (χ₂ (T₀.triangleMap a b c q)) 0, ι (χ₂ (T₀.triangleMap a b c q)) 1] :
        EuclideanSpace ℝ (Fin 2)) = χ₂ (T₀.triangleMap a b c q) := by
      ext l
      fin_cases l <;> simp [ι, faceInclusion_apply]
    rw [hpl, χ₂.left_inv hqs]
    simp [ι, faceInclusion_apply]
  exact DFunLike.congr_fun
    (h1.unique ((ι.hasFDerivAt.comp _ hframe).congr_of_eventuallyEq h2)) q

/-- **The side of a tetrahedron over a thickened triangle.**  The tetrahedron `v` has the sign
`ε`, its face opposite `v k` is the triangle `a b c` of sign `σ` of the surface, on the middle of
the thickening.  The points that leave the middle of this triangle towards `v k` are on the side
of sign `ε σ (-1) ^ (3 - k)`. -/
theorem eventually_normal_pos_thickening (hΦ : IsThickening o Φ) {T : TriangulationB X}
    (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (hcard : ∀ s ∈ T.faces, s.card ≤ 4)
    {T₀ : TriangulationB F.carrier} (hT₀ : T₀.IsOfClass (𝓡 2) 1)
    {a b c : Fin T₀.numVertices} (ht : T₀.IsTriangle a b c) {σ : ℤˣ}
    (hσ : HasSimplexSign T₀ F.orientation ![a, b, c] σ) {v : Fin 4 → Fin T.numVertices} {ε : ℤˣ}
    (hε : HasSimplexSign T o v ε) (k : Fin 4)
    (hface : ∀ q ∈ TriangulationB.cornerTriangle, ∀ z : T.complex.stdRealization,
      (∀ j, (z : Fin T.numVertices → ℝ) (v (k.succAbove j)) =
        (![1 - q 0 - q 1, q 0, q 1] : Fin 3 → ℝ) j) →
      (z : Fin T.numVertices → ℝ) (v k) = 0 →
      Φ (T₀.triangleMap a b c q, 0) = T.toHomeomorph z)
    {N : Set (F.carrier × ℝ)} (hN : N ∈ 𝓝 (T₀.triangleMap a b c !₂[1 / 3, 1 / 3], 0)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z : T.complex.stdRealization,
      (∀ i, (z : Fin T.numVertices → ℝ) (v i) = k.insertNth t ![1 / 3 - t, 1 / 3, 1 / 3] i) →
      ∃ p s, (p, s) ∈ N ∧
        0 < (((ε * σ * (-1) ^ (3 - (k : ℕ)) : ℤˣ) : ℤ) : ℝ) * s ∧ Φ (p, s) = T.toHomeomorph z := by
  obtain ⟨χ₂, h0, hmid, hχ₂, hχ₂s, hχ₂o, -, hframe⟩ := exists_triangleChart hT₀ ht hσ
  set x₀ := T₀.triangleMap a b c !₂[1 / 3, 1 / 3]
  obtain ⟨χ, hec, he0, hleft, hgood⟩ := exists_thickenedChart hΦ h0 hmid hχ₂s hχ₂o
  set e : EuclideanSpace ℝ (Fin 3) → F.carrier × ℝ := Prod.map χ₂.symm id ∘ spaceSplit with he
  have hχ0 : χ (Φ (x₀, 0)) = 0 := he0 ▸ hleft.self_of_nhds
  obtain ⟨hinj, hs, -⟩ := id hε
  obtain ⟨g, hg, hgsm, hginj⟩ := hT.2 _ hs
  set P : EuclideanSpace ℝ (Fin 3) → Fin T.numVertices → ℝ := fun u =>
    weightedVertices v (sideWeight k u) with hP
  have hPc : ContDiff ℝ 1 P := by
    rw [hP, sideWeight_eq k]
    exact (weightedVertices v).contDiff.comp (contDiff_const.add (sideLinear k).contDiff)
  set D : Set (EuclideanSpace ℝ (Fin 3)) := {u | ∀ i, 0 ≤ sideWeight k u i} with hD
  have hPmem : MapsTo P D (closedFace (Finset.univ.image v)) := fun u hu =>
    mem_closedFace_weightedVertices hinj hu
  have hreal : ∀ u ∈ D, P u ∈ T.complex.stdRealization := fun u hu =>
    mem_iUnion₂.2 ⟨_, hs, hPmem hu⟩
  have hgT : ∀ u (hu : u ∈ D), g (P u) = T.toHomeomorph ⟨P u, hreal u hu⟩ := fun u hu =>
    hg ⟨P u, hreal u hu⟩ (hPmem hu)
  have hDc : Convex ℝ D := by
    intro p hp q hq r s hr hs' hrs i
    have h2 : sideWeight k (r • p + s • q) i = r * sideWeight k p i + s * sideWeight k q i := by
      rw [congrFun (sideWeight_eq k) (r • p + s • q), congrFun (sideWeight_eq k) p,
        congrFun (sideWeight_eq k) q]
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(sideWeight k 0 i)) * hrs
    rw [h2]
    exact add_nonneg (mul_nonneg hr (hp i)) (mul_nonneg hs' (hq i))
  set u₀ : EuclideanSpace ℝ (Fin 3) := !₂[1 / 3, 1 / 3, 0] with hu₀
  set line : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => u₀ + t • EuclideanSpace.single 2 1
    with hline
  have hlineW : ∀ t, sideWeight k (line t) = k.insertNth t ![1 / 3 - t, 1 / 3, 1 / 3] := fun t => by
    simp [sideWeight, line, u₀]
    norm_num
  have hlinepos : ∀ t ∈ Ioo (0 : ℝ) (1 / 3), ∀ i, 0 < sideWeight k (line t) i := fun t ht i => by
    rw [hlineW]
    refine k.succAboveCases ?_ (fun j => ?_) i
    · simpa using ht.1
    · fin_cases j <;> simp <;> linarith [ht.2]
  set ι := faceInclusion with hι
  have hιW : ∀ q, sideWeight k (ι q) = k.insertNth 0 ![1 - q 0 - q 1, q 0, q 1] := fun q => by
    simp [sideWeight, ι, faceInclusion_apply]
  have hιD : ∀ q ∈ TriangulationB.cornerTriangle, ι q ∈ D := fun q hq i => by
    obtain ⟨h1, h2, h3⟩ := hq
    rw [hιW]
    refine k.succAboveCases ?_ (fun j => ?_) i
    · simp
    · fin_cases j <;> simp <;> linarith
  have hιu₀ : ι !₂[1 / 3, 1 / 3] = u₀ := by
    ext j
    fin_cases j <;> simp [ι, faceInclusion_apply, u₀]
  have hu₀D : u₀ ∈ D := hιu₀ ▸ hιD _ TriangulationB.mem_cornerTriangle_third
  have hfaceP : ∀ q ∈ TriangulationB.cornerTriangle,
      g (P (ι q)) = Φ (T₀.triangleMap a b c q, 0) := fun q hq => by
    rw [hgT _ (hιD q hq)]
    refine (hface q hq _ (fun j => ?_) ?_).symm
    · show P (ι q) (v (k.succAbove j)) = _
      simp [P, weightedVertices_apply hinj, hιW]
    · show P (ι q) (v k) = 0
      simp [P, weightedVertices_apply hinj, hιW]
  have hΨ0 : g (P u₀) = Φ (x₀, 0) := by
    rw [← hιu₀, hfaceP _ TriangulationB.mem_cornerTriangle_third]
  have hgPc : ContinuousWithinAt (g ∘ P) D u₀ :=
    (hgsm.continuousOn _ (hPmem hu₀D)).comp hPc.continuous.continuousWithinAt hPmem
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > (0 : ℝ), ∀ u ∈ D ∩ Metric.ball u₀ δ,
      ContMDiffAt (𝓡∂ (2 + 1)) (𝓡 3) 1 χ (g (P u)) ∧
      o.PreservesAt (Manifold.Orientation.euclidean 3) χ (g (P u)) ∧
      Φ (e (χ (g (P u)))) = g (P u) := by
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1
      (hgPc.preimage_mem_nhdsWithin (hΨ0.symm ▸ hgood))
    exact ⟨δ, hδ, fun u hu => h ⟨hu.2, hu.1⟩⟩
  set D' := D ∩ Metric.ball u₀ δ with hD'
  have hu₀D' : u₀ ∈ D' := ⟨hu₀D, Metric.mem_ball_self hδ⟩
  set f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := χ ∘ g ∘ P with hf
  have hfsm : ContDiffOn ℝ 1 f D' := by
    refine contMDiffOn_iff_contDiffOn.1 fun u hu => ?_
    exact (hball u hu).1.comp_contMDiffWithinAt u
      ((hgsm _ (hPmem hu.1)).comp u hPc.contMDiff.contMDiffAt.contMDiffWithinAt fun p hp => hPmem hp.1)
  have hlinec : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hline0 : line 0 = u₀ := by simp [line]
  have hlineD : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (1 / 3) ∧ line t ∈ D' := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num),
      nhdsWithin_le_nhds (hlinec.continuousAt.preimage_mem_nhds (t := Metric.ball u₀ δ)
        (by rw [hline0]; exact Metric.ball_mem_nhds u₀ hδ))] with t ht htb
    exact ⟨ht, fun i => (hlinepos t ht i).le, htb⟩
  have hint : (interior D').Nonempty := by
    obtain ⟨t, ht, htD⟩ := hlineD.exists
    refine ⟨line t, mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [eventually_sideWeight_pos k (hlinepos t ht), Metric.isOpen_ball.mem_nhds htD.2] with p hp hp'
    exact ⟨fun i => (hp i).le, hp'⟩
  have hu : UniqueDiffOn ℝ D' := uniqueDiffOn_convex (hDc.inter (convex_ball _ _)) hint
  set Δ : EuclideanSpace ℝ (Fin 3) → ℝ := fun u => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    fun j => fderivWithin ℝ f D' u (EuclideanSpace.single j (1 : ℝ)) with hΔ
  -- inside, the sign of the tetrahedron
  set τ : ℝ := (((ε * (-1) ^ (3 - (k : ℕ)) : ℤˣ) : ℤ) : ℝ) with hτ
  have hinside : ∀ u ∈ D', (∀ i, 0 < sideWeight k u i) → 0 < τ * Δ u := fun u hu hpos =>
    det_pos_of_mem hcard hε k hg hpos (hball u hu).1 (hball u hu).2.1 <| by
      filter_upwards [eventually_sideWeight_pos k hpos,
        Metric.isOpen_ball.mem_nhds hu.2] with p hp hp'
      exact ⟨fun i => (hp i).le, hp'⟩
  -- at the middle of the face
  set L₀ := fderivWithin ℝ f D' u₀ with hL₀def
  have hL₀ : HasFDerivWithinAt f L₀ D' u₀ :=
    ((hfsm u₀ hu₀D').differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hιL : ∀ q, L₀ (ι q) = ι (triangleFrame ((σ : ℤ) : ℝ) q) := by
    have hnh : TriangulationB.cornerTriangle ∈ 𝓝 (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) :=
      TriangulationB.cornerTriangle_mem_nhds (by simp) (by simp) (by norm_num)
    refine fderivWithin_faceInclusion hT₀ ht h0 hmid hframe hleft
      (fun q hq => congrArg χ (hfaceP q hq)) ?_ (by rw [hιu₀]; exact hL₀)
    filter_upwards [hnh, ι.continuous.continuousAt.preimage_mem_nhds
      (t := Metric.ball u₀ δ) (by rw [hιu₀]; exact Metric.ball_mem_nhds u₀ hδ)] with q hq hq'
    exact ⟨hιD q hq, hq'⟩
  set n₀ : ℝ := L₀ (EuclideanSpace.single 2 1) 2 with hn₀
  have hΔ₀ : Δ u₀ = 6 * ((σ : ℤ) : ℝ) * n₀ := by
    have e0 : L₀ (EuclideanSpace.single 0 1) = !₂[-1, 3 * ((σ : ℤ) : ℝ), 0] := by
      rw [show (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) =
        ι (EuclideanSpace.single 0 1) by
          ext j; fin_cases j <;> simp [ι, faceInclusion_apply], hιL]
      ext j
      fin_cases j <;> simp [ι, faceInclusion_apply, triangleFrame_apply]
    have e1 : L₀ (EuclideanSpace.single 1 1) = !₂[-2, 0, 0] := by
      rw [show (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) =
        ι (EuclideanSpace.single 1 1) by
          ext j; fin_cases j <;> simp [ι, faceInclusion_apply], hιL]
      ext j
      fin_cases j <;> simp [ι, faceInclusion_apply, triangleFrame_apply]
    simp only [hΔ, ← hL₀def, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, e0, e1, ← hn₀]
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    ring
  have hΔne : Δ u₀ ≠ 0 := by
    have hgd := ((hgsm _ (hPmem hu₀D)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    have hχat : ContMDiffAt (𝓡∂ (2 + 1)) (𝓡 3) 1 χ (g (P u₀)) := (hball u₀ hu₀D').1
    have hcomp := ((hχat.mdifferentiableAt one_ne_zero).hasMFDerivAt.hasMFDerivWithinAt
      (s := univ)).comp u₀ (hgd.comp u₀ (hasFDerivAt_weightedVertices v k u₀).hasMFDerivAt.hasMFDerivWithinAt
        fun p (hp : p ∈ D') => hPmem hp.1) (fun _ _ => mem_univ _)
    have hLeq : L₀ = _ := (hu u₀ hu₀D').eq hL₀ (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hcomp)
    have hχbij : Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡 3) χ (g (P u₀))) := by
      obtain ⟨B, hB, -⟩ := (hball u₀ hu₀D').2.1
      exact fun p q h => B.injective ((hB p).trans (h.trans (hB q).symm))
    have hinjL : Injective L₀ := (injective_iff_map_eq_zero L₀).2 fun p hp => by
      rw [hLeq] at hp
      have hz := hχbij (Eq.trans hp (map_zero _).symm)
      have h0' := hginj _ (hPmem hu₀D) _ hgd (weightedVertices v (sideLinear k p))
        (fun i hi => weightedVertices_of_notMem v _ hi)
        ((sum_weightedVertices hinj _).trans (by
          rw [Fin.sum_univ_succAbove _ k]
          simp [sideLinear_apply, Fin.sum_univ_three]
          ring)) hz
      have hw : ∀ i, sideLinear k p i = 0 := fun i => by rw [← weightedVertices_apply hinj (sideLinear k p) i, h0']; rfl
      have w2 := hw k
      have w0 := hw (k.succAbove 1)
      have w1 := hw (k.succAbove 2)
      simp [sideLinear_apply] at w0 w1 w2
      ext j
      fin_cases j <;> assumption
    rw [hΔ]
    simp only [← hL₀def]
    rw [show (fun j => L₀ (EuclideanSpace.single j (1 : ℝ))) =
        fun j => (L₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) (EuclideanSpace.single j (1 : ℝ))
        from rfl, Manifold.Orientation.basisFun_det_apply_single]
    exact LinearMap.bot_lt_ker_of_det_eq_zero.mt
      (by rw [LinearMap.ker_eq_bot.2 hinjL]; exact lt_irrefl _)
  have hΔc : ContinuousWithinAt Δ D' u₀ := by
    have hd := hfsm.continuousOn_fderivWithin hu le_rfl
    have hdet : Continuous fun M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          fun j => M (EuclideanSpace.single j (1 : ℝ)) := by
      simp only [Basis.det_apply]
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]
      fun_prop
    exact hdet.continuousAt.comp_continuousWithinAt (hd u₀ hu₀D')
  have hpos₀ : 0 < τ * Δ u₀ := by
    have hlim : Tendsto (fun t => τ * Δ (line t)) (𝓝[>] 0) (𝓝 (τ * Δ u₀)) := by
      refine (tendsto_const_nhds.mul (hΔc.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(hline0 ▸ hlinec.tendsto 0).mono_left nhdsWithin_le_nhds, hlineD.mono fun _ h => h.2⟩)))
    refine lt_of_le_of_ne (ge_of_tendsto hlim ?_) ?_
    · exact hlineD.mono fun t ht => (hinside _ ht.2 (hlinepos t ht.1)).le
    · refine (mul_ne_zero ?_ hΔne).symm
      rw [hτ]
      exact Int.cast_ne_zero.2 (Units.ne_zero _)
  have hn : 0 < (((ε * σ * (-1) ^ (3 - (k : ℕ)) : ℤˣ) : ℤ) : ℝ) * n₀ := by
    rw [hΔ₀, hτ] at hpos₀
    push_cast at hpos₀ ⊢
    nlinarith
  -- along the line
  have hfu₀ : f u₀ = 0 := by rw [hf, comp_apply, comp_apply, hΨ0, hχ0]
  have hder : HasDerivWithinAt (fun t => f (line t) 2) n₀ (line ⁻¹' D') 0 := by
    have h1 : HasDerivWithinAt line (EuclideanSpace.single 2 1) (line ⁻¹' D') 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add u₀).hasDerivWithinAt (s := line ⁻¹' D')
      rw [one_smul] at h
      exact h
    have h2 := (hline0.symm ▸ hL₀ : HasFDerivWithinAt f L₀ D' (line 0)).comp_hasDerivWithinAt
      0 h1 (mapsTo_preimage line D')
    exact (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt 0 h2
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hder
  have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[line ⁻¹' D' \ {0}] 0 :=
    nhdsWithin_le_iff.2 (hlineD.mono fun t ht => ⟨ht.2, ht.1.1.ne'⟩)
  have hlim : Tendsto (fun t => f (line t)) (𝓝[>] 0) (𝓝 0) := by
    rw [← hfu₀]
    exact (hfsm.continuousOn u₀ hu₀D').tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(hline0 ▸ hlinec.tendsto 0).mono_left nhdsWithin_le_nhds, hlineD.mono fun _ h => h.2⟩)
  have hNev : ∀ᶠ t in 𝓝[>] (0 : ℝ), e (f (line t)) ∈ N :=
    hlim.eventually (hec.preimage_mem_nhds (he0.symm ▸ hN))
  filter_upwards [hlineD, hNev, (hle.trans' le_rfl) ((tendsto_const_nhds.mul hslope).eventually
    (lt_mem_nhds hn))] with t ht htN hts z hz
  refine ⟨_, _, htN, ?_, ?_⟩
  · have h1 : slope (fun t => f (line t) 2) 0 t = t⁻¹ * f (line t) 2 := by
      simp [slope_def_field, hline0, hfu₀, div_eq_inv_mul]
    rw [h1, mul_left_comm] at hts
    show 0 < _ * (spaceSplit (f (line t))).2
    rw [spaceSplit_apply]
    exact (mul_pos_iff_of_pos_left (inv_pos.2 ht.1.1)).1 hts
  · show Φ (e (χ (g (P (line t))))) = _
    rw [(hball _ ht.2).2.2, hgT _ ht.2.1]
    refine congrArg T.toHomeomorph (Subtype.ext ?_)
    obtain ⟨s', -, hs'⟩ := mem_iUnion₂.1 z.2
    refine Eq.symm ((eq_linearCombination hinj hs'.1 (sum_sideWeight k (line t)) fun i => ?_).trans
      (weightedVertices_eq v _).symm)
    rw [hz, hlineW]

end FieldTheoryResults.RTDefect

end
