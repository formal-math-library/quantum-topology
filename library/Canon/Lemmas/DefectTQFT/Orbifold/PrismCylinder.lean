/-
The staircase prism over a triangulation as a triangulation of the cylinder.
-/
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.PrismTriangulation
import Canon.Manifold.ModelChangeEuclidean

/-!
# The staircase prism as a triangulation of a cylinder

The prism over a `C¹` triangulation of a manifold without boundary triangulates the cylinder
`[0, 1] × Y`, charted over the half-space, and is of class `C¹`. The heights in `[0, 1]` of a
collar embed this cylinder by an immersion.

These are helpers for the invariance of orbifolds and for the cylinders of defect surfaces.

## Main results

* `DefectTQFT.isOfClass_prismCylinder`: the prism is of class `C¹`.
* `DefectTQFT.exists_cylinderEmbedding`: the embedded cylinder of a collar.
-/

open scoped Manifold ContDiff
open Set Function Manifold AbstractSimplicialComplex TriangulationB

noncomputable section

namespace DefectTQFT

/-- A vector on a face of the prism whose layers add up to zero and whose top layer has total
weight zero is zero. -/
theorem eq_zero_of_prismBase_eq_zero {X : Type*} [TopologicalSpace X] (S : TriangulationB X)
    {s : Finset (Fin (S.numVertices + S.numVertices))} (hs : s ∈ S.prismFaces)
    {v : Fin (S.numVertices + S.numVertices) → ℝ} (hv : ∀ i, i ∉ s → v i = 0)
    (hbase : prismBase v = 0) (hheight : prismHeight v = 0) : v = 0 := by
  have hpair : ∀ a, v (Fin.castAdd S.numVertices a) = -v (Fin.natAdd S.numVertices a) := fun a =>
    eq_neg_of_add_eq_zero_left (congrFun hbase a)
  have hboth : ∀ a, v (Fin.natAdd S.numVertices a) ≠ 0 →
      Fin.castAdd S.numVertices a ∈ s ∧ Fin.natAdd S.numVertices a ∈ s := fun a ha =>
    ⟨not_not.1 fun h => ha (neg_eq_zero.1 ((hpair a).symm.trans (hv _ h))),
      not_not.1 fun h => ha (hv _ h)⟩
  have htop : ∀ a, v (Fin.natAdd S.numVertices a) = 0 := fun a => by
    by_contra ha
    refine ha ((Finset.sum_eq_single a (fun b _ hba => ?_) fun h => absurd (Finset.mem_univ a) h
      ).symm.trans hheight)
    by_contra hb
    exact hba (le_antisymm (hs.2 a b (hboth a ha).2 (hboth b hb).1)
      (hs.2 b a (hboth b hb).2 (hboth a ha).1))
  funext k
  induction k using Fin.addCases with
  | left a => rw [hpair, htop, neg_zero]; rfl
  | right a => exact htop a

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]

/-- The cylinder `[0, 1] × Y`, charted over the half-space. -/
abbrev PrismSpace (m : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] : Type _ :=
  ProdOverHalfSpace m (Icc (0 : ℝ) 1 × Y)

/-- The identity of the cylinder onto the cylinder charted over the half-space. -/
abbrev toPrismSpace (m : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] : Icc (0 : ℝ) 1 × Y ≃ₜ PrismSpace m Y :=
  ModelChange.homeomorph _ _ _

/-- The prism over a triangulation, on the cylinder charted over the half-space. -/
abbrev prismCylinder (S : TriangulationB Y) : TriangulationB (PrismSpace m Y) :=
  TriangulationB.ofHomeomorph S.prismComplex
    ((S.prismHomeomorph.trans ((S.toHomeomorph.prodCongr (Homeomorph.refl unitInterval)).trans
      (Homeomorph.prodComm _ _))).trans (toPrismSpace m Y))

/-- The height and the point below, as a linear map on the coordinates of the prism. -/
def prismCoord (n : ℕ) : (Fin (n + n) → ℝ) →L[ℝ] ℝ × (Fin n → ℝ) :=
  (∑ i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + n) => ℝ) (Fin.natAdd n i)).prod
    (ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + n) => ℝ) (Fin.castAdd n i) +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + n) => ℝ) (Fin.natAdd n i))

/-- The linear map reads the height and the sum of the layers. -/
theorem prismCoord_apply {n : ℕ} (z : Fin (n + n) → ℝ) :
    prismCoord n z = (prismHeight z, prismBase z) := by
  simp only [prismCoord, ContinuousLinearMap.prod_apply, sum_apply,
    ContinuousLinearMap.proj_apply]
  rfl

variable [IsManifold (𝓡 m) ∞ Y]

/-- The prism over a `C¹` triangulation is of class `C¹`. -/
theorem isOfClass_prismCylinder [IsManifold (𝓡 m) 1 Y] {S : TriangulationB Y}
    (hS : S.IsOfClass (𝓡 m) 1) :
    (prismCylinder (m := m) S).IsOfClass (𝓡∂ (m + 1)) 1 := by
  classical
  refine ⟨le_rfl, fun s hs => ?_⟩
  set b := s.image (prismProj S.numVertices)
  have hb : b ∈ S.faces := hs.1
  obtain ⟨g, hg, hgc, hinj⟩ := hS.2 b hb
  set D := ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × Y) ∞
  set P := prismCoord S.numVertices
  have hmaps : ∀ z ∈ closedFace s, (P z).1 ∈ Icc (0 : ℝ) 1 ∧ (P z).2 ∈ closedFace b := by
    intro z hz
    rw [prismCoord_apply]
    exact ⟨prismHeight_mem_Icc hz.1, prismBase_mem_closedFace hz⟩
  let G : (Fin (S.numVertices + S.numVertices) → ℝ) → PrismSpace m Y := fun z =>
    D (projIcc 0 1 zero_le_one (P z).1, g (P z).2)
  refine ⟨G, fun z hz => ?_, ?_, ?_⟩
  · refine congrArg D (Prod.ext (Subtype.ext ?_) ?_)
    · exact (congrArg Subtype.val (projIcc_of_mem zero_le_one (hmaps _ hz).1)).trans
        (congrArg Prod.fst (prismCoord_apply z.1))
    · refine Eq.trans ?_ (hg (S.prismHomeomorph z).1 (prismBase_mem_closedFace hz))
      exact congrArg g (congrArg Prod.snd (prismCoord_apply z.1))
  · exact (D.contMDiff.of_le (by simp)).comp_contMDiffOn
      ((contMDiffOn_projIcc.comp (contDiff_fst.contMDiff.comp P.contMDiff).contMDiffOn
        fun z hz => (hmaps z hz).1).prodMk
        (hgc.comp (contDiff_snd.contMDiff.comp P.contMDiff).contMDiffOn
          fun z hz => (hmaps z hz).2))
  intro z hz L hL v hv hsum hLv
  have hP : MDifferentiableAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) D.symm (G z) :=
    D.symm.mdifferentiable (by simp) _
  have h1 : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ)
      (fun p : PrismSpace m Y => ((D.symm p).1 : ℝ)) (G z) :=
    (contMDiff_subtypeVal_Icc.mdifferentiable (one_ne_zero (α := WithTop ℕ∞)) _).comp _
      (mdifferentiableAt_fst.comp _ hP)
  have hd1 : HasFDerivWithinAt (fun w => (P w).1)
      ((mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun p : PrismSpace m Y => ((D.symm p).1 : ℝ))
        (G z)).comp L) (closedFace s) z := by
    refine (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      (h1.hasMFDerivAt.comp_hasMFDerivWithinAt z hL)).congr_of_eventuallyEq ?_ ?_
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun w hw =>
        (congrArg Subtype.val (projIcc_of_mem zero_le_one (hmaps w hw).1)).symm
    · exact (congrArg Subtype.val (projIcc_of_mem zero_le_one (hmaps z hz).1)).symm
  have hlev : (P v).1 = 0 := by
    have h := mfderivWithin_eq_on_directions (I := 𝓘(ℝ, ℝ)) hz hv hsum
      (((ContinuousLinearMap.fst ℝ ℝ (Fin S.numVertices → ℝ)).comp P).hasFDerivWithinAt
        ).hasMFDerivWithinAt hd1.hasMFDerivWithinAt
    refine h.trans ?_
    show mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) _ _ (L v) = 0
    rw [hLv, map_zero]
  set y : Fin S.numVertices → ℝ := (P z).2
  have hy : y ∈ closedFace b := (hmaps z hz).2
  set L₂ := mfderivWithin 𝓘(ℝ, Fin S.numVertices → ℝ) (𝓡 m) g (closedFace b) y
  have hg₂ := ((hgc y hy).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hsrc : g y ∈ (chartAt (EuclideanSpace ℝ (Fin m)) (g y)).source := mem_chart_source _ _
  have hG₂ := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    ((mdifferentiableAt_extChartAt (I := 𝓡 m) hsrc).hasMFDerivAt.comp_hasMFDerivWithinAt y hg₂)
  have h2 : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      (fun p : PrismSpace m Y => extChartAt (𝓡 m) (g y) (D.symm p).2) (G z) :=
    MDifferentiableAt.comp (f := fun p : PrismSpace m Y => (D.symm p).2) _
      (mdifferentiableAt_extChartAt (I := 𝓡 m) hsrc) (mdifferentiableAt_snd.comp _ hP)
  have hd2 := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    (h2.hasMFDerivAt.comp_hasMFDerivWithinAt z hL)
  have hd2' := hG₂.comp z ((ContinuousLinearMap.snd ℝ ℝ (Fin S.numVertices → ℝ)).comp
    P).hasFDerivWithinAt fun w hw => (hmaps w hw).2
  have hu := mfderivWithin_eq_on_directions (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) hz hv hsum
    hd2'.hasMFDerivWithinAt hd2.hasMFDerivWithinAt
  have hzero : L₂ (P v).2 = 0 := by
    refine (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := 𝓡 m) (g y))).injective ?_
    refine (hu.trans ?_).trans
      (map_zero (mfderiv (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (extChartAt (𝓡 m) (g y)) (g y))).symm
    show mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) _ _ (L v) = 0
    rw [hLv, map_zero]
  have hbv : ∀ i, i ∉ b → (P v).2 i = 0 := fun i hi => by
    rw [prismCoord_apply]
    show v (Fin.castAdd _ i) + v (Fin.natAdd _ i) = 0
    rw [hv _ fun h => hi (Finset.mem_image.2 ⟨_, h, prismProj_castAdd _ i⟩),
      hv _ fun h => hi (Finset.mem_image.2 ⟨_, h, prismProj_natAdd _ i⟩), add_zero]
  have hsum₂ : ∑ i, (P v).2 i = 0 := by
    rw [prismCoord_apply, sum_prismBase]
    exact hsum
  have hsnd := hinj y hy L₂ hg₂ _ hbv hsum₂ hzero
  exact eq_zero_of_prismBase_eq_zero S hs hv
    ((congrArg Prod.snd (prismCoord_apply v)).symm.trans hsnd)
    ((congrArg Prod.fst (prismCoord_apply v)).symm.trans hlev)

/-- The heights in `[0, 1]` of a collar embed the cylinder by an immersion. -/
theorem exists_cylinderEmbedding {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
    {c : EuclideanHalfSpace 1 × Y → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c) :
    ∃ j : PrismSpace m Y → W, ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j ∧ Injective j ∧
      (∀ p, Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j p)) ∧
      range j = c '' {q | halfLineCoord q.1 ≤ 1} ∧
      ∀ (t : Icc (0 : ℝ) 1) (y : Y),
        j (toPrismSpace m Y (t, y)) = c (halfLineMk t, y) := by
  set g : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1 := fun t => halfLineMk t
  have h0 : ∀ t : Icc (0 : ℝ) 1, (0 : ℝ) ≤ t := fun t => t.2.1
  have hg : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ g := contMDiff_halfLineMk_comp contMDiff_subtypeVal_Icc h0
  have hgval : halfLineCoord ∘ g = Subtype.val := funext fun t => halfLineCoord_mk_of_nonneg (h0 t)
  have hgi : Injective g := Injective.of_comp (hgval ▸ Subtype.val_injective)
  have hgd : ∀ t, Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) g t) := fun t => by
    have h := mfderiv_comp t (((contMDiff_halfLineCoord :
      ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ halfLineCoord) (g t)).mdifferentiableAt (by simp))
      ((hg t).mdifferentiableAt (by simp))
    rw [hgval] at h
    have h2 := injective_mfderiv_subtypeVal_Icc t
    rw [h] at h2
    exact Injective.of_comp h2
  let D := ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × Y) ∞
  let G : PrismSpace m Y → EuclideanHalfSpace 1 × Y := Prod.map g id ∘ D.symm
  have hG : ContMDiff (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ G :=
    (hg.prodMap contMDiff_id).comp D.symm.contMDiff
  refine ⟨c ∘ G, hc.contMDiff.comp hG, hci.comp ((hgi.prodMap injective_id).comp D.symm.injective),
    fun p => ?_, ?_, fun t y => rfl⟩
  · rw [mfderiv_comp p ((hc _).mdifferentiableAt (by simp)) ((hG p).mdifferentiableAt (by simp)),
      mfderiv_comp p (((hg.prodMap contMDiff_id) _).mdifferentiableAt (by simp))
        ((D.symm.contMDiff p).mdifferentiableAt (by simp)),
      mfderiv_prodMap ((hg _).mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact ((hc _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (((hgd _).prodMap injective_id).comp
        (D.symm.mfderivToContinuousLinearEquiv (by simp) p).injective)
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      refine ⟨G p, ?_, rfl⟩
      show halfLineCoord (g (D.symm p).1) ≤ 1
      exact (congrFun hgval _).trans_le (D.symm p).1.2.2
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨D (⟨halfLineCoord q.1, halfLineCoord_nonneg q.1, hq⟩, q.2), ?_⟩
      show c (Prod.map g id (D.symm (D _))) = c q
      rw [D.symm_apply_apply]
      exact congrArg c (Prod.ext (halfLineMk_coord q.1) rfl)

end DefectTQFT

end
