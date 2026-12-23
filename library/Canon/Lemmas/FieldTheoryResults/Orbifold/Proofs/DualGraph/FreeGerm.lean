/-
Germs of dual lines at the faces on the boundary.
-/
import Canon.Lemmas.CGP.EndFlow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Germ

/-!
# Germs at the free faces

At a face on the boundary the segment of a collar over the centre, with the step along the face
pushed along the collar, is a germ of the line to that face: it enters the one tetrahedron at the
face, transversally.

## Main results

* `FieldTheoryResults.Orbifold.Dual.exists_isGerm_collar`: the germ at a face on the boundary.
-/

open Set Filter Function RibbonGraphB BordismB Manifold DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
  {T : TriangulationB M} {F : ClosedOrientedManifold 2}
  {c : EuclideanHalfSpace 1 × F.carrier → M} {s : T.Simplex 3} {i : Fin 4}

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- A short line from the centre of a face on the boundary along the face stays on the
boundary. -/
theorem eventually_faceLine_mem_boundary (hnone : partner T (s, i) = none) {a : ℝ × ℝ × ℝ}
    (ha : rate a i = 0) :
    ∀ᶠ τ : ℝ in 𝓝 0, cellPoint T s (faceCentre i + τ • a) ∈ (𝓡∂ (2 + 1)).boundary M := by
  have hpos : ∀ᶠ τ : ℝ in 𝓝 0, ∀ j, j ≠ i → 0 < bary (faceCentre i + τ • a) j := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    have hc : Continuous fun τ : ℝ => bary (faceCentre i + τ • a) (i.succAbove k) :=
      (continuous_apply _).comp (continuous_bary.comp (by fun_prop))
    refine ((hc.tendsto 0).eventually_const_lt ?_).mono fun _ h _ => h
    rw [zero_smul, add_zero, bary_faceCentre, Fin.insertNth_apply_succAbove]
    fin_cases k <;> simp
  filter_upwards [hpos, eventually_faceLine_mem ha] with τ hτ hmem
  have hi : bary (faceCentre i + τ • a) i = 0 := by
    rw [bary_add_smul, Pi.add_apply, Pi.smul_apply, bary_faceCentre, Fin.insertNth_apply_same, ha]
    simp
  rw [cellPoint, dif_pos hmem]
  refine (toSingular_mem_boundary_iff T s _ (Finset.card_le_one.2 fun j hj j' hj' => ?_)).2
    ⟨i, hi, hnone⟩
  have key : ∀ m, bary (faceCentre i + τ • a) m = 0 → m = i := fun m hm =>
    by_contra fun h => (hτ m h).ne' hm
  exact (key j (Finset.mem_filter.1 hj).2).trans (key j' (Finset.mem_filter.1 hj').2).symm

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- Near its foot a collar has a depth, differentiable, that is the parameter along the collar and
vanishes on the boundary. -/
theorem exists_depth (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hbd : ∀ q, c q ∈ (𝓡∂ (2 + 1)).boundary M → q.1.1 0 = 0)
    (p : F.carrier) :
    ∃ g : M → ℝ, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ) g (c (halfLineMk 0, p)) ∧
      (∀ᶠ y in 𝓝 (c (halfLineMk 0, p)), y ∈ (𝓡∂ (2 + 1)).boundary M → g y = 0) ∧
      ∀ᶠ τ in 𝓝[Ici 0] (0 : ℝ), g (c (halfLineMk τ, p)) = τ := by
  obtain ⟨Φ, hq, hΦ⟩ := hc (halfLineMk 0, p)
  have hxt : c (halfLineMk 0, p) ∈ Φ.target := by
    rw [hΦ hq]
    exact Φ.map_source' hq
  have hback : ∀ {y}, y ∈ Φ.target → c (Φ.symm y) = y := fun {y} hy =>
    (hΦ (Φ.map_target' hy)).trans (Φ.right_inv' hy)
  refine ⟨fun y => halfLineCoord (Φ.symm y).1, ?_, ?_, ?_⟩
  · refine ((contMDiff_halfLineCoord (n := ∞)).mdifferentiableAt (by simp)).comp
      (c (halfLineMk 0, p)) ?_
    exact (((Φ.symm.contMDiffOn).contMDiffAt (Φ.open_target.mem_nhds hxt)).fst).mdifferentiableAt
      (by simp)
  · filter_upwards [Φ.open_target.mem_nhds hxt] with y hy hyb
    exact hbd _ (by rwa [hback hy])
  · have ht : Tendsto (fun τ : ℝ => (halfLineMk τ, p)) (𝓝[Ici 0] 0) (𝓝 (halfLineMk 0, p)) :=
      (CGP.contMDiffOn_halfLineMk_Ici.continuousOn 0 self_mem_Ici).tendsto.prodMk_nhds
        tendsto_const_nhds
    filter_upwards [ht.eventually (Φ.open_source.mem_nhds hq), self_mem_nhdsWithin] with τ hτ h0
    show halfLineCoord (Φ.symm (c (halfLineMk τ, p))).1 = τ
    rw [show Φ.symm (c (halfLineMk τ, p)) = (halfLineMk τ, p) from
      (congrArg Φ.symm (hΦ hτ)).trans (Φ.left_inv' hτ), halfLineCoord_mk_of_nonneg h0]

/-- **The germ at a face on the boundary.** The segment of a collar over the centre of the face,
with the step along the face pushed along the collar, is a germ. -/
theorem exists_isGerm_collar (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hbd : ∀ q, c q ∈ (𝓡∂ (2 + 1)).boundary M → q.1.1 0 = 0)
    (hnone : partner T (s, i) = none) {p : F.carrier} {v : TangentSpace (𝓡 2) p}
    (hp : c (halfLineMk 0, p) = facePoint T s i)
    (hv : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (halfLineMk 0, y)) p v :
      EuclideanSpace ℝ (Fin (2 + 1))) = cellFrame T s (faceCentre i) (faceStep i)) :
    ∃ δ, IsGerm T s i (CGP.collarFlow c p v) δ := by
  set P := CGP.collarFlow c p v
  have hP : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ P (Icc 0 1) :=
    (CGP.contMDiffOn_collarFlow hc p v).mono Icc_subset_Ici_self
  have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (P u).1) (Ici 0) 0
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (P u).1) (Ici 0) 0) :=
    ((contMDiffOn_proj (P := P) (CGP.contMDiffOn_collarFlow hc p v)) 0
      self_mem_Ici).mdifferentiableWithinAt (by simp) |>.hasMFDerivWithinAt
  set w : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (P u).1) (Ici 0) 0 (1 : ℝ) with hw
  have hd' : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (P u).1) (Ici 0) 0
      (ContinuousLinearMap.toSpanSingleton ℝ w) :=
    hd.congr_mfderiv (ContinuousLinearMap.ext_ring (one_smul ℝ w).symm)
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (P τ).1 ∈ T.simplex s.1 := by
    have ht := hd.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    rw [show (P 0).1 = facePoint T s i from hp] at ht
    refine (ht.eventually (eventually_exists_mem_simplex s i)).mono ?_
    rintro τ ⟨a, ha, hy⟩
    by_cases has : a.1 = s
    · exact has ▸ hy
    · have := ((partner_eq_some_iff T (s, i) a).2 ⟨has, ha⟩).symm.trans hnone
      exact (Option.some_ne_none _ this).elim
  have hr : 0 < rate (cellVelocity T s ⟨facePoint T s i, w⟩) i := by
    refine (rate_cellVelocity_nonneg hT hd' hp hev.frequently).lt_of_ne' fun h0 => ?_
    set a := cellVelocity T s ⟨facePoint T s i, w⟩
    have hline := hasMFDerivAt_faceLine hT s h0
    have hwa : cellFrame T s (faceCentre i) a = w := by
      have h := cellFrame_cellVelocity hT s (cellPoint_mem s (faceCentre i)) w
      rwa [show cellCoord T s (cellPoint T s (faceCentre i)) = faceCentre i from
        cellCoord_facePoint s i] at h
    obtain ⟨g, hg, hg0, hgτ⟩ := exists_depth hc hbd p
    rw [hp] at hg hg0
    have hgm := hg.hasMFDerivAt
    set G : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ :=
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ) g (facePoint T s i)
    -- the depth is constant along the face
    have h1 : HasDerivAt (fun τ : ℝ => g (cellPoint T s (faceCentre i + τ • a))) (G w) 0 := by
      have hgm' : HasMFDerivAt (𝓡∂ (2 + 1)) 𝓘(ℝ) g
          ((cellPoint T s ∘ fun τ : ℝ => faceCentre i + τ • a) 0) G := by
        show HasMFDerivAt _ _ g (cellPoint T s (faceCentre i + (0 : ℝ) • a)) G
        rw [zero_smul, add_zero]
        exact hgm
      obtain ⟨L, hL, hc'⟩ : ∃ L : ℝ →L[ℝ] ℝ, L 1 = G w ∧
          HasFDerivAt (fun τ : ℝ => g (cellPoint T s (faceCentre i + τ • a))) L 0 := by
        refine ⟨_, ?_, hasMFDerivAt_iff_hasFDerivAt.1 (hgm'.comp (0 : ℝ) hline)⟩
        show G ((1 : ℝ) • cellFrame T s (faceCentre i) a) = G w
        rw [one_smul, hwa]
      exact hL ▸ hc'.hasDerivAt
    have e1 : G w = 0 := by
      refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      have hcl : Tendsto (fun τ : ℝ => cellPoint T s (faceCentre i + τ • a)) (𝓝 0)
          (𝓝 (facePoint T s i)) := by
        have h := hline.continuousAt.tendsto
        simpa [Function.comp_def, facePoint] using h
      filter_upwards [eventually_faceLine_mem_boundary hnone h0, hcl.eventually hg0] with τ hb hg'
      exact hg' hb
    -- and the parameter along the collar
    have h2 : HasDerivWithinAt (fun τ : ℝ => g (P τ).1) (G w) (Ici 0) 0 := by
      have hgm' : HasMFDerivAt (𝓡∂ (2 + 1)) 𝓘(ℝ) g ((fun u => (P u).1) 0) G := by
        show HasMFDerivAt _ _ g (c (halfLineMk 0, p)) G
        rw [hp]
        exact hgm
      obtain ⟨L, hL, hc'⟩ : ∃ L : ℝ →L[ℝ] ℝ, L 1 = G w ∧
          HasFDerivWithinAt (fun τ : ℝ => g (P τ).1) L (Ici 0) 0 := by
        refine ⟨_, ?_, hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
          (hgm'.comp_hasMFDerivWithinAt (0 : ℝ) hd')⟩
        show G ((1 : ℝ) • w) = G w
        rw [one_smul]
      exact hL ▸ hc'.hasDerivWithinAt
    have e2 : G w = 1 := by
      refine (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h2
        ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).congr_of_eventuallyEq hgτ ?_)
      exact hgτ.self_of_nhdsWithin self_mem_Ici
    exact zero_ne_one (e1.symm.trans e2)
  have hv0 : germVelocity P 1 0 = ⟨facePoint T s i, w⟩ := by
    have h1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (P u).1) (Icc 0 1) 0 =
        ContinuousLinearMap.toSpanSingleton ℝ w :=
      (hd'.mono Icc_subset_Ici_self).mfderivWithin
        ((uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)) 0
          (left_mem_Icc.2 zero_le_one))
    refine Bundle.TotalSpace.ext hp (heq_of_eq ?_)
    exact (DFunLike.congr_fun h1 (1 : ℝ)).trans (one_smul ℝ w)
  have hP0 : P 0 = ⟨facePoint T s i, cellFrame T s (faceCentre i) (faceStep i)⟩ :=
    Bundle.TotalSpace.ext hp (heq_of_eq ((CGP.collarFlow_snd hc p v 0).trans hv))
  have hF : cellVelocity T s (P 0) = faceStep i := by
    rw [hP0]
    exact cellVelocity_cellFrame hT s (faceCentre_mem i) _
  refine exists_isGerm hT zero_lt_one hP hp hev (by rw [hv0]; exact hr) ?_
  rw [hv0, hF, ← add_zero (faceStep i),
    ← zero_smul ℝ (cellVelocity T s ⟨facePoint T s i, w⟩), det3_sheets]
  exact mul_pos two_pos hr

end FieldTheoryResults.Orbifold.Dual

end
