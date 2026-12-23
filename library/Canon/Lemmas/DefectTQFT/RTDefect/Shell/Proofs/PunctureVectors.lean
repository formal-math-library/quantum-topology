/-
The tangent vectors at the punctures of decorated spheres.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallArc
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.RowTurns
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.StandardPosition
import Canon.Lemmas.Supplements.RTDefect.Punctured

/-!
# Tangent vectors at punctures

The punctures of a triangulated surface are marked points with the velocities of edges as tangent
vectors.  Those of the sphere with a row of punctures point to the front.

## Main results

* `DefectTQFT.RTDefect.IsMarkedBy.exists_marks`: the punctures of a triangulated surface.
* `DefectTQFT.RTDefect.punctureMark_vec`: the tangent vectors of a row.
-/

open BordismB BordismPresentation.ModularFunctor CategoryTheory DGGPR RibbonGraphB Set TensorCat
open ComplementaryLemmas.RTDefect Filter
open scoped Topology Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

/-- The velocity of a curve, read in a chart. -/
theorem exists_tendsto_slope {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {R : ℂ → Y} {j : ℂ}
    (hR : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ R j) {f : ℝ → ℂ} {γ : ℝ → Y}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 j)) (hfγ : ∀ᶠ u in 𝓝[>] 0, R (f u) = γ u) (h0 : γ 0 = R j)
    {v : EuclideanSpace ℝ (Fin 2)} (hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc 0 1) 0
      (ContinuousLinearMap.toSpanSingleton ℝ v)) :
    ∃ ζ : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) R j ζ = v ∧
      Tendsto (fun u : ℝ => (f u - j) / u) (𝓝[>] 0) (𝓝 ζ) := by
  obtain ⟨L, hL, hRL, hLR⟩ : ∃ L : Y → ℂ, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) L (R j) ∧
      R ∘ L =ᶠ[𝓝 (R j)] id ∧ L ∘ R =ᶠ[𝓝 j] id :=
    ⟨hR.localInverse, hR.localInverse_mdifferentiableAt (by simp),
      hR.localInverse_eventuallyEq_right, hR.localInverse_eventuallyEq_left⟩
  have hLj : L (R j) = j := hLR.eq_of_nhds
  refine ⟨mfderiv (𝓡 2) 𝓘(ℝ, ℂ) L (R j) v, ?_, ?_⟩
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) R (L (R j)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) R j) := by
      rw [hLj]
      exact (hR.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (h1.comp (R j) hL.hasMFDerivAt).mfderiv
    rw [hRL.mfderiv_eq, mfderiv_id] at h2
    exact (DFunLike.congr_fun h2 v).symm
  · have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (L ∘ γ) (Icc 0 1) 0
        ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) L (R j)).comp (ContinuousLinearMap.toSpanSingleton ℝ v)) :=
      (h0 ▸ hL.hasMFDerivAt : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) L (γ 0) _).comp_hasMFDerivWithinAt 0 hγ
    have h2 : HasDerivWithinAt (L ∘ γ) (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) L (R j) v) (Icc 0 1) 0 :=
      h1.hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.comp_toSpanSingleton (R₁ := ℝ) _ v)
    refine ((hasDerivWithinAt_iff_tendsto_slope.1 h2).mono_left
      (nhdsWithin_le_iff.2 ?_)).congr' ?_
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with u hu using ⟨⟨hu.1.le, hu.2⟩, hu.1.ne'⟩
    · filter_upwards [hfγ, hf.eventually hLR] with u hu hLu
      rw [slope_def_module, Function.comp_apply, Function.comp_apply, h0, hLj, ← hu,
        show L (R (f u)) = f u from hLu, sub_zero, Complex.real_smul, div_eq_inv_mul,
        Complex.ofReal_inv]

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E}

theorem pair_mem_faces_tangent (q : Puncture d.marks) :
    (d.marks q.1)[q.2] ≠ d.tangent q.1 q.2 ∧
      {(d.marks q.1)[q.2], d.tangent q.1 q.2} ∈ d.sphere.faces := by
  obtain ⟨-, star, hl, -, hs, -⟩ := (d.isPuncture q.1 q.2).isAround
  exact ⟨fun h => ((hs _).1 (hl.subset List.mem_cons_self)).1 h.symm,
    ((hs _).1 (hl.subset List.mem_cons_self)).2⟩

/-- The marked points are the punctures, and their tangent vectors are the velocities of the edges
to the next vertices. -/
theorem IsMarkedBy.exists_marks {τ : d.sphere.Space ≃ₜ d.surface.surface.carrier}
    (hτ : IsMarkedBy d τ) :
    ∃ m : Puncture d.marks → MarkedPoint (regionProduct E d.regions).carrier d.surface.surface,
      d.surface.marks = range m ∧ ∀ q, (m q).colour = (d.strand q.1 q.2).obj ∧
        (m q).positive = q.1 ∧ τ (edgePoint (pair_mem_faces_tangent q).2 0) = (m q).pt ∧
          HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2) (fun t => τ (edgePoint (pair_mem_faces_tangent q).2 t))
            (Icc 0 1) 0 (ContinuousLinearMap.toSpanSingleton ℝ (m q).vec) := by
  obtain ⟨T, v, hT, rfl, hm⟩ := hτ
  have key (q : Puncture d.marks) : ∃ m ∈ d.surface.marks, m.colour = (d.strand q.1 q.2).obj ∧
      m.positive = q.1 ∧ ∃ a b, v a = (d.marks q.1)[q.2] ∧ v b = d.tangent q.1 q.2 ∧
        Supplements.PointsAlong T m a b := by
    obtain ⟨hne, he⟩ := pair_mem_faces_tangent q
    obtain ⟨a, ha⟩ := hT.2.2.2.1 _ he (by simp : (d.marks q.1)[q.2] ∈ _)
    obtain ⟨b, hb⟩ := hT.2.2.2.1 _ he (by simp : d.tangent q.1 q.2 ∈ _)
    obtain ⟨m, h₁, h₂, hmab⟩ := Supplements.exists_pointsAlong hT.1
      (fun e => hne (ha.symm.trans ((congrArg v e).trans hb)))
      ((hT.2.2.1 {a, b}).2 (by simpa [ha, hb] using he)) (d.strand q.1 q.2).obj q.1
    exact ⟨m, (hm m).2 ⟨a, b, ⟨q, by rw [ha, hb, h₁, h₂]⟩, hmab⟩, h₁, h₂, a, b, ha, hb, hmab⟩
  choose m hmem hcol hpos a b ha hb hab using key
  refine ⟨m, Subset.antisymm (fun n hn => ?_) (range_subset_iff.2 hmem),
    fun q => ⟨hcol q, hpos q, ?_⟩⟩
  · obtain ⟨a', b', ⟨q, hq⟩, hn'⟩ := (hm n).1 hn
    simp only [Prod.mk.injEq] at hq
    obtain rfl := hT.2.1 (hq.1.symm.trans (ha q).symm)
    obtain rfl := hT.2.1 (hq.2.2.1.symm.trans (hb q).symm)
    exact ⟨q, (hab q).eq hn' ((hcol q).trans hq.2.1) ((hpos q).trans hq.2.2.2)⟩
  · obtain ⟨c, hc0, hc, hd⟩ := hab q
    have hτc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        FieldTheoryResults.RTDefect.realise hT (edgePoint (pair_mem_faces_tangent q).2 t) = c t := by
      obtain ⟨y, hy, hyc⟩ := hc t ht
      refine (FieldTheoryResults.RTDefect.realise_eq hT _ y fun i => ?_).trans hyc
      rw [hy, edgePoint_apply _ ht, ← ha, ← hb]
      simp [Pi.single_apply, hT.2.1.eq_iff]
    have h0 := (hτc 0 (left_mem_Icc.2 zero_le_one))
    exact ⟨h0.trans hc0, hd.congr_mono hτc h0 subset_rfl⟩

theorem punctureMark_vec (q : Puncture d.marks) :
    ((punctureMark d q).vec : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z : ℂ => rowChart (size d.marks) z) (place q : ℂ)
        (-Complex.I / 4 : ℂ) := by
  have hj : spherePoint ∘ rowStretch (place q) =ᶠ[𝓝 ((place q : ℕ) : ℂ)]
      fun z : ℂ => rowChart (size d.marks) z := by
    filter_upwards [Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 4 by norm_num)] with z hz
    exact (rowChart_eq_spherePoint (place q) (mem_ball_iff_norm.1 hz).le).symm
  set j := place q
  have hpos : wordPos j ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := (wordPlacement _).pos_mem j j.2
  have h₀ : faceCoord (1 / 2, wordPos j + 1 / 2) = (wordPos j : ℂ) := by
    apply Complex.ext <;> simp [faceCoord]
  have h₂ : ‖faceCoord (1 / 2, wordPos j + 1 / 2)‖ < 2 := by
    rw [h₀, Complex.norm_real]
    exact (abs_lt.2 ⟨by linarith [hpos.1], by linarith [hpos.2]⟩ : |wordPos j| < 1).trans
      (by norm_num)
  have hface : facePoint =ᶠ[𝓝 (1 / 2, wordPos j + 1 / 2)] spherePoint ∘ faceCoord :=
    eventually_of_mem ((isOpen_lt (continuous_norm.comp contDiff_faceCoord.continuous)
      continuous_const).mem_nhds h₂) fun q hq => facePoint_eq_spherePoint hq.le
  refine mfderiv_apply_eq_of_eventuallyEq_spherePoint hface (hasFDerivAt_faceCoord _) h₀ hj.symm
    (((ContinuousLinearEquiv.hasFDerivAt _).const_add _ : HasFDerivAt (rowStretch j) _ _)) ?_ ?_
  · rw [rowStretch, affineDiffeo_apply, stretch_apply]
    apply Complex.ext <;> simp
  · rw [faceLin_apply]
    refine Eq.trans ?_ (stretch_apply _ _ _ _ _).symm
    apply Complex.ext <;> simp
    norm_num

end DefectTQFT.RTDefect

end
