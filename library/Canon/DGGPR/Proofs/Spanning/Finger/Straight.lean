/-
Straightening a short piece of a ribbon of a drawing.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Band
import Canon.DGGPR.Proofs.Spanning.Finger.WindowMaps
import Canon.Lemmas.RibbonGraph.Tail.Cross

/-!
# Short pieces of ribbons

About an inner point of a ribbon a small ball of space is embedded into the cube so that the
second axis goes onto the ribbon in its direction, the first axis onto its framing, and nothing
else of the drawing comes into the ball.

## Main results

* `DGGPR.Finger.exists_ballParam`: space as a small ball, with its orientation.
* `DGGPR.Finger.exists_ribbonTube`: a straightened piece of a ribbon.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function Metric Manifold

noncomputable section

universe v u

namespace DGGPR.Finger

/-- Space is a ball as small as wished, with its orientation, so that the closed unit ball goes
onto a neighbourhood of the centre. -/
theorem exists_ballParam {r : ℝ} (hr : 0 < r) :
    ∃ β : E3 → E3, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ β ∧ Injective β ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) β ∧
      (∀ v, β v ∈ ball (0 : E3) r) ∧ β 0 = 0 ∧ β '' closedBall 0 1 ∈ 𝓝 (0 : E3) := by
  set b := OpenPartialHomeomorph.univBall (0 : E3) r with hb
  have hs : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univBall
  have hd : ∀ v, Bijective (mfderiv (𝓡 3) (𝓡 3) b v) := fun v => by
    rw [mfderiv_eq_fderiv]
    exact ⟨injective_fderiv_univBall hr v,
      LinearMap.surjective_of_injective (f := (fderiv ℝ b v).toLinearMap)
        (injective_fderiv_univBall hr v)⟩
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ b :=
    Canon.isLocalDiffeomorph_of_bijective_mfderiv hs.contMDiff hd
  have h0 : b 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hsrc : ∀ v, v ∈ b.source := fun v => by
    simp [hb, OpenPartialHomeomorph.univBall_source]
  refine ⟨b, hloc, fun x y e => b.injOn (hsrc x) (hsrc y) e,
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun v =>
      Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_univBall_pos hr v),
    fun v => ?_, h0, ?_⟩
  · rw [← OpenPartialHomeomorph.univBall_target (0 : E3) hr]
    exact b.map_source (hsrc v)
  · refine mem_of_superset ?_ (image_mono ball_subset_closedBall)
    exact (hloc.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self one_pos, h0⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **A piece of a ribbon straightened.**  A small ball maps into the open cube off the coupons,
reversing the orientation of space, so that it meets the drawing only in its second axis, which
runs along the ribbon in its direction with the first axis as the framing. -/
theorem exists_ribbonTube (D : Diagram A B) (ρ : Fin D.graph.ribbons) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ (F : E3 → ℝ × ℝ × ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ F ∧ InjOn F (ball 0 r) ∧
      (∀ y ∈ ball (0 : E3) r, IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F y ∧
        (Manifold.Orientation.euclidean 3).PreservesAt spaceReversed F y ∧ F y ∈ openCube ∧
        (∀ c, ∀ q ∈ unitSquare, D.plaque c q ≠ F y) ∧
        s₀ + outward (D.graph.dir ρ) * y 1 ∈ Ioo (0 : ℝ) 1) ∧
      (∀ y ∈ ball (0 : E3) r, ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, D.strand r' s = F y →
        r' = ρ ∧ y 0 = 0 ∧ y 2 = 0 ∧ s = s₀ + outward (D.graph.dir ρ) * y 1) ∧
      ∀ t : ℝ, F !₂[0, t, 0] = D.strand ρ (s₀ + outward (D.graph.dir ρ) * t) ∧
        fderiv ℝ F !₂[0, t, 0] acrossDir =
          D.framing ρ (s₀ + outward (D.graph.dir ρ) * t) := by
  set o := outward (D.graph.dir ρ)
  have ho : o * o = 1 := by cases h : D.graph.dir ρ <;> simp [o, h, outward]
  set γ := D.strand ρ
  set ν := D.framing ρ
  set n : ℝ × ℝ × ℝ := -cross3 (ν s₀) (o • deriv γ s₀) with hn
  set F : E3 → ℝ × ℝ × ℝ := fun y => γ (s₀ + o * y 1) + (y 0 • ν (s₀ + o * y 1) + y 2 • n)
    with hF
  have hγ : ContDiff ℝ ∞ γ := D.strand_contDiff ρ
  have hν : ContDiff ℝ ∞ ν := D.framing_contDiff ρ
  have hFs : ContDiff ℝ ∞ F := by fun_prop
  have hFd : ∀ t, ∀ v : E3, fderiv ℝ F !₂[0, t, 0] v =
      (o * v 1) • deriv γ (s₀ + o * t) + (v 0 • ν (s₀ + o * t) + v 2 • n) := by
    intro t v
    set P : E3 := !₂[0, t, 0]
    have hτ : HasFDerivAt (fun y : E3 => s₀ + o * y 1)
        (o • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : E3 →L[ℝ] ℝ)) P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul o).const_add s₀
    have hc : ∀ i : Fin 3, HasFDerivAt (fun y : E3 => y i)
        (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ) P :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hP : s₀ + o * P 1 = s₀ + o * t := by simp [P]
    have hg : HasFDerivAt (fun y : E3 => γ (s₀ + o * y 1)) _ P :=
      (hγ.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp P hτ
    have hv : HasFDerivAt (fun y : E3 => ν (s₀ + o * y 1)) _ P :=
      (hν.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp P hτ
    have H : HasFDerivAt F _ P := hg.add (((hc 0).smul hv).add ((hc 2).smul_const n))
    rw [H.fderiv]
    simp [P, mul_smul]
  set L := fderiv ℝ F 0
  have h00 : (!₂[0, 0, 0] : E3) = 0 := by ext i; fin_cases i <;> simp
  have hL : ∀ v : E3, L v = (o * v 1) • deriv γ s₀ + (v 0 • ν s₀ + v 2 • n) := fun v => by
    have h := hFd 0 v
    rw [h00] at h
    simpa using h
  have hli : LinearIndependent ℝ ![ν s₀, o • deriv γ s₀] := by
    have h := LinearIndependent.pair_iff.1
      (D.framing_independent ρ s₀ (Ioo_subset_Icc_self hs₀))
    refine LinearIndependent.pair_iff.2 fun x y e => ?_
    obtain ⟨h1, h2⟩ := h (y * o) x (by rw [mul_smul, add_comm]; exact e)
    exact ⟨h2, by linear_combination o * h1 - y * ho⟩
  set d : E3 → ℝ := fun y => det3 (fderiv ℝ F y (EuclideanSpace.single 0 1))
    (fderiv ℝ F y (EuclideanSpace.single 1 1)) (fderiv ℝ F y (EuclideanSpace.single 2 1))
  have hd0 : d 0 < 0 := by
    have e : d 0 = -det3 (ν s₀) (o • deriv γ s₀) (cross3 (ν s₀) (o • deriv γ s₀)) := by
      show det3 (L _) (L _) (L _) = _
      rw [hL, hL, hL]
      simp [hn, det3]
      ring
    rw [e]
    exact neg_neg_of_pos (det3_cross3_pos hli)
  have hdc : Continuous d := by
    have h := hFs.continuous_fderiv (by simp)
    show Continuous fun y => det3 _ _ _
    unfold det3
    fun_prop
  have hcoord : Continuous fun y : E3 => s₀ + o * y 1 := by fun_prop
  have hbij : ∀ y, d y < 0 → Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) F y) := fun y hy => by
    obtain ⟨A, hA, -⟩ := preservesAt_spaceReversed hy
    rw [show ⇑(mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) F y) = A from funext fun v => (hA v).symm]
    exact A.bijective
  have hloc : ∀ y, d y < 0 → IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F y := fun y hy =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun z => hFs.contMDiff.contMDiffAt) (hbij y hy)
  have hF0 : F 0 = γ s₀ := by simp [hF]
  have hinj : ∀ᶠ y in 𝓝 (0 : E3), y ∈ (hloc 0 hd0).localInverse.target :=
    (hloc 0 hd0).localInverse.open_target.mem_nhds (hloc 0 hd0).localInverse_mem_target
  -- the other points of the drawing
  have hcube : γ s₀ ∈ openCube := D.strand_mem_openCube ρ s₀ (Ioo_subset_Icc_self hs₀)
    fun e _ he => by cases e <;> simp [level] at he <;> linarith [hs₀.1, hs₀.2]
  have hcubeOpen : IsOpen openCube :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_Ioo.preimage continuous_snd.snd)
  have hplq : ∀ᶠ y in 𝓝 (0 : E3), ∀ c, ∀ q ∈ unitSquare, D.plaque c q ≠ F y := by
    refine eventually_all.2 fun c => ?_
    have hK : IsClosed (D.plaque c '' unitSquare) :=
      ((isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous).isClosed
    have hnot : F 0 ∉ D.plaque c '' unitSquare := fun ⟨q, hq, e⟩ => by
      obtain ⟨e', top, -, hs, -⟩ := D.strand_plaque ρ c s₀ q (Ioo_subset_Icc_self hs₀) hq
        (hF0.symm.trans e.symm)
      cases e' <;> simp [level] at hs <;> linarith [hs₀.1, hs₀.2]
    filter_upwards [hFs.continuous.continuousAt.eventually_mem
      (hK.isOpen_compl.mem_nhds hnot)] with y hy q hq e
    exact hy ⟨q, hq, e⟩
  obtain ⟨a, ha, hat⟩ : ∃ a > 0, ∀ t : ℝ, |t| < a →
      (!₂[0, t, 0] : E3) ∈ (hloc 0 hd0).localInverse.target := by
    have hc : Continuous fun t : ℝ => (!₂[0, t, 0] : E3) := by fun_prop
    have h := hc.continuousAt.eventually_mem
      (show (hloc 0 hd0).localInverse.target ∈ 𝓝 !₂[0, (0 : ℝ), 0] by rw [h00]; exact hinj)
    obtain ⟨a, ha, h⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨a, ha, fun t ht => h (by rwa [dist_zero_right, Real.norm_eq_abs])⟩
  have hfar : ∀ᶠ y in 𝓝 (0 : E3), ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, D.strand r' s = F y →
      r' = ρ ∧ |s - s₀| < a := by
    refine eventually_all.2 fun r' => ?_
    set K := D.strand r' '' (Icc (0 : ℝ) 1 \ {s | r' = ρ ∧ |s - s₀| < a})
    have hK : IsClosed K := by
      refine ((isCompact_Icc.of_isClosed_subset (isClosed_Icc.sdiff ?_) sdiff_subset).image
        (D.strand_contDiff r').continuous).isClosed
      by_cases h : r' = ρ
      · simp only [h, true_and]
        exact isOpen_lt (by fun_prop) continuous_const
      · simp [h]
    have hnot : F 0 ∉ K := by
      rintro ⟨s, ⟨hs, hns⟩, e⟩
      obtain ⟨rfl, h | ⟨-, h⟩⟩ := D.strand_injective r' ρ s s₀ hs (Ioo_subset_Icc_self hs₀)
        (e.trans hF0)
      · exact hns ⟨rfl, by simp [h, ha]⟩
      · rcases abs_choice (s - s₀) with h' | h' <;> rw [h'] at h <;>
          linarith [hs.1, hs.2, hs₀.1, hs₀.2]
    filter_upwards [hFs.continuous.continuousAt.eventually_mem
      (hK.isOpen_compl.mem_nhds hnot)] with y hy s hs e
    by_contra h
    exact hy ⟨s, ⟨hs, h⟩, e⟩
  have hall : ∀ᶠ y in 𝓝 (0 : E3), d y < 0 ∧ y ∈ (hloc 0 hd0).localInverse.target ∧
      F y ∈ openCube ∧ (∀ c, ∀ q ∈ unitSquare, D.plaque c q ≠ F y) ∧
      s₀ + o * y 1 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, D.strand r' s = F y → r' = ρ ∧ |s - s₀| < a :=
    (hdc.continuousAt.eventually (Iio_mem_nhds hd0)).and <| hinj.and <|
      (hFs.continuous.continuousAt.eventually_mem (hcubeOpen.mem_nhds (hF0 ▸ hcube))).and <|
      hplq.and <|
      (hcoord.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (by simpa using hs₀))).and hfar
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  have haxis : ∀ t, F !₂[0, t, 0] = γ (s₀ + o * t) := fun t => by simp [hF]
  have hI : InjOn F (hloc 0 hd0).localInverse.target := fun y hy z hz e => by
    rw [← (hloc 0 hd0).localInverse_left_inv hy, ← (hloc 0 hd0).localInverse_left_inv hz, e]
  refine ⟨F, r, hr, hFs, fun y hy z hz e => hI (hball y hy).2.1 (hball z hz).2.1 e,
    fun y hy => ?_, fun y hy r' s hs e => ?_, fun t => ⟨haxis t, ?_⟩⟩
  · obtain ⟨h1, -, h3, h4, h5, -⟩ := hball y hy
    exact ⟨hloc y h1, preservesAt_spaceReversed h1, h3, h4, h5⟩
  · obtain ⟨-, h2, -, -, -, h6⟩ := hball y hy
    obtain ⟨rfl, hsa⟩ := h6 r' s hs e
    have hot : |o * (s - s₀)| < a := by
      rwa [abs_mul, show |o| = 1 by cases h : D.graph.dir r' <;> simp [o, h, outward], one_mul]
    have e' : F !₂[0, o * (s - s₀), 0] = F y := by
      rw [haxis, show s₀ + o * (o * (s - s₀)) = s by linear_combination (s - s₀) * ho]
      exact e
    have hy' := hI (hat _ hot) h2 e'
    refine ⟨rfl, by simp [← hy'], by simp [← hy'], ?_⟩
    rw [← hy']
    simp only [Matrix.cons_val]
    linear_combination -(s - s₀) * ho
  · rw [hFd t acrossDir]
    simp [acrossDir, ν]

end DGGPR.Finger

end
