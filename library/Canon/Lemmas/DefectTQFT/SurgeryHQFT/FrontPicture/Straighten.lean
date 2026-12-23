/-
Front pictures flattened off the windows of their crossings and straightened at given heights.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Straight
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Push

/-!
# Sliced front pictures

Let the points of a front picture that are seen one before the other have heights in finitely
many windows, and let finitely many heights lie off the windows, off the coupons and off the
horizontal points of the ribbons.  A push puts the picture into the plane of the centres off the
windows and makes it vertical at the heights.

## Main definitions

* `RibbonGraphB.Diagram.windowWeight`: a weight positive exactly in the windows.

## Main results

* `RibbonGraphB.exists_slide`: a slide which straightens curves near given points.
* `RibbonGraphB.Diagram.exists_slicing`: the push.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- A slide along the horizontal lines, supported in a given open set, after which finitely many
curves are vertical near given points of theirs at which they are not horizontal. -/
theorem exists_slide {ι : Type*} [Finite ι] (c : ι → ℝ → ℝ × ℝ) (s : ι → ℝ)
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hs : ∀ i, deriv (fun u => (c i u).2) (s i) ≠ 0)
    (hinj : Function.Injective fun i => c i (s i)) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hmem : ∀ i, c i (s i) ∈ U) :
    ∃ γ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ γ ∧ tsupport γ ⊆ U ∧
      (∀ p, 0 < 1 + fderiv ℝ γ p (1, 0)) ∧
      ∀ i, ∀ᶠ u in 𝓝 (s i), (c i u).1 + γ (c i u) = (c i (s i)).1 := by
  classical
  cases nonempty_fintype ι
  set p : ι → ℝ × ℝ := fun i => c i (s i)
  have hsize : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i, closedBall (p i) δ ⊆ U ∧
      ∀ j, j ≠ i → δ + δ < dist (p i) (p j) := by
    refine eventually_all.2 fun i => Eventually.and ?_ (eventually_all.2 fun j =>
      eventually_imp_distrib_left.2 fun hij => ?_)
    · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU _ (hmem i)
      filter_upwards [gt_mem_nhds hρ] with δ hδ
      exact (closedBall_subset_ball hδ).trans hsub
    · exact (continuous_id.add continuous_id).continuousAt.eventually
        (gt_mem_nhds (show (0 : ℝ) + 0 < dist (p i) (p j) by
          simpa using dist_pos.2 fun e => hij (hinj e).symm))
  obtain ⟨δ, hδ, hball⟩ :=
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ)).and
      (hsize.filter_mono nhdsWithin_le_nhds)).exists
  choose T hT hzero hbound hat using fun i => exists_crossing_slide (hc i) (hs i) hδ
  have hnear : ∀ i x, x ∈ closedBall (p i) δ → ∀ j, j ≠ i → ∀ᶠ y in 𝓝 x, T j y = 0 := by
    intro i x hx j hj
    have hlt : δ < dist x (p j) := by
      linarith [(hball i).2 j hj, dist_triangle (p i) x (p j), dist_comm (p i) x,
        mem_closedBall.1 hx]
    filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun y =>
      dist y (p j))).mem_nhds hlt] with y hy using hzero j y hy
  have hsupp : tsupport (fun x => ∑ i, T i x) ⊆ ⋃ i, closedBall (p i) δ := by
    refine closure_minimal (fun x hx => ?_)
      (isClosed_iUnion_of_finite fun i => isClosed_closedBall)
    by_contra hnot
    exact hx (Finset.sum_eq_zero fun i _ => hzero i x (not_le.1 fun hle =>
      hnot (mem_iUnion.2 ⟨i, mem_closedBall.2 hle⟩)))
  have hone : ∀ i x, x ∈ closedBall (p i) δ → (fun x => ∑ i, T i x) =ᶠ[𝓝 x] T i := fun i x hx => by
    filter_upwards [eventually_all.2 fun j => eventually_imp_distrib_left.2 (hnear i x hx j)]
      with y hy
    exact Finset.sum_eq_single i (fun j _ hj => hy j hj) (by simp)
  refine ⟨fun x => ∑ i, T i x, ContDiff.sum fun i _ => hT i,
    hsupp.trans (iUnion_subset fun i => (hball i).1), fun x => ?_, fun i => ?_⟩
  · by_cases hx : x ∈ tsupport (fun x => ∑ i, T i x)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hsupp hx)
      rw [(hone i x hi).fderiv_eq]
      linarith [(abs_le.1 (hbound i x)).1]
    · rw [fderiv_of_notMem_tsupport ℝ hx]
      simp
  · have h₁ := (hc i).continuous.continuousAt.eventually
      (hone i (p i) (mem_closedBall_self hδ.le))
    filter_upwards [hat i, h₁] with u hu hu'
    rw [hu']
    exact hu

namespace Diagram

/-- A weight of the height, positive exactly inside the windows. -/
def windowWeight (W : Finset (ℝ × ℝ)) (z : ℝ) : ℝ :=
  Real.smoothTransition (∑ w ∈ W, expNegInvGlue (z - w.1) * expNegInvGlue (w.2 - z))

theorem contDiff_windowWeight (W : Finset (ℝ × ℝ)) : ContDiff ℝ ∞ (windowWeight W) :=
  Real.smoothTransition.contDiff.comp (ContDiff.sum fun _ _ =>
    (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)))

theorem windowWeight_mem (W : Finset (ℝ × ℝ)) (z : ℝ) : windowWeight W z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem windowWeight_pos {W : Finset (ℝ × ℝ)} {w : ℝ × ℝ} (hw : w ∈ W) {z : ℝ}
    (hz : z ∈ Ioo w.1 w.2) : 0 < windowWeight W z :=
  Real.smoothTransition.pos_of_pos (Finset.sum_pos'
    (fun _ _ => mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
    ⟨w, hw, mul_pos (expNegInvGlue.pos_of_pos (sub_pos.2 hz.1))
      (expNegInvGlue.pos_of_pos (sub_pos.2 hz.2))⟩)

theorem windowWeight_eq_zero {W : Finset (ℝ × ℝ)} {z : ℝ} (hz : ∀ w ∈ W, z ∉ Ioo w.1 w.2) :
    windowWeight W z = 0 :=
  Real.smoothTransition.zero_of_nonpos (le_of_eq (Finset.sum_eq_zero fun w hw => by
    rcases not_and_or.1 (hz w hw) with h | h
    · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_lt.1 h)), zero_mul]
    · rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_lt.1 h)), mul_zero]))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The height of a ribbon and its derivative. -/
theorem hasDerivAt_strand_height (D : Diagram A B) (r : Fin D.graph.ribbons) (s : ℝ) :
    HasDerivAt (fun u => (D.strand r u).2.2) (deriv (D.strand r) s).2.2 s :=
  (hasFDerivAt_snd.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
    ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt) :)

/-- The ribbons pass finitely often through heights at which none of them is horizontal. -/
theorem finite_passes (D : Diagram A B) {L : Set ℝ} (hL : L.Finite)
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L → (deriv (D.strand r) s).2.2 ≠ 0) :
    {x : Fin D.graph.ribbons × ℝ | x.2 ∈ Icc 0 1 ∧ (D.strand x.1 x.2).2.2 ∈ L}.Finite := by
  have h : ∀ r : Fin D.graph.ribbons, ∀ z ∈ L,
      {s ∈ Icc (0 : ℝ) 1 | (D.strand r s).2.2 = z}.Finite := fun r z hz => by
    refine (isCompact_Icc.inter_right (isClosed_eq ((D.strand_contDiff r).continuous.snd.snd)
      continuous_const)).finite ?_
    rw [isDiscrete_iff_nhdsNE]
    intro s hs
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [(D.hasDerivAt_strand_height r s).eventually_ne (c := z)
      (hreg r s hs.1 (by rw [show (D.strand r s).2.2 = z from hs.2]; exact hz))] with y hy hy'
      using hy hy'.2
  refine (Set.finite_iUnion fun r : Fin D.graph.ribbons =>
    ((hL.biUnion (h r)).image fun s => (r, s))).subset ?_
  rintro ⟨r, s⟩ ⟨hs, hz⟩
  exact mem_iUnion.2 ⟨r, s, mem_biUnion hz ⟨hs, rfl⟩, rfl⟩

/-- **A push which slices a front picture.**  It flattens the picture off the windows and makes
it vertical at the heights of `L`. -/
theorem exists_slicing (D : Diagram A B) (W : Finset (ℝ × ℝ))
    (hdouble : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        ∃ w ∈ W, (D.strand r s).2.2 ∈ Ioo w.1 w.2)
    {L : Set ℝ} (hL : L.Finite) (hL01 : L ⊆ Ioo 0 1) (hLW : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hreg : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L → (deriv (D.strand r) s).2.2 ≠ 0)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ L) :
    ∃ γ, D.IsDepthPush (windowWeight W) γ ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L →
        ∀ᶠ u in 𝓝 s, (pushPoint (windowWeight W) γ (D.strand r u)).1 = 1 / 2 ∧
          (pushPoint (windowWeight W) γ (D.strand r u)).2.1 = (D.strand r s).2.1 := by
  have hfin := D.finite_passes hL hreg
  set S := {x : Fin D.graph.ribbons × ℝ | x.2 ∈ Icc 0 1 ∧ (D.strand x.1 x.2).2.2 ∈ L}
  have : Finite S := hfin.to_subtype
  have hnd : ∀ x ∈ S, ∀ y ∈ S, (D.strand x.1 x.2).2 = (D.strand y.1 y.2).2 → x = y := by
    intro x hx y hy e
    by_contra hne
    obtain ⟨w, hw, hmem⟩ := hdouble _ _ _ hx.1 _ hy.1 e hne
    exact hLW _ hx.2 w hw (Ioo_subset_Icc_self hmem)
  have hU : IsOpen (openSquare \ ⋃ c, (fun q => (D.plaque c q).2) '' unitSquare) :=
    (isOpen_Ioo.prod isOpen_Ioo).sdiff (isClosed_iUnion_of_finite fun c =>
      ((isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous.snd).isClosed)
  obtain ⟨γ, hγ, hsupp, hslope, hev⟩ := exists_slide (fun i : S => fun u => (D.strand i.1.1 u).2)
    (fun i => i.1.2) (fun i => (D.strand_contDiff _).snd)
    (fun i => by rw [(D.hasDerivAt_strand_height _ _).deriv]; exact hreg _ _ i.2.1 i.2.2)
    (fun i j h => Subtype.ext (hnd _ i.2 _ j.2 h)) hU (fun i => by
      refine ⟨?_, fun hm => ?_⟩
      · have hm := D.strand_mem_openCube i.1.1 i.1.2 i.2.1 fun e he hse => by
          obtain ⟨top, a, -, -, -, hpt, -⟩ := D.free_end _ he
          have hz := hL01 i.2.2
          rw [hse, hpt] at hz
          cases top <;> simp [level] at hz
        exact ⟨hm.1.2, hm.2⟩
      · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hm
        exact hcoupon c q hq (by rw [congrArg Prod.snd e]; exact i.2.2))
  refine ⟨γ, ⟨contDiff_windowWeight W, hγ, windowWeight_mem W, fun r r' s hs s' hs' e hne => ?_,
    hsupp, hslope⟩, fun r s hs hz => ?_⟩
  · obtain ⟨w, hw, hmem⟩ := hdouble r r' s hs s' hs' e hne
    exact windowWeight_pos hw hmem
  · have hopen : ∀ᶠ u in 𝓝 s, ∀ w ∈ W, (D.strand r u).2.2 ∉ Icc w.1 w.2 :=
      (W.finite_toSet.eventually_all).2 fun w hw =>
        (D.strand_contDiff r).continuous.snd.snd.continuousAt.eventually
          (isClosed_Icc.isOpen_compl.mem_nhds (hLW _ hz w hw))
    filter_upwards [hev ⟨(r, s), hs, hz⟩, hopen] with u hu hu'
    refine ⟨?_, hu⟩
    simp [pushPoint, windowWeight_eq_zero fun w hw h => hu' w hw (Ioo_subset_Icc_self h)]

end Diagram

end RibbonGraphB

end
