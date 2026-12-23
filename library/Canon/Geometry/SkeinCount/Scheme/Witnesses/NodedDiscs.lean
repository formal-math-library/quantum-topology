/-
Discs with any number of nodes.
-/
import Canon.Geometry.SkeinCount.Witnesses.FamilyScheme
import Canon.Lemmas.SkeinCount.ClosedDisc
import Canon.Lemmas.SkeinCount.ConstantDisc
import Canon.Lemmas.SkeinCount.Cylinder.Series

/-!
# Discs with any number of nodes

The map `z ↦ ((2|z|² - 1) z, 0, 0)` has the boundary of the disc `z ↦ (z, 0, 0)` and sends a whole
circle to zero.  Opposite points of that circle can be identified to nodes, as many as one likes.

## Main definitions and results

* `SkeinsOnBranes.Cylinder.NodedDiscs.noded`: the map with `n + 1` nodes.
* `SkeinsOnBranes.Cylinder.NodedDiscs.allNoded`: the family of all these maps.
* `SkeinsOnBranes.Cylinder.NodedDiscs.isSkeinCount_allNoded`: the sum over it, which is an infinite
  series.
-/

noncomputable section

open Set Metric AlgebraicTopology Skein
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder.NodedDiscs

/-- The function `(2|z|² - 1) z`. -/
def fold (z : ℂ) : ℂ := (2 * ‖z‖ ^ 2 - 1) • z

theorem contMDiff_fold :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun p : Surface => firstAxis (fold (val p)) :=
  (firstAxis.contDiff.comp (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).smul
    contDiff_id)).contMDiff.comp Disc.contMDiff_val

/-- Points on the circle `|z|² = 1/2`, one for each number. -/
def spot (k : ℕ) : ℂ := ⟨√(1 / 2 - (1 / (k + 2)) ^ 2), 1 / (k + 2)⟩

theorem norm_spot (k : ℕ) : ‖spot k‖ ^ 2 = 1 / 2 := by
  have h : (1 / (k + 2 : ℝ)) ^ 2 ≤ 1 / 2 := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  refine (congrArg (· + 1 / (k + 2 : ℝ) * (1 / (k + 2)))
    (Real.mul_self_sqrt (sub_nonneg.2 h))).trans ?_
  ring

theorem norm_spot_lt (k : ℕ) : ‖spot k‖ < 1 := by
  nlinarith [norm_spot k, norm_nonneg (spot k)]

theorem val_spot (k : ℕ) : val (Disc.ofBall (spot k)) = spot k ∧
    val (Disc.ofBall (-spot k)) = -spot k :=
  ⟨Disc.val_ofBall (mem_closedBall_zero_iff.2 (norm_spot_lt k).le),
    Disc.val_ofBall (mem_closedBall_zero_iff.2 ((norm_neg _).trans_le (norm_spot_lt k).le))⟩

/-- The pairs of these points with the opposite ones. -/
def pair : ℕ ↪ Sym2 Surface :=
  ⟨fun k => s(Disc.ofBall (spot k), Disc.ofBall (-spot k)), fun k l h => by
    have h0 (k : ℕ) : 0 < (spot k).im := by
      show (0 : ℝ) < 1 / (k + 2)
      positivity
    rcases Sym2.eq_iff.1 h with h | h
    · have h1 := congrArg (fun p => (val p).im) h.1
      simp only [(val_spot _).1] at h1
      have h2 : (1 : ℝ) / (k + 2) = 1 / (l + 2) := h1
      field_simp at h2
      exact_mod_cast (add_right_cancel h2).symm
    · have h1 := congrArg (fun p => (val p).im) h.1
      simp only [(val_spot _).1, (val_spot _).2, Complex.neg_im] at h1
      linarith [h0 k, h0 l]⟩

theorem mem_pair {k : ℕ} {p q : Surface} (h : s(p, q) = pair k) :
    2 * ‖val p‖ ^ 2 = 1 ∧ val q = -val p ∧ p ≠ q := by
  have hk := norm_spot k
  have h0 : spot k ≠ 0 := fun h => by norm_num [h] at hk
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, ?_, fun h => ?_⟩
    · rw [(val_spot k).1, hk]
      norm_num
    · rw [(val_spot k).1, (val_spot k).2]
    · have := congrArg val h
      rw [(val_spot k).1, (val_spot k).2] at this
      exact h0 (self_eq_neg.1 this)
  · refine ⟨?_, ?_, fun h => ?_⟩
    · rw [(val_spot k).2, norm_neg, hk]
      norm_num
    · rw [(val_spot k).1, (val_spot k).2, neg_neg]
    · have := congrArg val h
      rw [(val_spot k).1, (val_spot k).2] at this
      exact h0 (self_eq_neg.1 this.symm)

theorem mem_interior_of_norm {p : Surface} (h : 2 * ‖val p‖ ^ 2 = 1) :
    p ∈ (𝓡∂ 2).interior Surface := by
  rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, mem_boundary_iff]
  show ¬ ‖val p‖ = 1
  intro h'
  norm_num [h'] at h

/-- The disc `z ↦ ((2|z|² - 1) z, 0, 0)` with `n + 1` nodes. -/
def noded (n : ℕ) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  { discCurve with
    toFun := fun p => firstAxis (fold (val p))
    contMDiff_toFun := contMDiff_fold
    nodes := (Finset.range (n + 1)).map pair
    isNodeSet := fun p q h => by
      obtain ⟨k, -, h⟩ := Finset.mem_map.1 h
      obtain ⟨h1, h2, h3⟩ := mem_pair h.symm
      have h4 : 2 * ‖val q‖ ^ 2 = 1 := by rw [h2, norm_neg, h1]
      refine ⟨?_, iff_of_true (mem_interior_of_norm h1) (mem_interior_of_norm h4),
        fun h => absurd h h3, fun q' h' => val_injective ?_⟩
      · show firstAxis ((2 * ‖val p‖ ^ 2 - 1) • val p) = firstAxis ((2 * ‖val q‖ ^ 2 - 1) • val q)
        rw [h1, h4, sub_self, zero_smul, zero_smul]
      · obtain ⟨k', -, h'⟩ := Finset.mem_map.1 h'
        exact (mem_pair h'.symm).2.1.trans h2.symm }

theorem smoothedEuler_noded (n : ℕ) : (noded n).smoothedEuler = -(2 * n + 1) := by
  classical
  have h : eulerCharacteristic (noded n).carrier = 1 := Disc.eulerCharacteristic_surface
  have h2 : (noded n).smoothedEuler = 1 - ∑ k ∈ Finset.range (n + 1), 2 := by
    unfold NodalMap.smoothedEuler
    refine congrArg₂ (· - ·) h ((Finset.sum_map _ pair _).trans (Finset.sum_congr rfl fun k _ =>
      if_pos ⟨fun hk => ?_, fun p hp => ?_⟩))
    · exact (mem_pair (k := k) rfl).2.2 (Sym2.mk_isDiag_iff.1 hk)
    · obtain ⟨q, hq⟩ := Sym2.mem_iff_exists.1 hp
      exact mem_interior_of_norm (mem_pair hq.symm).1
  rw [h2, Finset.sum_const, Finset.card_range]
  ring

/-- The interior of the disc goes into that of the disc `z ↦ (z, 0, 0)`. -/
theorem exists_discAt (n : ℕ) {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) :
    ∃ q ∈ (𝓡∂ 2).interior Surface, (noded n).toFun p = (discAt 0).toFun q := by
  have h1 := norm_lt hp
  have h2 : ‖fold (val p)‖ < 1 := by
    rw [fold, norm_smul, Real.norm_eq_abs]
    have h3 : |2 * ‖val p‖ ^ 2 - 1| ≤ 1 := abs_le.2 ⟨by nlinarith [norm_nonneg (val p)],
      by nlinarith [norm_nonneg (val p)]⟩
    nlinarith [norm_nonneg (val p), abs_nonneg (2 * ‖val p‖ ^ 2 - 1)]
  have h4 := Disc.val_ofBall (mem_closedBall_zero_iff.2 h2.le)
  refine ⟨Disc.ofBall (fold (val p)), ?_, ?_⟩
  · rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, mem_boundary_iff]
    show ¬ ‖val _‖ = 1
    rw [h4]
    exact h2.ne
  · rw [discAt_apply, h4]
    exact firstAxis_apply _

/-- On the boundary the map is that disc. -/
theorem noded_boundary (n : ℕ) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    (noded n).toFun p = (discAt 0).toFun p := by
  have h : ‖val p‖ = 1 := (mem_boundary_iff p).1 hp
  rw [discAt_apply]
  refine (firstAxis_apply _).trans ?_
  rw [fold, h]
  norm_num

/-- On the boundary the derivative is that of the disc, stretched in the normal direction. -/
theorem mfderiv_noded (n : ℕ) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface)
    {v : EuclideanSpace ℝ (Fin 2)} {w : ℂ} {c : ℝ}
    (hw : Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v = w)
    (hc : (4 * inner ℝ (val p) w) • val p = (c - 1) • w) :
    (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (noded n).toFun p v) =
      c • (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (discAt 0).toFun p v) := by
  have h1 : HasFDerivAt fold ((2 * ‖val p‖ ^ 2 - 1) • ContinuousLinearMap.id ℝ ℂ +
      ((2 : ℝ) • (2 • innerSL ℝ (val p))).smulRight (val p)) (val p) :=
    (((hasStrictFDerivAt_norm_sq (val p)).hasFDerivAt.const_mul 2).sub_const 1).smul
      (hasFDerivAt_id (val p))
  have h2 := (firstAxis.hasFDerivAt.comp (val p) h1).hasMFDerivAt.comp p
    ((Disc.contMDiff_val.mdifferentiable (by simp)) p).hasMFDerivAt
  have h3 := DFunLike.congr_fun h2.mfderiv v
  have h4 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val p v = w := (Disc.mfderiv_val p v).trans hw
  have h5 : ‖val p‖ = 1 := (mem_boundary_iff p).1 hp
  refine Eq.trans (h3.trans ?_) (congrArg (c • ·) (mfderiv_discAt 0 p v).symm)
  show firstAxis ((2 * ‖val p‖ ^ 2 - 1) • (show ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val p v) +
    (2 * (2 • inner ℝ (val p) (show ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val p v))) • val p) =
      c • firstAxis _
  rw [h4, hw, ← map_smul]
  refine congrArg firstAxis ?_
  rw [sub_smul, one_smul] at hc
  have h6 : (2 * (2 • inner ℝ (val p) w)) • val p = c • w - w := by
    rw [← hc]
    congr 1
    rw [two_nsmul]
    ring
  rw [h6, h5, one_pow, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, one_smul, add_sub_cancel]

/-- The maps leave the chain at their boundary. -/
theorem leavesChain_noded (n : ℕ) (s : ℝ) : (noded n).LeavesChain standing.toBraneFamily s := by
  have h := leavesChain_discAt 0 s
  refine ⟨fun p hp => ?_, fun (p : Surface) hp => ⟨fun w hw => (h.2 p hp).1 w
    ((noded_boundary n hp).symm.trans hw), fun m hm τ hτ he => (h.2 p hp).2 m
      (hm.trans (noded_boundary n hp)) τ ?_ ?_⟩⟩
  · rw [noded_boundary n hp]
    exact mem_standing_discAt 0 s hp
  · refine hτ.trans ((mfderiv_noded n hp (c := 1) (w := Disc.stretch p * (Complex.I * val p)) ?_
      ?_).trans (one_smul ℝ _))
    · rw [Disc.planeEquiv_single_one, mul_one, Disc.scale_boundary _ ((mem_boundary_iff p).1 hp)]
      rfl
    · rw [sub_self, zero_smul, Complex.inner]
      simp
      left
      ring
  · have h0 : BraneFamily.surfaceDeriv (Fin 3 → ℂ) (noded n).toFun p 0 =
        (5 : ℝ) • BraneFamily.surfaceDeriv (Fin 3 → ℂ) (discAt 0).toFun p 0 := by
      refine mfderiv_noded n hp (w := -(Disc.stretch p * val p)) ?_ ?_
      · rw [Disc.planeEquiv_single_zero, Disc.scale_boundary _ ((mem_boundary_iff p).1 hp),
          show ‖centre (Disc.index p) - val p‖ ^ 2 / 2 = Disc.stretch p from rfl]
        linear_combination (Disc.stretch p : ℂ) * val p * Complex.I_sq
      · have h1 : inner ℝ (val p) (-(Disc.stretch p * val p)) = -Disc.stretch p := by
          rw [Complex.inner]
          simp
          linear_combination -Disc.stretch p * Disc.sq_add_sq hp
        rw [h1, Complex.real_smul, Complex.real_smul]
        push_cast
        ring
    have h1 (a b : Fin 3 → ℂ) : Flat.form ![a, (5 : ℝ) • b] = 5 * Flat.form ![a, b] := by
      rw [Flat.form_apply, Flat.form_apply]
      simp [Fin.sum_univ_three]
      ring
    rw [h0] at he
    refine mul_left_cancel₀ (show (5 : ℝ) ≠ 0 by norm_num)
      ((mul_left_comm _ _ _).trans (Eq.trans ?_ (mul_left_comm _ _ _)))
    exact (congrArg (_ * ·) (h1 _ _).symm).trans (he.trans (congrArg (_ * ·) (h1 _ _)))

theorem linkingNumber_noded (n : ℕ) : (noded n).linkingNumber standing 0 = 0 := by
  classical
  refine (leavesChain_noded n 0).linkingNumber_eq.trans
    (finsum_eq_zero_of_forall_eq_zero fun r => ?_)
  split_ifs with hr
  · rw [Manifold.intersectionSign_of_ne, mul_zero, Finsupp.single_zero]
    obtain ⟨q, hq, h⟩ := exists_discAt n hr
    exact fun h' => chainMap_ne_discAt 0 0 hq r.2 (h.symm.trans h')
  · rfl

theorem isBoundaryBand_noded (n : ℕ) : (noded n).IsBoundaryBand standing.toBraneFamily 0
    (bandAt 0) := by
  obtain ⟨hb, γ, h1, h2, h3⟩ := isBoundaryBand_bandAt 0 0
  exact ⟨hb, γ, h1, h2, fun k θ => ⟨(h3 k θ).1.trans (noded_boundary n ((h1 k).2 θ).2.1).symm,
    (h3 k θ).2⟩⟩

theorem isCurveAt_noded (n : ℕ) : (noded n).IsCurveAt standing.toBraneFamily (flatDiscClass 0)
    0 := by
  have hL : MapsTo (noded n).toFun ((𝓡∂ 2).boundary Surface) (range (standing.map 0)) :=
    fun p hp => by
      rw [noded_boundary n hp]
      exact mem_standing_discAt 0 0 hp
  refine ⟨⟨{ noded n with
    mapsTo_boundary := hL
    mapsTo_elliptic := fun p h => ?_
    isStable := fun p _ => ?_ }, rfl⟩, Disc.fundamentalClass, fun p hp => hL hp,
      fun ψ h₀ hc hi hm hh => Disc.fundamentalClass_restrict ψ h₀ hc hi hm hh, ?_⟩
  · obtain ⟨k, -, h⟩ := Finset.mem_map.1 h
    exact absurd rfl (mem_pair h.symm).2.2
  · have hmem (q : Surface) : q ∈ connectedComponent p :=
      PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ q
    have h1 : eulerCharacteristic (connectedComponent p) = 1 :=
      Disc.eulerCharacteristic_connectedComponent_surface p
    have h2 := mem_pair (k := 0) rfl
    have h3 : 2 * ‖val (Disc.ofBall (-spot 0))‖ ^ 2 = 1 := by rw [h2.2.1, norm_neg, h2.1]
    have h0 : pair 0 ∈ (noded n).nodes := Finset.mem_map_of_mem _ (Finset.mem_range.2 n.succ_pos)
    have h4 : 1 < ((noded n).specialPoints p ∩ (𝓡∂ 2).interior Surface).ncard :=
      (one_lt_ncard (((Finset.finite_toSet _).biUnion fun q _ => q.ind fun a b =>
        ((finite_singleton b).insert a).subset fun x hx => Sym2.mem_iff.1 hx).subset
          fun x hx => mem_biUnion hx.1.2.choose_spec.1 hx.1.2.choose_spec.2)).2
        ⟨_, ⟨⟨hmem _, _, h0, Sym2.mem_mk_left _ _⟩, mem_interior_of_norm h2.1⟩, _,
          ⟨⟨hmem _, _, h0, Sym2.mem_mk_right _ _⟩, mem_interior_of_norm h3⟩, h2.2.2⟩
    show 2 * eulerCharacteristic (connectedComponent p) < _
    rw [h1]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by exact_mod_cast h4) two_pos)
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · refine (SkeinCount.map_discClass _ _ Disc.retract.continuous.continuousOn
      Disc.mapsTo_retract_sphere).trans ?_
    refine Disc.discClass_eq_of_homotopy
      (fun a z => (firstAxis ((2 * (1 - a) * (‖z‖ ^ 2 - 1) + 1) • z), 0)) ?_ ?_ ?_ ?_
    · exact ((firstAxis.continuous.comp (by fun_prop)).prodMk continuous_const).continuousOn
    · intro z hz
      show _ = (firstAxis (fold (val (Disc.retract z))), (0 : ℝ))
      rw [Disc.val_retract, max_eq_left (mem_closedBall_zero_iff.1 hz), inv_one, one_smul, fold]
      ring_nf
    · intro z _
      simp [flatDisc, firstAxis_apply]
    · intro a _ z hz
      simpa [flatDisc, firstAxis_apply, mem_sphere_zero_iff_norm.1 hz] using mapsTo_flatDisc 0 hz

/-- The family of all these maps. -/
abbrev allNoded : CurveFamily standing (flatDiscClass 0) where
  Label := ℕ
  curve := noded
  eq_of_isomorphic n m h := by
    have h := h.smoothedEuler_eq
    rw [smoothedEuler_noded, smoothedEuler_noded] at h
    omega
  hasCurveTopology := hasCurveTopology_of_discreteTopology _
  Param := Unit
  pathConnected := inferInstance
  time _ := 0
  continuous_time := continuous_const
  moduli _ := univ
  isCurveAt n := ⟨0, isCurveAt_noded n⟩
  isCurveAt_time _ n _ := isCurveAt_noded n

open Classical in
/-- The series `z + z³ + z⁵ + ⋯` times the boundary of the discs. -/
def oddSeries : SeriesSpace (𝓡 3) space :=
  show seriesSubgroup (𝓡 3) space from
    ⟨fun n => if ∃ m : ℕ, n = 2 * m + 1 then .single core 1 else 0, 0,
      fun n hn => if_neg fun ⟨m, hm⟩ => by omega⟩

/-- **An infinite series as a sum over curves**: the maps with one node, with two nodes, and so on.
The maps are not embedded, so the sum is written out and not stated with `IsSkeinCount`. -/
theorem isSkeinCount_allNoded :
    (∀ n : ℤ, {c ∈ allNoded.scheme.moduli () |
      (allNoded.scheme.curve c).smoothedEuler = n}.Finite) ∧
    (∀ c ∈ allNoded.scheme.moduli (),
      (allNoded.scheme.curve c).IsBoundaryBand standing.toBraneFamily 0 (bandAt 0)) ∧
    ∀ n : ℤ, oddSeries.coeff n = ∑ᶠ c ∈ {c ∈ allNoded.scheme.moduli () |
      (allNoded.scheme.curve c).smoothedEuler = -n}, Finsupp.single core
        (.single ((allNoded.scheme.curve c).linkingNumber standing 0) 1 : FramingRing space) := by
  have hpt (m : ℕ) : allNoded.scheme.curve (allNoded.point m) = noded m := allNoded.map_point m
  have hset (n : ℤ) : {c ∈ allNoded.scheme.moduli () |
      (allNoded.scheme.curve c).smoothedEuler = -n} =
        allNoded.point '' {m : ℕ | n = 2 * m + 1} := by
    refine Set.ext fun c => ⟨?_, ?_⟩
    · rintro ⟨⟨m, -, rfl⟩, h⟩
      rw [hpt, smoothedEuler_noded] at h
      exact mem_image_of_mem _ (neg_injective h).symm
    · rintro ⟨m, rfl, rfl⟩
      exact ⟨mem_image_of_mem _ (mem_univ m), by rw [hpt, smoothedEuler_noded]⟩
  have hs (n : ℤ) : {m : ℕ | n = 2 * m + 1}.Subsingleton := fun m hm m' hm' => by
    have h1 : n = 2 * m + 1 := hm
    have h2 : n = 2 * m' + 1 := hm'
    omega
  refine ⟨fun n => ?_, ?_, fun n => ?_⟩
  · have := hset (-n)
    rw [neg_neg] at this
    rw [this]
    exact (hs _).finite.image _
  · rintro _ ⟨m, -, rfl⟩
    rw [hpt]
    exact isBoundaryBand_noded m
  · rw [hset, finsum_mem_image allNoded.point_injective.injOn]
    by_cases h : ∃ m : ℕ, n = 2 * m + 1
    · refine (if_pos h).trans ?_
      obtain ⟨m, h⟩ := h
      rw [(hs n).eq_singleton_of_mem h, finsum_mem_singleton, hpt, linkingNumber_noded]
      rfl
    · exact (if_neg h).trans
        (finsum_mem_eq_zero_of_forall_eq_zero fun m hm => absurd ⟨m, hm⟩ h).symm

end SkeinsOnBranes.Cylinder.NodedDiscs
