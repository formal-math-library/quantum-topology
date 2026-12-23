/-
The quarter turn of the sphere with four marked points.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.SymmetricChart
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.Moebius

/-!
# The quarter turn of the four-marked sphere

A sphere with four marked points has a chart in which the points are `-1`, `0`, `1` and infinity.
The rotation `z ↦ (z + 1) / (1 - z)` of order four moves each of them to the next.

## Main results

* `Checks.SphereFour.RealChart`: a chart with the real Möbius transformations of the surface;
* `Checks.SphereFour.nonempty_realChart`: such a chart exists.
-/

noncomputable section

open Set Function Metric Complex Canon Canon.FourPuncturedSphere
open scoped Manifold ContDiff
open Export.SphereFour

namespace Checks.SphereFour

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- The four standard points of the round sphere are different. -/
theorem standard_injective :
    Injective ![north, planeToSphere (-1), planeToSphere 0, planeToSphere 1] := by
  have hi : Injective planeToSphere :=
    LeftInverse.injective (g := fun x : RoundSphere => projection x.1) fun z =>
      (projection_planeToSphere z).1
  have hne : ∀ z, planeToSphere z ≠ north := fun z h => by
    have := mem_range_self (f := planeToSphere) z
    rw [range_planeToSphere, h] at this
    exact this rfl
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [hne, (hne _).symm, hi.eq_iff] at h ⊢ <;> norm_num at h

/-- The stereographic projection is smooth off the pole. -/
theorem mdifferentiableAt_projection (z : ℂ) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x : RoundSphere => projection x.1) (planeToSphere z) := by
  have hne : 1 - (planeToSphere z).1 2 ≠ 0 := sub_ne_zero.2 (Ne.symm (projection_planeToSphere z).2)
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hR : ∀ g : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun x => (g x : ℂ) :=
    fun g hg => ofRealCLM.contDiff.comp hg
  have hp : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) =>
      ((x 0 : ℂ) + (x 1 : ℂ) * I) * (((1 - x 2 : ℝ) : ℂ))⁻¹) (planeToSphere z).1 :=
    ((hR _ (hc 0)).add ((hR _ (hc 1)).mul contDiff_const)).contDiffAt.mul
      ((hR _ ((contDiff_const (c := (1 : ℝ))).sub (hc 2))).contDiffAt.inv
        (Complex.ofReal_ne_zero.2 hne))
  have hp : ContDiffAt ℝ ∞ projection (planeToSphere z).1 := hp
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hv : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun x : RoundSphere => (x : EuclideanSpace ℝ (Fin 3)) := contMDiff_coe_sphere
  exact (ContMDiffAt.comp (g := projection) _ hp.contMDiffAt (hv _)).mdifferentiableAt (by simp)

/-- The differentials of the inverse projection are bijective. -/
theorem bijective_mfderiv_planeToSphere (z : ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) planeToSphere z) := by
  have hc := mfderiv_comp z (mdifferentiableAt_projection z)
    (contMDiff_planeToSphere.mdifferentiableAt (by simp))
  rw [show (fun x : RoundSphere => projection x.1) ∘ planeToSphere = id from
    funext fun w => (projection_planeToSphere w).1, mfderiv_id] at hc
  have hi : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) planeToSphere z) := fun a b h => by
    have ha := DFunLike.congr_fun hc a
    have hb := DFunLike.congr_fun hc b
    exact ha.trans ((congrArg _ h).trans hb.symm)
  let L : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) planeToSphere z).toLinearMap
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by simp [Complex.finrank_real_complex])).1 hi⟩

/-- The inverse projection is an open embedding. -/
theorem isOpenEmbedding_planeToSphere : Topology.IsOpenEmbedding planeToSphere := by
  have hinj : Injective planeToSphere :=
    LeftInverse.injective (g := fun x : RoundSphere => projection x.1) fun z =>
      (projection_planeToSphere z).1
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ planeToSphere := fun z =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_planeToSphere.contMDiffOn hinj.injOn
      (fun q _ => bijective_mfderiv_planeToSphere q) (mem_univ z)
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    contMDiff_planeToSphere.continuous hinj hloc.isOpenMap

omit [CompactSpace M] in
/-- A diffeomorphism from the round sphere that puts the four marked points at the standard
points. -/
theorem exists_diffeomorph_standard (o : ManifoldOrientation (𝓡 2) M) (hM : IsSurfaceOfType 0 0 M)
    {P : Finset M} (hP : P.card = 4) :
    ∃ F : RoundSphere ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M,
      (P : Set M) = insert (F north) ((fun z => F (planeToSphere z)) '' (points : Set ℂ)) := by
  classical
  obtain ⟨Φ⟩ := exists_diffeomorph_sphere o hM
  let Q : Fin 4 → RoundSphere := ![north, planeToSphere (-1), planeToSphere 0, planeToSphere 1]
  let e := P.equivFinOfCardEq hP
  have := hM.connectedSpace
  obtain ⟨g, hg, -, hgQ⟩ := exists_diffeomorph_apply_eq o
    (Φ.symm.injective.comp standard_injective) (Subtype.val_injective.comp e.symm.injective)
  obtain ⟨G, -, hG⟩ := IsIsotopicToIdIn.exists_markedDiffeomorphism (P := (∅ : Set M)) o
    (by simpa using hg)
  let D : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M :=
    { toEquiv := (G : M ≃ₜ M).toEquiv
      contMDiff_toFun := G.2.1.1
      contMDiff_invFun := G.2.1.2 }
  have hF : ∀ i, (Φ.symm.trans D) (Q i) = e.symm i := fun i => (hG _).trans (hgQ i)
  refine ⟨Φ.symm.trans D, ?_⟩
  ext x
  constructor
  · intro hx
    have h := hF (e ⟨x, hx⟩)
    rw [e.symm_apply_apply] at h
    rw [← show (Φ.symm.trans D) (Q (e ⟨x, hx⟩)) = x from h]
    generalize e ⟨x, hx⟩ = i
    fin_cases i <;> simp [Q, points]
  · have hm : ∀ i, (Φ.symm.trans D) (Q i) ∈ (P : Set M) := fun i => by
      rw [hF]
      exact (e.symm i).2
    rintro (rfl | ⟨z, hz, rfl⟩)
    · exact hm 0
    simp only [points, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hm 1
    · exact hm 2
    · exact hm 3

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- The inverse projection followed by such a diffeomorphism is a plane chart. -/
theorem isPlaneChart_of_standard {P : Finset M} (F : RoundSphere ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M)
    (hF : (P : Set M) = insert (F north) ((fun z => F (planeToSphere z)) '' (points : Set ℂ))) :
    IsPlaneChart (fun z => F (planeToSphere z)) P := by
  refine ⟨F.contMDiff.comp contMDiff_planeToSphere,
    F.toHomeomorph.isOpenEmbedding.comp isOpenEmbedding_planeToSphere, fun z => ?_, F north, ?_, hF⟩
  · have e := mfderiv_comp z (F.contMDiff.mdifferentiableAt (x := planeToSphere z) (by simp))
      (contMDiff_planeToSphere.mdifferentiableAt (x := z) (by simp))
    show Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (F ∘ planeToSphere) z)
    rw [e]
    exact (F.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp
      (bijective_mfderiv_planeToSphere z)
  · rw [range_comp' F planeToSphere, range_planeToSphere]
    exact (image_compl_eq F.bijective).trans (congrArg compl image_singleton)

/-- The Möbius transformation as a diffeomorphism of the round sphere. -/
def moebiusDiffeo (x y : ℝ) : RoundSphere ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ RoundSphere where
  toFun := moebius x y
  invFun := moebius (-x) y
  left_inv := moebius_neg x y
  right_inv p := by
    have h := moebius_neg (-x) y p
    rwa [neg_neg] at h
  contMDiff_toFun := contMDiff_moebius.comp
    ((contMDiff_const (c := (x, y))).prodMk contMDiff_id)
  contMDiff_invFun := contMDiff_moebius.comp
    ((contMDiff_const (c := (-x, y))).prodMk contMDiff_id)

/-- A plane chart of a surface with four marked points in which the real Möbius transformations
`z ↦ (z + x) / (1 - x y² z)` are diffeomorphisms of the surface. -/
structure RealChart (o : ManifoldOrientation (𝓡 2) M) (P : Finset M) where
  /-- The chart. -/
  chart : ℂ → M
  /-- The point that the chart misses. -/
  pole : M
  /-- The Möbius transformations. -/
  trans : ℝ → ℝ → (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M)
  isPlaneChart : IsPlaneChart chart P
  isOrientationPreserving : IsOrientationPreserving Canon.Manifold.planeOrientation o chart
  range_chart : range chart = {pole}ᶜ
  contMDiff_trans : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun q : (ℝ × ℝ) × M => trans q.1.1 q.1.2 q.2
  symm_trans : ∀ x y m, (trans x y).symm m = trans (-x) y m
  trans_chart : ∀ (x y : ℝ) (z : ℂ), 1 - (x * y ^ 2 : ℝ) * z ≠ 0 →
    trans x y (chart z) = chart ((z + x) / (1 - (x * y ^ 2 : ℝ) * z))
  trans_chart_of_eq_zero : ∀ (x y : ℝ) (z : ℂ), 1 - (x * y ^ 2 : ℝ) * z = 0 →
    trans x y (chart z) = pole
  trans_pole : ∀ x y : ℝ, x * y ^ 2 ≠ 0 →
    trans x y pole = chart ((-1 / (x * y ^ 2) : ℝ) : ℂ)
  trans_pole_of_eq_zero : ∀ x y : ℝ, x * y ^ 2 = 0 → trans x y pole = pole
  iterate_trans : ∀ m, (trans 1 1)^[4] m = m

omit [CompactSpace M] in
/-- A sphere with four marked points has such a chart. -/
theorem nonempty_realChart (o : ManifoldOrientation (𝓡 2) M) (hM : IsSurfaceOfType 0 0 M)
    {P : Finset M} (hP : P.card = 4) : Nonempty (RealChart o P) := by
  obtain ⟨F, hF⟩ := exists_diffeomorph_standard o hM hP
  have hψ := isPlaneChart_of_standard F hF
  have hr : range (fun z => F (planeToSphere z)) = {F north}ᶜ := by
    rw [range_comp' F planeToSphere, range_planeToSphere]
    exact (image_compl_eq F.bijective).trans (congrArg compl image_singleton)
  let T : ℝ → ℝ → (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M) := fun x y =>
    (F.symm.trans (moebiusDiffeo x y)).trans F
  have hT : ∀ x y m, T x y (F m) = F (moebius x y m) := fun x y m =>
    congrArg (fun m => F (moebius x y m)) (F.symm_apply_apply m)
  have hTs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : (ℝ × ℝ) × M => T q.1.1 q.1.2 q.2 :=
    F.contMDiff.comp (contMDiff_moebius.comp
      (contMDiff_fst.prodMk (F.symm.contMDiff.comp contMDiff_snd)))
  have hT4 : ∀ m, (T 1 1)^[4] m = m := fun m => by
    obtain ⟨m, rfl⟩ : ∃ m', F m' = m := F.surjective m
    have h : Semiconj F (moebius 1 1) (T 1 1) := fun m => (hT 1 1 m).symm
    rw [← (h.iterate_right 4) m, moebius_one_one_iterate]
  rcases isOrientationPreserving_or_conj o hψ with h | h
  · exact ⟨{
      chart := fun z => F (planeToSphere z)
      pole := F north
      trans := T
      isPlaneChart := hψ
      isOrientationPreserving := h
      range_chart := hr
      contMDiff_trans := hTs
      symm_trans := fun x y m => rfl
      trans_chart := fun x y z hz => (hT _ _ _).trans (congrArg F (moebius_planeToSphere x y hz))
      trans_chart_of_eq_zero := fun x y z hz =>
        (hT _ _ _).trans (congrArg F (moebius_planeToSphere_of_eq_zero hz))
      trans_pole := fun x y hz => (hT _ _ _).trans (congrArg F (moebius_north hz))
      trans_pole_of_eq_zero := fun x y hz =>
        (hT _ _ _).trans (congrArg F (moebius_north_of_eq_zero hz))
      iterate_trans := hT4 }⟩
  · have hc : ∀ (t : ℝ) (z : ℂ), 1 - (t : ℂ) * Complex.conjCLE z = Complex.conjCLE (1 - t * z) :=
      fun t z => by simp [Complex.conj_ofReal]
    have hc0 : ∀ {w : ℂ}, w ≠ 0 → Complex.conjCLE w ≠ 0 := fun h h0 =>
      h (Complex.conjCLE.injective (h0.trans (map_zero _).symm))
    exact ⟨{
      chart := fun z => F (planeToSphere (Complex.conjCLE z))
      pole := F north
      trans := T
      isPlaneChart := hψ.comp_conj
      isOrientationPreserving := h
      range_chart := by
        rw [← hr]
        exact Complex.conjCLE.surjective.range_comp fun z => F (planeToSphere z)
      contMDiff_trans := hTs
      symm_trans := fun x y m => rfl
      trans_chart := fun x y z hz => by
        rw [hT, moebius_planeToSphere x y (by rw [hc]; exact hc0 hz)]
        simp only [Complex.conjCLE_apply, map_div₀, map_add, map_sub, map_mul, map_one,
          Complex.conj_ofReal]
      trans_chart_of_eq_zero := fun x y z hz => by
        rw [hT, moebius_planeToSphere_of_eq_zero (by rw [hc, hz, map_zero])]
      trans_pole := fun x y hz => by
        rw [hT, moebius_north hz, Complex.conjCLE_apply, Complex.conj_ofReal]
      trans_pole_of_eq_zero := fun x y hz =>
        (hT _ _ _).trans (congrArg F (moebius_north_of_eq_zero hz))
      iterate_trans := hT4 }⟩

end Checks.SphereFour
