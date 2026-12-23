/-
The cyclic branched cover of a knot as the roots of a cut function over the sphere.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.RootCover
import Canon.Lemmas.CassonGordon.SliceExterior.ExteriorHomology
import Canon.Lemmas.CassonGordon.ZeroSurgery.BranchSet
import Canon.Lemmas.Covering.TwoSheets

/-!
# The branched cover inside the roots over the ball

On the sphere a cut function of a conical tube cuts out the knot in the standard form, so its
roots over the sphere form the cyclic branched cover of the knot.  Coverings of the complement
with one group are isomorphic, and the isomorphism extends by zero over the knot: every smooth
cyclic branched cover is carried onto the roots over the sphere, compatibly with the projections.

## Main results

* `Knot.ConicalTube.CutFunction.exists_cutOut`: the restriction to the sphere cuts out the knot.
* `Knot.CutOut.exists_root`: a branched cover has a root of the defining function that tells the
  sheets apart.
* `Knot.ConicalTube.CutFunction.exists_embedding_rootBall`: the embedding.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

namespace ConicalTube

variable (E : ConicalTube K)

/-- The plane meets the sphere in the knot. -/
theorem coe_mem_range_plane_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (x : EuclideanSpace ℝ (Fin 4)) ∈ range E.plane ↔ x ∈ K.carrier := by
  rw [E.mem_range_plane_iff, K.carrier_fin_one]
  constructor
  · rintro ⟨z, hz⟩
    have hδ : 1 - E.δ < ‖z‖ := not_le.1 fun h => by
      have h' := E.norm_le z 0 h (by simp)
      rw [hz, norm_eq_of_mem_sphere] at h'
      linarith [E.δ_pos]
    have hn : ‖z‖ = 1 := by
      rw [← E.norm_apply hδ.le (show ‖(0 : ℂ)‖ < 1 by simp), hz, norm_eq_of_mem_sphere]
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (Circle.exp θ : ℂ) = z :=
      ⟨_, congrArg Subtype.val (Circle.exp_arg ⟨z, mem_sphere_zero_iff_norm.2 hn⟩)⟩
    refine ⟨θ, Subtype.ext ?_⟩
    rw [← hz, ← hθ, E.rim θ 0 (by simp), mul_zero, E.tube.core]
  · rintro ⟨θ, rfl⟩
    exact ⟨(Circle.exp θ : ℂ), by rw [E.rim θ 0 (by simp), mul_zero, E.tube.core]⟩

namespace CutFunction

variable {E} (G : CutFunction E)

/-- Near the knot the cut function has the standard form in the tube. -/
theorem apply_knotTube (t : ℝ) {w : ℂ} (hw : ‖w‖ < 1 / 2) :
    G.toFun (E.tube 0 (t, w) : EuclideanSpace ℝ (Fin 4)) =
      w * Complex.exp (((-E.twist : ℤ) : ℂ) * t * Complex.I) := by
  set e : ℂ := Complex.exp (((-E.twist : ℤ) : ℂ) * t * Complex.I) with he
  have hn : ‖w * e‖ < 1 / 2 := by simpa [he, Complex.norm_exp] using hw
  have h := E.rim t (w * e) (by linarith)
  have hc : (Circle.exp (E.twist * t) : ℂ) * (w * e) = w := by
    rw [Circle.coe_exp, he, mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
    simp
  rw [hc] at h
  rw [← h, G.apply_tube _ _ hn]

/-- **On the sphere a cut function cuts out the knot.** -/
theorem exists_cutOut : ∃ C : CutOut K, C.g = G.toFun := by
  have hzero : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      G.toFun x = 0 ↔ x ∈ K.carrier := fun x => by
    rw [G.apply_eq_zero_iff, E.coe_mem_range_plane_iff]
  have hne : ∀ x : K.complement,
      G.toFun (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ 0 := fun x h =>
    x.2 ((hzero x.1).1 h)
  have hcont : Continuous fun x : K.complement =>
      G.toFun (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    G.contDiff.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  let u : C(↥K.complement, Circle) :=
    ⟨fun x => ⟨G.toFun (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) /
        (‖G.toFun (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by simp [hne x])⟩,
    (hcont.div (Complex.continuous_ofReal.comp hcont.norm)
      fun x => by simpa using hne x).subtype_mk _⟩
  refine ⟨⟨G.toFun, E.tube, -E.twist, u, G.contDiff, hzero, E.preserves,
    fun t w hw => G.apply_knotTube t hw, fun x => rfl,
    K.map_meridian_eq_of_tube u E.tube E.preserves ?_⟩, rfl⟩
  -- the phase on the circles of a meridian disc, divided by the direction
  set r : ℝ → ℝ := fun c => max (1 / 4) (min 1 c) with hr
  have hr0 : ∀ c, 0 < r c := fun c => lt_max_of_lt_left (by norm_num)
  let e : ℝ → Circle := fun s => Circle.exp (2 * π * s)
  let pt : ℝ × ℝ → K.complement := fun q => ⟨E.tube 0 (0, (r q.1 : ℂ) * (e q.2 : ℂ)),
    E.tube.mem_complement 0 0 (mul_ne_zero (Complex.ofReal_ne_zero.2 (hr0 _).ne')
      (Circle.coe_ne_zero _))⟩
  have hpt : Continuous pt := ((E.tube.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _
  let ψ : C(ℝ × ℝ, Circle) := ⟨fun q => u (pt q) / e q.2,
    (u.continuous.comp hpt).div' (by fun_prop)⟩
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ψ 0
    (Complex.arg (ψ 0 : ℂ)) (Circle.exp_arg _)
  have hφ' : ∀ q, Circle.exp (φ q) = ψ q := congrFun hφ
  have hone : ∀ s, ψ (0, s) = 1 := fun s => by
    refine div_eq_one.2 (Subtype.ext ?_)
    have hq : r 0 = 1 / 4 := by simp [hr]
    show G.toFun (E.tube 0 (0, (r 0 : ℂ) * (e s : ℂ)) : EuclideanSpace ℝ (Fin 4)) /
      (‖G.toFun (E.tube 0 (0, (r 0 : ℂ) * (e s : ℂ)) : EuclideanSpace ℝ (Fin 4))‖ : ℂ) = e s
    rw [G.apply_knotTube 0 (by rw [hq, norm_mul, Circle.norm_coe]; norm_num), hq]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, norm_mul,
      Circle.norm_coe, Complex.norm_real]
    norm_num
  have hper : ∀ q : ℝ × ℝ, ψ (q + (0, 1)) = ψ q := fun q => by
    have he : e (q.2 + 1) = e q.2 := by
      simp only [e, mul_add, mul_one, Circle.periodic_exp _]
    show u (pt (q + (0, 1))) / e (q.2 + 1) = u (pt q) / e q.2
    rw [he]
    congr 2
    refine Subtype.ext ?_
    show E.tube 0 (0, (r (q.1 + 0) : ℂ) * (e (q.2 + 1) : ℂ)) = _
    rw [he, add_zero]
  have hcst : φ (0, 1) = φ 0 := by
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s : ℝ => φ (0, s))
      (g₂ := fun _ : ℝ => φ 0) (by fun_prop) continuous_const (funext fun s => by
        show Circle.exp (φ (0, s)) = Circle.exp (φ 0)
        rw [hφ', hφ', hone, show ψ 0 = ψ (0, 0) from rfl, hone]) 0 rfl
    exact congrFun h 1
  have hΔ : φ (1, 1) = φ (1, 0) := by
    have h := Circle.lift_add_eq φ.continuous (v := ((0 : ℝ), (1 : ℝ)))
      (fun q => by rw [hφ', hφ', hper]) (1, 0)
    rw [hcst, sub_self, add_zero] at h
    simpa using h
  let Γ : C(unitInterval, ℝ) := ⟨fun s => φ (1, s) + 2 * π * s, by fun_prop⟩
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff ((E.tube.torusLoop 0 1 0).map u.continuous) Γ
    (fun s => ?_) 1).2 ?_
  · show Circle.exp (φ (1, (s : ℝ)) + 2 * π * s) = u (E.tube.torusLoop 0 1 0 s)
    rw [Circle.exp_add, hφ']
    show u (pt (1, (s : ℝ))) / e s * Circle.exp (2 * π * s) = _
    rw [div_mul_cancel]
    congr 1
    refine Subtype.ext ?_
    show E.tube 0 (0, (r 1 : ℂ) * (e s : ℂ)) = E.tube 0 _
    have h1 : r 1 = 1 := by norm_num [hr]
    simp [h1, e, Circle.coe_exp]
  · show φ (1, ((1 : unitInterval) : ℝ)) + 2 * π * ((1 : unitInterval) : ℝ) =
      φ (1, ((0 : unitInterval) : ℝ)) + 2 * π * ((0 : unitInterval) : ℝ) + _
    rw [Icc.coe_one, Icc.coe_zero, hΔ]
    push_cast
    ring

end CutFunction

end ConicalTube

namespace CutOut

variable (C : CutOut K) {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **A branched cover has a root of the defining function that tells the sheets apart**, and
every root occurs. -/
theorem exists_root (hc : IsSmoothCyclicBranchedCover n K o p) :
    ∃ ξ : C(M, ℂ), (∀ x, ξ x ^ n = C.g (p x)) ∧ Injective (fun x => (p x, ξ x)) ∧
      ∀ (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (w : ℂ), w ^ n = C.g y →
        ∃ x, p x = y ∧ ξ x = w := by
  classical
  have hn : n ≠ 0 := NeZero.ne n
  have hR := C.isCyclicBranchedCoveringOverKnot_proj n
  have hO : IsOpen K.carrierᶜ := K.isClosed_carrier.isOpen_compl
  set q := C.proj n
  let _ := (C.isSubmersiveLevelSet_rootCover n).chartedSpace Knot.CutOut.finrank_rootEq
  have hPo : IsOpen (p ⁻¹' K.carrierᶜ) := hO.preimage hc.1.continuous
  have hQo : IsOpen (q ⁻¹' K.carrierᶜ) := hO.preimage hR.continuous
  have : LocallyPathConnectedSpace ↥(p ⁻¹' K.carrierᶜ) :=
    hPo.locallyPathConnectedSpace_of_chartedSpace (EuclideanSpace ℝ (Fin 3))
  have : LocallyPathConnectedSpace ↥(q ⁻¹' K.carrierᶜ) :=
    hQo.locallyPathConnectedSpace_of_chartedSpace (EuclideanSpace ℝ (Fin 3))
  have : ConnectedSpace ↥(p ⁻¹' K.carrierᶜ) :=
    isConnected_iff_connectedSpace.1 hc.1.isConnected_preimage_compl
  have : ConnectedSpace ↥(q ⁻¹' K.carrierᶜ) :=
    isConnected_iff_connectedSpace.1 hR.isConnected_preimage_compl
  have : PathConnectedSpace ↥(p ⁻¹' K.carrierᶜ) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace ↥(q ⁻¹' K.carrierᶜ) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- isomorphic coverings of the complement
  obtain ⟨x₀, hx₀⟩ := hc.1.isConnected_preimage_compl.nonempty
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq (C.g (p x₀)) (Nat.pos_of_ne_zero hn)
  let e₀ : ↥(p ⁻¹' K.carrierᶜ) := ⟨x₀, hx₀⟩
  let e₁ : ↥(q ⁻¹' K.carrierᶜ) :=
    ⟨⟨((p x₀ : EuclideanSpace ℝ (Fin 4)), w₀), (C.mem_rootCover n).2 ⟨(p x₀).2, hw₀⟩⟩, hx₀⟩
  let pM := K.carrierᶜ.restrictPreimage p
  let pR := K.carrierᶜ.restrictPreimage q
  have hM : IsCoveringMap pM := hc.1.isCoveringMapOn.isCoveringMap_restrictPreimage
  have hQ : IsCoveringMap pR := hR.isCoveringMapOn.isCoveringMap_restrictPreimage
  have hmap : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (a : A),
      FundamentalGroup.mapOfEq f (rfl : f a = f a) = FundamentalGroup.map f a := fun f a => by
    ext g
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  obtain ⟨ψ, hψ, -⟩ := hM.exists_homeomorph_of_range_eq hQ (x := pM e₀) ⟨e₀, rfl⟩ ⟨e₁, rfl⟩ (by
    exact ((congrArg MonoidHom.range (hmap ⟨pM, hM.continuous⟩ e₀)).trans (hc.1.range_map e₀)).trans
      ((congrArg MonoidHom.range (hmap ⟨pR, hQ.continuous⟩ e₁)).trans (hR.range_map e₁)).symm)
  have hψp : ∀ x, q (ψ x).1 = p x.1 := fun x => congrArg Subtype.val (hψ x)
  have hψw : ∀ x, (ψ x).1.1.2 ^ n = C.g (p x.1) := fun x => by
    rw [← hψp x]
    exact C.snd_pow n (ψ x).1
  -- the root, zero over the knot
  let ξ : M → ℂ := fun x => if h : x ∈ p ⁻¹' K.carrierᶜ then (ψ ⟨x, h⟩).1.1.2 else 0
  have hξ : ∀ x, ξ x ^ n = C.g (p x) := fun x => by
    by_cases h : x ∈ p ⁻¹' K.carrierᶜ
    · simp only [ξ, dif_pos h]
      exact hψw ⟨x, h⟩
    · simp only [ξ, dif_neg h]
      rw [zero_pow hn, eq_comm, C.zero_iff]
      exact not_not.1 h
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun x => by
    by_cases h : x ∈ p ⁻¹' K.carrierᶜ
    · have hon : ContinuousOn ξ (p ⁻¹' K.carrierᶜ) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine ((continuous_snd.comp continuous_subtype_val).comp
          (continuous_subtype_val.comp ψ.continuous)).congr fun y => ?_
        exact (show ξ y.1 = (ψ y).1.1.2 from dif_pos y.2).symm
      exact hon.continuousAt (hPo.mem_nhds h)
    · have h0 : ξ x = 0 := dif_neg h
      have hlim : Tendsto (fun y => ‖C.g (p y)‖ ^ ((n : ℝ)⁻¹)) (𝓝 x) (𝓝 0) := by
        have hg : C.g (p x) = 0 := by rw [← hξ x, h0, zero_pow hn]
        have hct : Continuous fun y => ‖C.g (p y)‖ ^ ((n : ℝ)⁻¹) :=
          ((C.contDiff.continuous.comp
            (continuous_subtype_val.comp hc.1.continuous)).norm).rpow_const
              fun y => Or.inr (by positivity)
        simpa [hg, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hn))] using hct.tendsto x
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (fun y => le_of_eq ?_) hlim
      rw [← hξ y, norm_pow, Real.pow_rpow_inv_natCast (norm_nonneg _) hn]
  refine ⟨⟨ξ, hξc⟩, hξ, fun x y hxy => ?_, fun y w hw => ?_⟩
  · obtain ⟨hp, hx⟩ : p x = p y ∧ ξ x = ξ y := Prod.ext_iff.1 hxy
    by_cases h : x ∈ p ⁻¹' K.carrierᶜ
    · have h' : y ∈ p ⁻¹' K.carrierᶜ := by rw [mem_preimage, ← hp]; exact h
      have hval : (ψ ⟨x, h⟩).1.1 = (ψ ⟨y, h'⟩).1.1 := Prod.ext
        ((congrArg Subtype.val (hψp ⟨x, h⟩)).trans ((congrArg Subtype.val hp).trans
          (congrArg Subtype.val (hψp ⟨y, h'⟩)).symm))
        (by simpa only [ContinuousMap.coe_mk, ξ, dif_pos h, dif_pos h'] using hx)
      exact congrArg Subtype.val (ψ.injective (Subtype.ext (Subtype.ext hval)))
    · refine hc.injOn_preimage_carrier (not_not.1 h) ?_ hp
      rw [mem_preimage, ← hp]
      exact not_not.1 h
  · by_cases hy : y ∈ K.carrier
    · have := hc.1.compactSpace
      have hcl : closure K.carrierᶜ ⊆ range p :=
        closure_minimal (fun y hy => by
          obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (C.g y) (Nat.pos_of_ne_zero hn)
          let z : ↥(q ⁻¹' K.carrierᶜ) := C.offKnot n ⟨y, hy⟩ w hw
          refine ⟨(ψ.symm z).1, ?_⟩
          rw [← hψp (ψ.symm z), ψ.apply_symm_apply]
          rfl) (isCompact_range hc.1.continuous).isClosed
      have hyc : y ∈ closure K.carrierᶜ := by
        obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (C.g y) (Nat.pos_of_ne_zero hn)
        let z : C.rootCover n :=
          ⟨((y : EuclideanSpace ℝ (Fin 4)), w), (C.mem_rootCover n).2 ⟨y.2, hw⟩⟩
        exact image_closure_subset_closure_image hR.continuous
          (mem_image_of_mem q (hR.dense_preimage_compl z)) |> closure_mono
            (image_preimage_subset q _)
      obtain ⟨x, rfl⟩ := hcl hyc
      refine ⟨x, rfl, ?_⟩
      have hw0 : w = 0 := pow_eq_zero_iff hn |>.1 (hw.trans ((C.zero_iff _).2 hy))
      exact (dif_neg (not_not.2 hy)).trans hw0.symm
    · let z : ↥(q ⁻¹' K.carrierᶜ) := C.offKnot n ⟨y, hy⟩ w hw
      have hp : p (ψ.symm z).1 = y := by
        rw [← hψp (ψ.symm z), ψ.apply_symm_apply]
        rfl
      refine ⟨(ψ.symm z).1, hp, (dif_pos (ψ.symm z).2).trans ?_⟩
      rw [ψ.apply_symm_apply]
      rfl

end CutOut

namespace ConicalTube.CutFunction

variable {E : ConicalTube K} (G : CutFunction E) {n : ℕ} [NeZero n] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The branched cover is the part over the sphere of the roots over the ball.** -/
theorem exists_embedding_rootBall (hc : IsSmoothCyclicBranchedCover n K o p) :
    ∃ j : C(M, G.rootBall n), (∀ x, (j x).1.1 = p x) ∧ Injective j ∧
      range j = {q | ‖q.1.1‖ = 1} := by
  obtain ⟨C, hC⟩ := G.exists_cutOut
  obtain ⟨ξ, hξ, hinj, hsurj⟩ := C.exists_root hc
  refine ⟨⟨fun x => ⟨((p x : EuclideanSpace ℝ (Fin 4)), ξ x),
      (norm_eq_of_mem_sphere (p x)).le, hC ▸ hξ x⟩,
    ((continuous_subtype_val.comp hc.1.continuous).prodMk ξ.continuous).subtype_mk _⟩,
    fun x => rfl, fun x y h => hinj ?_, ?_⟩
  · have h' := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h' :)) (congrArg Prod.snd h' :)
  · ext q
    refine ⟨?_, fun hq => ?_⟩
    · rintro ⟨x, rfl⟩
      exact norm_eq_of_mem_sphere (p x)
    · obtain ⟨x, hx, hw⟩ := hsurj ⟨q.1.1, mem_sphere_zero_iff_norm.2 hq⟩ q.1.2 (hC ▸ q.2.2)
      exact ⟨x, Subtype.ext (Prod.ext (congrArg Subtype.val hx) hw)⟩

end ConicalTube.CutFunction

end Knot
