/-
A curve that crosses rims which are null with the other discs returns.
-/
import Canon.Bridge.Proofs.Waldhausen.BandMoves
import Canon.Bridge.Proofs.Waldhausen.ReturnArcs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Returns of a curve across null rims

Let a curve of the surface miss some of the rims of a system, each of the others bounding a disc
in the surface with the missed discs.  The radius in the annulus of the curve is a circle-valued
map there, so on the disc of a crossed rim two crossings are joined inside the annulus: an arc of
the curve is homotopic to one of that rim, and so holds a return.

## Main results

* `WaldhausenSphere.exists_circleCoord`: a coordinate of a strip read as a map to the circle.
* `WaldhausenSphere.Band.exists_homotopic_arc`: paths in the annulus are arcs up to homotopy.
* `WaldhausenSphere.DiscSystem.exists_return_complete`: the return.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace WaldhausenSphere

/-- A coordinate with values in `[-ρ, ρ]` on a compact piece of a set, whose open part is open in
the set, gives a continuous map of the set to the circle which is `0` off the open part. -/
theorem exists_circleCoord {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {A : Set Y} {φ : X → Y} {g : X → ℝ} {K : Set X} (hK : IsCompact K) (hφ : ContinuousOn φ K)
    (hinj : InjOn φ K) (hg : ContinuousOn g K) {ρ : ℝ} (hρ : 0 < ρ)
    (hgρ : ∀ x ∈ K, |g x| ≤ ρ)
    (hopen : IsOpen (Subtype.val ⁻¹' (φ '' (K ∩ {x | |g x| < ρ})) : Set A)) :
    ∃ θ : A → ℝ, (∀ y, θ y ∈ Ico (0 : ℝ) 1) ∧
      Continuous (fun y => (θ y : AddCircle (1 : ℝ))) ∧
      (∀ x ∈ K, |g x| < ρ → ∀ y : A, (y : Y) = φ x → θ y = (g x / ρ + 1) / 2) ∧
      ∀ y, θ y ≠ 0 → (y : Y) ∈ φ '' (K ∩ {x | |g x| < ρ}) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ => 0, fun _ => ⟨le_rfl, one_pos⟩, continuous_const,
      fun x => isEmptyElim x, fun y hy => absurd rfl hy⟩
  set U : Set Y := φ '' (K ∩ {x | |g x| < ρ})
  set r : Y → ℝ := fun y => (g (invFunOn φ K y) / ρ + 1) / 2
  set θ : A → ℝ := fun y => if (y : Y) ∈ U then r y else 0
  have hval : ∀ x ∈ K, ∀ y : A, (y : Y) = φ x → r y = (g x / ρ + 1) / 2 := fun x hx y hy => by
    simp only [r, hy, hinj.leftInvOn_invFunOn hx]
  refine ⟨θ, fun y => ?_, ?_, fun x hx hlt y hy => ?_, fun y hy => ?_⟩
  · simp only [θ]
    split_ifs with hy
    · obtain ⟨x, ⟨hx, hlt : |g x| < ρ⟩, hxy⟩ := hy
      rw [hval x hx y hxy.symm]
      obtain ⟨h1, h2⟩ := abs_lt.1 hlt
      have h3 : -1 < g x / ρ := by rw [lt_div_iff₀ hρ]; linarith
      have h4 : g x / ρ < 1 := by rw [div_lt_one hρ]; exact h2
      constructor <;> linarith
    · exact ⟨le_rfl, one_pos⟩
  · set P : Set A := Subtype.val ⁻¹' (φ '' K)
    set Q : Set A := (Subtype.val ⁻¹' U)ᶜ
    have hP : IsClosed P := (hK.image_of_continuousOn hφ).isClosed.preimage continuous_subtype_val
    have hPQ : P ∪ Q = univ := eq_univ_of_forall fun y => by
      by_cases hy : (y : Y) ∈ U
      exacts [Or.inl (image_mono inter_subset_left hy), Or.inr hy]
    rw [← continuousOn_univ, ← hPQ]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hP hopen.isClosed_compl
    · have hr : ContinuousOn r (φ '' K) :=
        (((hg.comp (continuousOn_invFunOn hK hφ hinj)
          fun y hy => invFunOn_mem hy).div_const ρ).add continuousOn_const).div_const 2
      refine (((AddCircle.continuous_mk' (1 : ℝ)).comp_continuousOn
        (hr.comp continuous_subtype_val.continuousOn fun y hy => hy))).congr fun y hy => ?_
      obtain ⟨x, hx, hxy⟩ := hy
      show (θ y : AddCircle (1 : ℝ)) = (r y : AddCircle (1 : ℝ))
      by_cases hyU : (y : Y) ∈ U
      · simp only [θ, if_pos hyU]
      simp only [θ, if_neg hyU, hval x hx y hxy.symm]
      have hx' : |g x| = ρ := (hgρ x hx).antisymm
        (not_lt.1 fun h => hyU ⟨x, ⟨hx, h⟩, hxy⟩)
      rcases (abs_eq hρ.le).1 hx' with h | h
      · rw [h, div_self hρ.ne']
        norm_num
        exact (AddCircle.coe_period 1).symm
      · rw [h, neg_div, div_self hρ.ne']
        norm_num
    · exact (continuousOn_const (c := ((0 : ℝ) : AddCircle (1 : ℝ)))).congr fun y hy => by
        show (θ y : AddCircle (1 : ℝ)) = _
        simp only [θ, if_neg (show (y : Y) ∉ U from hy)]
  · simp only [θ, if_pos (show (y : Y) ∈ U from hy ▸ mem_image_of_mem φ ⟨hx, hlt⟩), hval x hx y hy]
  · by_contra hn
    exact hy (if_neg hn)

/-- Angles less than a turn apart with one point of the circle are equal. -/
theorem eq_of_exp_add_eq {α s t : ℝ}
    (h : Circle.exp (α + 2 * π * s) = Circle.exp (α + 2 * π * t)) (hst : |s - t| < 1) : s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h2 : (s - t - m : ℝ) * (2 * π) = 0 := by linarith
  have h3 : (m : ℝ) = s - t := by linarith [(mul_eq_zero.1 h2).resolve_right (by positivity)]
  obtain ⟨h4, h5⟩ := abs_lt.1 hst
  obtain rfl : m = 0 := by
    have h6 : (m : ℝ) < (1 : ℤ) := by push_cast; linarith
    have h7 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
    rw [Int.cast_lt] at h6 h7
    omega
  simp at h3
  linarith

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k : N → ℝ}

/-- Arcs read backwards. -/
theorem Band.arc_symm (c : Band k) {A : Set N} (hA : {x | k x = 0} ⊆ A) (a b : ℝ) :
    (c.arc hA a b).symm = c.arc hA b a := by
  refine Path.ext (funext fun s => Subtype.ext ?_)
  show (c.arc hA a b (unitInterval.symm s) : N) = _
  rw [c.arc_apply, c.arc_apply, unitInterval.coe_symm_eq]
  congr 1
  ring

/-- A path of a thin annulus about the core that begins and ends on the core is an arc of the
core up to homotopy. -/
theorem Band.exists_homotopic_arc (c : Band k) {A : Set N} (hA : {x | k x = 0} ⊆ A) {ρ : ℝ}
    (hρ : ρ < Real.log 2) {x y : A} (γ : Path x y) (w : C(I, ℂ))
    (hw : ∀ s, w s ≠ 0 ∧ |Real.log ‖w s‖| ≤ ρ) (hwγ : ∀ s, c.toFun (w s) = γ s)
    (h0 : ‖w 0‖ = 1) (h1 : ‖w 1‖ = 1) :
    ∃ (a b : ℝ) (ha : c.curveIn hA a = x) (hb : c.curveIn hA b = y),
      (c.arc hA a b).Homotopic (γ.cast ha hb) := by
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hw 0).2
  set a := (w 0).arg
  have ha0 : w 0 = Complex.exp (a * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (w 0)
    rwa [h0, Complex.ofReal_one, one_mul, eq_comm] at h
  let γ₀ : C(I, {z : ℂ // z ≠ 0}) :=
    ⟨fun s => ⟨w s, (hw s).1⟩, w.continuous.subtype_mk _⟩
  have hlift : γ₀ 0 = ⟨Complex.exp (a * Complex.I), Complex.exp_ne_zero _⟩ := Subtype.ext ha0
  set v := Complex.isCoveringMap_exp.liftPath γ₀ (a * Complex.I) hlift
  have hv : ∀ s, Complex.exp (v s) = w s := fun s =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts γ₀ _ hlift) s)
  have hv0 : v 0 = a * Complex.I := Complex.isCoveringMap_exp.liftPath_zero γ₀ _ hlift
  have hre : ∀ s, (v s).re = Real.log ‖w s‖ := fun s => by
    rw [← hv, Complex.norm_exp, Real.log_exp]
  set b := (v 1).im
  have hv1 : v 1 = b * Complex.I := Complex.ext (by simp [hre, h1]) (by simp [b])
  have hxa : c.curveIn hA a = x := Subtype.ext (by
    show c.toFun (Complex.exp (a * Complex.I)) = _
    rw [← ha0, hwγ, γ.source])
  have hyb : c.curveIn hA b = y := Subtype.ext (by
    show c.toFun (Complex.exp (b * Complex.I)) = _
    rw [← hv1, hv, hwγ, γ.target])
  refine ⟨a, b, hxa, hyb, ?_⟩
  set Q : Set ℂ := Complex.reCLM ⁻¹' Icc (-ρ) ρ
  have : ContractibleSpace Q :=
    ((convex_Icc (-ρ) ρ).linear_preimage Complex.reCLM.toLinearMap).contractibleSpace
      ⟨0, by simp [hρ0]⟩
  have hQ : ∀ z ∈ Q, ‖Complex.exp z‖ ∈ Ioo (1 / 2 : ℝ) 2 := fun z hz => by
    have h2 : z.re ∈ Icc (-ρ) ρ := hz
    rw [Complex.norm_exp, mem_Ioo, ← Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2),
      ← Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
    exact ⟨by linarith only [h2.1, hρ], by linarith only [h2.2, hρ]⟩
  let f : C(Q, A) := ⟨fun z => ⟨c.toFun (Complex.exp z), hA (c.map_eq_zero _ (hQ z z.2))⟩,
    (c.contMDiffOn.continuousOn.comp_continuous (by fun_prop)
      fun z : Q => hQ z z.2).subtype_mk _⟩
  refine homotopic_of_factor f
    (p' := ⟨fun s : I => ⟨((a + s * (b - a) : ℝ) : ℂ) * Complex.I, by simp [Q, hρ0]⟩, by
      fun_prop⟩)
    (q' := ⟨fun s => ⟨v s, abs_le.1 (show |(v s).re| ≤ ρ by rw [hre]; exact (hw s).2)⟩,
      v.continuous.subtype_mk _⟩)
    (Subtype.ext (by simp [hv0])) (Subtype.ext (by simp [hv1])) (fun s => ?_) fun s => ?_
  · exact Subtype.ext (c.arc_apply hA a b s).symm
  · refine Subtype.ext ?_
    show c.toFun (Complex.exp (v s)) = γ s
    rw [hv, hwγ]

namespace DiscSystem

/-- Where a transverse core crosses a rim, a point of the annulus is fixed by its distance from
the centre and its height in the chart of the rim. -/
theorem IsTransverse.exists_injOn {D : DiscSystem h} {c : Band k} (hc : D.IsTransverse c)
    {j : Fin D.card} {z : ℂ} (hz : ‖z‖ = 1) (hzj : c.toFun z ∈ D.rim j) :
    ∃ U ∈ 𝓝 z, InjOn (fun w => (‖w‖ ^ 2, ((D.chart j).symm (c.toFun w)).2)) U := by
  set t := z.arg
  have hzt : z = Complex.exp (t * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul, eq_comm] at h
  obtain ⟨d, hd, hdd⟩ := hc.exists_deriv t j (by rwa [Band.curve, ← hzt])
  set f : ℂ → ℝ := fun w => ((D.chart j).symm (c.toFun w)).2
  have htgt : c.toFun z ∈ (D.chart j).target := by
    obtain ⟨u, hu, hue⟩ := hzj
    exact hue ▸ (D.chart j).map_source (D.disc_subset_source (mem_sphere_zero_iff_norm.1 hu).le)
  have hκ : ContDiffAt ℝ ∞ (fun w => (D.chart j).symm (c.toFun w)) z :=
    contMDiffAt_iff_contDiffAt.1 (((D.isMeridianChart j).contMDiffOn_symm.contMDiffAt
      ((D.chart j).open_target.mem_nhds htgt)).comp z (c.contMDiffAt (Band.norm_mem hz)))
  have hf : HasStrictFDerivAt f (fderiv ℝ f z) z :=
    (contDiff_snd.contDiffAt.comp z hκ : ContDiffAt ℝ ∞ f z).hasStrictFDerivAt (by simp)
  set L := fderiv ℝ f z
  have hL : L (Complex.I * z) ≠ 0 := by
    have he : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I)) (Complex.I * z) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
        simpa using ((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I
      exact h1.cexp.congr_deriv (by rw [hzt]; ring)
    have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq t he hzt
    rw [show L (Complex.I * z) = d from h2.unique hdd]
    exact hd
  set G : ℂ → ℂ := fun w => Complex.equivRealProdCLM.symm (‖w‖ ^ 2, f w)
  set M : ℂ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((2 • innerSL ℝ z).prod L)
  have hG : HasStrictFDerivAt G M z :=
    (Complex.equivRealProdCLM.symm.hasStrictFDerivAt).comp z
      ((hasStrictFDerivAt_norm_sq z).prodMk hf)
  have hM : Injective M.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h1 := (Complex.equivRealProdCLM.symm.injective
      (hu.trans (map_zero Complex.equivRealProdCLM.symm).symm) :
        ((2 • innerSL ℝ z).prod L) u = 0)
    obtain ⟨hu1, hu2⟩ := Prod.mk_eq_zero.1 h1
    have hu1' : z.re * u.re + z.im * u.im = 0 := by
      have : (2 : ℕ) • inner ℝ z u = (0 : ℝ) := by simpa using hu1
      rw [nsmul_eq_mul, mul_eq_zero, Complex.inner] at this
      simpa [mul_comm] using this.resolve_left (by norm_num)
    have h2 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    set r := z.re * u.im - z.im * u.re
    have hur : u = r • (Complex.I * z) := by
      apply Complex.ext <;> simp [r]
      · linear_combination (-u.re) * h2 + z.re * hu1'
      · linear_combination (-u.im) * h2 + z.im * hu1'
    rw [hur, map_smul, smul_eq_mul, mul_eq_zero] at hu2
    rw [hur, hu2.resolve_right hL, zero_smul]
  set E : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective M.toLinearMap
    ⟨hM, LinearMap.injective_iff_surjective.1 hM⟩).toContinuousLinearEquiv
  have hGE : HasStrictFDerivAt G (E : ℂ →L[ℝ] ℂ) z :=
    hG.congr_fderiv (ContinuousLinearMap.ext fun u => rfl)
  refine ⟨_, (hGE.toOpenPartialHomeomorph G).open_source.mem_nhds
    hGE.mem_toOpenPartialHomeomorph_source, fun v hv w hw hvw => ?_⟩
  exact (hGE.toOpenPartialHomeomorph G).injOn hv hw (congrArg Complex.equivRealProdCLM.symm hvw)

variable [T2Space N]

/-- An arc of a curve joins two points of a crossed rim and is homotopic to an arc of that rim,
if the rim bounds a disc in the surface with the discs that the curve misses. -/
theorem exists_arc_homotopic_disc [IsManifold (𝓡 3) ∞ N] (D : DiscSystem h)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) (hS : IsCompact {x | k x = 0})
    (hkpos : ∀ x, 0 < h x → 0 < k x) (c : Band k) (hc : D.IsTransverse c) {J : Set (Fin D.card)}
    (hJ : ∀ j ∈ J, Disjoint c.core (D.rim j)) {d : Fin D.card}
    (hd : ¬ Disjoint c.core (D.rim d)) {G : ℂ → N} (hG : ContinuousOn G (closedBall 0 1))
    (hGY : MapsTo G (closedBall 0 1) ({x | k x = 0} ∪ ⋃ i ∈ J, D.disc i))
    (hGd : ∀ z ∈ sphere (0 : ℂ) 1, G z = D.chart d (z, 0)) :
    ∃ (a b : ℝ) (q : Path (c.curveIn (A := {x | k x = 0} ∪ D.discs) subset_union_left a)
        (c.curveIn (A := {x | k x = 0} ∪ D.discs) subset_union_left b)),
      a < b ∧ c.curve a ∈ D.rim d ∧ c.curve b ∈ D.rim d ∧ (∀ s, (q s : N) ∈ D.disc d) ∧
        (c.arc subset_union_left a b).Homotopic q := by
  classical
  set A : Set N := {x | k x = 0} ∪ D.discs
  have hkA : {x | k x = 0} ⊆ A := subset_union_left
  set YJ : Set N := ⋃ i ∈ J, D.disc i
  set Y : Set N := {x | k x = 0} ∪ YJ
  have hYA : Y ⊆ A := union_subset_union_right _ (iUnion₂_subset fun i _ => subset_iUnion D.disc i)
  set Ann : Set ℂ := {w | ‖w‖ ∈ Ioo (1 / 2 : ℝ) 2}
  have hdiscS : ∀ i x, x ∈ D.disc i → k x = 0 → x ∈ D.rim i := by
    rintro i _ ⟨z, hz, rfl⟩ hx
    refine ⟨z, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).eq_or_lt.resolve_right
      fun hlt => ?_), rfl⟩
    exact (hkpos _ (((D.isMeridianChart i).pos_iff _ (D.disc_subset_source hlt.le)).2 hlt)).ne' hx
  have hdisc : ∀ i, IsClosed (D.disc i) := fun i =>
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn ((D.chart i).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun z hz => D.disc_subset_source (mem_closedBall_zero_iff.1 hz))).isClosed
  have hYJ : IsClosed YJ := (toFinite J).isClosed_biUnion fun i _ => hdisc i
  -- a thin annulus off the discs of `J`
  obtain ⟨ρ, hρ0, hρ2, hρA⟩ : ∃ ρ > (0 : ℝ), ρ < Real.log 2 ∧ ∀ w : ℂ, w ≠ 0 →
      |Real.log ‖w‖| ≤ ρ → w ∈ Ann ∧ c.toFun w ∉ YJ := by
    have hev : ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ sphere (0 : ℂ) 1,
        Real.exp r • z ∈ Ann ∧ c.toFun (Real.exp r • z) ∉ YJ := by
      refine (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_
      have hzA : Real.exp 0 • z ∈ Ann := by
        rw [Real.exp_zero, one_smul]; exact Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)
      have hcont : ContinuousAt (fun p : ℝ × ℂ => Real.exp p.1 • p.2) (0, z) := by fun_prop
      refine (hcont.eventually_mem ((isOpen_Ioo.preimage continuous_norm).mem_nhds hzA)).and ?_
      refine ((c.contMDiffAt hzA).continuousAt.comp (x := ((0 : ℝ), z))
        (f := fun p : ℝ × ℂ => Real.exp p.1 • p.2) hcont).eventually_mem
        (hYJ.isOpen_compl.mem_nhds ?_)
      simp only [comp_apply, Real.exp_zero, one_smul]
      intro hmem
      obtain ⟨i, hi, him⟩ := mem_iUnion₂.1 hmem
      exact disjoint_left.1 (hJ i hi) (mem_image_of_mem _ hz)
        (hdiscS i _ him (c.map_eq_zero _ (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))))
    obtain ⟨ε, hε, hεev⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (ε / 2) (Real.log 2 / 2), lt_min (half_pos hε) (half_pos (Real.log_pos one_lt_two)),
      (min_le_right _ _).trans_lt (half_lt_self (Real.log_pos one_lt_two)), fun w hw0 hw => ?_⟩
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have := hεev (show dist (Real.log ‖w‖) 0 < ε by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact hw.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)))
      (‖w‖⁻¹ • w) (mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']))
    rwa [Real.exp_log hn, smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at this
  set K : Set ℂ := {w | ‖w‖ ∈ Icc (Real.exp (-ρ)) (Real.exp ρ)}
  have hKw : ∀ w, w ∈ K ↔ w ≠ 0 ∧ |Real.log ‖w‖| ≤ ρ := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [K, Real.exp_pos]
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    rw [abs_le, Real.le_log_iff_exp_le hn, Real.log_le_iff_le_exp hn]
    exact (and_iff_right hw).symm
  have hKA : K ⊆ Ann := fun w hw => (hρA w ((hKw w).1 hw).1 ((hKw w).1 hw).2).1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) (Real.exp ρ)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun w hw => mem_closedBall_zero_iff.2 hw.2
  have hgK : ContinuousOn (fun w : ℂ => Real.log ‖w‖) K :=
    continuous_norm.continuousOn.log fun w hw => norm_ne_zero_iff.2 ((hKw w).1 hw).1
  -- its radius is a map of `Y` to the circle
  have hopen : IsOpen (Subtype.val ⁻¹' (c.toFun '' (K ∩ {w | |Real.log ‖w‖| < ρ})) : Set Y) := by
    set U : Set ℂ := {w | ‖w‖ ∈ Ioo (Real.exp (-ρ)) (Real.exp ρ)}
    have hU : ∀ w, w ∈ U ↔ w ∈ K ∩ {w | |Real.log ‖w‖| < ρ} := fun w => by
      rw [mem_inter_iff, hKw, mem_ofPred_eq]
      rcases eq_or_ne w 0 with rfl | hw
      · simp [(Real.exp_pos _).le]
      have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have h2 : |Real.log ‖w‖| < ρ := by
          rw [abs_lt, Real.lt_log_iff_exp_lt hn, Real.log_lt_iff_lt_exp hn]; exact h'
        exact ⟨⟨hw, h2.le⟩, h2⟩
      · have h2 : |Real.log ‖w‖| < ρ := h'.2
        rwa [abs_lt, Real.lt_log_iff_exp_lt hn, Real.log_lt_iff_lt_exp hn] at h2
    have hop := (c.isOpenEmbedding_restrict hk hreg hS).isOpenMap _
      ((isOpen_Ioo.preimage continuous_norm).preimage continuous_subtype_val :
        IsOpen ((↑) ⁻¹' U : Set Ann))
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hop
    rw [show (fun w : ℂ => ‖w‖) ⁻¹' Ioo (Real.exp (-ρ)) (Real.exp ρ) =
      K ∩ {w | |Real.log ‖w‖| < ρ} from Set.ext hU] at hOeq
    refine isOpen_induced_iff.2 ⟨O ∩ YJᶜ, hO.inter hYJ.isOpen_compl, Set.ext fun y => ?_⟩
    constructor
    · rintro ⟨hyO, hyJ⟩
      have hy0 : k y.1 = 0 := y.2.resolve_right hyJ
      have hmem : (⟨y.1, hy0⟩ : {x // k x = 0}) ∈ (Subtype.val ⁻¹' O : Set _) := hyO
      rw [hOeq] at hmem
      obtain ⟨w, hwU, hw⟩ := hmem
      exact ⟨w, hwU, congrArg Subtype.val hw⟩
    · rintro ⟨w, hwU, hw⟩
      have hwA : w ∈ Ann := hKA hwU.1
      refine ⟨?_, hw ▸ (hρA w ((hKw w).1 hwU.1).1 ((hKw w).1 hwU.1).2).2⟩
      have hmem : (⟨c.toFun w, c.map_eq_zero w hwA⟩ : {x // k x = 0}) ∈
          (Subtype.val ⁻¹' O : Set _) := hOeq ▸ ⟨⟨w, hwA⟩, hwU, rfl⟩
      show y.1 ∈ O
      rw [← hw]
      exact hmem
  obtain ⟨θ, hθI, hθc, hθv, hθ0⟩ := exists_circleCoord hK
    (c.contMDiffOn.continuousOn.mono hKA) (c.injOn.mono hKA) hgK hρ0
    (fun w hw => ((hKw w).1 hw).2) hopen
  have hhalf : ∀ y : Y, θ y = 1 / 2 ↔ (y : N) ∈ c.core := fun y => by
    constructor
    · intro hy
      obtain ⟨w, ⟨hw, hlt⟩, hwy⟩ := hθ0 y (by rw [hy]; norm_num)
      have h1 := (hθv w hw hlt y hwy.symm).symm.trans hy
      have h2 : Real.log ‖w‖ / ρ = 0 := by linarith
      have h3 : Real.log ‖w‖ = 0 := (div_eq_zero_iff.1 h2).resolve_right hρ0.ne'
      refine ⟨w, mem_sphere_zero_iff_norm.2 (Real.eq_one_of_pos_of_log_eq_zero
        (norm_pos_iff.2 ((hKw w).1 hw).1) h3), hwy⟩
    · rintro ⟨z, hz, hzy⟩
      have hz1 := mem_sphere_zero_iff_norm.1 hz
      have hl : |Real.log ‖z‖| < ρ := by simp [hz1, hρ0]
      rw [hθv z ((hKw z).2 ⟨by intro h0; simp [h0] at hz1, hl.le⟩) hl y hzy.symm]
      simp [hz1]
  -- the rim, begun off the curve
  set P₀ : ℝ → N := fun t => D.chart d ((Circle.exp t : ℂ), 0)
  have hP₀ : ∀ t, P₀ t ∈ D.rim d := fun t =>
    ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), rfl⟩
  have hP₀i : ∀ {s t}, P₀ s = P₀ t → Circle.exp s = Circle.exp t := fun {s t} he =>
    Subtype.ext (congrArg Prod.fst ((D.chart d).injOn
      (D.disc_subset_source (Circle.norm_coe _).le)
      (D.disc_subset_source (Circle.norm_coe _).le) he))
  have hfin : (c.core ∩ D.rim d).Finite := by
    refine ((hc.finite.image c.curve)).subset ?_
    rintro _ ⟨⟨z, hz, rfl⟩, hr⟩
    have hsub : sphere (0 : ℂ) 1 ⊆ (fun t : ℝ => Complex.exp (t * Complex.I)) '' Icc 0 (2 * π) :=
      fun z hz => by
        obtain ⟨v, hv⟩ := surjective_exp_two_pi ⟨z, hz⟩
        exact ⟨2 * π * v, ⟨by nlinarith [v.2.1, Real.pi_pos], by nlinarith [v.2.2, Real.pi_pos]⟩,
          congrArg Subtype.val hv⟩
    obtain ⟨t, ht, rfl⟩ := hsub hz
    exact ⟨t, ⟨ht, mem_iUnion.2 ⟨d, hr⟩⟩, rfl⟩
  have hfinP : ∀ α : ℝ, {t ∈ Ico (0 : ℝ) 1 | P₀ (α + 2 * π * t) ∈ c.core}.Finite := fun α => by
    refine Set.Finite.of_finite_image (f := fun t => P₀ (α + 2 * π * t))
      (hfin.subset ?_) fun s ⟨hs, _⟩ t ⟨ht, _⟩ hst => ?_
    · rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
      exact ⟨ht, hP₀ _⟩
    · exact eq_of_exp_add_eq (hP₀i hst)
        (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩)
  obtain ⟨α, hα⟩ : ∃ α, P₀ α ∉ c.core := by
    obtain ⟨t, ht, htc⟩ := ((Ico_infinite (zero_lt_one (α := ℝ))).sdiff (hfinP 0)).nonempty
    exact ⟨0 + 2 * π * t, fun h' => htc ⟨ht, h'⟩⟩
  set P : ℝ → N := fun t => P₀ (α + 2 * π * t)
  set ζ : ℂ := (Circle.exp α : ℂ)
  have hrot : ∀ z ∈ closedBall (0 : ℂ) 1, ζ * z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 hz
  obtain ⟨htc, htm, hti⟩ := toDisc_spec
  let F : ℂ → Y := fun z => ⟨G (ζ * toDisc z), hGY (hrot _ (htm z))⟩
  have hF : Continuous F :=
    (hG.comp_continuous (continuous_const.mul htc) fun z => hrot _ (htm z)).subtype_mk _
  have hFP : ∀ t, (F (Circle.exp (2 * π * t)) : N) = P t := fun t => by
    show G (ζ * toDisc _) = _
    rw [hti _ (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le), hGd _
      (mem_sphere_zero_iff_norm.2 (by rw [norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul]))]
    show _ = D.chart d ((Circle.exp (α + 2 * π * t) : ℂ), 0)
    rw [Circle.exp_add]
    rfl
  set S := (hfinP α).toFinset
  have hS : ∀ {t}, t ∈ S ↔ t ∈ Ico (0 : ℝ) 1 ∧ P t ∈ c.core := (hfinP α).mem_toFinset
  have hP1 : P 1 = P 0 := by
    simp only [P, P₀, mul_one, mul_zero, add_zero]
    rw [show Circle.exp (α + 2 * π) = Circle.exp α by simp [Circle.exp_add]]
  have hP0 : P 0 ∉ c.core := by simpa [P] using hα
  have hSI : ∀ t ∈ S, t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨(hS.1 ht).1.1.lt_of_ne fun h0 => hP0 (h0 ▸ (hS.1 ht).2), (hS.1 ht).1.2⟩
  have hne : S.Nonempty := by
    obtain ⟨x, hx, z, hz, rfl⟩ := not_disjoint_iff.1 hd
    let zc : Circle := ⟨z, hz⟩
    obtain ⟨v, hv⟩ := surjective_exp_two_pi ((Circle.exp α)⁻¹ * zc)
    have hPv : P v = D.chart d (z, 0) := by
      show D.chart d ((Circle.exp (α + 2 * π * v) : ℂ), 0) = _
      rw [Circle.exp_add, show Circle.exp (2 * π * v) = (Circle.exp α)⁻¹ * zc from hv,
        mul_inv_cancel_left]
    rcases v.2.2.eq_or_lt with h1 | h1
    · exact absurd (hP1 ▸ h1 ▸ hPv.symm ▸ hx) hP0
    · exact ⟨v, hS.2 ⟨⟨v.2.1, h1⟩, hPv.symm ▸ hx⟩⟩
  have hmid : ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ _ : Unit, θ (F (Circle.exp (2 * π * t))) = 1 / 2) ↔ t ∈ S := fun t ht => by
    rw [exists_const, hhalf, hFP, hS]
    refine ⟨fun h' => ⟨⟨ht.1, ht.2.lt_of_ne fun h1 => hP0 (hP1 ▸ h1 ▸ h')⟩, h'⟩, And.right⟩
  have hcross : ∀ t ∈ S, ∀ _ : Unit, θ (F (Circle.exp (2 * π * t))) = 1 / 2 →
      ((∀ᶠ u in 𝓝[>] t, 1 / 2 < θ (F (Circle.exp (2 * π * u)))) ∧
        ∀ᶠ u in 𝓝[<] t, θ (F (Circle.exp (2 * π * u))) < 1 / 2) ∨
      ((∀ᶠ u in 𝓝[>] t, θ (F (Circle.exp (2 * π * u))) < 1 / 2) ∧
        ∀ᶠ u in 𝓝[<] t, 1 / 2 < θ (F (Circle.exp (2 * π * u)))) := by
    intro t htS _ ht
    obtain ⟨z, hz, hzt⟩ := (hhalf _).1 ht
    rw [hFP] at hzt
    have hzr : c.toFun z ∈ D.rim d := hzt ▸ hP₀ _
    obtain ⟨U, hU, hUinj⟩ := hc.exists_injOn (mem_sphere_zero_iff_norm.1 hz) hzr
    set g : ℝ → ℂ := fun u => invFunOn c.toFun K (F (Circle.exp (2 * π * u)) : N)
    set r : ℝ → ℝ := fun u => Real.log ‖g u‖
    have hzK : z ∈ K := by simp [K, mem_sphere_zero_iff_norm.1 hz, hρ0.le]
    have hgz : g t = z := by
      simp only [g, hFP, ← hzt]
      exact (c.injOn.mono hKA).leftInvOn_invFunOn hzK
    have hcF : Continuous fun u : ℝ => F (Circle.exp (2 * π * u)) :=
      hF.comp (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))
    set W : Set ℝ := (fun u : ℝ => F (Circle.exp (2 * π * u))) ⁻¹'
      (Subtype.val ⁻¹' (c.toFun '' (K ∩ {w | |Real.log ‖w‖| < ρ})))
    have hW : W ∈ 𝓝 t := (hopen.preimage hcF).mem_nhds ⟨z, ⟨hzK, by
      simp [mem_sphere_zero_iff_norm.1 hz, hρ0]⟩, hzt.trans (hFP t).symm⟩
    have hgW : ∀ u ∈ W, g u ∈ K ∧ c.toFun (g u) = P u ∧
        θ (F (Circle.exp (2 * π * u))) = (r u / ρ + 1) / 2 := fun u hu => by
      obtain ⟨w, ⟨hw, hlt⟩, hwu⟩ := hu
      have hgw : g u = w := by
        simp only [g, ← hwu]
        exact (c.injOn.mono hKA).leftInvOn_invFunOn hw
      exact ⟨hgw ▸ hw, hgw.symm ▸ hwu.trans (hFP u), by
        simp only [r, hgw]; exact hθv w hw hlt _ hwu.symm⟩
    have hgc : ContinuousOn g W :=
      (continuousOn_invFunOn hK (c.contMDiffOn.continuousOn.mono hKA) (c.injOn.mono hKA)).comp
        (continuous_subtype_val.comp hcF).continuousOn fun u hu => image_mono inter_subset_left hu
    obtain ⟨δ, hδ, hsub⟩ := (nhds_basis_Icc_pos t).mem_iff.1
      (inter_mem hW (inter_mem ((hgc.continuousAt hW).preimage_mem_nhds (hgz.symm ▸ hU))
        (Ioo_mem_nhds (hSI t htS).1 (hSI t htS).2)))
    have hrc : ContinuousOn r (Icc (t - δ) (t + δ)) :=
      hgK.comp (hgc.mono fun u hu => (hsub hu).1) fun u hu => (hgW u (hsub hu).1).1
    have hinj : InjOn r (Icc (t - δ) (t + δ)) := fun u hu v hv huv => by
      obtain ⟨hu1, hu2, hu3⟩ := hgW u (hsub hu).1
      obtain ⟨hv1, hv2, hv3⟩ := hgW v (hsub hv).1
      have hn : ‖g u‖ = ‖g v‖ := Real.log_injOn_pos
        (norm_pos_iff.2 ((hKw _).1 hu1).1) (norm_pos_iff.2 ((hKw _).1 hv1).1) huv
      have hh : ∀ s, ((D.chart d).symm (P s)).2 = 0 := fun s => by
        simp only [P, P₀]
        rw [(D.chart d).left_inv (D.disc_subset_source (Circle.norm_coe _).le)]
      have he := hUinj (hsub hu).2.1 (hsub hv).2.1 (by simp [hn, hu2, hv2, hh])
      have hP : P u = P v := by rw [← hu2, ← hv2, he]
      exact eq_of_exp_add_eq (hP₀i hP) (abs_lt.2 ⟨by linarith [(hsub hu).2.2.1, (hsub hv).2.2.2],
        by linarith [(hsub hu).2.2.2, (hsub hv).2.2.1]⟩)
    have hrt : r t = 0 := by simp [r, hgz, mem_sphere_zero_iff_norm.1 hz]
    have hl : Ioo (t - δ) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (by linarith)
    have hr : Ioo t (t + δ) ∈ 𝓝[>] t := Ioo_mem_nhdsGT (by linarith)
    have hθu : ∀ u ∈ Icc (t - δ) (t + δ), (0 < r u → 1 / 2 < θ (F (Circle.exp (2 * π * u)))) ∧
        (r u < 0 → θ (F (Circle.exp (2 * π * u))) < 1 / 2) := fun u hu => by
      rw [(hgW u (hsub hu).1).2.2]
      exact ⟨fun h' => by linarith [div_pos h' hρ0],
        fun h' => by linarith [div_neg_of_neg_of_pos h' hρ0]⟩
    have htI : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
    rcases hrc.strictMonoOn_of_injOn_Icc' (by linarith) hinj with hm | hm
    · refine Or.inl ⟨?_, ?_⟩
      · filter_upwards [hr] with u hu
        have huI : u ∈ Icc (t - δ) (t + δ) := ⟨by linarith [hu.1], hu.2.le⟩
        exact (hθu u huI).1 (hrt ▸ hm htI huI hu.1)
      · filter_upwards [hl] with u hu
        have huI : u ∈ Icc (t - δ) (t + δ) := ⟨hu.1.le, by linarith [hu.2]⟩
        exact (hθu u huI).2 (hrt ▸ hm huI htI hu.2)
    · refine Or.inr ⟨?_, ?_⟩
      · filter_upwards [hr] with u hu
        have huI : u ∈ Icc (t - δ) (t + δ) := ⟨by linarith [hu.1], hu.2.le⟩
        exact (hθu u huI).2 (hrt ▸ hm htI huI hu.1)
      · filter_upwards [hl] with u hu
        have huI : u ∈ Icc (t - δ) (t + δ) := ⟨hu.1.le, by linarith [hu.2]⟩
        exact (hθu u huI).1 (hrt ▸ hm huI htI hu.2)
  obtain ⟨_, x, hx, y, hy, hxy, -, hθx, hθy, -, κ, hκc, hκm, hκ0, hκ1, hκθ⟩ :=
    exists_adjacent_return (fun _ : Unit => θ) (fun _ => hθI) (fun _ => hθc)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) hF.continuousOn S hSI hne hmid hcross
  -- the joining path and the arc of the core
  let inA : C(Y, A) := ⟨inclusion hYA, continuous_inclusion hYA⟩
  let γ : Path (inA (F (Circle.exp (2 * π * x)))) (inA (F (Circle.exp (2 * π * y)))) :=
    { toFun := fun s => inA (F (κ s))
      continuous_toFun := inA.continuous.comp
        (hF.comp (hκc.comp_continuous continuous_subtype_val fun s => s.2))
      source' := by rw [Icc.coe_zero, hκ0]
      target' := by rw [Icc.coe_one, hκ1] }
  have hwK : ∀ s : I, invFunOn c.toFun K (F (κ s) : N) ∈ K ∧
      c.toFun (invFunOn c.toFun K (F (κ s) : N)) = F (κ s) := fun s => by
    obtain ⟨w, ⟨hw, -⟩, hwy⟩ := hθ0 _ (hκθ s s.2)
    exact ⟨invFunOn_mem ⟨w, hw, hwy⟩, invFunOn_eq ⟨w, hw, hwy⟩⟩
  let w : C(I, ℂ) := ⟨fun s => invFunOn c.toFun K (F (κ s) : N),
    (continuousOn_invFunOn hK (c.contMDiffOn.continuousOn.mono hKA)
      (c.injOn.mono hKA)).comp_continuous
      (continuous_subtype_val.comp (hF.comp (hκc.comp_continuous continuous_subtype_val
        fun s => s.2))) fun s => ⟨_, (hwK s).1, (hwK s).2⟩⟩
  have hend : ∀ (s : I) (v : ℝ), κ s = Circle.exp (2 * π * v) →
      θ (F (Circle.exp (2 * π * v))) = 1 / 2 → ‖w s‖ = 1 := fun s v hv hv' => by
    obtain ⟨z, hz, hzv⟩ := (hhalf _).1 hv'
    have : w s = z := c.injOn (hKA (hwK s).1) (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))
      ((hwK s).2.trans (by rw [hv]; exact hzv.symm))
    rw [this]
    exact mem_sphere_zero_iff_norm.1 hz
  obtain ⟨a, b, ha, hb, hom⟩ := c.exists_homotopic_arc hkA hρ2 γ w
    (fun s => (hKw _).1 (hwK s).1) (fun s => (hwK s).2)
    (hend 0 x (by rw [Icc.coe_zero, hκ0]) hθx) (hend 1 y (by rw [Icc.coe_one, hκ1]) hθy)
  have hab : a ≠ b := fun he => by
    subst he
    have hP : P x = P y := by
      rw [← hFP, ← hFP]
      exact congrArg (fun y : A => (y : N)) (ha.symm.trans hb)
    exact hxy.ne (eq_of_exp_add_eq (hP₀i hP) (abs_lt.2
      ⟨by linarith [(hSI x hx).1, (hSI y hy).2], by linarith⟩))
  let q : Path (c.curveIn hkA a) (c.curveIn hkA b) :=
    { toFun := fun s => inA (F (Circle.exp (2 * π * (x + s * (y - x)))))
      continuous_toFun := inA.continuous.comp (hF.comp (by fun_prop))
      source' := by simp [ha]
      target' := by simp [hb] }
  have hq : ∀ s, (q s : N) ∈ D.disc d := fun s => by
    show (F _ : N) ∈ D.disc d
    rw [hFP]
    exact D.rim_subset_disc d (hP₀ _)
  have hγq : (γ.cast ha hb).Homotopic q := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    refine homotopic_of_factor
      (⟨fun z => inA (F z), inA.continuous.comp (hF.comp continuous_subtype_val)⟩ :
        C(closedBall (0 : ℂ) 1, A))
      (p' := ⟨fun s : I => ⟨κ s, hκm s.2⟩,
        (hκc.comp_continuous continuous_subtype_val fun s => s.2).subtype_mk _⟩)
      (q' := ⟨fun s : I => ⟨(Circle.exp (2 * π * (x + s * (y - x))) : ℂ),
        mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, by fun_prop⟩)
      (Subtype.ext (by simp [hκ0])) (Subtype.ext (by simp [hκ1])) (fun s => rfl) fun s => rfl
  have hrim : ∀ s v, (q s : N) = c.curve v → c.curve v ∈ D.rim d := fun s v hv =>
    hv ▸ hdiscS d _ (hq s) (hv.symm ▸ c.curve_eq_zero v)
  have har := hrim 0 a (congrArg Subtype.val q.source)
  have hbr := hrim 1 b (congrArg Subtype.val q.target)
  rcases hab.lt_or_gt with hlt | hlt
  · exact ⟨a, b, q, hlt, har, hbr, hq, hom.trans hγq⟩
  · refine ⟨b, a, q.symm, hlt, hbr, har, fun s => hq _, ?_⟩
    rw [← c.arc_symm hkA a b]
    exact (hom.trans hγq).symm₂

/-- A curve that crosses rims of a system, each of which bounds a disc in the surface with the
discs whose rims the curve misses, returns to one of them so that the returning arc and any arc of
that rim back bound a disc in the surface and the discs. -/
theorem exists_return_complete [IsManifold (𝓡 3) ∞ N] (D : DiscSystem h)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) (hS : IsCompact {x | k x = 0})
    (hkpos : ∀ x, 0 < h x → 0 < k x)
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0))
    (c : Band k) (hc : D.IsTransverse c) {J : Set (Fin D.card)}
    (hJ : ∀ j ∈ J, Disjoint c.core (D.rim j)) (hmeet : ¬ Disjoint c.core D.rims)
    (hnull : ∀ j ∉ J, ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
      MapsTo F (closedBall 0 1) ({x | k x = 0} ∪ ⋃ i ∈ J, D.disc i) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, F z = D.chart j (z, 0)) :
    ∃ R : D.Return c, ∀ β : ℝ → N, ContinuousOn β (Icc 0 1) →
      MapsTo β (Icc 0 1) (D.rim R.index) → β 0 = R.path 1 → β 1 = R.path 0 →
      IsNullPair ({x | k x = 0} ∪ D.discs) R.path β := by
  obtain ⟨d, hd⟩ : ∃ d, ¬ Disjoint c.core (D.rim d) := by
    by_contra! hall
    exact hmeet (disjoint_iUnion_right.2 hall)
  obtain ⟨G, hG, hGY, hGd⟩ := hnull d fun hdJ => hd (hJ d hdJ)
  obtain ⟨a, b, q, hab, ha, hb, hq, hom⟩ :=
    D.exists_arc_homotopic_disc hk hreg hS hkpos c hc hJ hd hG hGY hGd
  exact D.exists_return_of_homotopic hkpos hkh c hc hab ha hb q hq hom

end DiscSystem

end WaldhausenSphere
