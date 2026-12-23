/-
Maps to the circle of the diagram of a completed flow extended over the feet of the suture discs.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Orbits
import Canon.Lemmas.KnotFloer.GenusDetection.PunctureJoin

/-!
# Across the feet of the suture discs

Outside the side, where the sign is zero, lie two discs, each with a point of the knot as centre,
and their feet on the diagram contain the two basepoints.  A map to the circle of the diagram
without finitely many points of these feet becomes, times a power of a map that turns once round
the second basepoint, a map of the whole diagram, unchanged on a closed set away from the feet.

## Main results

* `Canon.Sutured.FilledFlow.Reading.exists_isPreconnected_back`: a foot is joined to a basepoint.
* `Canon.Sutured.FilledFlow.Reading.exists_extension_off_sutures`: the map of the whole diagram.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.FilledFlow.Reading

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} {G : FilledFlow K F}
  {D : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)
  {T : Knot.Tube K} {r : ℝ} (he : IsExteriorSide T r h s)
include R he

omit he in
/-- The point below a point of the knot at a sign zero is the basepoint on its side. -/
theorem back_apply_zero (m : Fin D.k) {t : ℝ} :
    (Real.sin t < 0 → R.back (T.toFun 0 (t, 0)) = z m) ∧
      (0 < Real.sin t → R.back (T.toFun 0 (t, 0)) = D.w m) := by
  have him : (Circle.exp t : ℂ).im = Real.sin t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have h0 : T.toFun 0 (t, 0) = K.toCircle 0 (Circle.exp t) := by
    rw [Knot.Link.toCircle_exp]
    exact T.core 0 t
  constructor <;> intro ht
  · rw [h0, back, G.middle.foot_eq_lowerFoot G.carries (by rwa [him]), ← R.z_eq m,
      R.foot.symm_apply_apply]
  · rw [h0, back, G.middle.foot_eq_upperFoot G.carries (by rwa [him]), ← R.w_eq m,
      R.foot.symm_apply_apply]

/-- The basepoints are below points outside the side where the sign is zero. -/
theorem basepoints_mem_back (m : Fin D.k) :
    D.w m ∈ R.back '' {x | h x ≤ 0 ∧ s x = 0} ∧ z m ∈ R.back '' {x | h x ≤ 0 ∧ s x = 0} := by
  have hmem : ∀ t : ℝ, Real.cos t = 0 → T.toFun 0 (t, 0) ∈ {x | h x ≤ 0 ∧ s x = 0} := by
    intro t ht
    have h2 : ‖(0 : ℂ)‖ ≤ 2 * r := by simpa using he.radius_pos.le
    refine ⟨?_, ?_⟩
    · rw [he.height_eq t 0 h2, norm_zero]
      nlinarith
    · rw [he.sign_eq t 0 h2, ht, neg_zero]
  exact ⟨⟨_, hmem (π / 2) Real.cos_pi_div_two, (R.back_apply_zero (T := T) m).2 (by simp)⟩,
    ⟨_, hmem (-(π / 2)) (by simp), (R.back_apply_zero (T := T) m).1 (by simp)⟩⟩

/-- A foot of a point outside the side where the sign is zero is joined to a basepoint by feet of
such points. -/
theorem exists_isPreconnected_back (m : Fin D.k) {x : M.carrier} (hx : h x ≤ 0) (hs : s x = 0) :
    ∃ C : Set D.Surface, IsPreconnected C ∧ C ⊆ R.back '' {y | h y ≤ 0 ∧ s y = 0} ∧
      R.back x ∈ C ∧ (D.w m ∈ C ∨ z m ∈ C) := by
  obtain ⟨t, w, hwr, rfl⟩ : ∃ (t : ℝ) (w : ℂ), ‖w‖ ≤ r ∧ T.toFun 0 (t, w) = x := by
    by_contra hne
    push Not at hne
    exact hx.not_gt (he.height_pos x hne)
  have h2 : r ≤ 2 * r := by linarith [he.radius_pos]
  have hcos : Real.cos t = 0 := by
    rw [he.sign_eq t w (hwr.trans h2)] at hs
    exact neg_eq_zero.1 hs
  set γ : ℝ → M.carrier := fun u => T.toFun 0 (t, u • w)
  have hγc : Continuous γ := (T.contMDiff 0).continuous.comp (by fun_prop)
  have hout : ∀ u ∈ Icc (0 : ℝ) 1, h (γ u) ≤ 0 ∧ s (γ u) = 0 := fun u hu => by
    have hn : ‖u • w‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hu.2).trans hwr
    refine ⟨?_, ?_⟩
    · rw [he.height_eq t _ (hn.trans h2), sub_nonpos]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    · rw [he.sign_eq t _ (hn.trans h2), hcos, neg_zero]
  refine ⟨(fun u => R.back (γ u)) '' Icc 0 1, isPreconnected_Icc.image _ fun u hu => ?_,
    ?_, ⟨1, right_mem_Icc.2 zero_le_one, by simp [γ]⟩, ?_⟩
  · exact ((R.continuousAt_back (R.back_mem_offCurves_of_outside he (hout u hu).1
      (hout u hu).2).1).comp hγc.continuousAt).continuousWithinAt
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨γ u, hout u hu, rfl⟩
  · have hne : Real.sin t ≠ 0 := fun h0 => by
      have := Real.sin_sq_add_cos_sq t
      rw [h0, hcos] at this
      norm_num at this
    have h0 : γ 0 = T.toFun 0 (t, 0) := by simp [γ]
    rcases hne.lt_or_gt with hl | hl
    · exact Or.inr ⟨0, left_mem_Icc.2 zero_le_one,
        (congrArg R.back h0).trans ((R.back_apply_zero (T := T) m).1 hl)⟩
    · exact Or.inl ⟨0, left_mem_Icc.2 zero_le_one,
        (congrArg R.back h0).trans ((R.back_apply_zero (T := T) m).2 hl)⟩

/-- **Across the feet of the suture discs.**  A map to the circle of the diagram without finitely
many feet of the suture discs becomes, times a power of a map that turns once round the second
basepoint, a map of the whole diagram with the same degrees on the loops away from these feet. -/
theorem exists_extension_off_sutures (m : Fin D.k) {A : Set D.Surface} (hA : IsClosed A)
    (hAd : ∀ x, h x ≤ 0 → s x = 0 → R.back x ∉ A) {Q : Set D.Surface} (hQf : Q.Finite)
    (hQ : Q ⊆ R.back '' {x | h x ≤ 0 ∧ s x = 0}) {U : TopologicalSpace.Opens D.Surface}
    (u : C(U, Circle)) (hU : (U : Set D.Surface) = {D.w m, z m}ᶜ)
    (hdisp : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (h : ∀ ζ, FloerAnalysis.coordCircle (z m) ε ζ ∈ U)
      (hc : Continuous fun ζ => (⟨FloerAnalysis.coordCircle (z m) ε ζ, h ζ⟩ : U)),
      Circle.displacement u (FloerAnalysis.curvePath
        (fun ζ => (⟨FloerAnalysis.coordCircle (z m) ε ζ, h ζ⟩ : U)) hc 0 (2 * π)) = 1)
    (Z₀ : C(↥(Qᶜ), Circle)) :
    ∃ (Z : C(D.Surface, Circle)) (n : ℤ), ∀ (γ : C(Circle, D.Surface)), (∀ t, γ t ∈ A) →
      ∀ (hγQ : ∀ t, γ t ∈ Qᶜ) (hγU : ∀ t, γ t ∈ U),
        Circle.degree (Z.comp γ) =
          Circle.degree (Z₀.comp ⟨fun t => ⟨γ t, hγQ t⟩, γ.continuous.subtype_mk _⟩) +
            n * Circle.degree (u.comp ⟨fun t => ⟨γ t, hγU t⟩, γ.continuous.subtype_mk _⟩) := by
  classical
  set f : D.Surface → Circle := fun p => if hp : p ∈ Qᶜ then Z₀ ⟨p, hp⟩ else 1
  set g : D.Surface → Circle := fun p => if hp : p ∈ U then u ⟨p, hp⟩ else 1
  have hf : ContinuousOn f Qᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Z₀.continuous.congr fun p => (by simp only [f, dif_pos p.2] : Z₀ p = f p)
  have hg : ContinuousOn g ({D.w m, z m} : Set D.Surface)ᶜ := by
    rw [← hU, continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr fun p =>
      (by simp only [g, dif_pos (SetLike.mem_coe.1 p.2)] : u p = g p)
  have hout : ∀ p ∈ R.back '' {x | h x ≤ 0 ∧ s x = 0}, p ∉ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact hAd x hx.1 hx.2
  obtain ⟨hw, hz⟩ := R.basepoints_mem_back he m
  have hwz : D.w m ≠ z m := fun e => G.middle.upperFoot_ne_lowerFoot G.carries
    (by rw [← R.w_eq m, e, R.z_eq m])
  have hjoin : ∀ q ∈ Q, ∃ C : Set D.Surface, IsPreconnected C ∧ C ⊆ Aᶜ ∧ q ∈ C ∧
      (D.w m ∈ C ∨ z m ∈ C) := fun q hq => by
    obtain ⟨x, hx, rfl⟩ := hQ hq
    obtain ⟨C, hC, hCd, hxC, hwzC⟩ := R.exists_isPreconnected_back he m hx.1 hx.2
    exact ⟨C, hC, fun p hp => hout p (hCd hp), hxC, hwzC⟩
  have hdeg : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ hc : Continuous fun ζ => g (FloerAnalysis.coordCircle (z m) ε ζ),
        Circle.degree ⟨fun ζ => g (FloerAnalysis.coordCircle (z m) ε ζ), hc⟩ = 1 := by
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
        Metric.closedBall (chartAt ℂ (z m) (z m)) ε ⊆ (chartAt ℂ (z m)).target ∧
        (chartAt ℂ (z m)).symm '' Metric.closedBall (chartAt ℂ (z m) (z m)) ε ⊆ {D.w m}ᶜ := by
      obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
        ((chartAt ℂ (z m)).open_target.mem_nhds (mem_chart_target ℂ (z m)))
        (((chartAt ℂ (z m)).continuousAt_symm (mem_chart_target ℂ (z m))).preimage_mem_nhds
          (isOpen_compl_singleton.mem_nhds (by
            rw [(chartAt ℂ (z m)).left_inv (mem_chart_source ℂ (z m))]
            exact hwz.symm))))
      filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
      have hs := (Metric.closedBall_subset_closedBall hε.2.le).trans hsub
      exact ⟨hε.1, hs.trans inter_subset_left, image_subset_iff.2 (hs.trans inter_subset_right)⟩
    filter_upwards [hdisp, hev] with ε hε ⟨hε0, hb, hsub⟩ hc
    have hcU : ∀ ζ, FloerAnalysis.coordCircle (z m) ε ζ ∈ U := fun ζ => by
      rw [← SetLike.mem_coe, hU]
      rintro (e | e)
      · exact hsub ⟨_, FloerAnalysis.coordCircle_mem_closedBall (z m) hε0.le ζ, rfl⟩ e
      · obtain ⟨-, hn⟩ := (FloerAnalysis.mem_range_coordCircle_iff hε0 hb).1 ⟨ζ, e⟩
        simp at hn
        linarith
    have hcc : Continuous fun ζ => (⟨FloerAnalysis.coordCircle (z m) ε ζ, hcU ζ⟩ : U) :=
      ((chartAt ℂ (z m)).continuousOn_symm.comp_continuous (by fun_prop) fun ζ =>
        hb (FloerAnalysis.coordCircle_mem_closedBall (z m) hε0.le ζ)).subtype_mk _
    have h1 := hε hcU hcc
    rw [FloerAnalysis.GenusDetection.displacement_curvePath_eq_degree] at h1
    refine Eq.trans (congrArg Circle.degree (ContinuousMap.ext fun ζ => ?_)) (by exact_mod_cast h1)
    exact dif_pos (hcU ζ)
  obtain ⟨Z, n, hZ⟩ := FloerAnalysis.GenusDetection.exists_extension_of_joined hA (hout _ hw)
    (hout _ hz) hwz hQf hjoin hf hg hdeg
  refine ⟨Z, n, fun γ hγ hγQ hγU => ?_⟩
  have e := Circle.degree_zpow_mul_zpow
    (Z₀.comp ⟨fun t => ⟨γ t, hγQ t⟩, γ.continuous.subtype_mk _⟩)
    (u.comp ⟨fun t => ⟨γ t, hγU t⟩, γ.continuous.subtype_mk _⟩) 1 n
  rw [one_mul] at e
  refine Eq.trans (congrArg Circle.degree (ContinuousMap.ext fun t => ?_)) e
  show Z (γ t) = Z₀ ⟨γ t, hγQ t⟩ ^ (1 : ℤ) * u ⟨γ t, hγU t⟩ ^ n
  rw [hZ _ (hγ t), zpow_one]
  simp only [f, g, dif_pos (hγQ t), dif_pos (hγU t)]

end Canon.Sutured.FilledFlow.Reading

end
