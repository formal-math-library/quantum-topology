/-
Turning sheets in a given class.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.SutureWinding
import Canon.Other.Proofs.Lemmas.Manifold.AngleNear
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Turning

/-!
# Turning sheets in a given class

A map to the circle of a piece is turned, near each suture, into one winding equally often with
monotone angle; the sutures on which it has a lift go to minus one. In general position and
straightened this is a turning sheet of the same class. So every class that has a lift on the
filled sutures is that of a turning sheet.

## Main results

* `Canon.Sutured.Piece.exists_turning_sheet_of_not_hasLiftOn`
-/

noncomputable section

open Set Metric Function Filter Topology MeasureTheory
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}
  {φ : N → ℂ}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A unit complex number is the exponential of its argument. -/
private theorem exp_arg_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    (Circle.exp (Complex.arg z) : ℂ) = z := by
  rw [Circle.coe_exp]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A smooth map turned by a smooth angle is smooth. -/
private theorem contMDiff_mul_exp (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {a : N → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => φ y * (Circle.exp (a y) : ℂ) :=
  (show ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1 * (Circle.exp q.2 : ℂ) by
    simp only [Circle.coe_exp]
    exact contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      contDiff_const).cexp).contMDiff.comp (hφ.prodMk_space ha)

/-- A map to the circle is, up to a turn, a smooth one with values on the circle near the side. -/
private theorem exists_contMDiff_turn {g : N → Circle} (hg : ContinuousOn g P.side) :
    ∃ (φ : N → ℂ) (U : Set N) (L : N → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ ∧ IsOpen U ∧
      P.side ⊆ U ∧ (∀ x ∈ U, ‖φ x‖ = 1) ∧ ContinuousOn L P.side ∧
      ∀ x ∈ P.side, φ x = g x * (Circle.exp (L x) : ℂ) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hsc : IsClosed P.side := isClosed_le continuous_const P.continuous_height
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hsc
    ⟨fun x : P.side => (g x : ℂ),
      continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.1 hg)⟩
  have hG' : ∀ x ∈ P.side, G x = (g x : ℂ) := fun x hx =>
    congrArg (fun f : C(P.side, ℂ) => f ⟨x, hx⟩) hG
  obtain ⟨h, hh, -⟩ := G.continuous.exists_contMDiff_approx (𝓡 3) (⊤ : ℕ∞)
    (continuous_const (y := (1 / 2 : ℝ))) fun _ => by norm_num
  have hre : ∀ x ∈ P.side, 0 < (h x * conj (g x : ℂ)).re := fun x hx => by
    have hn : ‖(g x : ℂ)‖ = 1 := Circle.norm_coe _
    have h1 : ‖h x * conj (g x : ℂ) - 1‖ < 1 / 2 := by
      rw [show h x * conj (g x : ℂ) - 1 = (h x - g x) * conj (g x : ℂ) by
        rw [sub_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num,
        norm_mul, Complex.norm_conj, hn, mul_one, ← hG' x hx, ← dist_eq_norm]
      exact hh x
    have h2 := (Complex.abs_re_le_norm _).trans_lt h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
    linarith
  have hne : ∀ x ∈ P.side, h x ≠ 0 := fun x hx h0 => by simpa [h0] using hre x hx
  obtain ⟨V, hV, hsV, hVc⟩ := exists_open_between_and_isCompact_closure P.isCompact_side
    (isOpen_ne_fun h.contMDiff.continuous continuous_const) hne
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hV.isClosed_compl hsc (disjoint_left.2 fun x hx hx' => hx (hsV hx'))
  set φ : N → ℂ := fun x => ((χ x * ‖h x‖⁻¹ : ℝ) : ℂ) * h x
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ := fun x => by
    by_cases hx : h x = 0
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet
        (show x ∈ Vᶜ from fun hxV => (hVc.1 (subset_closure hxV)) hx))] with y hy
      simp [φ, hy]
    · have hc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => χ y * ‖h y‖⁻¹) x :=
        χ.contMDiff.contMDiffAt.mul ((((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)) :
          ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖⁻¹) (h x)).contMDiffAt.comp x (h.contMDiff x))
      exact ((contDiff_fst.mul contDiff_snd).contMDiff.contMDiffAt).comp x
        ((Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x hc).prodMk_space (h.contMDiff x))
  obtain ⟨U₁, hU₁, hsU₁, hU₁χ⟩ := mem_nhdsSet_iff_exists.1 hχ1
  have hn : ∀ x ∈ U₁ ∩ {x | h x ≠ 0}, ‖φ x‖ = 1 := fun x hx => by
    simp [φ, show χ x = 1 from hU₁χ hx.1, show h x ≠ 0 from hx.2]
  have hpos : ∀ x ∈ P.side, 0 < (φ x * conj (g x : ℂ)).re := fun x hx => by
    rw [show φ x = ((‖h x‖⁻¹ : ℝ) : ℂ) * h x by simp [φ, show χ x = 1 from hU₁χ (hsU₁ hx)],
      mul_assoc, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hne x hx))) (hre x hx)
  refine ⟨φ, U₁ ∩ {x | h x ≠ 0}, fun x => Complex.arg (φ x * conj (g x : ℂ)), hφ,
    hU₁.inter (isOpen_ne_fun h.contMDiff.continuous continuous_const),
    fun x hx => ⟨hsU₁ hx, hne x hx⟩, hn, fun x hx => ?_, fun x hx => ?_⟩
  · exact (Complex.continuousAt_arg (Or.inl (hpos x hx))).comp_continuousWithinAt
      (f := fun y => φ y * conj (g y : ℂ)) ((hφ.continuous.continuousOn.mul
        (Complex.continuous_conj.comp_continuousOn
          (continuous_subtype_val.comp_continuousOn hg))) x hx)
  · rw [exp_arg_of_norm_eq_one (by
      rw [norm_mul, Complex.norm_conj, Circle.norm_coe, hn x ⟨hsU₁ hx, hne x hx⟩, one_mul]),
      mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num

omit [SigmaCompactSpace N] in
/-- A suture is compact. -/
private theorem isCompact_suture {x : N} (hx : x ∈ P.sutures) :
    IsCompact (connectedComponentIn P.sutures x) := by
  obtain ⟨e⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hx
  have := e.symm.compactSpace
  exact isCompact_iff_compactSpace.2 inferInstance

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- An angle that gains whole turns, not none, takes a value over one. -/
private theorem exists_exp_eq_one {θ : ℝ → ℝ} (hθ : Continuous θ) {d : ℤ} (hd : d ≠ 0)
    (h : θ (0 + 2 * π) = θ 0 + d * (2 * π)) : ∃ t, Circle.exp (θ t) = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) * (2 * π) ∈ uIcc (θ 0) (θ (0 + 2 * π)) := by
    have h0 := Real.two_pi_pos
    rcases lt_or_gt_of_ne hd with hd | hd
    · have hd' : (d : ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
      refine ⟨⌊θ 0 / (2 * π)⌋, ?_⟩
      have h1 := (le_div_iff₀ h0).1 (Int.floor_le (θ 0 / (2 * π)))
      have h2 := (div_lt_iff₀ h0).1 (Int.lt_floor_add_one (θ 0 / (2 * π)))
      rw [h, uIcc_of_ge (by nlinarith)]
      exact ⟨by nlinarith, h1⟩
    · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      refine ⟨⌈θ 0 / (2 * π)⌉, ?_⟩
      have h1 := (div_le_iff₀ h0).1 (Int.le_ceil (θ 0 / (2 * π)))
      have h2 := (lt_div_iff₀ h0).1 (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one (θ 0 / (2 * π))))
      rw [h, uIcc_of_le (by nlinarith)]
      exact ⟨h1, by nlinarith⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hθ.continuousOn hm
  exact ⟨t, Circle.exp_eq_one.2 ⟨m, ht⟩⟩

/-- Near a suture a map with values on the circle is turned into one of monotone angle along it,
crossing it transversally, minus one if it misses one, and missing one if the map has a lift
there. -/
private theorem exists_winding_turn (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {U : Set N}
    (hU : IsOpen U) (hsU : P.side ⊆ U) (hn : ∀ x ∈ U, ‖φ x‖ = 1) {x : N} (hx : x ∈ P.sutures) :
    ∃ (ℓ : N → ℝ) (f : N → ℂ) (W : Set N), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ℓ ∧ IsOpen W ∧
      connectedComponentIn P.sutures x ⊆ W ∧
      (∀ y ∈ W, φ y * (Circle.exp (ℓ y) : ℂ) = f y) ∧
      (∀ y ∈ connectedComponentIn P.sutures x, f y = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun z => (P.height z, P.sign z, (f z).im)) y)) ∧
      ((∀ y ∈ connectedComponentIn P.sutures x, f y ≠ 1) →
        ∀ y ∈ connectedComponentIn P.sutures x, f y = -1) ∧
      (∀ a : N → ℝ, ContinuousOn a (connectedComponentIn P.sutures x) →
        (∀ y ∈ connectedComponentIn P.sutures x, (Circle.exp (a y) : ℂ) = φ y) →
          ∀ y ∈ connectedComponentIn P.sutures x, f y ≠ 1) ∧
      ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
        ∀ t, (Circle.exp (θ t) : ℂ) = f (c.symm (Circle.exp t)) := by
  set C := connectedComponentIn P.sutures x
  have hCs : C ⊆ P.sutures := connectedComponentIn_subset _ _
  have hCU : C ⊆ U := fun y hy => hsU (edge_subset_side (hCs hy).1)
  obtain ⟨c, hwind⟩ := exists_winding_near_sutures hx
  have hc2 : ∀ u, c.symm (Circle.exp (u + 2 * π)) = c.symm (Circle.exp u) := fun u => by
    rw [Circle.exp_add_two_pi]
  obtain ⟨α, hα, hαe⟩ := exists_angle_parameter hφ.continuous (fun y hy => hn y (hsU hy)) c
  obtain ⟨a, ha⟩ := exists_angle_shift hα hαe 1
  simp only [Int.cast_one, one_mul] at ha
  obtain ⟨d, hd⟩ := Circle.exp_eq_exp.1 (show Circle.exp (α (0 + 2 * π)) = Circle.exp (α 0) from
    Subtype.ext (by rw [hαe, hαe, hc2]))
  have had : ∀ u, α (u + 2 * π) = α u + d * (2 * π) := fun u => by
    rw [ha] at hd ⊢
    linarith
  obtain ⟨f, θ, O, hf, hO, hsO, hfn, hθ, hθe, hθ2, hmono, hanti, hd0, htr⟩ := hwind d
  set w : N → ℂ := fun y => φ y * conj (f y)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ w :=
    (contDiff_fst.mul (Complex.conjCLE.contDiff.comp contDiff_snd)).contMDiff.comp
      (hφ.prodMk_space hf)
  have hwn : ∀ y ∈ U ∩ O, ‖w y‖ = 1 := fun y hy => by
    simp [w, hn y hy.1, hfn y hy.2]
  have hCO : C ⊆ U ∩ O := fun y hy => ⟨hCU hy, hsO (hCs hy)⟩
  obtain ⟨a₀, ha₀, ha₀e⟩ := (hasLiftOn_iff_periodic (g := fun y => Circle.exp (Complex.arg (w y)))
    c (θ := fun u => α u - θ u) (hα.sub hθ) fun u => Subtype.ext (by
      rw [exp_arg_of_norm_eq_one (hwn _ (hCO (c.symm (Circle.exp u)).2)), Circle.exp_sub,
        Circle.coe_div, hαe, hθe, div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq,
        hfn _ (hCO (c.symm (Circle.exp u)).2).2]
      simp [w])).2 fun u => by simp only [had, hθ2]; ring
  obtain ⟨ℓ, W, hW, hWO, hCW, hℓ, -, hℓe⟩ := exists_contMDiff_angle_near hw (hU.inter hO)
    (isCompact_suture hx) hCO hwn ha₀
    fun y hy => by
      rw [ha₀e y hy, exp_arg_of_norm_eq_one (hwn y (hCO hy))]
  refine ⟨fun y => -ℓ y, f, W, hℓ.neg, hW, hCW, fun y hy => ?_, fun y hy => htr y (hCs hy),
    fun hmiss y hy => ?_, fun a ha' hae y hy => ?_, ?_⟩
  · rw [Circle.exp_neg, Circle.coe_inv_eq_conj, hℓe y hy, map_mul, Complex.conj_conj, ← mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, hn y (hWO hy).1]
    norm_num
  · by_cases h0 : d = 0
    · exact hd0 h0 y
    · obtain ⟨t, ht⟩ := exists_exp_eq_one hθ h0 (hθ2 0)
      refine absurd ?_ (hmiss _ (c.symm (Circle.exp t)).2)
      rw [← hθe, ht, Circle.coe_one]
  · have hper : Periodic α (2 * π) :=
      (hasLiftOn_iff_periodic (g := fun y => Circle.exp (Complex.arg (φ y))) c hα fun u =>
        Subtype.ext (by rw [exp_arg_of_norm_eq_one (hn _ (hCU (c.symm (Circle.exp u)).2)), hαe])).1
        ⟨a, ha', fun z hz => Subtype.ext (by
          rw [exp_arg_of_norm_eq_one (hn _ (hCU hz)), hae z hz])⟩
    have h0 : d = 0 := by
      have h1 := had 0
      rw [hper] at h1
      have : (d : ℝ) = 0 := (mul_eq_zero.1 (show (d : ℝ) * (2 * π) = 0 by linarith)).resolve_right
        Real.two_pi_pos.ne'
      exact_mod_cast this
    rw [hd0 h0 y]
    norm_num
  · rcases le_total 0 d with hd' | hd'
    · exact ⟨c, θ, hθ, hmono hd', hθe⟩
    · refine ⟨c.trans (Homeomorph.inv Circle), fun t => θ (-t), hθ.comp continuous_neg,
        (hanti hd').comp (fun _ _ h => neg_le_neg h), fun t => ?_⟩
      rw [hθe, Circle.exp_neg]
      rfl

/-- A map to the circle without lift on the side, with a lift on the filled sutures, is up to a
turn a crossing map of monotone angle along each suture, minus one on the sutures it misses. -/
private theorem exists_isCrossingMap_in_class {g : N → Circle} (hg : ContinuousOn g P.side)
    (hgf : HasLiftOn g P.filled) (hno : ¬ HasLiftOn g P.side) :
    ∃ (ψ : N → ℂ) (D : N → ℝ), P.IsCrossingMap ψ ∧ ContinuousOn D P.side ∧
      (∀ x ∈ P.side, ψ x = g x * (Circle.exp (D x) : ℂ)) ∧
      ∀ x ∈ P.sutures, ((∀ y ∈ connectedComponentIn P.sutures x, ψ y ≠ 1) →
          ∀ y ∈ connectedComponentIn P.sutures x, ψ y = -1) ∧
        ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧
          Monotone θ ∧ ∀ t, (Circle.exp (θ t) : ℂ) = ψ (c.symm (Circle.exp t)) := by
  classical
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨Lf, hLf, hLfg⟩ := hgf
  obtain ⟨φ, U, L, hφ, hU, hsU, hn, hL, hφg⟩ := exists_contMDiff_turn hg
  choose ℓ f W hℓ hW hCW hWe htr hmiss hlift hpar using
    fun v : ↥P.sutures => exists_winding_turn hφ hU hsU hn v.2
  set S := P.finite_sutures_components.toFinset
  have hmem : ∀ C, C ∈ S ↔ ∃ x ∈ P.sutures, C = connectedComponentIn P.sutures x :=
    fun C => P.finite_sutures_components.mem_toFinset
  choose r hr hrC using fun C : S => (hmem _).1 C.2
  have hbump : ∀ C : S, ∃ χ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ y ∈ connectedComponentIn P.sutures (r C), ∀ᶠ z in 𝓝 y, χ z = 1) ∧
      ∀ y ∈ P.sutures, y ∉ connectedComponentIn P.sutures (r C) → ∀ᶠ z in 𝓝 y, χ z = 0 := by
    intro C
    have hcl : IsClosed (P.sutures \ connectedComponentIn P.sutures (r C)) := by
      refine isClosed_of_closure_subset fun y hy => ?_
      have hys : y ∈ P.sutures :=
        closure_minimal sdiff_subset P.isCurve_sutures.isClosed hy
      refine ⟨hys, fun hyC => ?_⟩
      obtain ⟨O, hO, hyO, hOc⟩ := P.isCurve_sutures.exists_nhds_subset_component hys
      obtain ⟨z, hzO, hz⟩ := mem_closure_iff.1 hy O hO hyO
      exact hz.2 (connectedComponentIn_eq hyC ▸ hOc ⟨hz.1, hzO⟩)
    obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
      hcl (isCompact_suture (hr C)).isClosed
      (disjoint_left.2 fun y hy hy' => hy.2 hy')
    exact ⟨χ, χ.contMDiff, fun y hy => hχ1.filter_mono (nhds_le_nhdsSet hy),
      fun y hy hy' => hχ0.filter_mono (nhds_le_nhdsSet
        (show y ∈ P.sutures \ connectedComponentIn P.sutures (r C) from ⟨hy, hy'⟩))⟩
  choose χ hχ hχ1 hχ0 using hbump
  set Λ : N → ℝ := fun z => ∑ C : S, χ C z * ℓ ⟨r C, hr C⟩ z
  have hΛ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Λ :=
    contMDiff_finsetSum fun C _ => (hχ C).mul (hℓ _)
  set ψ : N → ℂ := fun z => φ z * (Circle.exp (Λ z) : ℂ)
  have hnear : ∀ x (hx : x ∈ P.sutures), ∃ v : ↥P.sutures,
      connectedComponentIn P.sutures x = connectedComponentIn P.sutures v ∧
        ∀ y ∈ connectedComponentIn P.sutures x, ψ =ᶠ[𝓝 y] f v := by
    intro x hx
    have hx' : connectedComponentIn P.sutures x ∈ S := (hmem _).2 ⟨x, hx, rfl⟩
    set C₀ : S := ⟨_, hx'⟩
    have hC₀ : connectedComponentIn P.sutures x = connectedComponentIn P.sutures (r C₀) := hrC C₀
    refine ⟨⟨r C₀, hr C₀⟩, hC₀, fun y hy => ?_⟩
    have hy' : y ∈ connectedComponentIn P.sutures (r C₀) := hC₀ ▸ hy
    have hall : ∀ᶠ z in 𝓝 y, ∀ C ∈ (Finset.univ.erase C₀ : Finset S), χ C z = 0 :=
      (Finset.eventually_all _).2 fun C hC => hχ0 C y (connectedComponentIn_subset _ _ hy)
        fun hyC => (Finset.mem_erase.1 hC).1 <| Subtype.ext <| by
          rw [hrC C, hrC C₀, connectedComponentIn_eq hyC, connectedComponentIn_eq hy']
    filter_upwards [hall, hχ1 C₀ y hy', (hW ⟨r C₀, hr C₀⟩).mem_nhds (hCW _ hy')] with z h0 h1 hzW
    have hsum : Λ z = ℓ ⟨r C₀, hr C₀⟩ z := by
      simp only [Λ, ← Finset.add_sum_erase _ _ (Finset.mem_univ C₀)]
      rw [Finset.sum_eq_zero (fun C hC => by rw [h0 C hC, zero_mul]), h1, one_mul, add_zero]
    simp only [ψ, hsum]
    exact hWe _ z hzW
  have hψ : ∀ x ∈ P.side, ψ x = g x * (Circle.exp (L x + Λ x) : ℂ) := fun x hx => by
    simp only [ψ, hφg x hx, Circle.exp_add, Circle.coe_mul, mul_assoc]
  refine ⟨ψ, fun x => L x + Λ x, ⟨contMDiff_mul_exp hφ hΛ, fun x hx => ?_, fun x hx => ?_,
    fun x hx h1 => ?_, ?_⟩, hL.add hΛ.continuous.continuousOn, hψ, fun x hx => ?_⟩
  · rw [hψ x hx, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul]
  · obtain ⟨v, hv, hev⟩ := hnear x (P.filled_subset hx)
    have hxm := mem_connectedComponentIn (P.filled_subset hx)
    have hsub : connectedComponentIn P.sutures v ⊆ P.filled := hv ▸ P.filled_components x hx
    have hside : connectedComponentIn P.sutures v ⊆ P.side :=
      fun y hy => edge_subset_side (connectedComponentIn_subset _ _ hy).1
    rw [(hev x hxm).eq_of_nhds]
    refine hlift v (fun y => Lf y + L y) ((hLf.mono hsub).add (hL.mono hside)) (fun y hy => ?_)
      x (hv ▸ hxm)
    rw [hφg y (hside hy), Circle.exp_add, Circle.coe_mul, hLfg y (hsub hy)]
  · obtain ⟨v, hv, hev⟩ := hnear x hx
    have hxm := mem_connectedComponentIn hx
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := fun y => (P.height y, P.sign y, (ψ y).im))
      (f := fun y => (P.height y, P.sign y, (f v y).im))
      ((hev x hxm).mono fun y hy => by simp only [hy])]
    exact htr v x (hv ▸ hxm) ((hev x hxm).eq_of_nhds ▸ h1)
  · rintro ⟨θ, hθ, hθe⟩
    refine hno ⟨fun x => θ x - (L x + Λ x),
      hθ.sub (hL.add hΛ.continuous.continuousOn), fun x hx => Subtype.ext ?_⟩
    have h := hθe x hx
    rw [← Circle.coe_exp, hψ x hx] at h
    rw [Circle.exp_sub, Circle.coe_div, h, mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]
  · obtain ⟨v, hv, hev⟩ := hnear x hx
    refine ⟨fun hm y hy => ?_, ?_⟩
    · rw [(hev y hy).eq_of_nhds]
      exact hmiss v (fun z hz => (hev z (hv ▸ hz)).eq_of_nhds ▸ hm z (hv ▸ hz)) y (hv ▸ hy)
    · obtain ⟨c, θ, hθ, hmono, hθe⟩ := hpar v
      refine ⟨(Homeomorph.setCongr hv).trans c, θ, hθ, hmono, fun t => ?_⟩
      rw [hθe, ((hev _ ((Homeomorph.setCongr hv).trans c |>.symm (Circle.exp t)).2)).eq_of_nhds]
      rfl

/-- A crossing map turned a little away from the sutures is transversal to the edge. -/
private theorem exists_transverse_edge_turn (h : P.IsCrossingMap φ) :
    ∃ a : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a ∧ (∀ x ∈ P.sutures, a =ᶠ[𝓝 x] 0) ∧
      P.IsCrossingMap (fun y => φ y * (Circle.exp (a y) : ℂ)) ∧
      ∀ x ∈ P.edge, φ x * (Circle.exp (a x) : ℂ) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y * (Circle.exp (a y) : ℂ)).im)) x) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hh := P.isCompactSide.contMDiff
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, (φ y).im) :=
    hh.prodMk_space (Complex.imCLM.contDiff.contMDiff.comp h.contMDiff)
  set O := {y | φ y ≠ 1} ∪
    interior {y | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, (φ z).im)) y)}
  have hO : IsOpen O :=
    (isOpen_ne_fun h.contMDiff.continuous continuous_const).union isOpen_interior
  have hsO : P.sutures ⊆ O := fun x hx => or_iff_not_imp_left.2 fun h1 => by
    let K : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    have hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, (φ z).im)) x) :=
      surjective_mfderiv_comp K.differentiableAt
        ((hh.prodMk_space (P.contMDiff_sign.prodMk_space
          (Complex.imCLM.contDiff.contMDiff.comp h.contMDiff))) x |>.mdifferentiableAt (by simp))
        (by rw [K.fderiv]; exact fun v => ⟨(v.1, 0, v.2), rfl⟩)
        (h.transverse_sutures x hx (not_not.1 h1))
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
      (eventually_surjective_mfderiv_sub_smul hF hF hs)] with z hz
    have he : (fun w => (P.height w, (φ w).im) - ((0 : ℝ), z).1 • (P.height w, (φ w).im)) =
        fun w => (P.height w, (φ w).im) := funext fun w => by
      rw [show ((0 : ℝ), z).1 = 0 from rfl, zero_smul, sub_zero]
    exact he ▸ hz
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hO.isClosed_compl P.isCompact_sutures.isClosed
    (disjoint_left.2 fun y hy hy' => hy (hsO hy'))
  set β := fun y => 1 - χ y
  have hβ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ β := contMDiff_const.sub χ.contMDiff
  have hae := exists_regular_turn hh h.contMDiff hβ
    (fun y => ⟨by linarith [(hχI y).2], by linarith [(hχI y).1]⟩)
    (fun x hx => by
      refine LinearMap.surjective
        (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x).toLinearMap) fun h0 => ?_
      exact P.isCompactSide.regular x hx (ContinuousLinearMap.coe_injective h0))
    fun x _ hβ0 h1 => by
      by_cases hx : x ∈ O
      · exact hx.elim (fun hx => absurd h1 hx) fun hx => interior_subset (s := {y | Surjective
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, (φ z).im)) y)}) hx
      · simp [β, hχ0.self_of_nhdsSet x hx] at hβ0
  obtain ⟨α, -, hα⟩ : ∃ α ∈ Ioo (0 : ℝ) 1, ∀ x, P.height x = 0 →
      φ x * (Circle.exp (-(α * β x)) : ℂ) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y * (Circle.exp (-(α * β y)) : ℂ)).im)) x) := by
    by_contra! hall
    have hnull : volume (Ioo (0 : ℝ) 1) = 0 := measure_mono_null (fun α hα => by
      obtain ⟨x, hx0, hx1, hns⟩ := hall α hα
      exact fun hP => hns (hP hα x hx0 hx1)) (ae_iff.1 hae)
    norm_num [Real.volume_Ioo] at hnull
  set a := fun y => -(α * β y)
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a := (contMDiff_const.mul hβ).neg
  have ha0 : ∀ x ∈ P.sutures, a =ᶠ[𝓝 x] 0 := fun x hx => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [a, β, hy]
  have hnear : ∀ x ∈ P.sutures, (fun y => φ y * (Circle.exp (a y) : ℂ)) =ᶠ[𝓝 x] φ :=
    fun x hx => (ha0 x hx).mono fun y hy => by simp [show a y = 0 from hy]
  refine ⟨a, ha, ha0, ⟨contMDiff_mul_exp h.contMDiff ha, fun x hx => by
      rw [norm_mul, h.norm_eq_one x hx, Circle.norm_coe, one_mul],
    fun x hx => by
      rw [(hnear x (P.filled_subset hx)).eq_of_nhds]
      exact h.ne_one_of_filled x hx,
    fun x hx h1 => ?_, no_angle_mul_exp ha.continuous.continuousOn h.no_angle⟩,
    fun x hx h1 => hα x hx h1⟩
  rw [Filter.EventuallyEq.mfderiv_eq
    (f₁ := fun y => (P.height y, P.sign y, (φ y * (Circle.exp (a y) : ℂ)).im))
    (f := fun y => (P.height y, P.sign y, (φ y).im))
    ((hnear x hx).mono fun y hy => by simp only [hy])]
  exact h.transverse_sutures x hx ((hnear x hx).eq_of_nhds ▸ h1)

/-- A class with a lift on the filled sutures, not zero, has a straight turning sheet, with
monotone angle along each suture and minus one on those it misses. -/
theorem exists_turning_sheet_of_not_hasLiftOn {g : N → Circle} (hg : ContinuousOn g P.side)
    (hgf : HasLiftOn g P.filled) (hno : ¬ HasLiftOn g P.side) :
    ∃ (φ : N → ℂ) (δ : ℝ) (D : N → ℝ), P.IsSheet φ ∧ P.IsStraight φ δ ∧
      P.IsTurningOnSutures φ ∧ ContinuousOn D P.side ∧
      (∀ x ∈ P.side, φ x = g x * (Circle.exp (D x) : ℂ)) ∧
      ∀ x ∈ P.sutures, ((∀ y ∈ connectedComponentIn P.sutures x, φ y ≠ 1) →
          ∀ y ∈ connectedComponentIn P.sutures x, φ y = -1) ∧
        ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧
          Monotone θ ∧ ∀ t, (Circle.exp (θ t) : ℂ) = φ (c.symm (Circle.exp t)) := by
  obtain ⟨ψ, D, hψ, hD, hψg, hψm⟩ := exists_isCrossingMap_in_class hg hgf hno
  obtain ⟨a, ha, ha0, hψ', htr⟩ := exists_transverse_edge_turn hψ
  obtain ⟨d₁, hd₁, hd₁0, hs₁⟩ := exists_isSheet_turn hψ'.contMDiff hψ'.norm_eq_one htr
    (fun x h0 h1 => hψ'.transverse_sutures x ⟨h0, h1⟩) hψ'.ne_one_of_filled
  obtain ⟨φ, δ, hs, hst, d₂, hd₂, hde, hd₂0⟩ := exists_isStraight hs₁
  have he : EqOn φ ψ P.sutures := fun x hx => by
    rw [hde x (edge_subset_side hx.1), hd₂0 x hx.1 (Or.inl hx.2), (hd₁0 x hx.1).eq_of_nhds,
      (ha0 x hx).eq_of_nhds]
    simp
  refine ⟨φ, δ, fun x => D x + a x + 2 * π * d₁ x + 2 * π * d₂ x, hs, hst,
    (hψ.isTurningOnSutures fun x hx => (hψm x hx).2).congr he,
    ((hD.add ha.continuous.continuousOn).add
      (continuousOn_const.mul hd₁.continuous.continuousOn)).add (continuousOn_const.mul hd₂),
    fun x hx => ?_, fun x hx => ⟨fun hmiss y hy => ?_, ?_⟩⟩
  · rw [hde x hx, hψg x hx]
    simp only [Circle.exp_add, Circle.coe_mul]
    ring
  · rw [he (connectedComponentIn_subset _ _ hy)]
    exact (hψm x hx).1 (fun z hz => he (connectedComponentIn_subset _ _ hz) ▸ hmiss z hz) y hy
  · obtain ⟨c, θ, hθ, hm, hθe⟩ := (hψm x hx).2
    exact ⟨c, θ, hθ, hm, fun t =>
      (hθe t).trans (he (connectedComponentIn_subset _ _ (c.symm (Circle.exp t)).2)).symm⟩

end Canon.Sutured.Piece

end
