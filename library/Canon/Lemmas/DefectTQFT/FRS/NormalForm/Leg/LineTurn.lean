/-
Framings along a collar line turned into a fixed one.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Leg.LineChart
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Leg.PlaneMotions
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Analysis.Seeley.Segment

/-!
# Turning the directions along a line of a collar

Along a line of a collar, up to a depth `e < 1`, let directions in the plane across the line be
given by a smooth vector in a closed half plane, downwards at the boundary and upwards at the end.
A diffeomorphism of `X × ℝ` with small support turns them into the standard ones, downwards below
the depth `1 / 8` and upwards from the depth `3 / 8` on; it preserves the orientation and the
region `t² ≤ h`, fixes the level `t² = h` and what is given away from the line.

Route: near the boundary and near the end shears along the boundary, the first one vanishing where
`t² = h`, make the directions vertical, and turns in between make them standard.

## Main definitions

* `DefectTQFT.FRS.legAngle`: the standard angles with the upward direction.

## Main results

* `DefectTQFT.FRS.IsCollarLineChart.exists_lineTurn`: the diffeomorphism.
-/

open Set Filter Function Manifold
open SmoothDivision (hadamard contDiff_hadamard sub_mul_hadamard)
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The standard angle with the upward direction: `π` up to the depth `1 / 8`, `0` from `3 / 8`
on. -/
def legAngle (u : ℝ) : ℝ :=
  Real.pi * (1 - Real.smoothTransition (4 * u - 1 / 2))

theorem contDiff_legAngle : ContDiff ℝ ∞ legAngle :=
  contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem legAngle_of_le {u : ℝ} (h : u ≤ 1 / 8) : legAngle u = Real.pi := by
  rw [legAngle, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

theorem legAngle_of_ge {u : ℝ} (h : 3 / 8 ≤ u) : legAngle u = 0 := by
  rw [legAngle, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]

/-- The angle with the second axis of a direction. -/
private theorem turn_halfPlane {a b σ φ : ℝ} (hσ : σ * σ = 1)
    (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ β > (0 : ℝ), turnMap (σ * (φ - (Real.pi / 2 - Complex.arg ⟨a, b⟩))) (σ * a, b) =
      β • (σ * Real.sin φ, Real.cos φ) := by
  have hz : (⟨a, b⟩ : ℂ) ≠ 0 := fun h => by
    rcases hne with h' | h'
    exacts [h' (congrArg Complex.re h), h' (congrArg Complex.im h)]
  set n := ‖(⟨a, b⟩ : ℂ)‖
  set ψ := Complex.arg ⟨a, b⟩
  have hn : 0 < n := norm_pos_iff.2 hz
  have hc : a = n * Real.cos ψ := by rw [Complex.cos_arg hz]; field_simp; rfl
  have hs : b = n * Real.sin ψ := by rw [Complex.sin_arg]; field_simp; rfl
  refine ⟨n, hn, ?_⟩
  obtain ⟨α, rfl⟩ : ∃ α, φ = α + (Real.pi / 2 - ψ) := ⟨φ - (Real.pi / 2 - ψ), by ring⟩
  have e1 : Real.sin (α + (Real.pi / 2 - ψ)) = Real.cos (ψ - α) := by
    rw [← Real.sin_pi_div_two_sub (ψ - α)]; ring_nf
  have e2 : Real.cos (α + (Real.pi / 2 - ψ)) = Real.sin (ψ - α) := by
    rw [← Real.cos_pi_div_two_sub (ψ - α)]; ring_nf
  rw [add_sub_cancel_right, turnMap_apply, hc, hs, e1, e2, Real.cos_sub, Real.sin_sub]
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;>
    simp only [one_mul, neg_one_mul, Real.sin_neg, Real.cos_neg, Prod.smul_mk, smul_eq_mul,
      Prod.mk.injEq] <;> constructor <;> ring

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [T2Space X]
  {c : BoundaryCollar X} {d : X → ℝ} {π : X → X} {h : X → ℝ} {p : X}
  {γ : ℝ → c.base.carrier} {Y : X → ℝ} {C C₀ : EuclideanHalfSpace 1 × c.base.carrier → X} {ε : ℝ}

omit [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] in
/-- A composite of two motions, each acting linearly on the plane parts at a fixed point. -/
private theorem planePart_trans {x : X}
    (Φ Ψ : (X × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X × ℝ))
    (hx : Φ (x, 0) = (x, 0)) {L L' : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h : ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ, planePart Y x
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (x, 0) v) = L (planePart Y x v))
    (h' : ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ, planePart Y x
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ (x, 0) v) = L' (planePart Y x v))
    (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    planePart Y x (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Φ.trans Ψ) (x, 0) v) =
      L' (L (planePart Y x v)) := by
  have h1 := mfderiv_comp_apply (x, (0 : ℝ)) (Ψ.mdifferentiable (by simp) _)
    (Φ.mdifferentiable (by simp) (x, (0 : ℝ))) v
  refine (congrArg (planePart Y x) ?_).trans ((h' _).trans (congrArg L' (h v)))
  refine h1.trans ?_
  exact congrArg (fun z => (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ z
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (x, 0) v) :
      EuclideanSpace ℝ (Fin 2) × ℝ)) hx

/-- **The directions along a line of a collar are turned to the standard ones.** -/
theorem IsCollarLineChart.exists_lineTurn (hL : IsCollarLineChart c d π h p γ Y C C₀ ε)
    (o : Manifold.Orientation (𝓡∂ 2) X) (hd : IsCollar d π) (hh : IsBoundaryDefining h)
    {e : ℝ} (he : e ∈ Ioo (1 / 2 : ℝ) 1) {σ : ℝ} (hσ : σ * σ = 1) {a b : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Icc 0 e)) (hb : ContDiffOn ℝ ∞ b (Icc 0 e))
    (ha0 : ∀ u ∈ Icc 0 e, 0 ≤ a u) (hne : ∀ u ∈ Icc 0 e, a u ≠ 0 ∨ b u ≠ 0)
    (hstart : a 0 = 0 ∧ b 0 < 0) (hend : 0 < b e) {Z : Set (X × ℝ)} (hZ : IsClosed Z)
    (hZline : ∀ x, d x ≤ e → π x = p → (x, (0 : ℝ)) ∉ Z) {S : Set X} (hS : IsClosed S)
    (hSline : ∀ x ∈ S, d x ≤ e → π x = p → d x = e) :
    ∃ Φ : (X × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X × ℝ),
      (o.prod realLine).Preserves (o.prod realLine) Φ ∧
      (∀ q, (Φ q).2 ^ 2 ≤ h (Φ q).1 ↔ q.2 ^ 2 ≤ h q.1) ∧
      (∀ q : X × ℝ, q.2 ^ 2 = h q.1 → Φ q = q) ∧ (∀ q ∈ Z, ⇑Φ =ᶠ[𝓝 q] id) ∧
      (∀ x ∈ S, Φ (x, 0) = (x, 0)) ∧ (∀ x, d x ≤ e → π x = p → Φ (x, 0) = (x, 0)) ∧
      ∀ x, 0 < d x → d x ≤ e → π x = p → ∀ (v : EuclideanSpace ℝ (Fin 2) × ℝ) (β : ℝ), 0 < β →
        planePart Y x v = β • (σ * a (d x), b (d x)) → ∃ β' > (0 : ℝ),
          planePart Y x (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (x, 0) v) =
            β' • (σ * Real.sin (legAngle (d x)), Real.cos (legAngle (d x))) := by
  classical
  obtain ⟨he2, he1⟩ := he
  have he0 : 0 < e := by linarith
  -- the two parametrisations of the line
  set x : ℝ → X := fun u => C (halfLineMk u, γ 0) with hxdef
  set x₀ : ℝ → X := fun v => C₀ (halfLineMk v, γ 0) with hx₀def
  have hline : ∀ {Cm : EuclideanHalfSpace 1 × c.base.carrier → X},
      ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ Cm →
        ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun u => Cm (halfLineMk u, γ 0)) (Ici 0) := fun hC =>
    hC.comp_contMDiffOn ((contMDiffOn_iff_halfLineCoord_comp.2 (contMDiffOn_id.congr fun u hu =>
      halfLineCoord_mk_of_nonneg hu)).prodMk contMDiffOn_const)
  have hxu : ∀ u ∈ Icc (0 : ℝ) 1, d (x u) = u ∧ π (x u) = p := fun u hu => by
    obtain ⟨-, h2⟩ := hL.collar_eq (halfLineMk u, γ 0)
      (by rw [halfLineCoord_mk_of_nonneg hu.1]; exact hu.2)
    exact ⟨(hL.coord_collar hu 0).1, h2.trans hL.arc_zero⟩
  have hxc : Continuous x := hL.collar.contMDiff.continuous.comp
    (continuous_halfLineMk.prodMk continuous_const)
  have hx₀c : Continuous x₀ := hL.height.contMDiff.continuous.comp
    (continuous_halfLineMk.prodMk continuous_const)
  have hxeq : ∀ {y}, d y ≤ e → π y = p → y = x (d y) := fun hy hπ =>
    hL.eq_of_proj hd (hy.trans he1.le) hπ
  have hsub : Icc (0 : ℝ) e ⊆ Icc 0 1 := Icc_subset_Icc_right he1.le
  have hpos : ∀ u ∈ Ioc (0 : ℝ) 1, 0 < h (x u) := fun u hu =>
    (hh.nonneg _).lt_of_ne' fun h0 => hu.1.ne' ((hxu u ⟨hu.1.le, hu.2⟩).1 ▸
      (hd.1.eq_zero_iff _).2 ((hh.eq_zero_iff _).1 h0))
  set ν : ℝ → ℝ := fun u => h (x u) with hνdef
  have hνs : ContDiffOn ℝ ∞ ν (Icc 0 e) :=
    contMDiffOn_iff_contDiffOn.1 (hh.contMDiff.comp_contMDiffOn
      ((hline hL.collar.contMDiff).mono Icc_subset_Ici_self))
  set lam : ℝ → ℝ := fun v => d (x₀ v) with hlamdef
  have hb0v : ∀ v ∈ Ico (0 : ℝ) ε, h (x₀ v) = v ∧ π (x₀ v) = p := fun v hv => by
    obtain ⟨-, h2⟩ := hL.height_eq (halfLineMk v, γ 0)
      (by rw [halfLineCoord_mk_of_nonneg hv.1]; exact hv.2)
    exact ⟨(hL.coord_height hv 0).1, h2.trans hL.arc_zero⟩
  have h00 : x₀ 0 = x 0 ∧ lam 0 = 0 ∧ ν 0 = 0 := by
    obtain ⟨h1, h2⟩ := hxu 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨h3, h4⟩ := hb0v 0 ⟨le_rfl, hL.pos⟩
    have hb1 := (hd.1.eq_zero_iff _).1 h1
    have hb2 := (hh.eq_zero_iff _).1 h3
    have h5 : x₀ 0 = x 0 :=
      ((hd.2.2.1 _ hb2).symm.trans h4).trans ((hd.2.2.1 _ hb1).symm.trans h2).symm
    exact ⟨h5, by rw [hlamdef]; simp only; rw [h5, h1], (hh.eq_zero_iff _).2 hb1⟩
  -- the part near the boundary
  have hbc := hb.continuousOn
  obtain ⟨u₀, hu₀, hu₀p⟩ : ∃ u₀ ∈ Ioo (0 : ℝ) (1 / 8), ∀ u ∈ Icc 0 u₀,
      b u < 0 ∧ x₀ (ν u) = x u ∧ ν u < ε := by
    have hU : IsOpen (C₀ '' {q | halfLineCoord q.1 < ε}) :=
      hL.height.isLocalHomeomorph.isOpenMap _
        (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
    have h1 : ∀ᶠ u in 𝓝[Icc 0 e] (0 : ℝ), b u < 0 ∧ x u ∈ C₀ '' {q | halfLineCoord q.1 < ε} :=
      ((hbc 0 (left_mem_Icc.2 he0.le)).eventually (eventually_lt_nhds hstart.2)).and
        (hxc.continuousWithinAt.eventually_mem (hU.mem_nhds ⟨(halfLineMk 0, γ 0),
          by simpa using hL.pos, h00.1⟩))
    obtain ⟨ρ, hρ, hρp⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have hm : 0 < min (1 / 16) (ρ / 2) := lt_min (by norm_num) (by linarith)
    refine ⟨min (1 / 16) (ρ / 2), ⟨hm, (min_le_left _ _).trans_lt (by norm_num)⟩, fun u hu => ?_⟩
    have hue : u ≤ e := hu.2.trans ((min_le_left _ _).trans (by linarith))
    obtain ⟨hbu, q, hq, hqe⟩ := hρp ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      linarith [hu.2, min_le_right (1 / 16) (ρ / 2)], hu.1, hue⟩
    obtain ⟨h1, h2⟩ := hL.height_eq q hq
    rw [hqe] at h1 h2
    have h3 : c.point 0 q.2 = c.point 0 (γ 0) :=
      h2.symm.trans ((hxu u (hsub ⟨hu.1, hue⟩)).2.trans hL.arc_zero.symm)
    refine ⟨hbu, ?_, (show ν u = halfLineCoord q.1 from h1).trans_lt hq⟩
    show C₀ (halfLineMk (ν u), γ 0) = x u
    rw [← hqe, ← (c.point_injective le_rfl le_rfl h3).2, show ν u = halfLineCoord q.1 from h1,
      halfLineMk_coord]
  obtain ⟨c₀, hc₀, hc₀le⟩ : ∃ c₀ > (0 : ℝ), ∀ u ∈ Icc u₀ e, c₀ ≤ ν u := by
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc u₀ e)
      ⟨u₀, le_rfl, by linarith [hu₀.2]⟩
      ((hh.contMDiff.continuous.comp hxc).continuousOn)
    exact ⟨ν m, hpos m ⟨hu₀.1.trans_le hm.1, hm.2.trans he1.le⟩, fun u hu => hmin hu⟩
  obtain ⟨δ, hδ, hδp⟩ : ∃ δ > (0 : ℝ), 2 * δ < ε ∧ 2 * δ < c₀ ∧
      ∀ v ∈ Icc 0 (2 * δ), lam v < u₀ ∧ (x₀ v, (0 : ℝ)) ∉ Z := by
    have h1 : ∀ᶠ v in 𝓝 (0 : ℝ), lam v < u₀ ∧ (x₀ v, (0 : ℝ)) ∉ Z := by
      refine ((hd.1.contMDiff.continuous.comp hx₀c).tendsto 0 |>.eventually
        (eventually_lt_nhds (show (d ∘ x₀) 0 < u₀ from h00.2.1.trans_lt hu₀.1))).and
          ((hx₀c.prodMk continuous_const).tendsto 0 |>.eventually
            (hZ.isOpen_compl.eventually_mem ?_))
      rw [h00.1]
      exact hZline _ (((hxu 0 ⟨le_rfl, zero_le_one⟩).1).trans_le he0.le)
        (hxu 0 ⟨le_rfl, zero_le_one⟩).2
    obtain ⟨ρ, hρ, hρp⟩ := Metric.eventually_nhds_iff.1 h1
    have hm : 0 < min (min ε c₀) ρ := lt_min (lt_min hL.pos hc₀) hρ
    refine ⟨min (min ε c₀) ρ / 4, by linarith, ?_, ?_, fun v hv => hρp ?_⟩
    · linarith [min_le_left (min ε c₀) ρ, min_le_left ε c₀, hL.pos]
    · linarith [min_le_left (min ε c₀) ρ, min_le_right ε c₀]
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
      linarith [hv.2, min_le_right (min ε c₀) ρ]
  have hx₀eq : ∀ v ∈ Icc 0 (2 * δ), x₀ v = x (lam v) := fun v hv =>
    hxeq (by linarith [(hδp.2.2 v hv).1, hu₀.2]) (hb0v v ⟨hv.1, by linarith [hv.2, hδp.1]⟩).2
  -- the first shear
  have hlam : ContDiffOn ℝ ∞ lam (Icc 0 (2 * δ)) :=
    contMDiffOn_iff_contDiffOn.1 (hd.1.contMDiff.comp_contMDiffOn
      ((hline hL.height.contMDiff).mono Icc_subset_Ici_self))
  set κ : ℝ → ℝ := fun u => -(σ * a u) / b u with hκdef
  have hu₀e : Icc 0 u₀ ⊆ Icc 0 e := Icc_subset_Icc_right (by linarith [hu₀.2])
  have hκs : ContDiffOn ℝ ∞ κ (Icc 0 u₀) :=
    ((contDiffOn_const.mul (ha.mono hu₀e)).neg).div (hb.mono hu₀e) fun u hu => (hu₀p u hu).1.ne
  obtain ⟨f, hf, hfe⟩ := Skein.KRel.exists_contDiff_extension_Icc (show (0 : ℝ) < 2 * δ by linarith)
    (hκs.comp hlam fun v hv => ⟨hd.1.nonneg _, (hδp.2.2 v hv).1.le⟩)
  have hf0 : f 0 = 0 := by
    rw [hfe 0 ⟨le_rfl, by linarith⟩, comp_apply, h00.2.1]
    simp [hκdef, hstart.1]
  set k := hadamard f 0
  have hk : ∀ v, v * k v = f v := fun v => by
    have h1 := sub_mul_hadamard hf 0 v
    rw [sub_zero, hf0] at h1
    linarith
  set χ : ℝ → ℝ := heightCutoff δ (2 * δ)
  have hχs : ContDiff ℝ ∞ χ := contDiff_heightCutoff _ _
  have hχ1 : ∀ u, χ u ∈ Icc (0 : ℝ) 1 := fun u => Plane.heightCutoff_mem _ _ _
  have hχ0 : ∀ v, 2 * δ ≤ |v| → χ v = 0 := fun v hv =>
    heightCutoff_of_le_abs hδ.le (by linarith) hv
  let m₁ : ℝ × ℝ → ℝ := fun z => (z.1 - z.2 ^ 2) * χ z.1 * k z.1
  obtain ⟨r₁, hr₁, hbox₁⟩ := exists_lineBox hL.height.contMDiff.continuous
    hL.arc.contMDiff.continuous
    hZ.isOpen_compl (a := 0) (b := 2 * δ) fun v hv => (hδp.2.2 v hv).2
  obtain ⟨F₁, G₁, hF₁, hG₁, hFG₁, hGF₁, hF₁0, hout₁, hsnd₁, hzero₁, hder₁⟩ :=
    exists_shearFamily (m := m₁)
      (((contDiff_fst.sub (contDiff_snd.pow 2)).mul (hχs.comp contDiff_fst)).mul
        ((contDiff_hadamard hf 0).comp contDiff_fst)) (a := -(2 * δ)) (b := 2 * δ)
      (fun u t hu => by
        have : 2 * δ ≤ |u| := le_of_lt (not_le.1 fun h' => hu (abs_le.1 h'))
        simp [m₁, hχ0 u this]) hr₁
  obtain ⟨Φ₁, hp₁, hform₁, hloc₁, hcases₁⟩ := exists_boxTurn o hL.height hL.height_injective
    hL.arc hL.arc_injective (O := Zᶜ) (fun u hu hu0 => hbox₁ u ⟨hu0, hu.2⟩) hF₁ hG₁ hFG₁ hGF₁
    hF₁0 hout₁
  have hh₁ : ∀ v ∈ Icc (-(2 * δ)) (2 * δ), 0 ≤ v → ∀ w : ℝ × ℝ,
      h (linePoint C₀ γ v w).1 = v := fun v hv hv0 w =>
    (hL.coord_height ⟨hv0, by linarith [hv.2, hδp.1]⟩ w.1).1
  -- the second shear
  set a₁ : ℝ → ℝ := fun u => (1 - χ (ν u)) * a u with ha₁def
  have hχν : ∀ u ∈ Icc 0 e, χ (ν u) ≠ 0 → u ∈ Icc 0 u₀ := fun u hu h' =>
    ⟨hu.1, le_of_not_gt fun hlt => h' (hχ0 _ (by
      rw [abs_of_nonneg (hh.nonneg _)]
      linarith [hc₀le u ⟨hlt.le, hu.2⟩, hδp.2.1]))⟩
  have ha₁s : ContDiffOn ℝ ∞ a₁ (Icc 0 e) :=
    (contDiffOn_const.sub (hχs.comp_contDiffOn hνs)).mul ha
  obtain ⟨η, hη, hη8, hηb, hηe, hηZ⟩ : ∃ η > (0 : ℝ), η < 1 / 16 ∧
      (∀ u ∈ Icc (e - 2 * η) e, 0 < b u) ∧ e + 2 * η < 1 ∧
      ∀ u ∈ Icc (e - 2 * η) (e + 2 * η), (x u, (0 : ℝ)) ∉ Z := by
    have h1 := Metric.mem_nhdsWithin_iff.1
      ((hbc e (right_mem_Icc.2 he0.le)).eventually (eventually_gt_nhds hend))
    obtain ⟨ρ, hρ, hρp⟩ := h1
    obtain ⟨ρ', hρ', hρp'⟩ := Metric.eventually_nhds_iff.1
      (((hxc.prodMk continuous_const).tendsto e).eventually (hZ.isOpen_compl.eventually_mem
        (show (x e, (0 : ℝ)) ∈ Zᶜ from hZline _ (hxu e ⟨he0.le, he1.le⟩).1.le
          (hxu e ⟨he0.le, he1.le⟩).2)))
    set m := min (min ρ ρ') (1 - e)
    have hm : 0 < m := lt_min (lt_min hρ hρ') (by linarith)
    have hm1 : m ≤ ρ ∧ m ≤ ρ' ∧ m ≤ 1 - e :=
      ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        min_le_right _ _⟩
    refine ⟨min (m / 4) (1 / 32), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun u hu => hρp ⟨?_, ?_⟩, ?_,
      fun u hu => hρp' ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, min_le_left (m / 4) (1 / 32)]
    · exact ⟨by linarith [hu.1, min_le_right (m / 4) (1 / 32)], hu.2⟩
    · linarith [min_le_left (m / 4) (1 / 32)]
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, min_le_left (m / 4) (1 / 32)]
  obtain ⟨g, hg, hge⟩ := Skein.KRel.exists_contDiff_extension_Icc
    (show e - 2 * η < e by linarith) (f := fun u => -(σ * a₁ u) / b u)
    (((contDiffOn_const.mul ha₁s).neg.mono (Icc_subset_Icc_left (by linarith))).div
      (hb.mono (Icc_subset_Icc_left (by linarith))) fun u hu => (hηb u hu).ne')
  set χ' : ℝ → ℝ := fun u => heightCutoff η (2 * η) (u - e)
  have hχ's : ContDiff ℝ ∞ χ' :=
    (contDiff_heightCutoff _ _).comp (contDiff_id.sub contDiff_const)
  have hχ'0 : ∀ u, u ∉ Icc (e - 2 * η) (e + 2 * η) → χ' u = 0 := fun u hu =>
    heightCutoff_of_le_abs hη.le (by linarith) (le_of_lt (not_le.1 fun h' => hu
      ⟨by linarith [(abs_le.1 h').1], by linarith [(abs_le.1 h').2]⟩))
  set O : Set (X × ℝ) := Zᶜ ∩ {q | q.2 ^ 2 < h q.1}
  have hO : IsOpen O := hZ.isOpen_compl.inter
    (isOpen_lt (continuous_snd.pow 2) (hh.contMDiff.continuous.comp continuous_fst))
  obtain ⟨r₂, hr₂, hbox₂⟩ := exists_lineBox hL.collar.contMDiff.continuous
    hL.arc.contMDiff.continuous hO (a := e - 2 * η) (b := e + 2 * η) fun u hu =>
      ⟨hηZ u hu, by
        show (0 : ℝ) ^ 2 < h (x u)
        simpa using hpos u ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  let m₂ : ℝ × ℝ → ℝ := fun z => χ' z.1 * g z.1
  obtain ⟨F₂, G₂, hF₂, hG₂, hFG₂, hGF₂, hF₂0, hout₂, hsnd₂, hzero₂, hder₂⟩ :=
    exists_shearFamily (m := m₂) ((hχ's.comp contDiff_fst).mul (hg.comp contDiff_fst))
      (a := e - 2 * η) (b := e + 2 * η) (fun u t hu => by simp [m₂, hχ'0 u hu]) hr₂
  obtain ⟨Φ₂, hp₂, hform₂, hloc₂, hcases₂⟩ := exists_boxTurn o hL.collar hL.collar_injective
    hL.arc hL.arc_injective (fun u hu _ => hbox₂ u hu) hF₂ hG₂ hFG₂ hGF₂ hF₂0 hout₂
  -- the turn
  set a₂ : ℝ → ℝ := fun u => (1 - χ' u) * a₁ u with ha₂def
  have ha₂s : ContDiffOn ℝ ∞ a₂ (Icc 0 e) := (contDiffOn_const.sub hχ's.contDiffOn).mul ha₁s
  have hχ'1 : ∀ u, χ' u ∈ Icc (0 : ℝ) 1 := fun u => Plane.heightCutoff_mem _ _ _
  have ha₂0 : ∀ u ∈ Icc 0 e, 0 ≤ a₂ u := fun u hu =>
    mul_nonneg (sub_nonneg.2 (hχ'1 u).2) (mul_nonneg (sub_nonneg.2 (hχ1 _).2) (ha0 u hu))
  have hne₂ : ∀ u ∈ Icc 0 e, a₂ u ≠ 0 ∨ b u ≠ 0 := fun u hu => by
    by_cases h1 : χ (ν u) = 0
    · by_cases h2 : χ' u = 0
      · simpa [a₂, a₁, h1, h2] using hne u hu
      · exact Or.inr (hηb u ⟨(not_imp_comm.1 (hχ'0 u) h2).1, hu.2⟩).ne'
    · exact Or.inr (hu₀p u (hχν u hu h1)).1.ne
  obtain ⟨δ₁, hδ₁, hδ₁p⟩ : ∃ δ₁ ∈ Ioo 0 u₀, ∀ u ∈ Icc 0 δ₁, χ (ν u) = 1 := by
    obtain ⟨ρ, hρ, hρp⟩ := Metric.eventually_nhds_iff.1
      (((hh.contMDiff.continuous.comp hxc).tendsto 0).eventually
        (eventually_lt_nhds (show h (x 0) < δ from h00.2.2.trans_lt hδ)))
    have hm : 0 < min (ρ / 2) (u₀ / 2) := lt_min (by linarith) (by linarith [hu₀.1])
    refine ⟨min (ρ / 2) (u₀ / 2), ⟨hm, (min_le_right _ _).trans_lt (by linarith [hu₀.1])⟩,
      fun u hu => heightCutoff_of_abs_le hδ.le (by linarith) ?_⟩
    rw [abs_of_nonneg (hh.nonneg _)]
    refine (hρp ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    linarith [hu.2, min_le_left (ρ / 2) (u₀ / 2)]
  set α₀ : ℝ → ℝ := fun u => legAngle u - (Real.pi / 2 - Complex.arg ⟨a₂ u, b u⟩) with hα₀def
  have hα₀s : ContDiffOn ℝ ∞ α₀ (Icc 0 e) := by
    refine contDiff_legAngle.contDiffOn.sub (contDiffOn_const.sub fun u hu => ?_)
    refine (contDiffAt_arg ?_).comp_contDiffWithinAt u
      (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp_contDiffWithinAt u
        ((ha₂s u hu).prodMk (hb u hu)))
    show (Complex.equivRealProdCLM.symm (a₂ u, b u)) ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff]
    rcases hne₂ u hu with h' | h'
    · exact Or.inl (by simpa using (ha₂0 u hu).lt_of_ne' h')
    · exact Or.inr (by simpa using h')
  have hαends : ∀ u ∈ Icc 0 e, u ≤ δ₁ ∨ e - η ≤ u → α₀ u = 0 := fun u hu h' => by
    have ha' : a₂ u = 0 := by
      rcases h' with h' | h'
      · simp [a₂, a₁, hδ₁p u ⟨hu.1, h'⟩]
      · have : χ' u = 1 := heightCutoff_of_abs_le hη.le (by linarith)
          (abs_le.2 ⟨by linarith, by linarith [hu.2]⟩)
        simp [a₂, this]
    have hzb : (⟨a₂ u, b u⟩ : ℂ) = (b u : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [ha']
    rcases h' with h' | h'
    · have hbu := (hu₀p u ⟨hu.1, by linarith [hδ₁.2]⟩).1
      have harg : Complex.arg ⟨a₂ u, b u⟩ = -(Real.pi / 2) :=
        Complex.arg_eq_neg_pi_div_two_iff.2 ⟨by simp [ha'], hbu⟩
      rw [hα₀def]
      simp only
      rw [harg, legAngle_of_le (by linarith [hδ₁.2, hu₀.2])]
      ring
    · have hbu := hηb u ⟨by linarith, hu.2⟩
      have harg : Complex.arg ⟨a₂ u, b u⟩ = Real.pi / 2 :=
        Complex.arg_eq_pi_div_two_iff.2 ⟨by simp [ha'], hbu⟩
      rw [hα₀def]
      simp only
      rw [harg, legAngle_of_ge (by linarith)]
      ring
  obtain ⟨α₁, hα₁, hα₁e⟩ := Skein.KRel.exists_contDiff_extension_Icc he0 hα₀s
  set cut : ℝ → ℝ := fun u => Real.smoothTransition (2 / δ₁ * u - 1) *
    Real.smoothTransition (2 / η * (e - u) - 1) with hcutdef
  set α : ℝ → ℝ := fun u => σ * (α₁ u * cut u)
  have hα : ContDiff ℝ ∞ α := contDiff_const.mul (hα₁.mul
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))))
  have hαsupp : ∀ u ∉ Icc (δ₁ / 2) (e - η / 2), α u = 0 := fun u hu => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · have : 2 / δ₁ * u - 1 ≤ 0 := by
        rw [sub_nonpos, div_mul_eq_mul_div, div_le_one hδ₁.1]; linarith
      simp [α, cut, Real.smoothTransition.zero_of_nonpos this]
    · have : 2 / η * (e - u) - 1 ≤ 0 := by
        rw [sub_nonpos, div_mul_eq_mul_div, div_le_one hη]; linarith
      simp [α, cut, Real.smoothTransition.zero_of_nonpos this]
  have hαeq : ∀ u ∈ Icc 0 e, α u = σ * α₀ u := fun u hu => by
    by_cases h' : u ≤ δ₁ ∨ e - η ≤ u
    · simp [α, hα₁e u hu, hαends u hu h']
    · push Not at h'
      have h1 : 1 ≤ 2 / δ₁ * u - 1 := by
        rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hδ₁.1]; linarith
      have h2 : 1 ≤ 2 / η * (e - u) - 1 := by
        rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
      simp [α, cut, hα₁e u hu, Real.smoothTransition.one_of_one_le h1,
        Real.smoothTransition.one_of_one_le h2]
  set O' : Set (X × ℝ) := O ∩ (S ×ˢ ({0} : Set ℝ))ᶜ
  have hI3 : ∀ u ∈ Icc (δ₁ / 2) (e - η / 2), u ∈ Ioc (0 : ℝ) 1 ∧ u < e := fun u hu =>
    ⟨⟨by linarith [hu.1, hδ₁.1], by linarith [hu.2]⟩, by linarith [hu.2]⟩
  obtain ⟨r₃, hr₃, hbox₃⟩ := exists_lineBox hL.collar.contMDiff.continuous
    hL.arc.contMDiff.continuous
    (show IsOpen O' from hO.inter (hS.prod isClosed_singleton).isOpen_compl)
    (a := δ₁ / 2) (b := e - η / 2) fun u hu => by
      obtain ⟨h1, h2⟩ := hI3 u hu
      obtain ⟨h3, h4⟩ := hxu u ⟨h1.1.le, h1.2⟩
      refine ⟨⟨hZline _ (h3.trans_le h2.le) h4, ?_⟩, fun hmem => ?_⟩
      · show (0 : ℝ) ^ 2 < h (x u)
        simpa using hpos u h1
      · exact h2.ne (h3 ▸ hSline _ hmem.1 (h3.trans_le h2.le) h4)
  obtain ⟨F₃, G₃, hF₃, hG₃, hFG₃, hGF₃, hF₃0, hout₃, hder₃⟩ := exists_planeTurnFamily hα hαsupp hr₃
  obtain ⟨Φ₃, hp₃, hform₃, hloc₃, hcases₃⟩ := exists_boxTurn o hL.collar hL.collar_injective
    hL.arc hL.arc_injective (O := O') (fun u hu _ => hbox₃ u hu) hF₃ hG₃ hFG₃ hGF₃ hF₃0 hout₃
  -- the levels and the slice
  have hlevel₁ : ∀ q, ((Φ₁ q).2 = q.2 ∧ h (Φ₁ q).1 = h q.1) ∧
      (q.2 ^ 2 = h q.1 → Φ₁ q = q) ∧ (q.2 = 0 → Φ₁ q = q) := fun q => by
    rcases hcases₁ q with hq | ⟨v, hv, hv0, w, rfl, -, -⟩
    · rw [hq]; exact ⟨⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
    rw [hform₁ v hv0 w, hh₁ v hv hv0, hh₁ v hv hv0]
    refine ⟨⟨hsnd₁ 1 v w, rfl⟩, fun he' => ?_, fun he' => ?_⟩
    · rw [hzero₁ 1 v w (by rw [show m₁ (v, w.2) = 0 by
        simp only [m₁]
        rw [show w.2 ^ 2 = v from he', sub_self, zero_mul, zero_mul], mul_zero])]
    · rw [hzero₁ 1 v w (by rw [show w.2 = 0 from he', zero_mul])]
  have hslice₂ : ∀ q : X × ℝ, q.2 = 0 → Φ₂ q = q := fun q hq => by
    rcases hcases₂ q with h' | ⟨u, hu, hu0, w, rfl, -, -⟩
    · exact h'
    · rw [hform₂ u hu0 w, hzero₂ 1 u w (by rw [show w.2 = 0 from hq, zero_mul])]
  have hstrict : ∀ (Φ : X × ℝ → X × ℝ), (∀ q, Φ q = q ∨ q ∈ O ∧ Φ q ∈ O) → ∀ q,
      ((Φ q).2 ^ 2 ≤ h (Φ q).1 ↔ q.2 ^ 2 ≤ h q.1) ∧ (q.2 ^ 2 = h q.1 → Φ q = q) := fun Φ hΦ q => by
    rcases hΦ q with h' | ⟨h1, h2⟩
    · rw [h']; exact ⟨Iff.rfl, fun _ => rfl⟩
    · exact ⟨iff_of_true h2.2.le h1.2.le, fun e' => absurd e' h1.2.ne⟩
  have hlevel₂ := hstrict Φ₂ fun q => (hcases₂ q).imp id fun ⟨u, _, hu0, w, hw, h1, h2⟩ =>
    ⟨h1, by rw [hw, hform₂ u hu0 w]; exact h2⟩
  have hlevel₃ := hstrict Φ₃ fun q => (hcases₃ q).imp id fun ⟨u, _, hu0, w, hw, h1, h2⟩ =>
    ⟨h1.1, by rw [hw, hform₃ u hu0 w]; exact h2.1⟩
  have hline₃ : ∀ u ∈ Icc (0 : ℝ) 1, Φ₃ (x u, 0) = (x u, 0) := fun u hu => by
    rw [show (x u, (0 : ℝ)) = linePoint C γ u 0 from rfl, hform₃ u hu.1, (hder₃ u).1]
  have hfixline : ∀ u ∈ Icc (0 : ℝ) 1, Φ₁ (x u, 0) = (x u, 0) ∧ Φ₂ (x u, 0) = (x u, 0) :=
    fun u _ => ⟨(hlevel₁ _).2.2 rfl, hslice₂ _ rfl⟩
  refine ⟨(Φ₁.trans Φ₂).trans Φ₃, fun z => (hp₃ _).comp ((hp₂ _).comp (hp₁ z)
      (Φ₂.mdifferentiable (by simp) _) (Φ₁.mdifferentiable (by simp) _))
      (Φ₃.mdifferentiable (by simp) _) ((Φ₁.trans Φ₂).mdifferentiable (by simp) _),
    fun q => ?_, fun q hq => ?_, fun q hq => ?_, fun y hy => ?_, fun y hy hπ => ?_,
    fun y hy0 hy hπ v β hβ hv => ?_⟩
  · show (Φ₃ (Φ₂ (Φ₁ q))).2 ^ 2 ≤ h (Φ₃ (Φ₂ (Φ₁ q))).1 ↔ _
    rw [(hlevel₃ _).1, (hlevel₂ _).1, (hlevel₁ q).1.1, (hlevel₁ q).1.2]
  · show Φ₃ (Φ₂ (Φ₁ q)) = q
    rw [(hlevel₁ q).2.1 hq, (hlevel₂ q).2 hq, (hlevel₃ q).2 hq]
  · have h1 := hloc₁ q fun h' => h' hq
    have h2 := hloc₂ q fun h' => h'.1 hq
    have h3 := hloc₃ q fun h' => h'.1.1 hq
    filter_upwards [h1, (eventually_eventually_nhds.2 h2), (eventually_eventually_nhds.2 h3)]
      with z e1 e2 e3
    show Φ₃ (Φ₂ (Φ₁ z)) = z
    rw [show Φ₁ z = z from e1, show Φ₂ z = z from e2.self_of_nhds]
    exact e3.self_of_nhds
  · show Φ₃ (Φ₂ (Φ₁ (y, 0))) = (y, 0)
    rw [(hlevel₁ _).2.2 rfl, hslice₂ _ rfl]
    exact (hloc₃ (y, 0) fun h' => h'.2 ⟨hy, rfl⟩).self_of_nhds
  · have hu : d y ∈ Icc (0 : ℝ) 1 := hsub ⟨hd.1.nonneg y, hy⟩
    rw [hxeq hy hπ]
    show Φ₃ (Φ₂ (Φ₁ _)) = _
    rw [(hfixline _ hu).1, (hfixline _ hu).2, hline₃ _ hu]
  -- the differential on the line
  set u := d y with hudef
  have hu : u ∈ Icc (0 : ℝ) e := ⟨hy0.le, hy⟩
  have hu1 : u < 1 := hy.trans_lt he1
  have hyx : y = x u := hxeq hy hπ
  obtain ⟨hYs, hY0, -⟩ := hL.coord_smooth hd (hudef ▸ hu1) hπ
  have hYd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) Y y := hYs.mdifferentiableAt (by simp)
  have hdd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) d y := hd.1.contMDiff.mdifferentiableAt (by simp)
  have hnhdC : ∀ᶠ z in 𝓝 (y, (0 : ℝ)), ∃ u' w, 0 ≤ u' ∧ u' < 1 ∧ z = linePoint C γ u' w := by
    have hU : IsOpen ((C ∘ Prod.map id γ) '' {q | halfLineCoord q.1 < 1}) :=
      hL.isLocalDiffeomorph_collarArc.isLocalHomeomorph.isOpenMap _
        (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
    filter_upwards [(hU.preimage continuous_fst).mem_nhds
      (show ((y, (0 : ℝ)) : X × ℝ).1 ∈ (C ∘ Prod.map id γ) '' {q | halfLineCoord q.1 < 1} from
        ⟨(halfLineMk u, 0), by simpa [hy0.le] using hu1, hyx.symm⟩)]
      with z ⟨q, hq, hqz⟩
    exact ⟨halfLineCoord q.1, (q.2, z.2), halfLineCoord_nonneg _, hq, Prod.ext
      (by simp [linePoint, ← hqz, Prod.map]) rfl⟩
  have hchart : ∀ (Φ : (X × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X × ℝ))
      (F : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × (ℝ × ℝ) => F z.1 z.2.1 z.2.2) →
      (∀ u, 0 ≤ u → ∀ w, Φ (linePoint C γ u w) = linePoint C γ u (F 1 u w)) →
      (∀ u, F 1 u 0 = 0) → ∀ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (F 1 u) L 0 →
      ∀ v, planePart Y y (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (y, 0) v) =
        L (planePart Y y v) := by
    intro Φ F hF hform hF0 L hLd v
    refine planePart_mfderiv (ρ := d) (F := fun u w => F 1 u w) (Φ.mdifferentiable (by simp) _)
      hdd hYd (hF.comp (contDiff_const.prodMk contDiff_id)) hY0 ?_ hF0 ?_ hLd v
    · rw [hyx, show (x u, (0 : ℝ)) = linePoint C γ u 0 from rfl, hform u hy0.le, hF0]
    · filter_upwards [hnhdC] with z ⟨u', w, h0, h1, hz⟩
      rw [hz, hform u' h0]
      obtain ⟨e1, e2⟩ := hL.coord_collar ⟨h0, h1.le⟩ w.1
      obtain ⟨-, e3⟩ := hL.coord_collar ⟨h0, h1.le⟩ (F 1 u' w).1
      simp only [linePoint, e1, e2, e3]
  have hd₁ : ∀ v, planePart Y y (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ₁ (y, 0) v) =
      shearMap (χ (ν u) * κ u) (planePart Y y v) := by
    intro v
    by_cases hsh : u ∈ Icc 0 u₀
    · obtain ⟨-, hxe, hνε⟩ := hu₀p u hsh
      have hU : IsOpen ((C₀ ∘ Prod.map id γ) '' {q | halfLineCoord q.1 < ε}) :=
        (show IsLocalDiffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (C₀ ∘ Prod.map id γ) from fun z =>
          IsLocalDiffeomorphAt.comp _ _ (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1)
            ∞).isLocalDiffeomorph.prodMap hL.arc) z) (hL.height _)).isLocalHomeomorph.isOpenMap _
          (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
      have hν0 : 0 ≤ ν u := hh.nonneg _
      have hhy : h y = ν u := by rw [hyx]
      have hval : m₁ (ν u, 0) = χ (ν u) * κ u := by
        by_cases hc : χ (ν u) = 0
        · simp [m₁, hc]
        · have hv2 : ν u ∈ Icc 0 (2 * δ) :=
            ⟨hν0, le_of_not_gt fun hlt => hc (hχ0 _ (by rw [abs_of_nonneg hν0]; exact hlt.le))⟩
          have hfe' : f (ν u) = κ u := by
            rw [hfe _ hv2, comp_apply, hlamdef]
            simp only
            rw [hxe, (hxu u (hsub hu)).1]
          simp only [m₁]
          linear_combination (χ (ν u)) * hk (ν u) + χ (ν u) * hfe'
      have hF10 : ∀ v, F₁ 1 v 0 = 0 := fun v => hzero₁ 1 v 0 (by simp)
      refine hval ▸ planePart_mfderiv (ρ := h) (F := fun v w => F₁ 1 v w)
        (Φ₁.mdifferentiable (by simp) _) (hh.contMDiff.mdifferentiableAt (by simp)) hYd
        (hF₁.comp (contDiff_const.prodMk contDiff_id)) hY0 ((hlevel₁ _).2.2 rfl) hF10 ?_
        (hhy ▸ hder₁ _) v
      filter_upwards [(hU.preimage continuous_fst).mem_nhds (show ((y, (0 : ℝ)) : X × ℝ).1 ∈
        (C₀ ∘ Prod.map id γ) '' {q | halfLineCoord q.1 < ε} from
        ⟨(halfLineMk (ν u), 0), by simpa [hν0] using hνε, hxe.trans hyx.symm⟩)]
        with z ⟨q, hq, hqz⟩
      have hz : z = linePoint C₀ γ (halfLineCoord q.1) (q.2, z.2) :=
        Prod.ext (by simp [linePoint, ← hqz, Prod.map]) rfl
      rw [hz, hform₁ _ (halfLineCoord_nonneg _)]
      obtain ⟨e1, e2⟩ := hL.coord_height ⟨halfLineCoord_nonneg q.1, hq⟩ q.2
      obtain ⟨-, e3⟩ := hL.coord_height ⟨halfLineCoord_nonneg q.1, hq⟩
        (F₁ 1 (halfLineCoord q.1) (q.2, z.2)).1
      simp only [linePoint, e1, e2, e3]
    · have hlt : u₀ < u := not_le.1 fun h' => hsh ⟨hy0.le, h'⟩
      have hχu : χ (ν u) = 0 := of_not_not fun h' => hsh (hχν u hu h')
      have hev : ⇑Φ₁ =ᶠ[𝓝 (y, (0 : ℝ))] id := by
        have hbig : 2 * δ < h y := by
          rw [hyx]
          linarith [hc₀le u ⟨hlt.le, hy⟩, hδp.2.1]
        filter_upwards [(isOpen_lt continuous_const (hh.contMDiff.continuous.comp
          continuous_fst)).mem_nhds (show ((y, (0 : ℝ)) : X × ℝ) ∈ {z | 2 * δ < h z.1} from hbig)]
          with z hz
        rcases hcases₁ z with h' | ⟨v, hv, hv0, w, rfl, -, -⟩
        · exact h'
        · exact absurd ((hh₁ v hv hv0 w).trans_le hv.2) (not_le.2 hz)
      rw [hev.mfderiv_eq, mfderiv_id, hχu, zero_mul]
      simp [shearMap_apply]
      rfl
  have hd₂ := hchart Φ₂ F₂ hF₂ hform₂ (fun u => hzero₂ 1 u 0 (by simp)) _ (hder₂ u)
  have hd₃ := hchart Φ₃ F₃ hF₃ hform₃ (fun u => (hder₃ u).1) _ (hder₃ u).2
  have h12 := planePart_trans Φ₁ Φ₂ (x := y) ((hlevel₁ _).2.2 rfl) hd₁ hd₂
  have h123 := planePart_trans (Φ₁.trans Φ₂) Φ₃ (x := y)
    (L := (shearMap (m₂ (u, 0))).comp (shearMap (χ (ν u) * κ u)))
    (show Φ₂ (Φ₁ (y, 0)) = _ by rw [(hlevel₁ _).2.2 rfl, hslice₂ _ rfl]) h12 hd₃ v
  have hw : shearMap (m₂ (u, 0)) (shearMap (χ (ν u) * κ u) (σ * a u, b u)) =
      (σ * a₂ u, b u) := by
    have h1 : σ * a u + χ (ν u) * κ u * b u = σ * a₁ u := by
      by_cases hc : χ (ν u) = 0
      · simp [a₁, hc]
      · have := (hu₀p u (hχν u hu hc)).1.ne
        simp only [a₁, κ]
        field_simp
        ring
    have h2 : σ * a₁ u + m₂ (u, 0) * b u = σ * a₂ u := by
      by_cases hc : χ' u = 0
      · simp [a₂, m₂, hc]
      · have hu' : u ∈ Icc (e - 2 * η) e := ⟨(not_imp_comm.1 (hχ'0 u) hc).1, hy⟩
        have := (hηb u hu').ne'
        simp only [a₂, m₂, hge u hu']
        field_simp
        ring
    simp only [shearMap_apply, h1, h2]
  obtain ⟨n, hn, hturn⟩ := turn_halfPlane (φ := legAngle u) hσ (hne₂ u hu)
  refine ⟨β * n, mul_pos hβ hn, ?_⟩
  rw [h123, hv]
  simp only [ContinuousLinearMap.coe_comp, comp_apply, map_smul, hw, hαeq u hu]
  rw [show σ * α₀ u = σ * (legAngle u - (Real.pi / 2 - Complex.arg ⟨a₂ u, b u⟩)) from rfl, hturn,
    smul_smul]

end DefectTQFT.FRS

end
