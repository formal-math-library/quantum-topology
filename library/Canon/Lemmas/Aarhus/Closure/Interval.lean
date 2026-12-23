/-
Isotopic tangles in normal closure pictures: the parts in the box can be made equal.
-/
import Canon.Lemmas.Aarhus.Closure.NormalForm
import Canon.Lemmas.Tangle.RigidCollar

/-!
# The part of a closure in the box

If the tangles of two normal pictures are fixed-end isotopic, a collared isotopy between them,
glued to the returning arcs of the first picture, gives a picture isotopic to the first which
agrees with the second on the marked times.

* `Aarhus.Closure.isLinkCurves_of_halves`: curves given by a half in the box and a half that stays
  clear of it.
* `Aarhus.Closure.exists_eqOn_interval`: the picture with the part of the other.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {n : ℕ}

/-- Curves whose first halves lie in the box and whose second halves stay clear of it are link
curves if both halves are embedded. -/
theorem isLinkCurves_of_halves {η : Fin n → ℝ → ℝ × ℝ × ℝ} {h : ℝ}
    (hc : ∀ i, ContDiff ℝ ∞ (η i)) (hp : ∀ i, Periodic (η i) (2 * π))
    (hd₁ : ∀ i, ∀ t ∈ Icc 0 π, deriv (η i) t ≠ 0)
    (hd₂ : ∀ i, ∀ t ∈ Ioo π (2 * π), deriv (η i) t ≠ 0)
    (hi₁ : ∀ i j, ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, η i s = η j t → i = j ∧ s = t)
    (hi₂ : ∀ i j, ∀ s ∈ Ioo π (2 * π), ∀ t ∈ Ioo π (2 * π), η i s = η j t → i = j ∧ s = t)
    (hbox : ∀ i, ∀ t ∈ Icc 0 π,
      (η i t).1 ∈ Icc 0 1 ∧ (η i t).2.2 ∈ Icc 0 h ∧ (η i t).2.1 < 1)
    (hclear : ∀ i, ∀ t ∈ Ioo π (2 * π),
      ¬((η i t).1 ∈ Icc 0 1 ∧ (η i t).2.2 ∈ Icc 0 h) ∨ 1 ≤ (η i t).2.1) :
    IsLinkCurves η := by
  have hne : ∀ i j, ∀ s ∈ Icc 0 π, ∀ t ∈ Ioo π (2 * π), η i s ≠ η j t := by
    intro i j s hs t ht he
    obtain ⟨h1, h2, h3⟩ := hbox i s hs
    rw [he] at h1 h2 h3
    rcases hclear j t ht with h4 | h4
    · exact h4 ⟨h1, h2⟩
    · linarith
  have hsplit : ∀ t ∈ Ico (0 : ℝ) (0 + 2 * π), t ∈ Icc 0 π ∨ t ∈ Ioo π (2 * π) := fun t ht =>
    (le_or_gt t π).imp (fun h' => ⟨ht.1, h'⟩) fun h' => ⟨h', by linarith [ht.2]⟩
  refine isLinkCurves_of_period hc hp (a := fun _ => 0) (fun i t ht => ?_)
    fun i j s hs t ht he => ?_
  · exact (hsplit t ht).elim (hd₁ i t) (hd₂ i t)
  · rcases hsplit s hs with hs' | hs' <;> rcases hsplit t ht with ht' | ht'
    · exact hi₁ i j s hs' t ht' he
    · exact absurd he (hne i j s hs' t ht')
    · exact absurd he.symm (hne j i t ht' s hs')
    · exact hi₂ i j s hs' t ht' he

variable {p : Fin n → ℝ} {h δ : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ}

/-- A normal picture runs in the closed box during the marked times. -/
theorem IsNormal.mem_box (hN : IsNormal p h δ γ) (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 π) :
    (γ i t).1 ∈ Icc 0 1 ∧ (γ i t).2.2 ∈ Icc 0 h ∧ (γ i t).2.1 < 1 := by
  have hh := hN.picture.height_pos
  have hp := Ioo_subset_Icc_self (hN.picture.mem i)
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [show γ i 0 = (p i, 0, h) from hN.picture.top i]
    exact ⟨hp, ⟨hh.le, le_rfl⟩, one_pos⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [show γ i π = (p i, 0, 0) from hN.picture.bottom i]
    exact ⟨hp, ⟨le_rfl, hh.le⟩, one_pos⟩
  obtain ⟨g1, g2, -, g4, g5, g6⟩ := hN.picture.inside i t ⟨h0, h1⟩
  exact ⟨⟨g1.le, g2.le⟩, ⟨g5.le, g6.le⟩, g4⟩

/-- The tangle of a normal picture in the parameter of the picture. -/
theorem IsNormal.tangle_arc (hN : IsNormal p h δ γ) (i : Fin n) (s : ℝ) :
    hN.picture.tangle.arc i s = γ i (π * s) := by
  rw [IsClosurePicture.tangle_arc, IsClosurePicture.time]
  simp

/-- The tangle of a normal picture has vertical ends. -/
theorem IsNormal.hasVerticalEnds (hN : IsNormal p h δ γ) :
    hN.picture.tangle.HasVerticalEnds := by
  intro i
  have hδπ : 0 < δ / π := div_pos hN.delta_pos Real.pi_pos
  refine ⟨δ / π / 2, half_pos hδπ, fun s hs => ?_⟩
  have hnear : |π * s| < δ ∨ |π * s - π| < δ := by
    have e : π * (δ / π) = δ := mul_div_cancel₀ δ Real.pi_ne_zero
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ?_
      rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le h1)]
      nlinarith [mul_le_mul_of_nonneg_left h2 Real.pi_pos.le, hN.delta_pos]
    · refine Or.inr ?_
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith [Real.pi_pos])]
      nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le, hN.delta_pos]
  have hcomp : ∀ c : ℝ, HasDerivAt (fun x => ((p i, (0 : ℝ), c - π * x) : ℝ × ℝ × ℝ))
      ((0 : ℝ), (0 : ℝ), -π) s := fun c =>
    (hasDerivAt_const s (p i)).prodMk ((hasDerivAt_const s (0 : ℝ)).prodMk
      ((((hasDerivAt_id' s).const_mul π).congr_deriv (mul_one π)).const_sub c))
  have hcont : Continuous fun x : ℝ => π * x := continuous_const.mul continuous_id
  rcases hnear with hn | hn
  · have hev : hN.picture.tangle.arc i =ᶠ[𝓝 s] fun x => (p i, 0, h - π * x) := by
      filter_upwards [(continuous_abs.comp hcont).continuousAt.eventually_lt_const hn] with x hx
      rw [hN.tangle_arc]
      exact hN.top_line i _ hx.le
    simp [hev.deriv_eq, (hcomp h).deriv]
  · have hev : hN.picture.tangle.arc i =ᶠ[𝓝 s] fun x => (p i, 0, π - π * x) := by
      filter_upwards [(continuous_abs.comp (hcont.sub continuous_const)).continuousAt
        |>.eventually_lt_const hn] with x hx
      rw [hN.tangle_arc]
      exact hN.bottom_line i _ hx.le
    simp [hev.deriv_eq, (hcomp π).deriv]

/-- **The parts in the box.** If the tangles of two normal pictures are fixed-end isotopic, the
first picture is isotopic to a normal one that agrees with the second on the marked times. -/
theorem exists_eqOn_interval {δ' : ℝ} {γ' : Fin n → ℝ → ℝ × ℝ × ℝ} (hN : IsNormal p h δ γ)
    (hN' : IsNormal p h δ' γ')
    (hT : hN.picture.tangle.FixedEndIsotopic hN'.picture.tangle) :
    ∃ (η : Fin n → ℝ → ℝ × ℝ × ℝ) (δ'' : ℝ), IsNormal p h δ'' η ∧ CurveIsotopic γ η ∧
      ∀ i, EqOn (η i) (γ' i) (Icc 0 π) := by
  have hP := hN.picture
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- a family with rigid ends
  obtain ⟨F, hF, hE, hr0, hr1⟩ := hT
  obtain ⟨G, hG, hGE, hG0, hG1, η₀, ζ, hcol⟩ := TangleB.exists_isCollared_family hF hE
    (hr0.hasVerticalEnds hN.hasVerticalEnds) (hr1.symm.hasVerticalEnds hN'.hasVerticalEnds)
  obtain ⟨R, ε, ρ, hε, hε2, -, hR, hGR, -, -, hrig, -, -, -⟩ :=
    TangleB.exists_rigid_collar_family hG hGE
      (fun u hu => (hG0 u hu).trans (hG0 0 le_rfl).symm)
      (fun u hu => (hG1 u hu).trans (hG1 1 le_rfl).symm) hcol
  have hstart : hN.picture.tangle.IsReparam (R 0) :=
    hr0.trans (by rw [← hG0 0 le_rfl]; exact hGR 0)
  have hend : (R 1).IsReparam hN'.picture.tangle :=
    ((by rw [← hG1 1 le_rfl]; exact hGR 1 : (F 1).IsReparam (R 1)).symm).trans hr1
  have hw : ∀ u, (R u).width = 1 := fun u => (hR.width_eq u 0).trans hstart.width_eq.symm
  have hh : ∀ u, (R u).height = h := fun u => (hR.height_eq u 0).trans hstart.height_eq.symm
  obtain ⟨σ, τ, φ, ψ, -, -, hφ, -⟩ := hstart.symm
  -- the part in the box, on the whole line
  set D : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun u i t =>
    (R u).arc (σ.symm i) (φ (σ.symm i) (t / π)) - (R 0).arc (σ.symm i) (φ (σ.symm i) (t / π))
    with hD
  have hγR : ∀ i, ∀ t ∈ Icc 0 π, γ i t = (R 0).arc (σ.symm i) (φ (σ.symm i) (t / π)) := by
    intro i t ht
    obtain ⟨-, -, -, he⟩ := hφ (σ.symm i)
    rw [← he (t / π) ⟨div_nonneg ht.1 Real.pi_pos.le, (div_le_one Real.pi_pos).2 ht.2⟩,
      Equiv.apply_symm_apply, hN.tangle_arc, mul_div_cancel₀ t Real.pi_ne_zero]
  have hDc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => D q.1 i q.2 := by
    intro i
    have hφc : ContDiff ℝ ∞ fun q : ℝ × ℝ => φ (σ.symm i) (q.2 / π) :=
      (hφ (σ.symm i)).1.contDiff.comp (contDiff_snd.div_const π)
    exact ((hR.2.2.1 (σ.symm i)).comp (contDiff_fst.prodMk hφc)).sub
      (((R 0).arc_contDiff (σ.symm i)).comp hφc)
  obtain ⟨σ₀, hσ₀, hσπ, hσD⟩ : ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ < π ∧
      ∀ u i t, t ≤ σ₀ ∨ π - σ₀ ≤ t → D u i t = 0 := by
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), s < π ∧ ∀ i,
        φ (σ.symm i) (s / π) < ε ∧ 1 - ε < φ (σ.symm i) ((π - s) / π) := by
      refine (eventually_lt_nhds Real.pi_pos).and (eventually_all.2 fun i => ?_)
      obtain ⟨hd, h0, h1, -⟩ := hφ (σ.symm i)
      exact ((hd.contDiff.continuous.comp (continuous_id.div_const π)).continuousAt
          |>.eventually_lt_const (by simpa [h0] using hε)).and
        ((hd.contDiff.continuous.comp ((continuous_const.sub continuous_id).div_const π))
          |>.continuousAt.eventually_const_lt
            (by simp [h1]; linarith))
    obtain ⟨s, ⟨hs, hsi⟩, hs0⟩ :=
      ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
    refine ⟨s, hs0, hs, fun u i t ht => sub_eq_zero.2 (hrig u (σ.symm i) _ ?_)⟩
    have hm := (hφ (σ.symm i)).1.strictMono.monotone
    rcases ht with ht | ht
    · exact Or.inl ((hm (div_le_div_of_nonneg_right ht Real.pi_pos.le)).trans (hsi i).1.le)
    · exact Or.inr ((hsi i).2.le.trans (hm (div_le_div_of_nonneg_right ht Real.pi_pos.le)))
  -- the family
  choose Γ hΓc hΓp hΓe using fun i => exists_contDiff_periodic Real.two_pi_pos
    (f := fun q : ℝ × ℝ => γ i q.2 + D q.1 i q.2)
    (((hP.isLink.contDiff i).comp contDiff_snd).add (hDc i)) hσ₀ (fun u t ht => by
      rw [abs_lt] at ht
      show γ i (t + 2 * π) + D u i (t + 2 * π) = γ i t + D u i t
      rw [hσD u i (t + 2 * π) (Or.inr (by linarith [Real.pi_pos])), hσD u i t (Or.inl ht.2.le),
        hP.isLink.periodic i t])
  set Γc : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun u i t => Γ i (u, t) with hΓc'
  have hleft : ∀ u i, ∀ t ∈ Icc 0 π,
      Γc u i t = (R u).arc (σ.symm i) (φ (σ.symm i) (t / π)) := fun u i t ht => by
    show Γ i (u, t) = _
    rw [hΓe i u t ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩, hγR i t ht]
    simp [hD]
  have hright : ∀ u i, ∀ t ∈ Icc π (2 * π), Γc u i t = γ i t := fun u i t ht => by
    show Γ i (u, t) = _
    rw [hΓe i u t ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩,
      hσD u i t (Or.inr (by linarith [ht.1]))]
    exact add_zero _
  have hlines : ∀ u i t, (|t| ≤ σ₀ ∨ |t - π| ≤ σ₀) → Γc u i t = γ i t := by
    intro u i t ht
    show Γ i (u, t) = _
    rcases ht with ht | ht <;> rw [abs_le] at ht
    · by_cases h0 : 0 ≤ t
      · rw [hΓe i u t ⟨h0, by linarith [Real.pi_pos]⟩, hσD u i t (Or.inl ht.2)]
        exact add_zero _
      · rw [← hΓp i u t, hΓe i u _ ⟨by linarith [Real.pi_pos], by linarith [not_le.1 h0]⟩,
          hσD u i _ (Or.inr (by linarith [Real.pi_pos])), hP.isLink.periodic i t]
        exact add_zero _
    · rw [hΓe i u t ⟨by linarith, by linarith⟩, hσD u i t (Or.inr (by linarith))]
      exact add_zero _
  have hfam : ∀ u, IsClosurePicture p h (Γc u) (fun _ => 0) (fun _ => π) := by
    intro u
    have hmem : ∀ i, ∀ t ∈ Icc 0 π, φ (σ.symm i) (t / π) ∈ Icc (0 : ℝ) 1 := fun i t ht =>
      (hφ (σ.symm i)).1.mem_Icc (hφ _).2.1 (hφ _).2.2.1
        ⟨div_nonneg ht.1 Real.pi_pos.le, (div_le_one Real.pi_pos).2 ht.2⟩
    have hin : ∀ i, ∀ t ∈ Ioo 0 π, Γc u i t ∈ TangleB.openBox 1 h := fun i t ht => by
      rw [hleft u i t (Ioo_subset_Icc_self ht), ← hw u, ← hh u]
      exact (R u).arc_mem_openBox _ _ ((hφ (σ.symm i)).1.mem_Ioo (hφ _).2.1 (hφ _).2.2.1
        ⟨div_pos ht.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 ht.2⟩)
    have hend₀ : ∀ i, Γc u i 0 = (p i, 0, h) := fun i => by
      rw [hlines u i 0 (Or.inl (by simp [hσ₀.le]))]
      exact hP.top i
    have hend₁ : ∀ i, Γc u i π = (p i, 0, 0) := fun i => by
      rw [hlines u i π (Or.inr (by simp [hσ₀.le]))]
      exact hP.bottom i
    have hc : ∀ i, ContDiff ℝ ∞ (Γc u i) := fun i =>
      (hΓc i).comp (contDiff_const.prodMk contDiff_id)
    refine ⟨isLinkCurves_of_halves (h := h) hc (fun i => hΓp i u) (fun i t ht => ?_)
      (fun i t ht => ?_) (fun i j s hs t ht he => ?_) (fun i j s hs t ht he => ?_)
      (fun i t ht => ?_) (fun i t ht => ?_), hP.height_pos, hP.inj, hP.mem,
      fun _ => Real.pi_pos, fun _ => by linarith [Real.pi_pos], hend₀, hend₁, hin,
      fun i t ht => ?_⟩
    · obtain ⟨hd, -, -, -⟩ := hφ (σ.symm i)
      have hD' := (((R u).arc_contDiff (σ.symm i)).differentiable (by simp) _).hasDerivAt.scomp t
        ((hd.hasDerivAt (t / π)).comp t ((hasDerivAt_id' t).div_const π))
      rw [deriv_eq_of_eqOn_Icc Real.pi_pos ht ((hc i).differentiable (by simp) t)
        hD'.differentiableAt (hleft u i)]
      exact hD'.deriv.trans_ne (smul_ne_zero
        (mul_ne_zero (hd.deriv_pos _).ne' (div_ne_zero one_ne_zero Real.pi_ne_zero))
        ((R u).arc_deriv_ne_zero _ _ (hmem i t ht)))
    · rw [deriv_eq_of_eqOn_Icc (by linarith [Real.pi_pos]) (Ioo_subset_Icc_self ht)
        ((hc i).differentiable (by simp) t) ((hP.isLink.contDiff i).differentiable (by simp) t)
        (hright u i)]
      exact hP.isLink.deriv_ne i t
    · rw [hleft u i s hs, hleft u j t ht] at he
      obtain ⟨hij, hst⟩ := (R u).arc_injective _ _ _ (hmem i s hs) _ (hmem j t ht) he
      obtain rfl := σ.symm.injective hij
      exact ⟨rfl, (div_left_inj' Real.pi_ne_zero).1 ((hφ (σ.symm i)).1.strictMono.injective hst)⟩
    · rw [hright u i s (Ioo_subset_Icc_self hs), hright u j t (Ioo_subset_Icc_self ht)] at he
      exact hP.eq_of_eq ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
        ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩ he
    · rcases ht.1.eq_or_lt with rfl | h0
      · rw [hend₀]
        exact ⟨Ioo_subset_Icc_self (hP.mem i), ⟨hP.height_pos.le, le_rfl⟩, one_pos⟩
      rcases ht.2.eq_or_lt with rfl | h1
      · rw [hend₁]
        exact ⟨Ioo_subset_Icc_self (hP.mem i), ⟨le_rfl, hP.height_pos.le⟩, one_pos⟩
      obtain ⟨g1, g2, -, g4, g5, g6⟩ := hin i t ⟨h0, h1⟩
      exact ⟨⟨g1.le, g2.le⟩, ⟨g5.le, g6.le⟩, g4⟩
    · rw [hright u i t (Ioo_subset_Icc_self ht)]
      exact Or.inl (hP.outside i t ⟨ht.1, by linarith [ht.2]⟩).2
    · rw [hright u i t ⟨ht.1.le, by linarith [ht.2]⟩]
      exact hP.outside i t ht
  have h00 : Γc 0 = γ := by
    funext i t
    have he : EqOn (Γc 0 i) (γ i) (Icc 0 (2 * π)) := fun s hs => by
      show Γ i (0, s) = _
      rw [hΓe i 0 s hs]
      simp [hD]
    obtain ⟨r, hr, hrt⟩ := ((show Periodic (Γc 0 i) (2 * π) from hΓp i 0).sub
      (hP.isLink.periodic i)).exists_mem_Ico Real.two_pi_pos t 0
    simp only [Pi.sub_apply] at hrt
    rw [he ⟨hr.1, by linarith [hr.2]⟩, sub_self] at hrt
    exact sub_eq_zero.1 hrt
  have hiso := (IsClosurePicture.isotopic_of_family hΓc fun u _ => hfam u).2
  rw [h00] at hiso
  -- the change of parameter
  have hP' := hN'.picture
  obtain ⟨σ', τ', φ', ψ', -, -, hφ', -⟩ := hend
  have hθex : ∀ i, ∃ θ : ℝ → ℝ, TangleB.IsIncrDiffeo θ ∧ θ 0 = 0 ∧ θ 1 = 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, hN'.picture.tangle.arc i s = (hfam 1).tangle.arc i (θ s) := by
    intro i
    refine TangleB.exists_isIncrDiffeo_of_image_subset ((hfam 1).tangle.arc_contDiff i)
      (hN'.picture.tangle.arc_contDiff i)
      (fun s hs t ht he => ((hfam 1).tangle.arc_injective i i s hs t ht he).2)
      (fun s hs t ht he => (hN'.picture.tangle.arc_injective i i s hs t ht he).2)
      ((hfam 1).tangle.arc_deriv_ne_zero i) (hN'.picture.tangle.arc_deriv_ne_zero i) ?_
      ((hP'.tangle_arc_zero i).trans ((hfam 1).tangle_arc_zero i).symm)
      ((hP'.tangle_arc_one i).trans ((hfam 1).tangle_arc_one i).symm)
    obtain ⟨hd', h0', h1', he'⟩ := hφ' (σ.symm i)
    obtain ⟨hd, h0, h1, -⟩ := hφ (σ.symm i)
    have hi : σ' (σ.symm i) = i := by
      refine hP.inj ?_
      have e1 := he' 0 m0
      rw [h0', hP'.tangle_arc_zero] at e1
      have e2 := hleft 1 i 0 ⟨le_rfl, Real.pi_pos.le⟩
      rw [zero_div, h0, ← e1, (hfam 1).top i] at e2
      exact congrArg Prod.fst e2.symm
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨invFun (φ (σ.symm i)) (φ' (σ.symm i) s), hd.invFun.mem_Icc ?_ ?_
      (hd'.mem_Icc h0' h1' hs), ?_⟩
    · rw [← h0, hd.invFun_apply, h0]
    · rw [← h1, hd.invFun_apply, h1]
    have hx := hd.invFun.mem_Icc (by rw [← h0, hd.invFun_apply, h0])
      (by rw [← h1, hd.invFun_apply, h1]) (hd'.mem_Icc h0' h1' hs)
    rw [IsClosurePicture.tangle_arc, hleft 1 i _ ((hfam 1).time_mem_Icc i hx)]
    simp only [IsClosurePicture.time, zero_add, sub_zero, mul_div_assoc]
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, hd.apply_invFun, ← he' s hs, hi]
  choose θ hθ hθ0 hθ1 hθe using hθex
  set δ₁ := min (min σ₀ δ) δ' with hδ₁
  have hδ₁p : 0 < δ₁ := lt_min (lt_min hσ₀ hN.delta_pos) hN'.delta_pos
  have hline₁ : ∀ i t, |t| ≤ δ₁ → Γc 1 i t = (p i, 0, h - t) := fun i t ht => by
    rw [hlines 1 i t (Or.inl (ht.trans ((min_le_left _ _).trans (min_le_left _ _))))]
    exact hN.top_line i t (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hline₂ : ∀ i t, |t - π| ≤ δ₁ → Γc 1 i t = (p i, 0, π - t) := fun i t ht => by
    rw [hlines 1 i t (Or.inr (ht.trans ((min_le_left _ _).trans (min_le_left _ _))))]
    exact hN.bottom_line i t (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨e, he0, heπ, he⟩ : ∃ e : ℝ, 0 < e ∧ e < π ∧ ∀ i, ∀ t,
      (t ∈ Ioo 0 e ∨ t ∈ Ioo (π - e) π) → π * θ i (t / π) = t := by
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), x < π ∧ x < δ₁ ∧ ∀ i,
        π * θ i (x / π) < δ₁ ∧ π - δ₁ < π * θ i ((π - x) / π) := by
      refine (eventually_lt_nhds Real.pi_pos).and ((eventually_lt_nhds hδ₁p).and
        (eventually_all.2 fun i => ?_))
      exact ((continuous_const.mul ((hθ i).contDiff.continuous.comp
          (continuous_id.div_const π))).continuousAt.eventually_lt_const
          (by simpa [hθ0] using hδ₁p)).and
        ((continuous_const.mul ((hθ i).contDiff.continuous.comp
          ((continuous_const.sub continuous_id).div_const π))).continuousAt.eventually_const_lt
          (by simp [hθ1]; linarith))
    obtain ⟨e, ⟨he1, he2, he3⟩, he0⟩ :=
      ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
    refine ⟨e, he0, he1, fun i t ht => ?_⟩
    have hst : t / π ∈ Icc (0 : ℝ) 1 := by
      rcases ht with ht | ht <;> exact ⟨div_nonneg (by linarith [ht.1]) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (by linarith [ht.2])⟩
    have hm := (hθ i).strictMono.monotone
    have hin := (hθ i).mem_Icc (hθ0 i) (hθ1 i) hst
    have e1 := hθe i (t / π) hst
    rw [hN'.tangle_arc, mul_div_cancel₀ t Real.pi_ne_zero, IsClosurePicture.tangle_arc] at e1
    simp only [IsClosurePicture.time, zero_add, sub_zero] at e1
    rcases ht with ht | ht
    · have h2 : π * θ i (t / π) ≤ π * θ i (e / π) := mul_le_mul_of_nonneg_left
        (hm (div_le_div_of_nonneg_right ht.2.le Real.pi_pos.le)) Real.pi_pos.le
      have h3 := he3 i
      rw [hN'.top_line i t (by rw [abs_of_pos ht.1]; linarith [min_le_right (min σ₀ δ) δ', ht.2]),
        hline₁ i _ (by
          rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hin.1)]; linarith)] at e1
      linarith [congrArg (fun q => q.2.2) e1]
    · have h2 : π * θ i ((π - e) / π) ≤ π * θ i (t / π) := mul_le_mul_of_nonneg_left
        (hm (div_le_div_of_nonneg_right ht.1.le Real.pi_pos.le)) Real.pi_pos.le
      have h3 := he3 i
      rw [hN'.bottom_line i t (by
          rw [abs_sub_comm, abs_of_pos (by linarith [ht.2])]
          linarith [min_le_right (min σ₀ δ) δ', ht.1]),
        hline₂ i _ (by
          rw [abs_sub_comm, abs_of_nonneg (by nlinarith [hin.2, Real.pi_pos])]; linarith)] at e1
      linarith [congrArg (fun q => q.2.2) e1]
  set f : Fin n → ℝ → ℝ := fun i t => if t ∈ Ioo 0 π then π * θ i (t / π) else t with hf
  have hfid : ∀ i t, t < e ∨ π - e < t → f i t = t := by
    intro i t ht
    simp only [hf]
    split_ifs with hm
    · exact he i t (ht.imp (fun h' => ⟨hm.1, h'⟩) fun h' => ⟨h', hm.2⟩)
    · rfl
  have hfd : ∀ i t, ContDiffAt ℝ ∞ (f i) t ∧ 0 < deriv (f i) t := by
    intro i t
    by_cases hm : t ∈ Ioo 0 π
    · have hev : f i =ᶠ[𝓝 t] fun x => π * θ i (x / π) := by
        filter_upwards [isOpen_Ioo.mem_nhds hm] with x hx
        simp only [hf, if_pos hx]
      have hd : HasDerivAt (fun x => π * θ i (x / π)) (π * (deriv (θ i) (t / π) * (1 / π))) t :=
        (((hθ i).hasDerivAt (t / π)).comp t ((hasDerivAt_id' t).div_const π)).const_mul π
      refine ⟨((contDiff_const.mul ((hθ i).contDiff.comp
        (contDiff_id.div_const π))).contDiffAt).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.deriv_eq, hd.deriv]
      have := (hθ i).deriv_pos (t / π)
      positivity
    · have hev : f i =ᶠ[𝓝 t] fun x => x := by
        rcases le_or_gt t 0 with h' | h'
        · filter_upwards [eventually_lt_nhds (h'.trans_lt he0)] with x hx
          exact hfid i x (Or.inl hx)
        · have : π ≤ t := not_lt.1 fun hlt => hm ⟨h', hlt⟩
          filter_upwards [eventually_gt_nhds (show π - e < t by linarith)] with x hx
          exact hfid i x (Or.inr hx)
      exact ⟨contDiffAt_id.congr_of_eventuallyEq hev, by rw [hev.deriv_eq]; simp⟩
  choose χ hχs hχd hχp hχe using fun i => exists_periodic_param
    (contDiff_iff_contDiffAt.2 fun t => (hfd i t).1) (fun t _ => (hfd i t).2) he0 fun t ht => by
      rw [abs_lt] at ht
      rw [hfid i _ (Or.inr (by linarith [Real.pi_pos])), hfid i t (Or.inl ht.2)]
  have hχline : ∀ i t, |t| < e ∨ |t - π| < e → χ i t = t := by
    intro i t ht
    rcases ht with ht | ht <;> rw [abs_lt] at ht
    · by_cases h0 : 0 ≤ t
      · rw [hχe i ⟨h0, by linarith [Real.pi_pos]⟩, hfid i t (Or.inl ht.2)]
      · have e1 := hχp i t
        rw [hχe i (x := t + 2 * π) ⟨by linarith [Real.pi_pos], by linarith [not_le.1 h0]⟩,
          hfid i _ (Or.inr (by linarith [Real.pi_pos]))] at e1
        linarith
    · rw [hχe i ⟨by linarith, by linarith⟩, hfid i t (Or.inr (by linarith))]
  have hη' := (hfam 1).isLink.exists_reparam hχs hχd hχp
  have hlinkη : IsLinkCurves fun i t => Γc 1 i (χ i t) := let ⟨_, h', _⟩ := hη'; h'
  have hpart : ∀ i, EqOn (fun t => Γc 1 i (χ i t)) (γ' i) (Icc 0 π) := by
    intro i t ht
    show Γc 1 i (χ i t) = _
    rw [hχe i ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩]
    simp only [hf]
    split_ifs with hm
    · have e1 := hθe i (t / π) ⟨div_nonneg ht.1 Real.pi_pos.le, (div_le_one Real.pi_pos).2 ht.2⟩
      rw [hN'.tangle_arc, mul_div_cancel₀ t Real.pi_ne_zero] at e1
      rw [e1, IsClosurePicture.tangle_arc]
      simp [IsClosurePicture.time]
    · rcases ht.1.eq_or_lt with rfl | h0
      · exact ((hfam 1).top i).trans (hP'.top i).symm
      · obtain rfl : t = π := le_antisymm ht.2 (not_lt.1 fun hlt => hm ⟨h0, hlt⟩)
        exact ((hfam 1).bottom i).trans (hP'.bottom i).symm
  refine ⟨fun i t => Γc 1 i (χ i t), min δ₁ (e / 2), ⟨⟨hlinkη, hP.height_pos, hP.inj, hP.mem,
    fun _ => Real.pi_pos, fun _ => by linarith [Real.pi_pos],
    fun i => (hpart i ⟨le_rfl, Real.pi_pos.le⟩).trans (hP'.top i),
    fun i => (hpart i ⟨Real.pi_pos.le, le_rfl⟩).trans (hP'.bottom i),
    fun i t ht => (congrArg (· ∈ TangleB.openBox 1 h) (hpart i (Ioo_subset_Icc_self ht))).mpr
      (hP'.inside i t ht), fun i t ht => ?_⟩,
    lt_min hδ₁p (half_pos he0), fun i t ht => ?_, fun i t ht => ?_⟩, hiso.trans hη', hpart⟩
  · have hmem : t ∈ Icc 0 (2 * π) := ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    show (Γc 1 i (χ i t)).2.1 = 0 ∧ _
    rw [hχe i hmem]
    simp only [hf]
    rw [if_neg fun hm => absurd ht.1 hm.2.le.not_gt]
    exact (hfam 1).outside i t ht
  · show Γc 1 i (χ i t) = _
    rw [hχline i t (Or.inl ((ht.trans (min_le_right _ _)).trans_lt (by linarith)))]
    exact hline₁ i t (ht.trans (min_le_left _ _))
  · show Γc 1 i (χ i t) = _
    rw [hχline i t (Or.inr ((ht.trans (min_le_right _ _)).trans_lt (by linarith)))]
    exact hline₂ i t (ht.trans (min_le_left _ _))

end Aarhus.Closure

end
