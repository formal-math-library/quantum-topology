/-
The band through a capped point whose parallels are the images of two curves of the system.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.BandArc
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedGroup
import Canon.Bridge.Proofs.Surface.DehnLickorish.CapsSplit
import Canon.Bridge.Proofs.Surface.DehnLickorish.RadialBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# The band through a capped point between the images of `c 3` and `c 0`

On the surface cut along `c 1` and capped, the images of `c 3` and of `c 0` are the two parallels
of a band whose core runs through one of the two new points and which misses the other one; from
the point an arc in the band reaches the image of `c 3` without meeting the further curves of the
chain.

## Main results

* `Surface.DehnLickorish.exists_band_through_centre`.
-/

noncomputable section

open Set Function Filter Metric Canon
open scoped Topology Manifold ContDiff unitInterval

namespace Surface.DehnLickorish

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {g : ℕ}
  {c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier}

/-- **The band through a cap.** On the surface cut along `c 1` and capped, a band has the core
through one of the centres, misses the other and has the images of `c 3` and `c 0` as parallels;
a path in the plane from the origin to height one is carried off the images of `c 4, …, c (2 g)`. -/
theorem exists_band_through_centre (hg : 2 ≤ g) (hS : homTwoCard S.carrier = 2 ^ (2 * g))
    (hmeet : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, humphriesMeets i j →
      (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1)
    (hdisj : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g, i ≠ j → ¬ humphriesMeets i j →
      Disjoint (c i).range (c j).range) (C : (c 1).CutAndCap) :
    ∃ (e : ℝ × ℝ → C.surface.carrier) (p q : C.surface.carrier),
      IsAnnularBand (𝓡 2) e ∧ C.centres = {p, q} ∧ p ≠ q ∧ e (0, 0) = p ∧ q ∉ range e ∧
      range (fun x => e (x, 1)) = C.toFun '' (c 3).range ∧
      range (fun x => e (x, -1)) = C.toFun '' (c 0).range ∧
      ∃ (r : ℝ) (v : Path ((0 : ℝ), (0 : ℝ)) (r, 1)), ∀ t, ∀ j, 4 ≤ j → j ≤ 2 * g →
        e (v t) ∉ C.toFun '' (c j).range := by
  have hidx : ∀ {i}, i ≤ 2 * g → i ∈ humphriesIndices g := fun {i} hi => by
    rw [humphriesIndices, if_pos hg, Finset.mem_range]; omega
  have hd : ∀ i j, i ≤ 2 * g → j ≤ 2 * g → i ≠ j → ¬ humphriesMeets i j →
      Disjoint (c i).range (c j).range := fun i j hi hj => hdisj i (hidx hi) j (hidx hj)
  have hoff : ∀ i, i ≤ 2 * g → i ≠ 1 → i ≠ 2 → (c i).range ⊆ (c 1).rangeᶜ := fun i hi h1 h2 =>
    subset_compl_iff_disjoint_right.2
      (hd i 1 hi (by omega) h1 (by unfold humphriesMeets; omega))
  have h30 : Disjoint (c 3).range (c 0).range :=
    hd 3 0 (by omega) (by omega) (by omega) (by unfold humphriesMeets; omega)
  by_contra hG
  obtain ⟨δ, hδ, hδr⟩ := C.exists_curve_toFun (c 3) (hoff 3 (by omega) (by omega) (by omega))
  obtain ⟨b, hb, -, hbc, hb₁, hb₀⟩ := (c 3).exists_band_off_two (γ := c 1) (γ' := c 0)
    (subset_compl_iff_disjoint_right.1 (hoff 3 (by omega) (by omega) (by omega))) h30
  have hB := SimpleClosedCurve.CutAndCap.isAnnularBand_toFun_comp (c := C) hb hb₁
  obtain ⟨D, hD⟩ := δ.exists_cutAndCap_band hB fun t => (congrArg C.toFun (hbc t)).trans (hδ t).symm
  obtain ⟨f, p, q, x, y, u, s, hf, hfi, hfS, hpq, hpqne, hxy, hxyne, hxf, hyf, hpf, hqf, hs,
    hlim, hu1, hu3⟩ := exists_disc_split hg hS hmeet hdisj C hδ hb hbc hb₁ D hD
  have hcen : ∀ z ∈ C.centres, ∀ i, i ≤ 2 * g → i ≠ 1 → i ≠ 2 → z ∉ C.toFun '' (c i).range :=
    fun z hz i hi h1 h2 ⟨w, hw, hwz⟩ => C.mapsTo_toFun (hoff i hi h1 h2 hw) (hwz ▸ hz)
  have hp : p ∈ C.centres := hpq ▸ .inl rfl
  have hq : q ∈ C.centres := hpq ▸ .inr rfl
  have hpδ : p ∉ δ.range := hδr ▸ hcen p hp 3 (by omega) (by omega) (by omega)
  have hqδ : q ∉ δ.range := hδr ▸ hcen q hq 3 (by omega) (by omega) (by omega)
  have h0δ : C.toFun '' (c 0).range ⊆ δ.rangeᶜ := by
    rw [hδr, subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty,
      ← C.leftInvOn.injOn.image_inter (hoff 0 (by omega) (by omega) (by omega))
        (hoff 3 (by omega) (by omega) (by omega)), h30.symm.inter_eq, image_empty]
  have hxC : x ∈ D.centres := hxy ▸ .inl rfl
  -- the small circle about the cap inside, and the chart
  obtain ⟨d, ε, hε, hdl, hdi, hd0, hdband⟩ := D.exists_disc hxC
  have hbadx : d 0 ∉ ({D.toFun p, D.toFun q, y} : Set D.surface.carrier) := by
    rw [hd0]
    rintro (h | h | h)
    · exact D.mapsTo_toFun hpδ (h ▸ hxC)
    · exact D.mapsTo_toFun hqδ (h ▸ hxC)
    · exact hxyne h
  obtain ⟨φ, r, hr, hφ, hφi, hφS, hφB, hφd, hdis, hφ0⟩ :=
    exists_chart_about_centre hf hfi hdl hdi (hd0 ▸ hxf) (toFinite _).isClosed hbadx
  set a := (√2)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := inv_lt_one_of_one_lt₀ (by simp [Real.lt_sqrt])
  have ha4 : (1 : ℝ) ≤ 4 * a := by
    have : √2 ≤ 4 := by rw [Real.sqrt_le_left] <;> norm_num
    rw [ha, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hbound : ∀ {z}, z ∈ f '' ball 0 1 → ∃ v, φ v = z ∧ ‖v‖ < 1 := fun {z} hz => by
    obtain ⟨v, hv, rfl⟩ : z ∈ φ '' closedBall 0 1 := hφB ▸ image_mono ball_subset_closedBall hz
    refine ⟨v, rfl, (mem_closedBall_zero_iff.1 hv).lt_of_ne fun h => ?_⟩
    obtain ⟨w, hw, hwv⟩ : φ v ∈ f '' sphere 0 1 :=
      hφS ▸ mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 h)
    obtain ⟨w', hw', hwv'⟩ := hz
    exact sphere_disjoint_ball.le_bot ⟨hw, hfi (hwv.trans hwv'.symm) ▸ hw'⟩
  obtain ⟨z, hz, hz1⟩ := hbound hpf
  have hza : a < ‖z‖ := lt_of_not_ge fun h =>
    disjoint_left.1 hdis (.inl rfl) ⟨z, mem_closedBall_zero_iff.2 h, hz⟩
  -- the radii of the caps and of `q` are off the annulus
  set N := norm '' (φ ⁻¹' {D.toFun q, x, y}) with hN
  have hNc : IsClosed N := (((toFinite _).preimage hφi.injOn).image _).isClosed
  have hNoff : ∀ l ∈ Icc a 1, l ∉ N := by
    rintro l ⟨hal, hl1⟩ ⟨v, hv, rfl⟩
    have hv' : φ v ∈ f '' closedBall 0 1 := hφB ▸ mem_image_of_mem φ (mem_closedBall_zero_iff.2 hl1)
    rcases hv with h | h | h
    · exact hqf (h ▸ hv')
    · obtain ⟨w, hw, hwv⟩ := hφ0
      obtain rfl : v = w := hφi ((h.trans hd0.symm).trans hwv.symm)
      exact (mem_ball_zero_iff.1 hw).not_ge hal
    · exact hyf (h ▸ hv')
  obtain ⟨η₁, hη₁, hη₁N⟩ := Metric.isOpen_iff.1 hNc.isOpen_compl a (hNoff a ⟨le_rfl, ha1.le⟩)
  obtain ⟨η₂, hη₂, hη₂N⟩ := Metric.isOpen_iff.1 hNc.isOpen_compl 1 (hNoff 1 ⟨ha1.le, le_rfl⟩)
  set η := min η₁ η₂
  obtain ⟨e₀, he₀, he₀0, he₀a, he₀1, he₀r⟩ :=
    exists_band_three_circles hφ hφi ha0 (lt_min hη₁ hη₂) ha4 hza hz1
  have he₀N : ∀ v, φ v ∈ range e₀ → φ v ∉ ({D.toFun q, x, y} : Set D.surface.carrier) := by
    intro v hv hbad
    obtain ⟨v', ⟨hv1, hv2⟩, hv'⟩ := he₀r hv
    obtain rfl := hφi hv'
    have hl : ‖v'‖ ∈ N := ⟨v', hbad, rfl⟩
    rcases lt_or_ge ‖v'‖ a with h | h
    · exact hη₁N (by rw [mem_ball, Real.dist_eq, abs_lt]
                     constructor <;> linarith [min_le_left η₁ η₂]) hl
    · rcases le_or_gt ‖v'‖ 1 with h' | h'
      · exact hNoff _ ⟨h, h'⟩ hl
      · exact hη₂N (by rw [mem_ball, Real.dist_eq, abs_lt]
                       constructor <;> linarith [min_le_right η₁ η₂]) hl
  have he₀off : range e₀ ⊆ ({D.disc₁ 0, D.disc₂ 0} : Set D.surface.carrier)ᶜ := fun w hw hwc => by
    obtain ⟨v, -, rfl⟩ := he₀r hw
    exact he₀N v hw (.inr (show φ v ∈ ({x, y} : Set D.surface.carrier) from hxy ▸ hwc))
  have he₁ := (SimpleClosedCurve.CutAndCap.isAnnularBand_invFun_comp (c := D) he₀ he₀off).flip
  set e₁ := fun w : ℝ × ℝ => (D.invFun ∘ e₀) (w.1, -w.2) with he₁def
  -- moving the parallel of the small circle onto the image of `c 3`
  obtain ⟨_, ⟨Φ, -, -, -, rfl, K, -, hKB, hΦK⟩, hmove⟩ :=
    exists_isIsotopicToIdIn_parallel C.surface.orientation hB.isOpen_range hB subset_rfl (ε * r) 0
  have hfix : ∀ w, w ∉ range (C.toFun ∘ b) → Φ 1 w = w := fun w hw =>
    hΦK 1 w fun h => hw (hKB h)
  have hcfix : ∀ w ∈ C.centres, Φ 1 w = w := fun w hw => hfix w fun ⟨t, ht⟩ => by
    subst ht
    exact C.mapsTo_toFun (hb₁ ⟨t, rfl⟩) hw
  have he : IsAnnularBand (𝓡 2) (Φ 1 ∘ e₁) := _root_.Surface.isAnnularBand_comp (Φ 1) he₁
  have hinv : ∀ {A : Set C.surface.carrier}, A ⊆ δ.rangeᶜ → D.invFun '' (D.toFun '' A) = A :=
    fun hA => (D.leftInvOn.mono hA).image_image
  have hbot : range (fun t => (Φ 1 ∘ e₁) (t, -1)) = C.toFun '' (c 0).range := by
    rw [show (fun t => (Φ 1 ∘ e₁) (t, -1)) = (Φ 1 ∘ D.invFun) ∘ fun t => e₀ (t, 1) from
        funext fun t => by simp [he₁def], range_comp, he₀1, hφS, hfS, image_comp, hinv h0δ]
    refine (image_congr fun w hw => hfix w ?_).trans (image_id _)
    rintro ⟨t, rfl⟩
    obtain ⟨w, hw', hww⟩ := hw
    exact hb₀ ⟨t, rfl⟩
      (C.leftInvOn.injOn (hoff 0 (by omega) (by omega) (by omega) hw') (hb₁ ⟨t, rfl⟩) hww ▸ hw')
  have htop : range (fun t => (Φ 1 ∘ e₁) (t, 1)) = C.toFun '' (c 3).range := by
    have hsph : sphere (0 : EuclideanSpace ℝ (Fin 2)) r = range fun t : ℝ => turnPolar (t, r) := by
      refine Subset.antisymm (fun v hv => ⟨(Complex.orthonormalBasisOneI.repr.symm v).arg /
        (2 * Real.pi), ?_⟩) (range_subset_iff.2 fun t => ?_)
      · show turnPolar (_, r) = v
        rw [← mem_sphere_zero_iff_norm.1 hv, turnPolar_arg]
      · rw [mem_sphere_zero_iff_norm, norm_turnPolar, abs_of_pos hr]
    rw [show (fun t => (Φ 1 ∘ e₁) (t, 1)) = (Φ 1 ∘ D.invFun) ∘ fun t => e₀ (t, -1) from
        funext fun t => by simp [he₁def], range_comp, he₀a, hφd, hsph, ← range_comp, ← range_comp,
      ← hδr]
    refine congrArg range (funext fun t => ?_)
    show Φ 1 (D.invFun (d (turnPolar (t, r)))) = δ t
    rw [← hdband t r hr, hD]
    have hoffd : (C.toFun ∘ b) (t, ε * r) ∈ δ.rangeᶜ := fun ⟨t', ht'⟩ => by
      have h := hB.injective_mod (t', 0) (t, ε * r) <| by
        rw [← ht', hδ]
        exact congrArg C.toFun (hbc t')
      exact mul_ne_zero hε hr.ne' h.1.symm
    rw [D.leftInvOn hoffd]
    exact (hmove t).trans ((congrArg C.toFun (hbc t)).trans (hδ t).symm)
  have he0 : (Φ 1 ∘ e₁) (0, 0) = p := by
    show Φ 1 (D.invFun (e₀ (0, -0))) = p
    rw [neg_zero, he₀0, hz, D.leftInvOn hpδ, hcfix p hp]
  refine hG ⟨Φ 1 ∘ e₁, p, q, he, hpq, hpqne, he0, ?_, htop, hbot, ?_⟩
  · rintro ⟨w, hw⟩
    have h1 : D.invFun (e₀ (w.1, -w.2)) = q := (Φ 1).injective (hw.trans (hcfix q hq).symm)
    obtain ⟨v, -, hv⟩ := he₀r ⟨(w.1, -w.2), rfl⟩
    refine he₀N v (hv ▸ mem_range_self _) (.inl ?_)
    rw [hv, ← h1, D.rightInvOn (he₀off ⟨_, rfl⟩)]
  -- the arc of `c 2`
  set γ := fun τ : ℝ => C.toFun (c 2 (u + τ * (s - u))) with hγ
  have hcτ : Continuous fun τ : ℝ => c 2 (u + τ * (s - u)) :=
    (c 2).contMDiff_toFun.continuous.comp
      (continuous_const.add (continuous_id.mul continuous_const))
  obtain ⟨r₀, v, hv⟩ := exists_path_of_arc he (γ := γ)
    (C.contMDiffOn_toFun.continuousOn.comp hcτ.continuousOn fun τ hτ => hu1 τ hτ)
    (by rw [he0]; exact hlim)
    (fun τ hτ h => by
      have h1 := hu1 τ (Ioo_subset_Ioc_self hτ)
      rw [htop, hbot] at h
      rcases h with h | h
      · exact hu3 τ hτ ((C.leftInvOn.injOn.mem_image_iff
          (hoff 3 (by omega) (by omega) (by omega)) h1).1 h)
      · exact disjoint_left.1 (hd 2 0 (by omega) (by omega) (by omega)
          (by unfold humphriesMeets; omega)) ⟨_, rfl⟩ ((C.leftInvOn.injOn.mem_image_iff
            (hoff 0 (by omega) (by omega) (by omega)) h1).1 h))
    (by rw [htop, hγ]; simpa using mem_image_of_mem C.toFun hs)
  refine ⟨r₀, v, fun t j hj hjg h => ?_⟩
  rcases hv t with h' | ⟨τ, hτ, h'⟩
  · exact hcen p hp j hjg (by omega) (by omega) (by rwa [h', he0] at h)
  · rw [h', hγ, C.leftInvOn.injOn.mem_image_iff (hoff j hjg (by omega) (by omega)) (hu1 τ hτ)] at h
    exact disjoint_left.1 (hd 2 j (by omega) hjg (by omega) (by unfold humphriesMeets; omega))
      ⟨_, rfl⟩ h

end Surface.DehnLickorish

end
