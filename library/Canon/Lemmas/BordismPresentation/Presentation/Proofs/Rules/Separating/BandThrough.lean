/-
The band through the point between the first curve and the second parallel.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedGroup
import Canon.Bridge.Proofs.Surface.DehnLickorish.RadialBand
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.CapPath
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# The band through the point

Let `y` cross the second curve of a chain of full length once and miss the others, and let no
connected set off `y` and the first curve join a point `p` to the third curve.  Then `y` and the
first curve are the parallels of a band through `p`; something off the band is off the chain, and
a path in the band leads from `p` to the first curve off the later curves.

## Main results

* `BordismPresentation.Separating.exists_band_through_point`.
-/

noncomputable section

open Set Function Filter Metric Canon
open scoped Topology Manifold ContDiff

namespace BordismPresentation.Separating

variable {T : ClosedOrientedManifold 2} [ConnectedSpace T.carrier] {n : ℕ}
  {d : ℕ → SimpleClosedCurve (𝓡 2) T.carrier}

omit [ConnectedSpace T.carrier] in
/-- An open set with a point has one off the curves of a chain. -/
theorem exists_mem_notMem_chain {V : Set T.carrier} (hV : IsOpen V) (hne : V.Nonempty) (m : ℕ) :
    ∃ x ∈ V, ∀ i, 1 ≤ i → i ≤ m → x ∉ (d i).range := by
  by_contra hcon
  push Not at hcon
  have h := interior_eq_empty_of_subset_curves (I := 𝓡 2) (K := V)
    (γ := fun i : Fin m => (d (i + 1)).toFun) (s := fun _ => univ) (by simp)
    (fun i t _ => ((d _).contMDiff_toFun.contMDiffAt).of_le (by simp)) fun x hx => by
      obtain ⟨i, h1, h2, t, ht⟩ := hcon x hx
      refine mem_iUnion.2 ⟨⟨i - 1, by omega⟩, t, trivial, ?_⟩
      rw [Nat.sub_add_cancel h1]
      exact ht
  rw [hV.interior_eq] at h
  exact hne.ne_empty h

/-- **The band.** -/
theorem exists_band_through_point (hT : homTwoCard T.carrier = 2 ^ (2 * (n + 1)))
    (hd : IsTransverseChain d (2 * (n + 1))) {y : SimpleClosedCurve (𝓡 2) T.carrier}
    (hyt : y.IsTransverse (d 2)) (hy1 : (y.range ∩ (d 2).range).ncard = 1)
    (hyd : ∀ i, 1 ≤ i → i ≤ 2 * (n + 1) → i ≠ 2 → Disjoint y.range (d i).range) {p : T.carrier}
    (hp : ∀ i, 1 ≤ i → i ≤ 2 * (n + 1) → p ∉ (d i).range) (hpy : p ∉ y.range)
    (hout : 1 ≤ n →
      Disjoint (connectedComponentIn ((d 1).range ∪ y.range)ᶜ p) (d 3).range) :
    ∃ e : ℝ × ℝ → T.carrier, IsAnnularBand (𝓡 2) e ∧ e (0, 0) = p ∧
      (range fun t : ℝ => e (t, 1)) = (d 1).range ∧
      (range fun t : ℝ => e (t, -1)) = y.range ∧
      (∃ q, q ∉ range e ∧ ∀ i, 1 ≤ i → i ≤ 2 * (n + 1) → q ∉ (d i).range) ∧
      ∃ (r : ℝ) (v : Path ((0 : ℝ), (0 : ℝ)) (r, 1)), ∀ t, ∀ j, 2 ≤ j → j ≤ 2 * (n + 1) →
        e (v t) ∉ (d j).range := by
  -- the cut along the first curve, with a band off `y` and the point
  have hpx : p ∉ (d 1).range := hp 1 le_rfl (by omega)
  have hyoff : y.range ⊆ (d 1).rangeᶜ :=
    subset_compl_iff_disjoint_right.2 (hyd 1 le_rfl (by omega) (by omega))
  obtain ⟨b, hb, hb0, hbU⟩ := exists_annularBand_subset T.orientation
    (U := ({p} ∪ y.range)ᶜ) (isClosed_singleton.union y.isCompact_range.isClosed).isOpen_compl
    (γ := d 1) fun z hz h => h.elim (fun h => hpx (h ▸ hz)) fun h => hyoff h hz
  have hbc : ∀ t, b (t, 0) = d 1 t := congrFun (congrArg SimpleClosedCurve.toFun hb0)
  obtain ⟨D, hD⟩ := (d 1).exists_cutAndCap_band hb hbc
  obtain ⟨f, x₀, y₀, hf, hfi, hfS, hxy, hxyne, hx₀, hy₀, hfp, hfd⟩ :=
    exists_disc_about_point hT hd hyt hy1 hyd hp hpy hout D
  have hxC : x₀ ∈ D.centres := hxy ▸ .inl rfl
  -- the small circle about the centre inside, and the chart
  obtain ⟨δ, σ, hσ, hδl, hδi, hδ0, hδband⟩ := D.exists_disc hxC
  set L := Complex.orthonormalBasisOneI.repr with hL
  have hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (f ∘ L) := fun z =>
    (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp (K := 𝓡 2)
      (P := D.surface.carrier) (hf _)
  have himg : ∀ s : Set (EuclideanSpace ℝ (Fin 2)), ∀ s' : Set ℂ, L '' s' = s →
      (f ∘ L) '' s' = f '' s := fun s s' h => by rw [image_comp, h]
  have hgB := himg (ball 0 1) (ball 0 1) (by rw [L.image_ball, map_zero])
  have hgS := himg (sphere 0 1) (sphere 0 1) (by rw [L.image_sphere, map_zero])
  have hgC := himg (closedBall 0 1) (closedBall 0 1) (by rw [L.image_closedBall, map_zero])
  have hbadx : δ 0 ∉ ({D.toFun p, y₀} : Set D.surface.carrier) := by
    rw [hδ0]
    rintro (h | h)
    · exact D.mapsTo_toFun hpx (h ▸ hxC)
    · exact hxyne h
  obtain ⟨φ, r, hr, hφ, hφi, hφS, hφB, hφd, hdis, hφ0⟩ :=
    exists_chart_about_centre hg (hfi.comp L.injective) hδl hδi (hgB.symm ▸ hδ0 ▸ hx₀)
      (toFinite _).isClosed hbadx
  rw [hgS] at hφS
  rw [hgC] at hφB
  set a := (√2)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := inv_lt_one_of_one_lt₀ (by simp [Real.lt_sqrt])
  have ha4 : (1 : ℝ) ≤ 4 * a := by
    have : √2 ≤ 4 := by rw [Real.sqrt_le_left] <;> norm_num
    rw [ha, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨z, hz, hz1⟩ : ∃ z, φ z = D.toFun p ∧ ‖z‖ < 1 := by
    obtain ⟨v, hv, hvp⟩ : D.toFun p ∈ φ '' closedBall 0 1 :=
      hφB ▸ image_mono ball_subset_closedBall hfp
    refine ⟨v, hvp, (mem_closedBall_zero_iff.1 hv).lt_of_ne fun h => ?_⟩
    obtain ⟨w, hw, hwv⟩ : φ v ∈ f '' sphere 0 1 :=
      hφS ▸ mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 h)
    obtain ⟨w', hw', hwv'⟩ := hfp
    exact sphere_disjoint_ball.le_bot ⟨hw, hfi ((hwv.trans hvp).trans hwv'.symm) ▸ hw'⟩
  have hza : a < ‖z‖ := lt_of_not_ge fun h =>
    disjoint_left.1 hdis (.inl rfl) ⟨z, mem_closedBall_zero_iff.2 h, hz⟩
  -- the radii of the centres are off the annulus
  set N := norm '' (φ ⁻¹' {x₀, y₀}) with hN
  have hNf : N.Finite := ((toFinite _).preimage hφi.injOn).image _
  have hNoff : ∀ l ∈ Icc a 1, l ∉ N := by
    rintro l ⟨hal, hl1⟩ ⟨v, hv, rfl⟩
    rcases hv with h | h
    · obtain ⟨w, hw, hwv⟩ := hφ0
      obtain rfl : v = w := hφi ((h.trans hδ0.symm).trans hwv.symm)
      exact (mem_ball_zero_iff.1 hw).not_ge hal
    · exact hy₀ (h ▸ hφB ▸ mem_image_of_mem φ (mem_closedBall_zero_iff.2 hl1))
  obtain ⟨η₁, hη₁, hη₁N⟩ := Metric.isOpen_iff.1 hNf.isClosed.isOpen_compl a
    (hNoff a ⟨le_rfl, ha1.le⟩)
  obtain ⟨η₂, hη₂, hη₂N⟩ := Metric.isOpen_iff.1 hNf.isClosed.isOpen_compl 1
    (hNoff 1 ⟨ha1.le, le_rfl⟩)
  set η := min η₁ η₂
  obtain ⟨e₀, he₀, he₀0, he₀a, he₀1, he₀r⟩ :=
    exists_band_three_circles hφ hφi ha0 (lt_min hη₁ hη₂) ha4 hza hz1
  have he₀off : range e₀ ⊆ D.centresᶜ := fun w hw hwc => by
    obtain ⟨v, ⟨hv1, hv2⟩, rfl⟩ := he₀r hw
    have hl : ‖v‖ ∈ N := ⟨v, show φ v ∈ ({x₀, y₀} : Set _) from hxy ▸ hwc, rfl⟩
    rcases lt_or_ge ‖v‖ a with h | h
    · exact hη₁N (by rw [mem_ball, Real.dist_eq, abs_lt]
                     constructor <;> linarith [min_le_left η₁ η₂]) hl
    · rcases le_or_gt ‖v‖ 1 with h' | h'
      · exact hNoff _ ⟨h, h'⟩ hl
      · exact hη₂N (by rw [mem_ball, Real.dist_eq, abs_lt]
                       constructor <;> linarith [min_le_right η₁ η₂]) hl
  have he₁ := (SimpleClosedCurve.CutAndCap.isAnnularBand_invFun_comp (c := D) he₀ he₀off).flip
  set e₁ := fun w : ℝ × ℝ => (D.invFun ∘ e₀) (w.1, -w.2) with he₁def
  -- moving the parallel of the small circle onto the first curve
  obtain ⟨_, ⟨Φ, -, -, -, rfl, K, -, hKB, hΦK⟩, hmove⟩ :=
    exists_isIsotopicToIdIn_parallel T.orientation hb.isOpen_range hb subset_rfl (σ * r) 0
  have hfix : ∀ w, w ∉ range b → Φ 1 w = w := fun w hw => hΦK 1 w fun h => hw (hKB h)
  have he : IsAnnularBand (𝓡 2) (Φ 1 ∘ e₁) := _root_.Surface.isAnnularBand_comp (Φ 1) he₁
  have hbot : (range fun t : ℝ => (Φ 1 ∘ e₁) (t, -1)) = y.range := by
    rw [show (fun t => (Φ 1 ∘ e₁) (t, -1)) = (Φ 1 ∘ D.invFun) ∘ fun t => e₀ (t, 1) from
        funext fun t => by simp [he₁def], range_comp, he₀1, hφS, hfS, image_comp,
      (D.leftInvOn.mono hyoff).image_image]
    exact (image_congr fun w hw => hfix w fun h => hbU h (.inr hw)).trans (image_id _)
  have htop : (range fun t : ℝ => (Φ 1 ∘ e₁) (t, 1)) = (d 1).range := by
    have hsph : sphere (0 : EuclideanSpace ℝ (Fin 2)) r = range fun t : ℝ => turnPolar (t, r) := by
      refine Subset.antisymm (fun v hv => ⟨(Complex.orthonormalBasisOneI.repr.symm v).arg /
        (2 * Real.pi), ?_⟩) (range_subset_iff.2 fun t => ?_)
      · show turnPolar (_, r) = v
        rw [← mem_sphere_zero_iff_norm.1 hv, turnPolar_arg]
      · rw [mem_sphere_zero_iff_norm, norm_turnPolar, abs_of_pos hr]
    rw [show (fun t => (Φ 1 ∘ e₁) (t, 1)) = (Φ 1 ∘ D.invFun) ∘ fun t => e₀ (t, -1) from
        funext fun t => by simp [he₁def], range_comp, he₀a, hφd, hsph, ← range_comp, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    show Φ 1 (D.invFun (δ (turnPolar (t, r)))) = d 1 t
    rw [← hδband t r hr, hD]
    have hoffd : b (t, σ * r) ∈ (d 1).rangeᶜ := fun ⟨t', ht'⟩ =>
      mul_ne_zero hσ hr.ne' (hb.injective_mod (t', 0) (t, σ * r) ((hbc t').trans ht')).1.symm
    rw [D.leftInvOn hoffd]
    exact (hmove t).trans (hbc t)
  have he0 : (Φ 1 ∘ e₁) (0, 0) = p := by
    show Φ 1 (D.invFun (e₀ (0, -0))) = p
    rw [neg_zero, he₀0, hz, D.leftInvOn hpx, hfix p fun h => hbU h (.inl rfl)]
  -- a point far out
  obtain ⟨s, hs, hsN⟩ := ((Ioi_infinite (1 + η)).sdiff hNf).nonempty
  set O := φ '' {v | 1 + η < ‖v‖}
  have hO : IsOpen O := hφ.isOpenMap _ (isOpen_lt continuous_const continuous_norm)
  set V := (d 1).rangeᶜ ∩ D.toFun ⁻¹' O with hV
  have hVo : IsOpen V := D.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
    (d 1).isCompact_range.isClosed.isOpen_compl hO
  have hnorm : ‖turnPolar (0, s)‖ = s := by
    rw [norm_turnPolar, abs_of_pos]
    linarith [mem_Ioi.1 hs, lt_min hη₁ hη₂]
  have hVne : V.Nonempty := by
    have hc : φ (turnPolar (0, s)) ∈ D.centresᶜ := fun h => hsN
      ⟨_, show φ (turnPolar (0, s)) ∈ ({x₀, y₀} : Set _) from hxy ▸ h, hnorm⟩
    refine ⟨_, D.mapsTo_invFun hc, ?_⟩
    rw [mem_preimage, D.rightInvOn hc]
    exact ⟨_, show 1 + η < ‖turnPolar (0, s)‖ from hnorm.symm ▸ hs, rfl⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hqd⟩ := exists_mem_notMem_chain (d := d)
    ((Φ 1).toHomeomorph.isOpenMap V hVo) (hVne.image (Φ 1)) (2 * (n + 1))
  refine ⟨Φ 1 ∘ e₁, he, he0, htop, hbot, ⟨Φ 1 u, ?_, hqd⟩,
    exists_path_off_chain hd hy1 hyd hp D hf hfi hfS hxy hx₀ hy₀ hfp hfd he he0 htop hbot⟩
  rintro ⟨w, hw⟩
  have h1 : D.invFun (e₀ (w.1, -w.2)) = u := (Φ 1).injective hw
  obtain ⟨v, ⟨-, hv⟩, hve⟩ := he₀r ⟨(w.1, -w.2), rfl⟩
  obtain ⟨v', hv', hve'⟩ := hu.2
  rw [← h1, D.rightInvOn (he₀off ⟨_, rfl⟩), ← hve] at hve'
  exact hv.not_gt (hφi hve' ▸ hv')

end BordismPresentation.Separating
