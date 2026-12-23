import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Minimal.Level
import Canon.Other.Proofs.Lemmas.Analysis.SemicircleBump
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SegmentPush
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.TubeMove
import Canon.Other.Proofs.Lemmas.Manifold.EmbeddingNearCompact

/-!
# A minimal nonseparating sphere has no half disc on the core leading off it

An embedded half disc whose diameter is an arc of the core with an end on a minimal sphere has
points of the sphere arbitrarily close outside its semicircle: otherwise the arc would be pushed
over the half disc to just beyond it, and the sphere would meet the core less often.

## Main results

* `Canon.SpherePair.SphereLevel.IsMinimal.exists_near_semicircle`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.SpherePair

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane times the line as space. -/
private def planeLineEquiv : E3 ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X => (⟨X 0, X 1⟩, X 2)
      invFun := fun p => !₂[p.1.re, p.1.im, p.2]
      map_add' := fun X Y => by simp [Complex.ext_iff]
      map_smul' := fun a X => by simp [Complex.ext_iff]
      left_inv := fun X => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp }

private lemma planeLineEquiv_apply (X : E3) : planeLineEquiv X = (⟨X 0, X 1⟩, X 2) := rfl

/-- A map with bijective differentials that is injective on a compact set is, near it, a chart
with smooth inverse. -/
private lemma exists_chart_near {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] {f : E3 → N} {A : Set E3} (hA : IsCompact A)
    {O : Set E3} (hO : IsOpen O) (hAO : A ⊆ O)
    (hd : ∀ x ∈ A, IsLocalDiffeomorphAt 𝓘(ℝ, E3) (𝓡 3) ∞ f x) (hinj : InjOn f A) :
    ∃ e : OpenPartialHomeomorph E3 N, A ⊆ e.source ∧ e.source ⊆ O ∧ (∀ x, e x = f x) ∧
      ContMDiffOn 𝓘(ℝ, E3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, E3) ∞ e.symm e.target := by
  obtain ⟨W, hW, hAW, hWi⟩ := hinj.exists_isOpen_superset hA
    (fun x hx => (hd x hx).contMDiffAt.continuousAt) fun x hx => by
      obtain ⟨Φ, hxΦ, heq⟩ := hd x hx
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, fun a ha b hb h => Φ.toPartialEquiv.injOn ha hb
        (by rwa [← heq ha, ← heq hb])⟩
  set U := {x | IsLocalDiffeomorphAt 𝓘(ℝ, E3) (𝓡 3) ∞ f x}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun x ⟨Φ, hxΦ, heq⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hxΦ) fun y hy => ⟨Φ, hy, heq⟩
  set V := W ∩ O ∩ U
  have hV : IsOpen V := (hW.inter hO).inter hU
  have hVi : InjOn f V := hWi.mono fun x hx => hx.1.1
  have hopen : ∀ s ⊆ V, IsOpen s → IsOpen (f '' s) := fun s hs ho => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, heq⟩ := (hs hx).2
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (ho.inter Φ.open_source) inter_subset_right).mem_nhds
        ⟨x, ⟨hx, hxΦ⟩, (heq hxΦ).symm⟩) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha.1, heq ha.2⟩
  have hcont : ∀ x ∈ V, ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ f x := fun x hx => hx.2.contMDiffAt
  let e : OpenPartialHomeomorph E3 N := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hVi.toPartialEquiv f V)
    (fun x hx => (hcont x hx).continuousAt.continuousWithinAt)
    (fun s hs => by
      show IsOpen (V.domRestrict f '' s)
      rw [show V.domRestrict f '' s = f '' (Subtype.val '' s) from image_comp f Subtype.val s]
      exact hopen _ (Subtype.coe_image_subset _ _) (hV.isOpenMap_subtype_val s hs)) hV
  refine ⟨e, fun x hx => ⟨⟨hAW hx, hAO hx⟩, hd x hx⟩, fun x hx => hx.1.2, fun x => rfl,
    fun x hx => (hcont x hx).contMDiffWithinAt, fun y hy => ?_⟩
  obtain ⟨Φ, hxΦ, heq⟩ := (e.map_target hy).2
  have hy' : y = Φ (e.symm y) := (e.right_inv hy).symm.trans (heq hxΦ)
  refine (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds
    (hy' ▸ Φ.map_source' hxΦ))).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
  have hn : Φ '' (V ∩ Φ.source) ∈ 𝓝 y :=
    ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hV.inter Φ.open_source)
      inter_subset_right).mem_nhds ⟨_, ⟨e.map_target hy, hxΦ⟩, hy'.symm⟩)
  filter_upwards [hn] with z hz
  obtain ⟨a, ⟨haV, haΦ⟩, rfl⟩ := hz
  rw [show Φ.invFun (Φ a) = a from Φ.toPartialEquiv.left_inv haΦ, ← heq haΦ]
  exact e.left_inv haV

/-- An embedded half disc on the new core with an end on a minimal sphere has points of the
sphere arbitrarily close outside its semicircle. -/
theorem SphereLevel.IsMinimal.exists_near_semicircle {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {f₀ : Circle × ℂ → M} {L : SphereLevel f₀}
    (hL : L.IsMinimal) (hf₀ : Continuous f₀) {Φ : ℂ × ℝ → M}
    (hd : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Φ (w, 0))
    (hinj : InjOn Φ (({w : ℂ | 0 ≤ w.im} ∩ closedBall 0 1) ×ˢ {(0 : ℝ)}))
    (hcore : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ 1 → ∀ᶠ p in 𝓝 (w, (0 : ℝ)),
      (Φ p ∈ coreCircle f₀ ↔ p.1.im = 0 ∧ p.2 = 0))
    (hend : Φ (1, 0) ∈ (range fun y => L.collar (y, 0))) :
    ∃ w : ℂ, 0 ≤ w.im ∧ ‖w‖ = 1 ∧
      ∃ᶠ v in 𝓝 w, 0 ≤ v.im ∧ 1 < ‖v‖ ∧ Φ (v, 0) ∈ (range fun y => L.collar (y, 0)) := by
  classical
  by_contra! hcon
  set f : E3 → M := Φ ∘ planeLineEquiv
  set H : Set ℂ := {w : ℂ | 0 ≤ w.im} ∩ closedBall 0 1 with hH
  set A : Set E3 := planeLineEquiv ⁻¹' (H ×ˢ {(0 : ℝ)})
  have hHc : IsCompact H :=
    (isCompact_closedBall 0 1).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have hA : IsCompact A := planeLineEquiv.toHomeomorph.isCompact_preimage.2
    (hHc.prod isCompact_singleton)
  have hmem : ∀ {X : E3}, X ∈ A → 0 ≤ (planeLineEquiv X).1.im ∧ ‖(planeLineEquiv X).1‖ ≤ 1 ∧
      planeLineEquiv X = ((planeLineEquiv X).1, 0) := fun {X} hX =>
    ⟨hX.1.1, mem_closedBall_zero_iff.1 hX.1.2, Prod.ext rfl hX.2⟩
  set O₁ := interior {X : E3 | f X ∈ coreCircle f₀ ↔ X 1 = 0 ∧ X 2 = 0}
  have hAO : A ⊆ O₁ := fun X hX => by
    obtain ⟨h1, h2, h3⟩ := hmem hX
    have h := hcore _ h1 h2
    rw [← h3] at h
    exact mem_interior_iff_mem_nhds.2 ((planeLineEquiv.continuous.continuousAt.eventually h).mono
      fun Y hY => by simpa [f, planeLineEquiv_apply] using hY)
  obtain ⟨e, hAe, heO, hef, he, he'⟩ := exists_chart_near (f := f) hA isOpen_interior hAO
    (fun X hX => by
      obtain ⟨h1, h2, h3⟩ := hmem hX
      have h := hd _ h1 h2
      rw [← h3] at h
      exact (planeLineEquiv.toDiffeomorph.isLocalDiffeomorph X).comp _ _ h)
    (fun X hX Y hY h => planeLineEquiv.injective (hinj hX hY h))
  -- the shell outside the semicircle
  let pt : ℂ → E3 := fun v => planeLineEquiv.symm (v, 0)
  have hpt : Continuous pt := planeLineEquiv.symm.continuous.comp (by fun_prop)
  have hev : ∀ᶠ r : ℝ in 𝓝 0, ∀ w ∈ {w : ℂ | 0 ≤ w.im ∧ ‖w‖ = 1}, 0 ≤ r →
      pt ((1 + r : ℝ) * w) ∈ e.source ∧
        (0 < r → 0 ≤ w.im → ‖w‖ = 1 → f (pt ((1 + r : ℝ) * w)) ∉ (range fun y => L.collar (y, 0)))
            := by
    refine IsCompact.eventually_forall_of_forall_eventually ?_ fun w hw => ?_
    · exact (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_eq continuous_norm continuous_const))
        fun w hw => mem_sphere_zero_iff_norm.2 hw.2
    · have hc : Continuous fun q : ℝ × ℂ => ((1 + q.1 : ℝ) : ℂ) * q.2 := by fun_prop
      have hT : Tendsto (fun q : ℝ × ℂ => ((1 + q.1 : ℝ) : ℂ) * q.2) (𝓝 (0, w)) (𝓝 w) := by
        simpa using hc.tendsto (0, w)
      have hs : ∀ᶠ v in 𝓝 w, pt v ∈ e.source :=
        (e.open_source.preimage hpt).mem_nhds (hAe (by
          simp [A, pt, H, hw.1, hw.2]))
      filter_upwards [hT.eventually hs, hT.eventually (hcon w hw.1 hw.2)] with q hq hq' _
      refine ⟨hq, fun hr h1 h2 hmem' => hq' ?_ ?_ (by simpa [f, pt] using hmem')⟩
      · simp [Complex.mul_im]
        nlinarith
      · rw [norm_mul, Complex.norm_real, h2, Real.norm_of_nonneg (by linarith)]
        linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hshell : ∀ v : ℂ, 0 ≤ v.im → ‖v‖ ≤ 1 + δ / 2 →
      pt v ∈ e.source ∧ (1 < ‖v‖ → f (pt v) ∉ (range fun y => L.collar (y, 0))) := fun v hv hv' =>
          by
    rcases le_or_gt ‖v‖ 1 with h | h
    · exact ⟨hAe (by simp [A, pt, H, hv, h]), fun h' => absurd h' (not_lt.2 h)⟩
    · have h0 : (0 : ℝ) < ‖v‖ := by linarith
      obtain ⟨h1, h2⟩ := hball (y := ‖v‖ - 1) (by
        rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; linarith)
        (((‖v‖⁻¹ : ℝ) : ℂ) * v) ⟨by simp [Complex.mul_im]; positivity, by simp [h0.ne']⟩
        (by linarith)
      have : ((1 + (‖v‖ - 1) : ℝ) : ℂ) * (((‖v‖⁻¹ : ℝ) : ℂ) * v) = v := by
        rw [← mul_assoc, ← Complex.ofReal_mul, add_sub_cancel, mul_inv_cancel₀ h0.ne']
        simp
      rw [this] at h1 h2
      exact ⟨h1, fun _ => h2 (by linarith) (by simp [Complex.mul_im]; positivity)
        (by simp [h0.ne'])⟩
  obtain ⟨b, hb, hb0, hbfar, hbnear⟩ := exists_bump_over_semicircle one_pos hδ 0
  simp only [sub_zero] at hbfar hbnear
  -- the segment and the marks that are not to be moved
  set axisPt : ℝ → E3 := fun t => pt t
  set P : Set E3 := axisPt '' Icc (-(1 + δ / 4)) (1 + δ / 4)
  set F : Finset Circle := L.points.filter fun z =>
    f₀ (z, 0) ∉ f '' (axisPt '' Icc (-1) 1)
  set O : Set E3 := e.source ∩ e ⁻¹' ((fun z => f₀ (z, 0)) '' F)ᶜ
  have hO : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source
    ((F.finite_toSet.image _).isClosed.isOpen_compl)
  set D : E3 → E3 := fun X => b (X 0) • EuclideanSpace.single 1 (1 : ℝ)
  have hD : ContDiff ℝ ∞ D :=
    (hb.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul contDiff_const
  have hmove : ∀ t s : ℝ, axisPt t + s • D (axisPt t) = pt ⟨t, s * b t⟩ := fun t s => by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [axisPt, pt, D, planeLineEquiv]
  have hcoord : ∀ v : ℂ, (pt v) 0 = v.re ∧ (pt v) 1 = v.im ∧ (pt v) 2 = 0 := fun v => by
    simp [pt, planeLineEquiv]
  have hinO : ∀ t s : ℝ, |t| ≤ 1 + δ / 4 → s ∈ Icc (0 : ℝ) 1 →
      pt ⟨t, s * b t⟩ ∈ e.source ∧
        (1 < ‖(⟨t, s * b t⟩ : ℂ)‖ → f (pt ⟨t, s * b t⟩) ∉ (range fun y => L.collar (y, 0))) := fun
            t s ht hs => by
    refine hshell _ (mul_nonneg hs.1 (hb0 t)) ?_
    refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
    rw [Complex.sq_norm, Complex.normSq_mk]
    have h1 : (s * b t) ^ 2 ≤ b t ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs.1 hs.2)
    nlinarith [(hbnear t ht).1]
  obtain ⟨ψ, hψP, hψfix, C, hC, hCO, hψout⟩ := AmbientIsotopy.exists_segmentPush hD
    (fun X s => by simp [D]) (P := P) (O := O) (isCompact_Icc.image (hpt.comp (by fun_prop))) hO
    (by
      rintro _ ⟨t, ht, rfl⟩ s hs
      obtain ⟨h1, h2⟩ := hinO t s (abs_le.2 ht) hs
      rw [hmove]
      refine ⟨h1, fun ⟨z, hz, hzX⟩ => ?_⟩
      obtain ⟨hzm, hzseg⟩ := Finset.mem_filter.1 hz
      have hX : f (pt ⟨t, s * b t⟩) ∈ coreCircle f₀ ∧ f (pt ⟨t, s * b t⟩) ∈ (range fun y =>
          L.collar (y, 0)) := by
        rw [← hef, ← hzX]
        exact ⟨mem_range_self z, (L.tube_mem_middle_iff z 0 (by simp)).2 hzm⟩
      have him : s * b t = 0 := by
        simpa [hcoord] using (((interior_subset (heO h1) :
          pt ⟨t, s * b t⟩ ∈ {X : E3 | f X ∈ coreCircle f₀ ↔ X 1 = 0 ∧ X 2 = 0}) :
            _ ↔ _).1 hX.1).1
      rw [him] at hzX h2 hX
      rcases le_or_gt |t| 1 with h | h
      · exact hzseg ⟨axisPt t, ⟨t, abs_le.1 h, rfl⟩, by rw [← hef]; exact hzX.symm⟩
      · refine h2 ?_ hX.2
        rw [show (⟨t, 0⟩ : ℂ) = (t : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
        exact h)
  let g : E3 ≃ₘ[ℝ] E3 :=
    ⟨⟨ψ.toFun 1, ψ.invFun 1, ψ.left_inv 1, ψ.right_inv 1⟩,
      (ψ.smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
      (ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩
  obtain ⟨G, hG, hGout⟩ := Chartwise.exists_diffeomorph_supported e he he' g hC
    (fun X hX => (hCO hX).1) fun X hX => hψout X hX 1
  have hclosed : IsClosed (e '' C) :=
    (hC.image_of_continuousOn (e.continuousOn.mono fun X hX => (hCO hX).1)).isClosed
  have hle := hL.card_le_of_diffeomorph hf₀ G (Z := F) (Finset.filter_subset _ _)
    (fun z hz => by
      refine eventually_of_mem (hclosed.isOpen_compl.mem_nhds ?_) hGout
      rintro ⟨X, hX, hXz⟩
      exact (hCO hX).2 ⟨z, hz, hXz.symm⟩)
    (fun z hz => by
      by_cases hin : f₀ (z, 0) ∈ e '' C
      · obtain ⟨X, hX, hXz⟩ := hin
        have hXs := (hCO hX).1
        have hax : X 1 = 0 ∧ X 2 = 0 :=
          ((interior_subset (heO hXs) :
            X ∈ {X : E3 | f X ∈ coreCircle f₀ ↔ X 1 = 0 ∧ X 2 = 0}) : _ ↔ _).1
            (by rw [← hef, hXz]; exact mem_range_self z)
        have hXt : X = axisPt (X 0) := by
          refine PiLp.ext fun i => ?_
          fin_cases i <;> simp [axisPt, hcoord, hax]
        rw [← hXz, hG X hXs] at hz
        rcases le_or_gt |X 0| (1 + δ / 4) with h | h
        · exfalso
          have hgX : g X = pt ⟨X 0, 1 * b (X 0)⟩ := by
            rw [← hmove, one_smul, ← hXt]
            exact hψP X (hXt ▸ ⟨X 0, abs_le.1 h, rfl⟩)
          rw [hgX, hef] at hz
          refine (hinO _ 1 h ⟨zero_le_one, le_rfl⟩).2 ?_ hz
          refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
          rw [Complex.sq_norm, Complex.normSq_mk, one_mul]
          nlinarith [(hbnear _ h).2]
        · have hgX : g X = X := hψfix X (by simp [D, hbfar _ h.le]) 1
          rw [hgX, hXz] at hz
          refine Finset.mem_filter.2 ⟨(L.tube_mem_middle_iff z 0 (by simp)).1 hz, ?_⟩
          rintro ⟨_, ⟨t, ht, rfl⟩, htz⟩
          have ht' : axisPt t ∈ e.source := hAe (by
            simp [A, axisPt, pt, H, abs_le.2 ht])
          have := e.injOn ht' hXs (by rw [hef, htz, hXz])
          rw [← this] at h
          simp [axisPt, hcoord] at h
          linarith [abs_le.2 ht]
      · rw [hGout _ hin] at hz
        refine Finset.mem_filter.2 ⟨(L.tube_mem_middle_iff z 0 (by simp)).1 hz, ?_⟩
        rintro ⟨_, ⟨t, ht, rfl⟩, htz⟩
        refine hin ⟨axisPt t, ?_, by rw [hef, htz]⟩
        by_contra hnC
        have h1 := (hψP (axisPt t) ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩).symm.trans
          (hψout _ hnC 1)
        have h2 := (hbnear t (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])).2
        have h3 : b t = 0 := by
          have := congrArg (fun Y : E3 => Y 1) h1
          simpa [D, axisPt, hcoord] using this
        rw [h3] at h2
        have := abs_le.2 ht
        nlinarith [sq_abs t, abs_nonneg t])
  have h10 : f (axisPt 1) = Φ (1, 0) := by simp [f, axisPt, pt]
  obtain ⟨z, hz⟩ : Φ (1, 0) ∈ coreCircle f₀ :=
    (hcore 1 (by simp) (by simp)).self_of_nhds.2 ⟨by simp, rfl⟩
  have hzm : z ∈ L.points := (L.tube_mem_middle_iff z 0 (by simp)).1
    ((show f₀ (z, 0) = Φ (1, 0) from hz) ▸ hend :)
  have : F ⊂ L.points := Finset.filter_ssubset.2 ⟨z, hzm, fun h =>
    h ⟨axisPt 1, ⟨1, by norm_num, rfl⟩, h10.trans hz.symm⟩⟩
  exact absurd hle (not_le.2 (Finset.card_lt_card this))

end Canon.SpherePair

end
