/-
The two parts of a smooth union meet transversally in the topological sense.
-/
import Canon.Bridge.Proofs.MarkedSkein.Images
import Canon.MarkedSurface.Skein

/-!
# Transversality of unions of smooth diagrams

If a smooth diagram is the union of two diagrams without common directions, then at a common
unmarked point each of the two has one strand, these are independent, and the inverse function
theorem turns them into the two axes; a common marked point is an isolated common point because
germs in different directions are disjoint.

## Main results

* `Canon.MarkedSurface.CurveDiagram.IsUnion.transverse`: the two parts are transverse.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

lemma linearIndependent_or_exists_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {v w : E}
    (hv : v ≠ 0) : LinearIndependent ℝ ![v, w] ∨ ∃ c : ℝ, w = c • v := by
  by_contra h
  push Not at h
  exact h.1 ((LinearIndependent.pair_iff' hv).2 fun c hc => h.2 c hc.symm)

namespace CurveDiagram

variable {D D' : CurveDiagram S}

/-- A strand of a diagram that runs in the points of another has the direction of one of its
strands. -/
lemma exists_smul_of_image_subset {x : S.carrier} {r : Fin D'.numCurves × ℝ}
    (hr : r.2 ∈ innerDomain (D'.isArc r.1)) (hrx : D'.curve r.1 r.2 = x)
    {R : Finset (Fin D.numCurves × ℝ)}
    (hR : ∀ a ∈ R, a.2 ∈ innerDomain (D.isArc a.1) ∧ D.curve a.1 a.2 = x)
    (hrep : ∀ i, ∀ t ∈ paramDomain (D.isArc i), D.curve i t = x →
      ∃ a ∈ R, ∃ k : ℤ, IsShift (D.isArc i) k ∧ a.1 = i ∧ a.2 = t + k)
    (hsub : D'.image ⊆ D.image) :
    ∃ a ∈ R, ∃ c : ℝ, curveVelocityWithin S (D'.isArc r.1) (D'.curve r.1) r.2 =
      c • curveVelocityWithin S (D.isArc a.1) (D.curve a.1) a.2 := by
  by_contra hno
  push Not at hno
  have hU : (chartAt (EuclideanHalfSpace 2) x).source ∈ 𝓝 x :=
    (chartAt (EuclideanHalfSpace 2) x).open_source.mem_nhds (ChartedSpace.mem_chart_source x)
  have hr' : ∀ a ∈ ({r} : Finset (Fin D'.numCurves × ℝ)),
      a.2 ∈ innerDomain (D'.isArc a.1) ∧ D'.curve a.1 a.2 = x := by simp [hr, hrx]
  obtain ⟨ρ₁, hρ₁, h₁⟩ := D.exists_strand_radius hR hU
  obtain ⟨ρ₂, hρ₂, h₂⟩ := D'.exists_strand_radius hr' hU
  set τ : ℝ := min ρ₁ ρ₂ / 2 with hτdef
  have hτ : 0 < τ := half_pos (lt_min hρ₁ hρ₂)
  have hτ₁ : τ < ρ₁ := by linarith [min_le_left ρ₁ ρ₂]
  have hτ₂ : τ < ρ₂ := by linarith [min_le_right ρ₁ ρ₂]
  set g := D'.strandGerm x r
  set v := planeToComplex (curveVelocityWithin S (D'.isArc r.1) (D'.curve r.1) r.2)
  have hv : v ≠ 0 := fun h => D'.isTransverse.2.2.1 r.1 r.2
    (mem_of_mem_nhds (D'.paramDomain_mem_nhds hr)) (planeToComplex.map_eq_zero_iff.1 h)
  have hg : ContDiffOn ℝ 1 g (Icc 0 τ) :=
    contDiffOn_complexCoords_comp (D'.isTransverse.2.1 r.1) (contDiff_const.add contDiff_id)
      fun s hs => h₂ r (Finset.mem_singleton_self r) s
        (by rw [abs_of_nonneg hs.1]; linarith [hs.2])
  have hg0 : g 0 = 0 := by simp [g, strandGerm, hrx]
  have hud := uniqueDiffOn_Icc hτ 0 (left_mem_Icc.2 hτ.le)
  have hgd : derivWithin g (Icc 0 τ) 0 = v :=
    (D'.hasDerivAt_strandGerm hr hrx).hasDerivWithinAt.derivWithin hud
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), StrictMonoOn (fun t => ‖g t‖) (Icc 0 δ) ∧
      ∀ a ∈ R, ∀ σ ∈ ({1, -1} : Finset ℝ), ∀ s ∈ Ioc 0 δ, ∀ t ∈ Ioc 0 δ,
        g s ≠ D.strandGerm x a (σ * t) := by
    refine Eventually.and (eventually_strictMonoOn_norm hτ hg hg0 (hgd ▸ hv))
      ((eventually_all_finset R).2 fun a ha => (eventually_all_finset _).2 fun σ hσ => ?_)
    have hσ1 : |σ| = 1 := by
      rcases Finset.mem_insert.1 hσ with rfl | h
      · exact abs_one
      · rw [Finset.mem_singleton.1 h, abs_neg, abs_one]
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ1
    have hd : derivWithin (fun t => D.strandGerm x a (σ * t)) (Icc 0 τ) 0 =
        σ • planeToComplex (curveVelocityWithin S (D.isArc a.1) (D.curve a.1) a.2) := by
      have h := (D.hasDerivAt_strandGerm (hR a ha).1 (hR a ha).2)
      have h' : HasDerivAt (D.strandGerm x a)
          (planeToComplex (curveVelocityWithin S (D.isArc a.1) (D.curve a.1) a.2)) (σ * 0) := by
        rwa [mul_zero]
      have h'' := h'.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul σ)
      rw [mul_one] at h''
      exact h''.hasDerivWithinAt.derivWithin hud
    refine eventually_ne_germ hτ hg hg0 (hgd ▸ hv)
      (contDiffOn_complexCoords_comp (D.isTransverse.2.1 a.1)
        (contDiff_const.add (contDiff_const.mul contDiff_id)) fun t ht => h₁ a ha _ ?_)
      (by simp [strandGerm, (hR a ha).2]) ?_ fun c hc h => ?_
    · rw [id, abs_mul, hσ1, one_mul, abs_of_nonneg ht.1]
      linarith [ht.2]
    · rw [hd]
      exact smul_ne_zero hσ0 fun h => D.isTransverse.2.2.1 a.1 a.2
        (mem_of_mem_nhds (D.paramDomain_mem_nhds (hR a ha).1)) (planeToComplex.map_eq_zero_iff.1 h)
    · rw [hgd, hd, smul_smul, ← map_smul] at h
      exact hno a ha (c * σ) (planeToComplex.injective h)
  obtain ⟨δ, ⟨⟨hmono, hne⟩, hδτ⟩, hδ⟩ := ((hev.and ((eventually_le_nhds hτ).filter_mono
    nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  have hδ : (0 : ℝ) < δ := hδ
  have hcont : ContinuousAt (fun s => D'.curve r.1 (r.2 + s)) 0 := by
    have h : ContinuousAt (D'.curve r.1) (r.2 + 0) := by
      rw [add_zero]
      exact (D'.isTransverse.continuousOn r.1).continuousAt (D'.paramDomain_mem_nhds hr)
    exact h.comp (f := fun s : ℝ => r.2 + s) (continuous_const.add continuous_id).continuousAt
  have hnear := (hcont.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun s => D'.curve r.1 (r.2 + s)) (𝓝[>] (0 : ℝ)) _).eventually
      (show ∀ᶠ y in 𝓝 (D'.curve r.1 (r.2 + 0)), y ∈ D.image →
          ∃ a ∈ R, ∃ u : ℝ, |u| < δ ∧ y = D.curve a.1 (a.2 + u) by
        rw [add_zero, hrx]; exact D.eventually_exists_strand hrep hδ)
  obtain ⟨s, hs, hsδ⟩ := (hnear.and (Ioo_mem_nhdsGT hδ)).exists
  have hsρ : |s| < ρ₂ := by rw [abs_of_pos hsδ.1]; linarith [hsδ.2]
  obtain ⟨a, ha, u, hu, he⟩ := hs (hsub (mem_iUnion.2
    ⟨r.1, _, (h₂ r (Finset.mem_singleton_self r) s hsρ).1, rfl⟩))
  have he' : g s = D.strandGerm x a u := congrArg (complexCoords x) he
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · refine hne a ha (-1) (by simp) s ⟨hsδ.1, hsδ.2.le⟩ (-u)
      ⟨by linarith, by linarith [neg_le_abs u]⟩ ?_
    rw [he', neg_one_mul, neg_neg]
  · have h := hmono (left_mem_Icc.2 hδ.le) (Ioo_subset_Icc_self hsδ) hsδ.1
    simp [he', hg0, strandGerm, (hR a ha).2] at h
  · exact hne a ha 1 (by simp) s ⟨hsδ.1, hsδ.2.le⟩ u ⟨hu0, by linarith [le_abs_self u]⟩
      (by rw [he', one_mul])

/-- At a strand the multiples of the velocity are directions. -/
lemma smul_velocity_mem_directions {x : S.carrier} {r : Fin D.numCurves × ℝ}
    (hr : r.2 ∈ innerDomain (D.isArc r.1)) (hrx : D.curve r.1 r.2 = x) {c : ℝ} (hc : c ≠ 0) :
    c • curveVelocityWithin S (D.isArc r.1) (D.curve r.1) r.2 ∈ D.directions x := by
  refine ⟨r.1, r.2, mem_of_mem_nhds (D.paramDomain_mem_nhds hr), hrx, c, hc, fun hi => ?_, rfl⟩
  rw [hi] at hr
  exact ⟨fun h => absurd h hr.1.ne', fun h => absurd h hr.2.ne⟩

/-- The velocity at an end, into the arc, is a direction. -/
lemma smul_endVec_mem_directions {x : S.carrier} {a : D.ends} (ha : D.endPoint a = x) {c : ℝ}
    (hc : 0 < c) : c • D.endVec a ∈ D.directions x := by
  refine ⟨a.1.1, endParam a.1.2, ?_, ha, c * (bif a.1.2 then (-1 : ℝ) else 1), ?_,
    fun _ => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [isArc_of_mem_ends a]
    exact endParam_mem_paramDomain _
  · exact mul_ne_zero hc.ne' (by cases a.1.2 <;> simp)
  · cases hb : a.1.2 <;> simp [hb, endParam] at h ⊢
    exact hc
  · cases hb : a.1.2 <;> simp [hb, endParam] at h ⊢
    exact hc
  · rw [isArc_of_mem_ends a, endVec, endVelocity, smul_smul]

/-- The two parts of a union of diagrams meet transversally. -/
theorem IsUnion.transverse {D₁ D₂ : CurveDiagram S} (h : IsUnion D₁ D₂ D) :
    _root_.MarkedSurface.Transverse (S.marked : Set S.carrier) D₁.image D₂.image := by
  obtain ⟨himg, hdisj⟩ := h
  refine ⟨fun x hx hxM => ?_, fun x hx hxM => ?_⟩
  · obtain ⟨R, hcard, -, hR, hrep⟩ := D.exists_representatives hxM
    obtain ⟨R₁, -, -, hR₁, hrep₁⟩ := D₁.exists_representatives hxM
    obtain ⟨R₂, -, -, hR₂, hrep₂⟩ := D₂.exists_representatives hxM
    obtain ⟨a₀, ha₀⟩ : ∃ a, a ∈ R₁ := by
      obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1 hx.1
      obtain ⟨a, ha, -⟩ := hrep₁ i t ht hit
      exact ⟨a, ha⟩
    obtain ⟨b₀, hb₀⟩ : ∃ b, b ∈ R₂ := by
      obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1 hx.2
      obtain ⟨b, hb, -⟩ := hrep₂ i t ht hit
      exact ⟨b, hb⟩
    have hv₁ : ∀ a ∈ R₁, curveVelocityWithin S (D₁.isArc a.1) (D₁.curve a.1) a.2 ≠ 0 :=
      fun a ha => D₁.isTransverse.2.2.1 a.1 a.2
        (mem_of_mem_nhds (D₁.paramDomain_mem_nhds (hR₁ a ha).1))
    have hv₂ : ∀ b ∈ R₂, curveVelocityWithin S (D₂.isArc b.1) (D₂.curve b.1) b.2 ≠ 0 :=
      fun b hb => D₂.isTransverse.2.2.1 b.1 b.2
        (mem_of_mem_nhds (D₂.paramDomain_mem_nhds (hR₂ b hb).1))
    have hcross : ∀ a ∈ R₁, ∀ b ∈ R₂, LinearIndependent ℝ
        ![curveVelocityWithin S (D₁.isArc a.1) (D₁.curve a.1) a.2,
          curveVelocityWithin S (D₂.isArc b.1) (D₂.curve b.1) b.2] := fun a ha b hb => by
      rcases linearIndependent_or_exists_smul (hv₁ a ha)
        (w := curveVelocityWithin S (D₂.isArc b.1) (D₂.curve b.1) b.2) with hl | ⟨c, hc⟩
      · exact hl
      · have hc0 : c ≠ 0 := fun h0 => hv₂ b hb (by rw [hc, h0, zero_smul])
        exact absurd (smul_velocity_mem_directions (hR₂ b hb).1 (hR₂ b hb).2 one_ne_zero)
          (disjoint_left.1 (hdisj x) (by
            rw [one_smul, hc]
            exact smul_velocity_mem_directions (hR₁ a ha).1 (hR₁ a ha).2 hc0))
    -- each part has one strand at `x`
    have hone : ∀ {A B : CurveDiagram S}, A.image ⊆ D.image → B.image ⊆ D.image →
        ∀ {a a' : Fin A.numCurves × ℝ} {b : Fin B.numCurves × ℝ},
        a.2 ∈ innerDomain (A.isArc a.1) → A.curve a.1 a.2 = x →
        a'.2 ∈ innerDomain (A.isArc a'.1) → A.curve a'.1 a'.2 = x →
        b.2 ∈ innerDomain (B.isArc b.1) → B.curve b.1 b.2 = x →
        LinearIndependent ℝ ![curveVelocityWithin S (A.isArc a.1) (A.curve a.1) a.2,
          curveVelocityWithin S (B.isArc b.1) (B.curve b.1) b.2] →
        LinearIndependent ℝ ![curveVelocityWithin S (A.isArc a'.1) (A.curve a'.1) a'.2,
          curveVelocityWithin S (B.isArc b.1) (B.curve b.1) b.2] →
        a'.1 = a.1 ∧ ∃ k : ℤ, a'.2 = a.2 + k := by
      intro A B hA hB a a' b ha hax ha' hax' hb hbx hab hab'
      by_contra hne
      have haa := A.isTransverse.2.2.2.2.2.1 a.1 a'.1 a.2 ha a'.2 ha' (hax.trans hax'.symm)
        fun ⟨h1, h2⟩ => hne ⟨h1.symm, h2⟩
      obtain ⟨p, hp, c, hc⟩ := exists_smul_of_image_subset ha hax hR hrep hA
      obtain ⟨p', hp', c', hc'⟩ := exists_smul_of_image_subset ha' hax' hR hrep hA
      obtain ⟨q, hq, d, hd⟩ := exists_smul_of_image_subset hb hbx hR hrep hB
      have key : ∀ {u w : EuclideanSpace ℝ (Fin 2)}, LinearIndependent ℝ ![u, w] →
          ∀ {z : EuclideanSpace ℝ (Fin 2)} {e e' : ℝ}, u = e • z → w = e' • z → False := by
        intro u w huw z e e' hu hw
        rw [LinearIndependent.pair_iff] at huw
        have h2 := huw e' (-e) (by rw [hu, hw, smul_smul, smul_smul, ← add_smul]; simp [mul_comm])
        have he : e = 0 := by simpa using h2.2
        exact one_ne_zero (huw 1 0 (by simp [hu, he])).1
      rcases eq_or_ne p p' with rfl | hpp
      · exact key haa hc hc'
      · rcases eq_or_ne q p with rfl | hqp
        · exact key hab hc hd
        · rcases eq_or_ne q p' with rfl | hqp'
          · exact key hab' hc' hd
          · exact (Finset.two_lt_card_iff.2 ⟨p, p', q, hp, hp', hq, hpp, hqp.symm,
              hqp'.symm⟩).not_ge hcard
    have hsub₁ : D₁.image ⊆ D.image := himg ▸ subset_union_left
    have hsub₂ : D₂.image ⊆ D.image := himg ▸ subset_union_right
    have hone₁ : ∀ a ∈ R₁, a.1 = a₀.1 ∧ ∃ k : ℤ, a.2 = a₀.2 + k := fun a ha =>
      hone hsub₁ hsub₂ (hR₁ a₀ ha₀).1 (hR₁ a₀ ha₀).2 (hR₁ a ha).1 (hR₁ a ha).2 (hR₂ b₀ hb₀).1
        (hR₂ b₀ hb₀).2 (hcross a₀ ha₀ b₀ hb₀) (hcross a ha b₀ hb₀)
    have hone₂ : ∀ b ∈ R₂, b.1 = b₀.1 ∧ ∃ k : ℤ, b.2 = b₀.2 + k := fun b hb =>
      hone hsub₂ hsub₁ (hR₂ b₀ hb₀).1 (hR₂ b₀ hb₀).2 (hR₂ b hb).1 (hR₂ b hb).2 (hR₁ a₀ ha₀).1
        (hR₁ a₀ ha₀).2 (LinearIndependent.pair_symm_iff.1 (hcross a₀ ha₀ b₀ hb₀))
        (LinearIndependent.pair_symm_iff.1 (hcross a₀ ha₀ b hb))
    have hint : (𝓡∂ 2).IsInteriorPoint x :=
      (hR₁ a₀ ha₀).2 ▸ (D₁.isTransverse.2.2.2.2.1 _ _ (hR₁ a₀ ha₀).1).1
    obtain ⟨e, hxe, he0, hes, he⟩ := exists_planeChart hint
    obtain ⟨ρ₁, hρ₁, h₁⟩ := D₁.exists_strand_radius hR₁ (e.open_source.mem_nhds hxe)
    obtain ⟨ρ₂, hρ₂, h₂⟩ := D₂.exists_strand_radius hR₂ (e.open_source.mem_nhds hxe)
    set ρ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    have hlt₁ : ∀ {s : ℝ}, |s| < ρ → |s| < ρ₁ := fun hs => hs.trans_le (min_le_left _ _)
    have hlt₂ : ∀ {s : ℝ}, |s| < ρ → |s| < ρ₂ := fun hs => hs.trans_le (min_le_right _ _)
    obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨv⟩ := exists_openPartialHomeomorph_cross hρ
      (α := D₁.strandGerm x a₀) (β := D₂.strandGerm x b₀)
      (contDiffOn_complexCoords_comp (D₁.isTransverse.2.1 a₀.1) (contDiff_const.add contDiff_id)
        fun s hs => ⟨(h₁ a₀ ha₀ s (hlt₁ (abs_lt.2 hs))).1, hes (h₁ a₀ ha₀ s (hlt₁ (abs_lt.2
            hs))).2⟩)
      (contDiffOn_complexCoords_comp (D₂.isTransverse.2.1 b₀.1) (contDiff_const.add contDiff_id)
        fun s hs => ⟨(h₂ b₀ hb₀ s (hlt₂ (abs_lt.2 hs))).1, hes (h₂ b₀ hb₀ s (hlt₂ (abs_lt.2
            hs))).2⟩)
      (D₁.hasDerivAt_strandGerm (hR₁ a₀ ha₀).1 (hR₁ a₀ ha₀).2)
      (D₂.hasDerivAt_strandGerm (hR₂ b₀ hb₀).1 (hR₂ b₀ hb₀).2)
      (by simp [strandGerm, (hR₁ a₀ ha₀).2]) (by simp [strandGerm, (hR₂ b₀ hb₀).2])
      (LinearIndependent.pair_iff.2 fun p q h => LinearIndependent.pair_iff.1
        (hcross a₀ ha₀ b₀ hb₀) p q (planeToComplex.injective (by simpa using h)))
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 Ψ.open_source 0 hΨ
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1
      ((D₁.eventually_exists_strand hrep₁ (lt_min hδ hρ)).and
        (D₂.eventually_exists_strand hrep₂ (lt_min hδ hρ)))
    refine ⟨(e.trans Ψ.symm).restrOpen O hOo,
      ⟨⟨hxe, show e x ∈ Ψ.target by rw [he0, ← hΨ0]; exact Ψ.map_source hΨ⟩, hxO⟩, ?_, ?_, ?_⟩
    · show Ψ.symm (e x) = 0
      conv_lhs => rw [he0, ← hΨ0]
      exact Ψ.left_inv hΨ
    all_goals rw [_root_.MarkedSurface.image_inter_source_eq_iff]
    all_goals rintro y ⟨⟨hye, hyt⟩, hyO⟩
    all_goals constructor
    · intro hyD
      obtain ⟨a, ha, s, hs, rfl⟩ := (hO _ hyO).1 hyD
      have hs' : |s| < ρ := hs.trans_le (min_le_right _ _)
      obtain ⟨h1, k, hk⟩ := hone₁ a ha
      show (Ψ.symm (e (D₁.curve a.1 (a.2 + s)))).im = 0
      rw [D₁.curve_add_eq_of_equiv (hR₁ a ha).1 (hR₁ a₀ ha₀).1 h1 hk,
        he _ (h₁ a₀ ha₀ s (hlt₁ hs')).2]
      show (Ψ.symm (D₁.strandGerm x a₀ s)).im = 0
      rw [← (hΨv s).1, Ψ.left_inv (hδs (by simpa using hs.trans_le (min_le_left _ _)))]
      exact Complex.ofReal_im s
    · intro hy0
      set z := Ψ.symm (e y)
      have hzs : z ∈ Ψ.source := Ψ.map_target hyt
      have hz : ((z.re : ℝ) : ℂ) = z :=
        Complex.ext rfl (by simpa using (show z.im = 0 from hy0).symm)
      have hzρ : |z.re| < ρ := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 (hΨs hzs))
      obtain ⟨hm, hm'⟩ := h₁ a₀ ha₀ z.re (hlt₁ hzρ)
      have : e (D₁.curve a₀.1 (a₀.2 + z.re)) = e y := by
        rw [he _ hm']
        show D₁.strandGerm x a₀ z.re = e y
        rw [← (hΨv z.re).1, hz, Ψ.right_inv (show e y ∈ Ψ.target from hyt)]
      exact e.injOn hm' hye this ▸ mem_iUnion.2 ⟨a₀.1, _, hm, rfl⟩
    · intro hyD
      obtain ⟨b, hb, s, hs, rfl⟩ := (hO _ hyO).2 hyD
      have hs' : |s| < ρ := hs.trans_le (min_le_right _ _)
      obtain ⟨h1, k, hk⟩ := hone₂ b hb
      show (Ψ.symm (e (D₂.curve b.1 (b.2 + s)))).re = 0
      rw [D₂.curve_add_eq_of_equiv (hR₂ b hb).1 (hR₂ b₀ hb₀).1 h1 hk,
        he _ (h₂ b₀ hb₀ s (hlt₂ hs')).2]
      show (Ψ.symm (D₂.strandGerm x b₀ s)).re = 0
      rw [← (hΨv s).2, Ψ.left_inv (hδs (by simpa using hs.trans_le (min_le_left _ _)))]
      simp
    · intro hy0
      set z := Ψ.symm (e y)
      have hzs : z ∈ Ψ.source := Ψ.map_target hyt
      have hz : ((z.im : ℝ) : ℂ) * Complex.I = z :=
        Complex.ext (by simpa using (show z.re = 0 from hy0).symm) (by simp)
      have hzρ : |z.im| < ρ := (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 (hΨs hzs))
      obtain ⟨hm, hm'⟩ := h₂ b₀ hb₀ z.im (hlt₂ hzρ)
      have : e (D₂.curve b₀.1 (b₀.2 + z.im)) = e y := by
        rw [he _ hm']
        show D₂.strandGerm x b₀ z.im = e y
        rw [← (hΨv z.im).2, hz, Ψ.right_inv (show e y ∈ Ψ.target from hyt)]
      exact e.injOn hm' hye this ▸ mem_iUnion.2 ⟨b₀.1, _, hm, rfl⟩
  · have hU : (chartAt (EuclideanHalfSpace 2) x).source ∈ 𝓝 x :=
      (chartAt (EuclideanHalfSpace 2) x).open_source.mem_nhds (ChartedSpace.mem_chart_source x)
    obtain ⟨τ₁, hτ₁, ht₁⟩ := D₁.exists_endGerm_radius x hU
    obtain ⟨τ₂, hτ₂, ht₂⟩ := D₂.exists_endGerm_radius x hU
    set τ := min τ₁ τ₂
    have hτ : τ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hτ₁.1 hτ₂.1, (min_le_left _ _).trans hτ₁.2⟩
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (a : D₁.ends) (b : D₂.ends), D₁.endPoint a = x →
        D₂.endPoint b = x → ∀ s ∈ Ioc 0 δ, ∀ t ∈ Ioc 0 δ,
          D₁.endGerm x a s ≠ D₂.endGerm x b t := by
      refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
      by_cases ha : D₁.endPoint a = x
      · by_cases hb : D₂.endPoint b = x
        · refine (eventually_ne_germ hτ.1 ?_ ?_ ?_ ?_ ?_ ?_ fun r hr h => ?_).mono fun δ h _ _ => h
          · exact contDiffOn_complexCoords_comp (D₁.isTransverse.2.1 a.1.1)
              (contDiff_endInto _) fun s hs =>
                ⟨endInto_mem_paramDomain a ⟨hs.1, hs.2.trans hτ.2⟩,
                  ht₁ a ha s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
          · rw [endGerm, endInto_zero, show D₁.curve a.1.1 (endParam a.1.2) = x from ha,
              complexCoords_self]
          · rw [derivWithin_endGerm ha hτ]
            exact fun h => endVec_ne_zero a (planeToComplex.map_eq_zero_iff.1 h)
          · exact contDiffOn_complexCoords_comp (D₂.isTransverse.2.1 b.1.1)
              (contDiff_endInto _) fun s hs =>
                ⟨endInto_mem_paramDomain b ⟨hs.1, hs.2.trans hτ.2⟩,
                  ht₂ b hb s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩⟩
          · rw [endGerm, endInto_zero, show D₂.curve b.1.1 (endParam b.1.2) = x from hb,
              complexCoords_self]
          · rw [derivWithin_endGerm hb hτ]
            exact fun h => endVec_ne_zero b (planeToComplex.map_eq_zero_iff.1 h)
          · rw [derivWithin_endGerm ha hτ, derivWithin_endGerm hb hτ, ← map_smul] at h
            have h1 := smul_endVec_mem_directions ha one_pos
            rw [one_smul, planeToComplex.injective h] at h1
            exact disjoint_left.1 (hdisj x) h1 (smul_endVec_mem_directions hb hr)
        · exact Eventually.of_forall fun _ _ h => absurd h hb
      · exact Eventually.of_forall fun _ h => absurd h ha
    obtain ⟨δ, hne, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
    have hδ : (0 : ℝ) < δ := hδ
    refine ⟨_, (D₁.eventually_exists_end hxM hδ).and (D₂.eventually_exists_end hxM hδ),
      Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hx, ?_⟩)⟩
    · rintro y ⟨⟨hy₁, hy₂⟩, hn₁, hn₂⟩
      obtain ⟨a, ha, s, hs, hsδ, rfl⟩ := hn₁ hy₁
      obtain ⟨b, hb, t, ht, htδ, hst⟩ := hn₂ hy₂
      rcases hs.1.eq_or_lt with rfl | hs0
      · rw [endInto_zero]; exact ha
      rcases ht.1.eq_or_lt with rfl | ht0
      · rw [hst, endInto_zero]; exact hb
      · exact absurd (congrArg (complexCoords x) hst)
          (hne a b ha hb s ⟨hs0, hsδ.le⟩ t ⟨ht0, htδ.le⟩)
    · obtain ⟨h1, h2⟩ := ((D₁.eventually_exists_end hxM hδ).and
        (D₂.eventually_exists_end hxM hδ)).self_of_nhds
      exact ⟨h1, h2⟩

end CurveDiagram

end Canon.MarkedSurface
