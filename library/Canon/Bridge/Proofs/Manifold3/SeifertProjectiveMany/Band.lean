/-
The circle bundle over a band of regular points of the projective plane.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.RegularBand
import Canon.Bridge.Proofs.Manifold3.SeifertProjective.Base
import Canon.Lemmas.Topology.CircleBundleAnnulus

/-!
# The bundle over the band

If the points outside the open disc of radius `r` at the pole are regular, the part of the
manifold over them is a quotient of `S¹ × [-1, 1] × S¹` by `(σ, t, v) ↦ (-σ, -t, J v)`, with `J`
the identity or the inversion.

## Main result

* `Manifold3.SeifertFibration.exists_twisted_band`.
-/

open Set Function Topology
open Canon (RealProjectivePlane)

noncomputable section

namespace Manifold3

/-- Over the band outside a disc of regular complement a Seifert fibration is a twisted bundle. -/
theorem SeifertFibration.exists_twisted_band {M : Type*} [TopologicalSpace M] [T2Space M]
    (S : SeifertFibration M) (h : Quotient S.fibres ≃ₜ RealProjectivePlane) {r : ℝ} (hr : 0 < r)
    (hreg : ∀ b, (∀ v : ℂ, ‖v‖ < r → h b ≠ projectiveDisc v) → b ∈ S.regularPart) :
    ∃ (J : Circle → Circle) (P : (Circle × ℝ) × Circle → M),
      (J = id ∨ J = fun v => v⁻¹) ∧ Continuous P ∧
      (∀ σ t v, P ((-σ, -t), J v) = P ((σ, t), v)) ∧
      (∀ x y : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 → |y.1.2| ≤ 1 → P x = P y →
        y = x ∨ y = ((-x.1.1, -x.1.2), J x.2)) ∧
      (∀ m, (∀ v : ℂ, ‖v‖ < r → h (S.fibreMk m) ≠ projectiveDisc v) →
        ∃ x : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 ∧ P x = m) ∧
      (∀ m, (∀ v : ℂ, ‖v‖ ≤ r → h (S.fibreMk m) ≠ projectiveDisc v) ↔
        ∃ x : (Circle × ℝ) × Circle, |x.1.2| < 1 ∧ P x = m) ∧
      ∀ x : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 →
        ∀ m, S.fibreMk m = S.fibreMk (P x) → ∃ v, P (x.1, v) = m := by
  obtain ⟨w, hwc, hwflip, hwinj, -, hwcov, hwmeet, hwu⟩ := exists_projective_band hr
  let c : ℝ → ℝ := fun t => (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ)
  have hcb : ∀ t, |c t| ≤ 1 := fun t => abs_le.2 (projIcc (-1 : ℝ) 1 _ t).2
  have hcid : ∀ t, |t| ≤ 1 → c t = t := fun t ht => by
    simp only [c, projIcc_of_mem _ (abs_le.1 ht : t ∈ Icc (-1 : ℝ) 1)]
  have hcn : ∀ t, c (-t) = -c t := fun t => by
    simp only [c, coe_projIcc, max_def, min_def]
    split_ifs <;> linarith
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  let f : ℝ × ℝ → Quotient S.fibres := fun b => h.symm (w (Circle.exp (Real.pi * b.1), c b.2))
  have hf : Continuous f := h.symm.continuous.comp
    (hwc.comp ((Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).prodMk
      (hcc.comp continuous_snd)))
  have hπ : ∀ s : ℝ, Circle.exp (Real.pi * (s + 1)) = -Circle.exp (Real.pi * s) := fun s => by
    ext
    simp [mul_add, Circle.exp_add]
  have hper : ∀ s t, f (s + 1, -t) = f (s, t) := fun s t => by
    simp only [f, hπ, hcn, hwflip]
  obtain ⟨J, P, hJ, hPc, hPp, hPJ, hPi, hPs⟩ :=
    exists_twisted_param_involutive (p := S.fibreMk) continuous_neg neg_neg hper fun b => by
      obtain ⟨A, hA, Φ, Ψ, hΨ⟩ := S.exists_isTrivialPullback_nhds (hreg (f b) fun v hv hb => by
        have h1 := (hwmeet (Circle.exp (Real.pi * b.1), c b.2) v (hcb _) hv.le
          ((h.apply_symm_apply _).symm.trans hb)).2
        exact hv.ne h1)
      exact ⟨_, hf.continuousAt.preimage_mem_nhds hA, _, _, hΨ.comp hf⟩
  have hJJ : ∀ v, J (J v) = v := by rcases hJ with rfl | rfl <;> simp
  obtain ⟨e, hec, hee⟩ := exists_descend_annulus
    (P := fun x => P ((2 * x.1.1, x.1.2), x.2)) (hPc.comp (by fun_prop)) fun s t v => by
      show P ((2 * (s + 1), t), v) = P ((2 * s, t), v)
      rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring]
      rw [← neg_neg t, hPJ, hPJ, neg_neg, hJJ]
  have heP : ∀ s t v, e ((Circle.exp (Real.pi * s), t), v) = P ((s, t), v) := fun s t v => by
    have := hee (s / 2) t v
    rwa [show 2 * Real.pi * (s / 2) = Real.pi * s by ring,
      show 2 * (s / 2) = s by ring] at this
  have hsurj : ∀ σ : Circle, ∃ s, Circle.exp (Real.pi * s) = σ := fun σ => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective σ
    exact ⟨x / Real.pi, by field_simp⟩
  have heproj : ∀ x : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 → h (S.fibreMk (e x)) = w x.1 := by
    rintro ⟨⟨σ, t⟩, v⟩ ht
    obtain ⟨s, rfl⟩ := hsurj σ
    rw [heP, hPp]
    simp only [f, h.apply_symm_apply, hcid t ht]
  have hefull : ∀ b : Circle × ℝ, |b.2| ≤ 1 → ∀ m, h (S.fibreMk m) = w b →
      ∃ v, e (b, v) = m := by
    rintro ⟨σ, t⟩ ht m hm
    obtain ⟨s, rfl⟩ := hsurj σ
    obtain ⟨v, hv⟩ := hPs (s, t) m (by
      rw [← h.symm_apply_apply (S.fibreMk m), hm]
      simp only [f, hcid t ht])
    exact ⟨v, (heP s t v).trans hv⟩
  have heinj : ∀ b, Injective fun v => e (b, v) := by
    rintro ⟨σ, t⟩ v v' hv
    obtain ⟨s, rfl⟩ := hsurj σ
    simp only [heP] at hv
    exact hPi _ hv
  have heflip : ∀ σ t v, e ((-σ, -t), J v) = e ((σ, t), v) := fun σ t v => by
    obtain ⟨s, rfl⟩ := hsurj σ
    rw [← hπ, heP, heP, hPJ, hJJ]
  refine ⟨J, e, hJ, hec, heflip, ?_, fun m hm => ?_, fun m => ⟨fun hm => ?_, ?_⟩,
    fun x hx m hm => ?_⟩
  · rintro ⟨b, v⟩ ⟨b', v'⟩ hb hb' hxy
    have h0 := congrArg (fun m => h (S.fibreMk m)) hxy
    rw [heproj _ hb, heproj _ hb'] at h0
    rcases hwinj b b' hb hb' h0 with rfl | rfl
    · exact Or.inl (by rw [heinj _ hxy])
    · right
      rw [← heflip b.1 b.2 v] at hxy
      rw [heinj _ hxy]
  · rcases hwcov (h (S.fibreMk m)) with ⟨b, hb, hbm⟩ | ⟨v, hv, hvm⟩
    · obtain ⟨v, hv⟩ := hefull b hb m hbm.symm
      exact ⟨(b, v), hb, hv⟩
    · rcases hv.lt_or_eq with hv | hv
      · exact absurd hvm.symm (hm v hv)
      · obtain ⟨u, rfl⟩ : ∃ u : Circle, (r : ℂ) * u = v :=
          ⟨⟨v / r, by simp [Submonoid.unitSphere, hv, abs_of_pos hr, div_self hr.ne']⟩,
            mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')⟩
        obtain ⟨v', hv'⟩ := hefull (u, 1) (by simp) m (by rw [← hvm, hwu])
        exact ⟨((u, 1), v'), by simp, hv'⟩
  · rcases hwcov (h (S.fibreMk m)) with ⟨b, hb, hbm⟩ | ⟨v, hv, hvm⟩
    · obtain ⟨v, hv⟩ := hefull b hb m hbm.symm
      refine ⟨(b, v), lt_of_le_of_ne hb fun hb1 => ?_, hv⟩
      have key : ∀ u : Circle, h (S.fibreMk m) ≠ w (u, 1) := fun u hu =>
        hm ((r : ℂ) * u) (by simp [abs_of_pos hr, Circle.norm_coe]) (hu.trans (hwu u).symm)
      rcases (abs_eq zero_le_one).1 hb1 with h1 | h1
      · exact key b.1 (hbm.symm.trans (by rw [← h1]))
      · refine key (-b.1) (hbm.symm.trans ?_)
        rw [← hwflip (-b.1) 1, neg_neg, ← h1]
    · exact absurd hvm.symm (hm v hv)
  · rintro ⟨x, hx, rfl⟩ v hv hxv
    rw [heproj x hx.le] at hxv
    exact hx.ne (hwmeet x.1 v hx.le hv hxv).1
  · exact hefull x.1 hx m (by rw [hm, heproj x hx])

end Manifold3
