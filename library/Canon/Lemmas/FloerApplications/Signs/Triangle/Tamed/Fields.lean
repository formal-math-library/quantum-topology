/-
The coefficient fields of a representative for a tamed family over the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Scaling
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRepField

/-!
# The coefficient fields of a tamed family

Far out at each of the three ends a tamed family read in the frame of a representative is the
lead of the path of that end along the folded representative, so it has a limit there and is
uniformly totally real on the edges.  So it and the potential of a representative for it are
coefficient fields.

## Main results

* `FarFloer.Signs.IsTamedTriangleFamily.exists_end_leads`: the leads at the ends.
* `FarFloer.Signs.IsTamedTriangleFamily.isTriangleField`: the coefficient fields.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap endMap_apply)
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerCoordinate cornerRep
  cornerDerivative IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Along a representative read through a map the lead of a path that the family agrees with
there is the family read in the frame. -/
theorem lead_reparam_eq {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {ι : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}
    (h : K (stripPoint (ι q)) = J q.1) :
    lead (reparam r ι) J q = ContactIndependence.frameStructure r K (ι q) := by
  show (r.coframe (ι q)).comp ((GLUB.flatPath J q.1 (r.map (ι q))).comp (r.frame (ι q))) = _
  rw [show GLUB.flatPath J q.1 (r.map (ι q)) = GLUB.flatPath (fun _ => K (stripPoint (ι q))) 0
    (r.map (ι q)) from (congrFun h (r.map (ι q))).symm]
  rfl

private theorem frameStructure_withPotential (r : StripRep d X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (p : ℝ × ℝ) :
    ContactIndependence.frameStructure ((r.map, r.frame, r.coframe, P) : StripRep d X) K p =
      ContactIndependence.frameStructure r K p :=
  rfl

private theorem lead_reparam_cornerRep (r : StripRep d X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (ι : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) :
    lead (reparam (cornerRep r K) ι) J q = lead (reparam r (cornerPoint ∘ ι)) J q :=
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- At an end the lead of a smooth path tends to the path in the limit of the frame. -/
theorem exists_endLimit_lead {Tα Tβ : Set X} {x y z : X} {φ : WhitneyClass Tα Tβ x y}
    {r : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {σ : ℤˣ}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) (he : r.HasEnd z σ) :
    ∃ l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧
      EndLimit (r.frameInChart z) l σ ∧
      EndLimit (lead r J)
        (fun s => Ring.inverse (l s) * GLUB.flatPath J s z * l s) σ := by
  obtain ⟨R, l, hR, hlu, hmap, hl, -⟩ := exists_rep_end hr he
  have hc : EndLimit (fun p => coefficients J z (p.1, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)))
      (fun s => GLUB.flatPath J s z) σ :=
    (hmap.comp (Φ := coefficients J z) (V := univ ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)
      (isOpen_univ.prod (isOpen_extChartAt_target z))
      ((contDiffOn_coefficients hJ.2 z).mono fun a ha => ⟨ha.1.1, ha.2.2⟩)
      fun s _ => ⟨mem_univ _, mem_extChartAt_target z⟩).congr_limit
      fun s _ => (coefficients_self J z s).symm
  refine ⟨l, hlu, hl, (((hl.inverse hlu).mul hc).mul hl).congr (T₀ := R) fun p hp hT => ?_⟩
  exact lead_eq_chart hr hp (hR p hp hT)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}

namespace IsTamedTriangleFamily

/-- **The leads at the ends.**  Beyond some time at each end the family read in the frame is the
lead of the tamed path of that end along the folded representative; at the middle corner the fold
is that of the representative moved to the complex family. -/
theorem exists_end_leads (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ) :
    ∃ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (φl : WhitneyClass Tα Tβ x x)
      (φr : WhitneyClass Tα Tγ v v) (φc : WhitneyClass Tβ Tγ y y) (R : ℝ), 3 ≤ R ∧
      IsTamedPath Tα Tβ Jab ∧ IsTamedPath Tβ Tγ Jbc ∧ IsTamedPath Tα Tγ Jac ∧
      (reparam (scaledTriangleRep r K 0) (leftFold (1 / 4))).IsOver φl ∧
      (reparam (scaledTriangleRep r K 0) (rightFold (1 / 4))).IsOver φr ∧
      (reparam (cornerRep (scaledTriangleRep r K 0) (scaledFamily 0 K)) cornerFold).IsOver φc ∧
      ∀ q ∈ HeegaardFloer.strip,
        (q.2 ≤ -R → lead (reparam (scaledTriangleRep r K 0) (leftFold (1 / 4))) Jab q =
          ContactIndependence.frameStructure r K q) ∧
        (R ≤ q.2 → lead (reparam (scaledTriangleRep r K 0) (rightFold (1 / 4))) Jac q =
          ContactIndependence.frameStructure r K q) ∧
        (q.2 ≤ -R → lead (reparam (cornerRep (scaledTriangleRep r K 0) (scaledFamily 0 K))
            cornerFold) Jbc q = ContactIndependence.frameStructure r K (cornerPoint q)) := by
  obtain ⟨Jab, Jbc, Jac, R, hR, hab, hbc, hac, hs⟩ := hK.exists_endPaths
  have hr₀ := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  obtain ⟨φl, hφl⟩ := exists_isOver_leftFold hr₀ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨φr, hφr⟩ := exists_isOver_rightFold hr₀ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨φc, hφc⟩ := exists_isOver_corner hr₀ (isComplexFamily_scaledFamily_zero K)
  refine ⟨Jab, Jbc, Jac, φl, φr, φc, max R 3, le_max_right _ _, hab, hbc, hac, hφl, hφr, hφc,
    fun q hq => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · have e : leftFold (1 / 4) q = q :=
      (leftFold_eq (by norm_num) (by norm_num) q).1 (Or.inl (by linarith [le_max_right R 3]))
    have h' := (hs q.1 hq.1 q.2 (by linarith [le_max_left R 3])).1
    have k := lead_reparam_eq (r := scaledTriangleRep r K 0) (K := K) (J := Jab)
      (ι := leftFold (1 / 4)) (q := q) (by rw [e]; exact h')
    rw [e] at k
    exact k.trans (frameStructure_withPotential r K _ q)
  · have e : rightFold (1 / 4) q = q :=
      (rightFold_eq (by norm_num) (by norm_num) q).1 (Or.inl (by linarith [le_max_right R 3]))
    have h' := (hs q.1 hq.1 (-q.2) (by linarith [le_max_left R 3])).2.1
    rw [neg_neg] at h'
    have k := lead_reparam_eq (r := scaledTriangleRep r K 0) (K := K) (J := Jac)
      (ι := rightFold (1 / 4)) (q := q) (by rw [e]; exact h')
    rw [e] at k
    exact k.trans (frameStructure_withPotential r K _ q)
  · have e : cornerFold q = q := by
      simp [cornerFold, foldTime_of_le one_pos (show q.2 ≤ -(2 * 1) by linarith [le_max_right R 3])]
    have h' := (hs q.1 hq.1 q.2 (by linarith [le_max_left R 3])).2.2
    have k := lead_reparam_eq (r := scaledTriangleRep r K 0) (K := K) (J := Jbc)
      (ι := cornerPoint ∘ cornerFold) (q := q) (by rw [Function.comp_apply, e]; exact h')
    rw [Function.comp_apply, e] at k
    exact (lead_reparam_cornerRep _ _ Jbc cornerFold q).trans
      (k.trans (frameStructure_withPotential r K _ (cornerPoint q)))

/-- At the three ends the family read in the frame has limits. -/
theorem exists_endLimit_frameStructure (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) :
    (∀ σ : ℤˣ, ∃ a, EndLimit (ContactIndependence.frameStructure r K) a σ) ∧
      ∃ a, EndLimit (ContactIndependence.frameStructure r K ∘ cornerPoint) a (-1) := by
  obtain ⟨Jab, Jbc, Jac, φl, φr, φc, R, -, hab, hbc, hac, hl, hr', hc, he⟩ :=
    hK.exists_end_leads hr
  refine ⟨fun σ => ?_, ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · obtain ⟨l, -, -, h⟩ := exists_endLimit_lead hac.1 hr' hr'.2.2.2.2.2.2
      exact ⟨_, h.congr (T₀ := R) fun p hp hT => ((he p hp).2.1 (by simpa using hT)).symm⟩
    · obtain ⟨l, -, -, h⟩ := exists_endLimit_lead hab.1 hl hl.2.2.2.2.2.1
      exact ⟨_, h.congr (T₀ := R) fun p hp hT =>
        ((he p hp).1 (by simp at hT; linarith)).symm⟩
  · obtain ⟨l, -, -, h⟩ := exists_endLimit_lead hbc.1 hc hc.2.2.2.2.2.1
    exact ⟨_, h.congr (T₀ := R) fun p hp hT => ((he p hp).2.2 (by simp at hT; linarith)).symm⟩

/-- **The edges.**  The family read in the frame is uniformly totally real on the edges. -/
theorem exists_edge_bound {F : FramedTriple (d := d) Tα Tβ Tγ}
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hF : F.ExtendsLocally)
    (hr : IsOverTriangle r K ψ) :
    ∃ k : ℝ, ∀ q ∈ triangleStrip, q.1 = 0 ∨ q.1 = 1 → ∀ w, ‖w‖ ≤ k *
      (‖TorusChart.coordIm d w‖ +
        ‖TorusChart.coordIm d (ContactIndependence.frameStructure r K q w)‖) := by
  set A := ContactIndependence.frameStructure r K
  obtain ⟨Jab, Jbc, Jac, φl, φr, φc, R, hR, hab, hbc, hac, hl, hr', hc, he⟩ :=
    hK.exists_end_leads hr
  obtain ⟨k₁, h₁⟩ := hab.exists_edge_bound_lead hF.1 hl
  obtain ⟨k₂, h₂⟩ := hac.exists_edge_bound_lead hF.2.2 hr'
  obtain ⟨k₃, h₃⟩ := hbc.exists_edge_bound_lead hF.2.1 hc
  obtain ⟨ε, hε, hε2, hearly⟩ := exists_cornerCoordinate_lt R
  set E : Set (ℝ × ℝ) :=
    ({(1 : ℝ)} ×ˢ Icc (-R) R) ∪ ({(0 : ℝ)} ×ˢ (Icc (-R) (-(ε / 2)) ∪ Icc (ε / 2) R))
  have hEc : IsCompact E := (isCompact_singleton.prod isCompact_Icc).union
    (isCompact_singleton.prod (isCompact_Icc.union isCompact_Icc))
  have hEs : ∀ a ∈ E, a ∈ triangleStrip ∧ (a.1 = 0 ∨ a.1 = 1) := by
    rintro ⟨s, t⟩ (⟨hs, -⟩ | ⟨hs, ht⟩) <;> simp only [mem_singleton_iff] at hs <;> subst hs
    · exact ⟨⟨⟨by simp, mem_univ _⟩, fun h =>
        one_ne_zero (congrArg Prod.fst (mem_singleton_iff.1 h))⟩, Or.inr rfl⟩
    · refine ⟨⟨⟨by simp, mem_univ _⟩, fun h => ?_⟩, Or.inl rfl⟩
      have h0 : t = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      rcases ht with ht | ht <;> rw [h0] at ht <;> linarith [ht.1, ht.2]
  obtain ⟨C, hC⟩ := hEc.exists_bound_of_continuousOn
    (f := fun a => Ring.inverse (edgeTest (A a))) fun a ha =>
      (continuousAt_inverse_edgeTest (hK.isUnit_edgeTest hr (hEs a ha).1 (hEs a ha).2))
        |>.comp_continuousWithinAt (f := A)
          (((hK.contDiffOn_frameStructure hr).continuousOn.mono fun b hb => (hEs b hb).1) a ha)
  refine ⟨max C (max k₁ (max k₂ k₃)), fun q hq hqe w => ?_⟩
  set N := ‖TorusChart.coordIm d w‖ + ‖TorusChart.coordIm d (A q w)‖
  have hN : 0 ≤ N := add_nonneg (norm_nonneg _) (norm_nonneg _)
  suffices h : ∃ k' ∈ ({C, k₁, k₂, k₃} : Set ℝ), ‖w‖ ≤ k' * N by
    obtain ⟨k', hk', h⟩ := h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hN)
    rcases hk' with rfl | rfl | rfl | rfl
    exacts [le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)]
  by_cases hE : q ∈ E
  · exact ⟨C, by simp, (norm_le_of_isUnit_edgeTest (hK.isUnit_edgeTest hr hq hqe) w).trans
      (mul_le_mul_of_nonneg_right (hC q hE) hN)⟩
  rcases le_or_gt q.2 (-R) with hm | hm
  · refine ⟨k₁, by simp, ?_⟩
    have := h₁ q hq.1 hqe w
    rwa [(he q hq.1).1 hm] at this
  rcases le_or_gt R q.2 with hp | hp
  · refine ⟨k₂, by simp, ?_⟩
    have := h₂ q hq.1 hqe w
    rwa [(he q hq.1).2.1 hp] at this
  obtain ⟨s, t⟩ := q
  rcases hqe with hs | hs <;> simp only at hs hm hp <;> subst hs
  swap
  · exact absurd (Or.inl ⟨rfl, hm.le, hp.le⟩) hE
  have ht : |t| < ε / 2 := by
    by_contra hcon
    rcases le_abs.1 (not_lt.1 hcon) with h | h
    · exact hE (Or.inr ⟨rfl, Or.inr ⟨h, hp.le⟩⟩)
    · exact hE (Or.inr ⟨rfl, Or.inl ⟨hm.le, by linarith⟩⟩)
  have ht0 : t ≠ 0 := fun h => hq.2 (by simp [h])
  have hn : ‖((0 : ℝ), t)‖ < ε := by
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg t)]
    linarith
  have hcm := cornerCoordinate_mem hq (by norm_num : ((0 : ℝ), t).1 < 1 / 2)
  have hcp := cornerPoint_cornerCoordinate hq (by norm_num : ((0 : ℝ), t).1 < 1 / 2)
  have hlead := (he _ hcm.1).2.2 (by linarith [hearly _ hq hn])
  rw [hcp] at hlead
  refine ⟨k₃, by simp, ?_⟩
  have := h₃ _ hcm.1 (by rw [cornerCoordinate_fst_edge ht0]; split <;> simp) w
  rwa [hlead] at this

/-- **The coefficient fields.** -/
theorem isTriangleField {F : FramedTriple (d := d) Tα Tβ Tγ}
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hF : F.ExtendsLocally)
    (hr : IsOverTriangle r K ψ) :
    IsTriangleField (ContactIndependence.frameStructure r K) r.potential := by
  have hA := hK.contDiffOn_frameStructure hr
  obtain ⟨hs, hc⟩ := hK.exists_endLimit_frameStructure hr
  refine ⟨hA, hr.2.2.2.1, fun p hp w => DFunLike.congr_fun (hK.frameStructure_mul_self hr hp) w,
    hK.exists_edge_bound hF hr, fun σ => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hs σ
    obtain ⟨T, -, -, -, hbA, -⟩ := ha.exists_bounds
    have hend : ∃ z, r.HasEnd z σ := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      exacts [⟨v, hr.2.2.2.2.2.2.1⟩, ⟨x, hr.2.2.2.2.2.1⟩]
    obtain ⟨z, hz⟩ := hend
    obtain ⟨T', hbB⟩ := exists_hasBoundedDerivs_of_hasEnd hz
      (hr.2.2.2.1.mono (endRegion_subset_triangleStrip σ))
    exact ⟨max T T', Transverse.hasBoundedDerivs_mono (le_max_left _ _) hbA,
      Transverse.hasBoundedDerivs_mono (le_max_right _ _) hbB⟩
  · obtain ⟨a, ha⟩ := hc
    obtain ⟨T, -, -, -, hbA, -⟩ := ha.exists_bounds
    have hsub : Orientation.endRegion (-1) 0 ⊆ {q : ℝ × ℝ | q.2 < 0} := fun q hq => by
      simpa using hq.2
    have hcp := contDiffOn_cornerPoint.mono hsub
    have hk := Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_cornerDerivative.mono hsub)
    have hP : ContDiffOn ℝ ∞ (cornerRep r K).potential (Orientation.endRegion (-1) 0) :=
      (((Complex.reCLM.contDiff.comp_contDiffOn hk).smul contDiffOn_const).add
        ((Complex.imCLM.contDiff.comp_contDiffOn hk).smul
          (hA.comp hcp mapsTo_cornerPoint))).clm_comp (hr.2.2.2.1.comp hcp mapsTo_cornerPoint)
    obtain ⟨T', hbB⟩ := exists_hasBoundedDerivs_of_hasEnd hr.2.2.2.2.2.2.2 hP
    exact ⟨max T T', Transverse.hasBoundedDerivs_mono (le_max_left _ _) hbA,
      Transverse.hasBoundedDerivs_mono (le_max_right _ _) hbB⟩

end IsTamedTriangleFamily

end FarFloer.Signs
