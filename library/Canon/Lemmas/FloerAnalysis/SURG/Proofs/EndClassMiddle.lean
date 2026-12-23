/-
The middle family of a step has the classes of the winding family that it translates.
-/
import Canon.Lemmas.FloerAnalysis.SURG.EndClassLabels
import Canon.Lemmas.FloerAnalysis.SURG.EndClassStep
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LabelledShortStep
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.MiddleRanks

/-!
# The middle family of a step and the winding family

The middle family is the graph of a wave in the dipped bands, and after a quarter turn and a
thinning of the bands it is a short step from the winding family.  The surgery labels of lifts on
the planes of the bands agree along triangles with a corner on both families, since the heights
vanish there.  So for all small heights each class has the same rank on the two diagrams.

## Main results

* `FloerAnalysis.Surgery.exists_pos_notMem_band`: thin bands avoid a finite set.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_pos_middle_classes_eq`: the classes.
-/

noncomputable section

open Set Function Filter Module HeegaardFloer Manifold3
open scoped Manifold ContDiff Topology Real TensorProduct

namespace FloerAnalysis.Surgery

open Isotopy (IsBand IsBandFamily IsDiagramFamily withCircles isDiagramFamily_lower wave)

/-- A family of bands is, when thinned, off a finite set that its cores miss. -/
theorem exists_pos_notMem_band {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T1Space S]
    {d : ℕ} {G : Fin d → ℝ × ℝ → S} (hG : ∀ j, IsBand (G j)) {K : Set S} (hK : K.Finite)
    (hcore : ∀ j t, G j (t, 0) ∉ K) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ∀ j t u, |u| < s → G j (t, u) ∉ K := by
  have h : ∀ᶠ u : ℝ in 𝓝 0, ∀ x ∈ (univ : Set (Fin d)) ×ˢ Icc (0 : ℝ) (2 * π),
      G x.1 (x.2, u) ∉ K := by
    refine ((finite_univ.isCompact).prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun x _ => ?_
    have hc : Continuous fun z : Fin d × (ℝ × ℝ) => G z.1 z.2 :=
      continuous_prod_of_discrete_left.2 fun j => (hG j).contMDiff.continuous
    have h1 : Continuous fun z : ℝ × Fin d × ℝ => G z.2.1 (z.2.2, z.1) :=
      hc.comp (g := fun z : Fin d × (ℝ × ℝ) => G z.1 z.2)
        (f := fun z : ℝ × Fin d × ℝ => (z.2.1, z.2.2, z.1)) (by fun_prop)
    exact (h1.continuousAt (x := ((0 : ℝ), x))).preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds (hcore x.1 x.2))
  obtain ⟨s, hs, hh⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨min s 1, ⟨lt_min hs one_pos, min_le_right _ _⟩, fun j t u hu => ?_⟩
  obtain ⟨y, hy, he⟩ := Periodic.exists_mem_Ico₀ (f := fun t => G j (t, u))
    (fun t => (hG j).periodic t u) Real.two_pi_pos t
  rw [show G j (t, u) = G j (y, u) from he]
  exact hh (y := u) (by simpa [Real.dist_eq] using hu.trans_le (min_le_left _ _)) (j, y)
    ⟨trivial, Ico_subset_Icc_self hy⟩

namespace WindingFrame.IsLongitudeBand

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {κ : ℝ} {L : ℝ × ℝ → S} {a b : ℕ}
  {M : Fin d → ℝ × ℝ → ℝ} {Hw : Fin d → ℝ → ℝ} {P : Fin d → ℝ × ℝ → ℝ}

/-- **The middle family has the classes of the winding family.**  Let the dipped bands be a band
family and the angles `π / 2 + k π` on their cores be off the lower circles.  For all small heights
each class of the labels of lifts on the planes of the bands has, at some paths in any generic
sets for any data, one rank on the winding diagram and on that of the middle family. -/
theorem exists_pos_middle_classes_eq (hL : F.IsLongitudeBand κ L) (I : BP.MoveInputs)
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M z J K)
    (hmodels : Isotopy.HasBandModels) (hadm : (F.windingDiagram a b).IsAdmissible) {e ψ c : ℝ}
    (hc : |c| ≤ 1) (hband : IsBandFamily ∅ (F.dippedBand L a b e ψ c))
    (hoff : ∀ (j : Fin d) (k : ℤ),
      F.dippedBand L a b e ψ c j (π / 2 + k * π, 0) ∉ circleSet F.lower)
    (hHw : F.IsWindingLifts a b M Hw) (hP : F.IsWindingBandLifts L a b Hw P) :
    ∃ η₀ ∈ Ioc (0 : ℝ) 1, ∀ η ∈ Ioo 0 η₀,
      ∀ (hγ : IsDiagramFamily (F.windingDiagram a b) (F.graphFamily L a b (F.middleHeight e ψ c η)))
        (hx : CurveFamily.Crosses F.lower (F.graphFamily L a b (F.middleHeight e ψ c η)))
        (A : AnalyticData (F.windingDiagram a b))
        (A' : AnalyticData (withCircles (isDiagramFamily_lower (F.windingDiagram a b)) hγ hx))
        (Q Q' : (ℝ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop),
        A.HoldsForGenericPath Q → A'.HoldsForGenericPath Q' →
        ∃ J J', Q J ∧ Q' J' ∧ ∀ l : ZMod (a + b + 1),
          finrank (ZMod 2) (differentialHomology (levelComponent
            (fun x : (F.windingDiagram a b).Generator =>
              surgeryLabel (a + b + 1) (F.winding a b) Hw x.1)
            (fun x : (F.windingDiagram a b).Generator =>
              surgeryLabel (a + b + 1) (F.winding a b) Hw x.1) {l}
            ((F.windingDiagram a b).hatDifferential J))) =
          finrank (ZMod 2) (differentialHomology (levelComponent
            (fun x : (withCircles (isDiagramFamily_lower (F.windingDiagram a b)) hγ hx).Generator =>
              surgeryLabel (a + b + 1) (F.graphFamily L a b (F.middleHeight e ψ c η))
                (fun j t => P j (t, F.middleHeight e ψ c η j t)) x.1)
            (fun x : (withCircles (isDiagramFamily_lower (F.windingDiagram a b)) hγ hx).Generator =>
              surgeryLabel (a + b + 1) (F.graphFamily L a b (F.middleHeight e ψ c η))
                (fun j t => P j (t, F.middleHeight e ψ c η j t)) x.1) {l}
            ((withCircles (isDiagramFamily_lower (F.windingDiagram a b)) hγ hx).hatDifferential
              J'))) := by
  obtain ⟨Q₀, hQ₀, hwit⟩ := Isotopy.exists_isCircleWitness hadm
  have hK : (range (F.windingDiagram a b).w ∪ Q₀).Finite := (finite_range _).union hQ₀
  have hcore : ∀ j t, F.dippedBand L a b e ψ c j (t, 0) ∉ range (F.windingDiagram a b).w ∪ Q₀ :=
    fun j t hmem => by
      refine disjoint_left.1 hwit.1 hmem (Or.inr (mem_iUnion.2 ⟨j, ?_⟩))
      exact (hL.range_dippedBand_core e ψ c j).subset ⟨t, rfl⟩
  obtain ⟨s, hs, hthin⟩ := exists_pos_notMem_band hband.isBand hK hcore
  refine ⟨s, hs, fun η hη hγ hx A A' Q Q' hQ hQ' => ?_⟩
  have hη1 : |η| < 1 := by rw [abs_of_pos hη.1]; linarith [hη.2, hs.2]
  obtain ⟨hms, hmp, hmb⟩ := F.middleHeight_spec (e := e) (ψ := ψ) hc hη1
  have hm1 : ∀ j t, |F.middleHeight e ψ c η j t| < 1 := fun j t => (hmb j t).2
  have hN : ∀ j, ((F.windingDegree a b j : ℤ) : ZMod (a + b + 1)) = 0 := fun j => by
    simp only [windingDegree]
    split_ifs
    · rw [Int.cast_neg, neg_eq_zero]
      exact_mod_cast ZMod.natCast_self (a + b + 1)
    · exact Int.cast_zero
  have hG : IsBandFamily (range (F.windingDiagram a b).w ∪ Q₀)
      fun j p => F.dippedBand L a b e ψ c j (p.1 + π / 2, s * p.2) :=
    { isBand := fun j => isBand_scale (INV.isBand_shift (hband.isBand j) (π / 2)) hs.1 hs.2
      eq_of_apply_eq := fun i j p q hp hq h => hband.eq_of_apply_eq i j
        (p.1 + π / 2, s * p.2) (q.1 + π / 2, s * q.2) (abs_mul_lt hs.1 hs.2 hp)
        (abs_mul_lt hs.1 hs.2 hq) h
      notMem := fun j p hp => hthin j _ _ (by
        rw [abs_mul, abs_of_pos hs.1]
        exact mul_lt_of_lt_one_right hs.1 hp) }
  refine exists_classes_eq_of_shortStep I htri hmodels hadm hγ hx hQ₀ hwit hG (r := η / s)
    (fun j => ?_) (div_pos hη.1 hs.1) ((div_lt_one hs.1).2 hη.2) (fun j => ?_)
    (fun j t ht => ?_) (fun x y φ _ => hHw.surgeryLabel_eq φ)
    (fun x y φ _ => ?_) (fun p hp x _ y _ ψ' _ => ?_) A A' Q Q' hQ hQ'
  · rw [show range ((F.windingDiagram a b).upper j) = range (F.winding a b j) from rfl,
      ← hL.range_dippedBand_core e ψ c j]
    simp only [mul_zero]
    exact ((Equiv.addRight (π / 2)).surjective.range_comp
      fun t => F.dippedBand L a b e ψ c j (t, 0)).symm
  · refine (hL.range_middle hc hη1 j).trans ?_
    rw [← (Equiv.addRight (π / 2)).surjective.range_comp]
    refine congrArg range (funext fun t => ?_)
    simp only [comp_apply, Equiv.coe_addRight, wave, zero_mul, zero_add, Real.cos_add_pi_div_two]
    rw [← mul_assoc, mul_div_cancel₀ η hs.1.ne']
    ring_nf
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 ht
    simp only [mul_zero]
    rw [← hk, add_comm]
    exact hoff j k
  · exact surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower
      (hL.isCurveFamily_graphFamily hms hmp hm1) (fun i u => F.map_lower i u)
      (hP.isLift_graphFamily hL (fun j => (hms j).continuous) hmp)
      (fun j t => hP.add_two_pi_graph hmp j t) hN φ
  · have hs' : ∀ k, ∃ t : ℝ, F.winding a b k (Circle.exp t) = p k ∧
        F.graphFamily L a b (F.middleHeight e ψ c η) k (Circle.exp t) = p k ∧
        F.middleHeight e ψ c η k t = 0 := fun k => by
      obtain ⟨⟨u, hu⟩, v, hv⟩ := hp k
      obtain ⟨t, rfl⟩ := Circle.exp_surjective v
      obtain ⟨t', rfl⟩ := Circle.exp_surjective u
      have hw' : F.winding a b k (Circle.exp t') = p k := hu
      rw [hL.winding_exp, ← hv, hL.graphFamily_exp hmp] at hw'
      obtain ⟨h0, n, hn⟩ := (hL.isBand_windingBand k).injective (t', 0)
        (t, F.middleHeight e ψ c η k t) (by simp) (hm1 k t) hw'
      simp only at h0
      refine ⟨t, ?_, hv, h0.symm⟩
      rw [← hv, hL.winding_exp, hL.graphFamily_exp hmp, ← h0]
    choose t htb htc ht0 using hs'
    have h := surgeryLabel_eq_add_of_triangleClass (s := t) (m := fun _ => 0) F.isCurveFamily_lower
      (F.isCurveFamily_winding a b) (hL.isCurveFamily_graphFamily hms hmp hm1)
      (fun i u => F.map_lower i u) hHw.isLift
      (hP.isLift_graphFamily hL (fun j => (hms j).continuous) hmp) hHw.add_two_pi
      (fun j u => hP.add_two_pi_graph hmp j u) hN hN (congrArg _ (funext htb))
      (congrArg _ (funext htc))
      (fun k => by rw [ht0, hP.apply_zero]; simp) ψ'
    exact h.trans (by simp)

end WindingFrame.IsLongitudeBand

end FloerAnalysis.Surgery

end
