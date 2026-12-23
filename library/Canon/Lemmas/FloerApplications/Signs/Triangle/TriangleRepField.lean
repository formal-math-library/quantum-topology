/-
The coefficient fields of a representative along a triangle and the linearised equation.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.REG.EdgeRegularity
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedLinearisation
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleRegularity
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRepEnds

/-!
# The coefficient fields of a representative along a triangle

The structures read in the frame of the representative of a decaying section and its term of order
zero are coefficient fields: they have bounded derivatives at the three ends, and the first leaves
no real vector real on the edges, uniformly, since late at each end the edges repeat a point.  So
a Fredholm derivative of the equation in the sections at such a section realises the operator of
the representative.

## Main results

* `FarFloer.Signs.exists_edge_bound_triangleLead`: the edges.
* `FarFloer.Signs.isTriangleField_triangleRep`: the coefficient fields.
* `FarFloer.Signs.realises_triangleRep`: the realisation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter ContinuousLinearMap MeasureTheory HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap)
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (frameStructure cornerPoint cornerCoordinate cornerRep
  cornerDerivative triangleStrip triangleOperator triangleSections)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The potential of a representative with an end has bounded derivatives there. -/
theorem exists_hasBoundedDerivs_of_hasEnd {r : StripRep d X} {z : X} {σ : ℤˣ} {R : ℝ}
    (h : r.HasEnd z σ) (hP : ContDiffOn ℝ ∞ r.potential (Orientation.endRegion σ R)) :
    ∃ T, HasBoundedDerivs (r.potential ∘ endMap σ) T := by
  obtain ⟨l, l', hll, hl, -, -, -, hpot⟩ := h
  have hl' : ∀ s ∈ Icc (0 : ℝ) 1, l' s = Ring.inverse (l s) := fun s hs =>
    (Ring.inverse_unit (⟨l s, l' s, (hll s hs).1, (hll s hs).2⟩ :
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ)).symm
  have hd : ContDiffOn ℝ ∞ (fun s => (l' s).comp (derivWithin l (Icc 0 1) s)) (Icc 0 1) := by
    refine ContDiffOn.clm_comp (ContDiffOn.congr (fun s hs => ?_) hl')
      ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).1 hl).2
    exact (Units.contDiffAt_ringInverse (⟨l s, l' s, (hll s hs).1, (hll s hs).2⟩ :
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ)).comp_contDiffWithinAt s (hl s hs)
  obtain ⟨T, -, -, -, hb, -⟩ := (endLimit_of_convergesAtEnd hP hd hpot).exists_bounds
  exact ⟨T, hb⟩

/-- The coordinates at the middle corner of a point of the left edge have abscissa one below and
zero above the corner. -/
theorem cornerCoordinate_fst_edge {t : ℝ} (ht : t ≠ 0) :
    (cornerCoordinate (0, t)).1 = if t < 0 then 1 else 0 := by
  have hw : ContactIndependence.halfPlanePoint (0, t) = (Real.exp (-(Real.pi * t)) : ℂ) := by
    rw [ContactIndependence.halfPlanePoint_re_im]
    simp
  rw [show (cornerCoordinate (0, t)).1 = Complex.arg ((1 +
    ContactIndependence.halfPlanePoint (0, t))
      / (1 - ContactIndependence.halfPlanePoint (0, t))) / Real.pi from fst_equivRealProd_log _, hw,
    ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  split_ifs with h
  · rw [Complex.arg_ofReal_of_neg, div_self Real.pi_ne_zero]
    exact div_neg_of_pos_of_neg (by linarith [Real.exp_pos (-(Real.pi * t))])
      (sub_neg.2 (Real.one_lt_exp_iff.2 (by nlinarith [Real.pi_pos])))
  · rw [Complex.arg_ofReal_of_nonneg, zero_div]
    exact (div_pos (by linarith [Real.exp_pos (-(Real.pi * t))]) (sub_pos.2 (Real.exp_lt_one_iff.2
      (by nlinarith [Real.pi_pos, lt_of_le_of_ne (not_lt.1 h) ht.symm])))).le

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Tα Tβ Tγ : Set X} {x y v : X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' r : ℝ}
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
    (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T₀ : ℝ}
  (hKab : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint q) = Jab q.1)
  (hKac : ∀ q ∈ HeegaardFloer.strip, T₀ ≤ q.2 → K (stripPoint q) = Jac q.1)
  (hKbc : ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint (cornerPoint q)) = Jbc q.1)
include hc hab hKab hKac hKbc

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The edges.**  On the edges the leading coefficient leaves no real vector real, uniformly on
real vectors of a closed ball inside the chart. -/
theorem exists_edge_bound_triangleLead (hr : r < ρ) :
    ∃ k : ℝ, ∀ q ∈ triangleStrip, q.1 = 0 ∨ q.1 = 1 → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      w ∈ realVectors d → ∀ v, ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d
        (triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, w) v)‖) := by
  -- far out and deep at the corner
  set T := max (max T₀ (R + 1)) 1
  have hT₀ : T₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTR : R + 1 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT1 : 1 ≤ T := le_max_right _ _
  obtain ⟨δ₁, hδ₁, hdeep⟩ := exists_corner_deep (R + 1)
  obtain ⟨δ₂, hδ₂, -, hearly⟩ := exists_cornerCoordinate_lt (max T₀ 0)
  set δ := min (min δ₁ δ₂) 1
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) one_pos
  set A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun a => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) a.1 (0, a.2)
  set D : Set ((ℝ × ℝ) × (Fin d → ℂ)) := triangleStrip ×ˢ ball 0 ρ
  have hAc : ContinuousOn A D := by
    refine hab.contDiffOn_lead.continuousOn.comp
      (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, ((0 : EuclideanSpace ℝ (Fin 0)), a.2)))
      (by fun_prop) fun a ha => ⟨?_, mem_univ _, ha.2⟩
    rw [puncturedStrip_zero]
    exact ha.1
  have hre : IsClosed (realVectors d) := by
    simp only [realVectors, Set.ofPred_forall]
    exact isClosed_iInter fun k =>
      isClosed_eq (Complex.continuous_im.comp (continuous_apply k)) continuous_const
  set E : Set (ℝ × ℝ) :=
    ({(1 : ℝ)} ×ˢ Icc (-T) T) ∪ ({(0 : ℝ)} ×ˢ (Icc (-T) (-(δ / 2)) ∪ Icc (δ / 2) T))
  have hE : IsCompact E := (isCompact_singleton.prod isCompact_Icc).union
    (isCompact_singleton.prod (isCompact_Icc.union isCompact_Icc))
  have hEs : ∀ a ∈ E, a ∈ triangleStrip ∧ (a.1 = 0 ∨ a.1 = 1) := by
    rintro ⟨s, t⟩ (⟨hs, -⟩ | ⟨hs, ht⟩) <;> simp only [mem_singleton_iff] at hs <;> subst hs
    · exact ⟨⟨⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, fun h =>
        one_ne_zero (congrArg Prod.fst (mem_singleton_iff.1 h))⟩, Or.inr rfl⟩
    · refine ⟨⟨⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, fun h => ?_⟩, Or.inl rfl⟩
      have h0 : t = 0 := congrArg Prod.snd (mem_singleton_iff.1 h)
      rcases ht with ht | ht <;> rw [h0] at ht <;> linarith [ht.1, ht.2]
  have hKc : IsCompact (E ×ˢ (closedBall (0 : Fin d → ℂ) r ∩ realVectors d)) :=
    hE.prod ((isCompact_closedBall 0 r).inter_right hre)
  have hKD : E ×ˢ (closedBall (0 : Fin d → ℂ) r ∩ realVectors d) ⊆ D := fun a ha =>
    ⟨(hEs _ ha.1).1, closedBall_subset_ball hr ha.2.1⟩
  obtain ⟨U, -, hKU, c, -, hb⟩ := exists_isOpen_injective_bound (TorusChart.coordIm d) hAc hKc hKD
    (fun a ha v hv hAv => hab.totallyReal a.1 (puncturedStrip_zero ▸ (hEs _ ha.1).1) (hEs _ ha.1).2
      ((0 : EuclideanSpace ℝ (Fin 0)), a.2) ⟨mem_univ _, closedBall_subset_ball hr ha.2.1⟩ ha.2.2 v
      (fun k => congrFun hv k) fun k => congrFun hAv k)
  refine ⟨c, fun q hq hqe w hw hwr v => ?_⟩
  have hwρ : w ∈ ball (0 : Fin d → ℂ) ρ := closedBall_subset_ball hr hw
  -- the same coefficient at a point of the compact part
  suffices h : ∃ q' ∈ E, A (q, w) = A (q', w) by
    obtain ⟨q', hq', he⟩ := h
    have := hb (q', w) ⟨hKU ⟨hq', hw, hwr⟩, hKD ⟨hq', hw, hwr⟩⟩ v
    rwa [← he] at this
  have hsame : ∀ q' ∈ triangleStrip, EndEquiv (R + 1) q q' →
      K (stripPoint q) = K (stripPoint q') → A (q, w) = A (q', w) := fun q' hq' he hK => by
    obtain ⟨h1, h2, -⟩ := hc.endEquiv_static (by linarith) hq hq' he hwρ
    simp only [A, triangleLead, trianglePoint, ← Orientation.stripPoint_eq_stripMap, hK,
      GLUB.chartA, h1, h2]
    rfl
  obtain ⟨s, t⟩ := q
  have hsm : s ∈ Icc (0 : ℝ) 1 := hq.1.1
  rcases le_or_gt T t with htT | htT
  · have hm : ((s, T) : ℝ × ℝ) ∈ E := by
      rcases hqe with h | h <;> simp only at h <;> subst h
      · exact Or.inr ⟨rfl, Or.inr ⟨by linarith [min_le_right (min δ₁ δ₂) 1], le_rfl⟩⟩
      · exact Or.inl ⟨rfl, by linarith, le_rfl⟩
    exact ⟨_, hm, hsame _ (hEs _ hm).1 (Or.inl ⟨hTR.trans htT, hTR, rfl⟩)
      ((hKac (s, t) hq.1 (hT₀.trans htT)).trans (hKac (s, T) ⟨hsm, mem_univ _⟩ hT₀).symm)⟩
  rcases le_or_gt t (-T) with htT' | htT'
  · have hm : ((s, -T) : ℝ × ℝ) ∈ E := by
      rcases hqe with h | h <;> simp only at h <;> subst h
      · exact Or.inr ⟨rfl, Or.inl ⟨le_rfl, by linarith [min_le_right (min δ₁ δ₂) 1]⟩⟩
      · exact Or.inl ⟨rfl, le_rfl, by linarith⟩
    exact ⟨_, hm, hsame _ (hEs _ hm).1 (Or.inr (Or.inl ⟨by show t ≤ -(R + 1); linarith,
      by show -T ≤ -(R + 1); linarith, rfl⟩))
      ((hKab (s, t) hq.1 (by show t ≤ -T₀; linarith)).trans
        (hKab (s, -T) ⟨hsm, mem_univ _⟩ (by show -T ≤ -T₀; linarith)).symm)⟩
  rcases hqe with h | h <;> simp only at h <;> subst h
  swap
  · exact ⟨((1 : ℝ), t), Or.inl ⟨rfl, htT'.le, htT.le⟩, rfl⟩
  rcases le_or_gt (δ / 2) |t| with habs | habs
  · rcases le_abs.1 habs with h | h
    · exact ⟨((0 : ℝ), t), Or.inr ⟨rfl, Or.inr ⟨h, htT.le⟩⟩, rfl⟩
    · exact ⟨((0 : ℝ), t), Or.inr ⟨rfl, Or.inl ⟨htT'.le, by linarith⟩⟩, rfl⟩
  -- deep at the corner
  have ht0 : t ≠ 0 := fun h => hq.2 (by simp [h])
  have hnear : ∀ a : ℝ, a ≠ 0 → |a| ≤ δ / 2 → (cornerCoord (0, a)).2 ≤ -(R + 1) ∧
      (cornerCoordinate (0, a)).1 = (if a < 0 then 1 else 0) ∧
      (cornerPoint (cornerCoordinate (0, a)) = (0, a)) ∧
      cornerCoordinate (0, a) ∈ HeegaardFloer.strip ∧ (cornerCoordinate (0, a)).2 ≤ -T₀ :=
    fun a ha hle => by
    have hm : ((0 : ℝ), a) ∈ triangleStrip :=
      ⟨⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, fun h => ha (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
    have hn : ‖((0 : ℝ), a)‖ < δ := by
      rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg a)]
      linarith
    refine ⟨(hdeep _ hm (hn.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).le,
      cornerCoordinate_fst_edge ha, cornerPoint_cornerCoordinate hm (by norm_num),
      (cornerCoordinate_mem hm (by norm_num)).1, ?_⟩
    have := hearly _ hm (hn.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    linarith [le_max_left T₀ 0]
  set a := if t < 0 then -(δ / 2) else δ / 2 with ha
  have ha0 : a ≠ 0 ∧ |a| ≤ δ / 2 ∧ (a < 0 ↔ t < 0) := by
    rw [ha]
    split_ifs with h
    · exact ⟨by linarith, by rw [abs_neg, abs_of_pos (half_pos hδ)],
        ⟨fun _ => h, fun _ => by linarith⟩⟩
    · exact ⟨by linarith, by rw [abs_of_pos (half_pos hδ)],
        ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' h⟩⟩
  have hm : ((0 : ℝ), a) ∈ E := by
    refine Or.inr ⟨rfl, ?_⟩
    rw [ha]
    split_ifs with h
    · exact Or.inl ⟨by linarith [min_le_right (min δ₁ δ₂) 1], le_rfl⟩
    · exact Or.inr ⟨le_rfl, by linarith [min_le_right (min δ₁ δ₂) 1]⟩
  obtain ⟨c1, f1, p1, s1, e1⟩ := hnear t ht0 habs.le
  obtain ⟨c2, f2, p2, s2, e2⟩ := hnear a ha0.1 ha0.2.1
  refine ⟨_, hm, hsame _ (hEs _ hm).1 (Or.inr (Or.inr ⟨c1, c2, ?_⟩)) ?_⟩
  · rcases lt_or_gt_of_ne ht0 with h | h
    · rw [cornerCoord_fst_lower h, cornerCoord_fst_lower (ha0.2.2.2 h)]
    · rw [cornerCoord_fst_upper h, cornerCoord_fst_upper (lt_of_le_of_ne
        (not_lt.1 fun h' => (h.trans' (ha0.2.2.1 h')).false) ha0.1.symm)]
  · have k1 := hKbc _ s1 e1
    have k2 := hKbc _ s2 e2
    rw [p1, f1] at k1
    rw [p2, f2] at k2
    rw [k1, k2]
    simp only [ha0.2.2]

variable {f : ℝ × ℝ → Fin d → ℂ} (hJab : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jab)
  (hJbc : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc)
  (hJac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jac) (hf : f ∈ triangleSections d) (hr : r < ρ)
  (hfr : ∀ q ∈ triangleStrip, ‖f q‖ ≤ r)
include hJab hJbc hJac hf hr hfr

/-- **The coefficient fields** of the representative of a decaying section. -/
theorem isTriangleField_triangleRep :
    IsTriangleField (frameStructure (triangleRep Φ K f) K) (triangleRep Φ K f).potential := by
  have hsmall : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f q‖ < ρ := fun q hq => (hfr q hq).trans_lt hr
  obtain ⟨-, hfs, hfe, hfc⟩ := mem_triangleTargets_iff.1 hf.1
  have hlead : ∀ q, frameStructure (triangleRep Φ K f) K q =
      triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, f q) :=
    frameStructure_triangleRep
  have hA : ContDiffOn ℝ ∞ (frameStructure (triangleRep Φ K f) K) triangleStrip := by
    refine (hab.contDiffOn_lead.comp (contDiffOn_id.prodMk ((contDiffOn_const
        (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk hfs))
      fun q hq => ⟨by rw [puncturedStrip_zero]; exact hq, mem_univ _,
        mem_ball_zero_iff.2 (hsmall q hq)⟩).congr
        fun q _ => ?_
    rw [hlead]
    rfl
  have hB := contDiffOn_potential_triangleRep (K := K) hfs hsmall hab
  obtain ⟨k, hk⟩ := exists_edge_bound_triangleLead hc hab hKab hKac hKbc hr
  refine ⟨hA, hB, fun q hq w => ?_, ⟨k, fun q hq he w => ?_⟩, fun σ => ?_, ?_⟩
  · rw [hlead]
    exact hab.sq_lead q (by rw [puncturedStrip_zero]; exact hq)
      ((0 : EuclideanSpace ℝ (Fin 0)), f q)
      ⟨mem_univ _, mem_ball_zero_iff.2 (hsmall q hq)⟩ w
  · rw [hlead]
    refine hk q hq he (f q) (mem_closedBall_zero_iff.2 (hfr q hq)) ?_ w
    rcases he with h | h <;>
      [exact (show q = (0, q.2) from Prod.ext h rfl) ▸ (hf.2 q.2).1;
       exact (show q = (1, q.2) from Prod.ext h rfl) ▸ (hf.2 q.2).2]
  · obtain ⟨J, z, hJ, hKσ, hz⟩ : ∃ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (z : X),
        IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
        (∀ q ∈ HeegaardFloer.strip, T₀ ≤ ((σ : ℤ) : ℝ) * q.2 → K (stripPoint q) = J q.1) ∧
        ∀ p ∈ FloerAnalysis.triangleStrip, R < ((σ : ℤ) : ℝ) * p.2 → Φ (p, 0) = z := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact ⟨Jac, v, hJac, fun q hq h => hKac q hq (by simpa using h),
          fun p hp h => hc.zero_pos p (hc.zero_mem hp) (by simpa using h)⟩
      · exact ⟨Jab, x, hJab, fun q hq h => hKab q hq (by simp at h; linarith),
          fun p hp h => hc.zero_neg p (hc.zero_mem hp) (by simp at h; linarith)⟩
    obtain ⟨hend, a, ha⟩ := ends_triangleRep hc hsmall hJ (hfe σ) hKσ hz
    obtain ⟨T, -, -, -, hbA, -⟩ := ha.exists_bounds
    obtain ⟨T', hbB⟩ := exists_hasBoundedDerivs_of_hasEnd hend
      (hB.mono (endRegion_subset_triangleStrip σ))
    exact ⟨max T T', Transverse.hasBoundedDerivs_mono (le_max_left _ _) hbA,
      Transverse.hasBoundedDerivs_mono (le_max_right _ _) hbB⟩
  · obtain ⟨hend, a, ha⟩ := ends_cornerRep_triangleRep hc hsmall hJbc hfs hfc hKbc
    obtain ⟨T, -, -, -, hbA, -⟩ := ha.exists_bounds
    have hD : ∀ {q : ℝ × ℝ}, q ∈ Orientation.endRegion (-1) 0 → q.2 < 0 := fun hq => by
      simpa using hq.2
    have hcp := contDiffOn_cornerPoint.mono
      (fun q (hq : q ∈ Orientation.endRegion (-1) 0) => hD hq)
    have hk' := contDiffOn_cornerDerivative.mono
      (fun q (hq : q ∈ Orientation.endRegion (-1) 0) => hD hq)
    have hP : ContDiffOn ℝ ∞ (cornerRep (triangleRep Φ K f) K).potential
        (Orientation.endRegion (-1) 0) := by
      refine contDiffOn_clm_apply.2 fun w => ?_
      show ContDiffOn ℝ ∞ (fun q => (ContactIndependence.scaleBy
        (starRingEnd ℂ (cornerDerivative q))
        (frameStructure (triangleRep Φ K f) K (cornerPoint q)))
          ((triangleRep Φ K f).potential (cornerPoint q) w)) _
      simp only [scaleBy_conj, Punctured.cornerFactor_apply]
      have hPc := (hB.comp hcp mapsTo_cornerPoint).clm_apply (contDiffOn_const (c := w))
      exact ((Complex.reCLM.contDiff.comp_contDiffOn hk').smul hPc).sub
        ((Complex.imCLM.contDiff.comp_contDiffOn hk').smul
          ((hA.comp hcp mapsTo_cornerPoint).clm_apply hPc))
    obtain ⟨T', hbB⟩ := exists_hasBoundedDerivs_of_hasEnd hend hP
    exact ⟨max T T', Transverse.hasBoundedDerivs_mono (le_max_left _ _) hbA,
      Transverse.hasBoundedDerivs_mono (le_max_right _ _) hbB⟩

omit hf hfr in
/-- **The realisation.**  A Fredholm derivative of the equation in the sections at the embedded
section realises the operator of its representative. -/
theorem realises_triangleRep {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (u : triangleSectionSubmodule d) (hu : ∀ q ∈ triangleStrip, ‖(u : ℝ × ℝ → Fin d → ℂ) q‖ ≤ r)
    (hL : ((fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
          (0, triangleSectionEmb (p := p) hp hp' u)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (Punctured.PuncturedSections d isSpaced_zero p))).IsFredholm) :
    (triangleRealisation hp hp').Realises (triangleOperator (triangleRep Φ K u) K)
      ((fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
          (0, triangleSectionEmb (p := p) hp hp' u)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (Punctured.PuncturedSections d isSpaced_zero p))) := by
  have hfld := isTriangleField_triangleRep hc hab hKab hKac hKbc hJab hJbc hJac u.2 hr hu
  set η := triangleSectionEmb (p := p) hp hp' u
  have hrep : Punctured.rep η = (u : ℝ × ℝ → Fin d → ℂ) := rep_triangleSectionEmb hp hp' u
  have hz : ((0 : EuclideanSpace ℝ (Fin 0)), η) ∈ Punctured.puncturedDomain univ ρ := by
    refine ⟨mem_univ _, max r 0, max_lt hr hab.radius_pos, fun q => ?_⟩
    rw [hrep]
    by_cases hq : q ∈ triangleStrip
    · exact (hu q hq).trans (le_max_left _ _)
    · rw [u.2.1.1 q hq, norm_zero]
      exact le_max_right _ _
  have hsm : ContDiffOn ℝ 1 (Punctured.rep η) openStrip := by
    rw [hrep]
    exact (u.2.1.2.1.mono openStrip_subset_triangleStrip).of_le (by exact_mod_cast le_top)
  have hζ : (fun q => ((η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).2.2)
      =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun q => Punctured.scale ({0} : Finset ℝ) q •
        fderiv ℝ (Punctured.rep η) q (0, 1) :=
    (Punctured.jet_ae_eq_fderiv η hsm).mono fun q hq => by simp [hq]
  refine realises_triangleFieldOperator hp hp' hfld hL fun η' => ?_
  filter_upwards [Punctured.fderiv_puncturedMap_slice_ae hp hp' hab hz hζ η', ae_mem_openStrip]
    with q hq hqo
  rw [hq, frameStructure_triangleRep, potential_triangleRep]
  simp only [Punctured.linLead, Punctured.linZero, hrep, Transverse.chartPotential, triangleLead,
    triangleZero, trianglePoint, ← Orientation.stripPoint_eq_stripMap,
    fderivWithin_of_mem_nhds (strip_mem_nhds hqo), map_smul, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_add]

end FarFloer.Signs
