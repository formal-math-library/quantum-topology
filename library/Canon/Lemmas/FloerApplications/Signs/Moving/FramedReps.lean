/-
Representatives of discs in frames of the two tori, at rest at early and at late times.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GaugeSign
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticRep

/-!
# Framed representatives

The frame and the potential of a representative of a class of discs can be replaced.  Over every
class lies a representative which has the frames of two framed tori on the edges, whose frame is
complex linear, and which stands still at early and at late times.

## Main definitions

* `FarFloer.Signs.withFrame`: a representative with another frame and potential.
* `FarFloer.Signs.IsFramedRep`: representatives in frames of the two tori.

## Main results

* `FarFloer.Signs.operator_withFrame`: the operator.
* `FarFloer.Signs.isOver_withFrame`: the class is kept.
* `FarFloer.Signs.isContinuousFamily_withFrame`: continuous families.
* `FarFloer.Signs.exists_isFramedRep`: framed representatives exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

/-- The field `f` on the strip does not depend on the time before `-R` and after `R`. -/
def IsStill {F : Type*} (f : ℝ × ℝ → F) (R : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (t ≤ -R → f (s, t) = f (s, -R)) ∧ (R ≤ t → f (s, t) = f (s, R))

/-- Its values at two times at one end agree. -/
theorem IsStill.eq {F : Type*} {f : ℝ × ℝ → F} {R : ℝ} (hf : IsStill f R) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {σ : ℤˣ} {t t' : ℝ} (ht : R ≤ ((σ : ℤ) : ℝ) * t)
    (ht' : R ≤ ((σ : ℤ) : ℝ) * t') : f (s, t) = f (s, t') := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact ((hf s hs t).2 (by simpa using ht)).trans ((hf s hs t').2 (by simpa using ht')).symm
  · exact ((hf s hs t).1 (by simp at ht; linarith)).trans
      ((hf s hs t').1 (by simp at ht'; linarith)).symm

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The representative `r` with the frame changed by `N` and the potential `S`. -/
def withFrame (r : StripRep d X) (N S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : StripRep d X :=
  (r.map, fun p => r.frame p * N p, fun p => Ring.inverse (N p) * r.coframe p, S)

variable {r : StripRep d X} {N S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Its operator is the normal form if `N` carries `i` to the structure in the frame. -/
theorem operator_withFrame {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hN : ∀ p ∈ strip, IsUnit (N p) ∧ lead r J p * N p = N p * Gauge.mulI d) :
    (withFrame r N S).operator J = modelOperator S := by
  funext ξ p
  simp only [StripRep.operator, modelOperator, fieldOperator]
  split_ifs with hp
  · refine congrArg (fun e => fderivWithin ℝ ξ strip p (1, 0) + e + S p (ξ p)) ?_
    show (Ring.inverse (N p) * (lead r J p * N p)) (fderivWithin ℝ ξ strip p (0, 1)) = _
    rw [(hN p hp).2, ← mul_assoc, Ring.inverse_mul_cancel _ (hN p hp).1, one_mul]
  · rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- **A change of frame and potential** with the right edges and ends keeps the class. -/
theorem isOver_withFrame (hr : r.IsOver φ) (hN : ContDiffOn ℝ ∞ N strip)
    (hu : ∀ p ∈ strip, IsUnit (N p)) (hS : ContDiffOn ℝ ∞ S strip)
    (hedge : ∀ t : ℝ,
      (withFrame r N S).frame (1, t) '' realVectors d = tangentVectors Tα (r.map (1, t)) ∧
        (withFrame r N S).frame (0, t) '' realVectors d = tangentVectors Tβ (r.map (0, t)))
    (hx : (withFrame r N S).HasEnd x (-1)) (hy : (withFrame r N S).HasEnd y 1) :
    (withFrame r N S).IsOver φ := by
  refine ⟨hr.1, fun p hp => ?_, ?_, hS, hedge, hx, hy⟩
  · have h1 : r.frame p * r.coframe p = 1 := (hr.2.1 p hp).1
    have h2 : r.coframe p * r.frame p = 1 := (hr.2.1 p hp).2
    refine ⟨?_, ?_⟩
    · show r.frame p * N p * (Ring.inverse (N p) * r.coframe p) = 1
      rw [mul_assoc, ← mul_assoc (N p), Ring.mul_inverse_cancel _ (hu p hp), one_mul, h1]
    · show Ring.inverse (N p) * r.coframe p * (r.frame p * N p) = 1
      rw [mul_assoc, ← mul_assoc (r.coframe p), h2, one_mul, Ring.inverse_mul_cancel _ (hu p hp)]
  · exact hr.2.2.1.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, N a.1 a.2))
      (contDiffOn_fst.prodMk ((hN.comp contDiffOn_fst fun a ha => ha.1).clm_apply
        contDiffOn_snd)).contMDiffOn fun a ha => ⟨ha.1, mem_univ _⟩

/-- **Continuous families** of changes that stand still give continuous families. -/
theorem isContinuousFamily_withFrame {N S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hr : r.IsOver φ)
    (hN : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => N a.1 a.2) (Icc (0 : ℝ) 1 ×ˢ strip))
    (hS : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => S a.1 a.2) (Icc (0 : ℝ) 1 ×ˢ strip)) {R : ℝ}
    (hmap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (t ≤ -R → r.map (s, t) = x) ∧ (R ≤ t → r.map (s, t) = y))
    (hf : IsStill r.frame R) (hNR : ∀ τ ∈ Icc (0 : ℝ) 1, IsStill (N τ) R)
    (hSR : ∀ τ ∈ Icc (0 : ℝ) 1, IsStill (S τ) R) :
    StripRep.IsContinuousFamily (fun τ => withFrame r (N τ) (S τ)) x y := by
  have hend : ∀ (z : X) (σ : ℤˣ), (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ ((σ : ℤ) : ℝ) * t →
      r.map (s, t) = z) → StripRep.HasUniformEnd (fun τ => withFrame r (N τ) (S τ)) z σ := by
    refine fun z σ hz ε hε => ⟨R, fun τ hτ s hs t t' ht ht' => ?_⟩
    have e1 : (withFrame r (N τ) (S τ)).map (s, t) = z := hz s hs t ht
    have e1' : (withFrame r (N τ) (S τ)).map (s, t') = z := hz s hs t' ht'
    have e2 : (withFrame r (N τ) (S τ)).frame (s, t) = (withFrame r (N τ) (S τ)).frame (s, t') :=
      congrArg₂ (· * ·) (hf.eq hs ht ht') ((hNR τ hτ).eq hs ht ht')
    have e3 : (withFrame r (N τ) (S τ)).potential (s, t) =
        (withFrame r (N τ) (S τ)).potential (s, t') := (hSR τ hτ).eq hs ht ht'
    rw [frameInChart_eq, frameInChart_eq, e1, e1', e2, e3]
    simp only [sub_self, norm_zero, hε, and_true]
    exact mem_extChartAt_source z
  refine ⟨?_, hS, hend x (-1) fun s hs t ht => (hmap s hs t).1 (by simp at ht; linarith),
    hend y 1 fun s hs t ht => (hmap s hs t).2 (by simpa using ht)⟩
  exact hr.2.2.1.continuousOn.comp
    (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.2.1, N a.1 a.2.1 a.2.2))
    (((continuous_fst.comp continuous_snd).continuousOn).prodMk
      ((hN.comp (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, a.2.1))
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun a ha => ⟨ha.1, ha.2.1⟩).clm_apply (continuous_snd.comp continuous_snd).continuousOn))
    fun a ha => ⟨ha.2.1, mem_univ _⟩

variable {F : FramedTori (d := d) Tα Tβ}

/-- The representative `r` with the frames of `F` on the edges stands still before `-R` and after
`R`, at the crossings and there in the frames rotated with their speeds, the last one with `k` more
turns, and its frame is complex linear. -/
structure IsFramedRep (F : FramedTori (d := d) Tα Tβ) (r : StripRep d X) (x y : X) (k : ℤ) (R : ℝ) :
    Prop where
  one_le : 1 ≤ R
  map_smul_I : ∀ p ∈ strip, ∀ v, r.frame p (Complex.I • v) = Complex.I • r.frame p v
  edge_zero : ∀ t v, r.frame (0, t) v = F.frameβ (r.map (0, t)) v
  edge_one : ∀ t v, r.frame (1, t) v = F.frameα (r.map (1, t)) v
  left : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, r.map (s, t) = x ∧
    r.frame (s, t) = (F.frameβ x).restrictScalars ℝ * TR.endRotation (F.angle x) s
  right : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, r.map (s, t) = y ∧
    r.frame (s, t) = (F.frameβ y).restrictScalars ℝ * TR.endRotation (shiftEnd k (F.angle y)) s

/-- It is in the gauge one. -/
theorem IsFramedRep.isGauge {k : ℤ} {R : ℝ} (hr : IsFramedRep F r x y k R) :
    IsGauge F r x y k fun _ => 1 := by
  have key : ∀ (p : ℝ × ℝ) (z : X) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), r.map p = z →
      r.frame p = A → (r.frameInChart z p).comp 1 = A := fun p z A hm hA => by
    change (chartDeriv z (r.map p) * r.frame p) * 1 = A
    rw [hm, chartDeriv_self, one_mul, mul_one, hA]
  refine ⟨contDiffOn_const, fun _ _ => Function.bijective_id, hr.map_smul_I, hr.edge_zero,
    hr.edge_one, ?_, ?_⟩
  · refine ((EndLimit.of_fst (contDiffOn_const.mul (contDiffOn_rotation _)) (-1)).congr (T₀ := R)
      fun p hp ht => ?_).convergesAtEnd
    obtain ⟨e1, e2⟩ := hr.left p.1 hp.1 p.2 (by simp at ht; linarith)
    exact key p _ _ e1 e2
  · refine ((EndLimit.of_fst (contDiffOn_const.mul (contDiffOn_rotation _)) 1).congr (T₀ := R)
      fun p hp ht => ?_).convergesAtEnd
    obtain ⟨e1, e2⟩ := hr.right p.1 hp.1 p.2 (by simpa using ht)
    exact key p _ _ e1 e2

/-- A change of the frame by one keeps it. -/
theorem IsFramedRep.withFrame_of_one {k : ℤ} {R : ℝ} (hr : IsFramedRep F r x y k R)
    (hN : ∀ p ∈ strip, N p = 1) : IsFramedRep F (withFrame r N S) x y k R := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (withFrame r N S).frame (s, t) = r.frame (s, t) :=
    fun s hs t => (congrArg (r.frame (s, t) * ·) (hN (s, t) ⟨hs, mem_univ _⟩)).trans (mul_one _)
  exact ⟨hr.one_le, fun p hp v => e p.1 hp.1 p.2 ▸ hr.map_smul_I p hp v,
    fun t v => e 0 h0 t ▸ hr.edge_zero t v, fun t v => e 1 h1 t ▸ hr.edge_one t v,
    fun s hs t ht => e s hs t ▸ hr.left s hs t ht, fun s hs t ht => e s hs t ▸ hr.right s hs t ht⟩

/-- **A change of frame and potential** that gives a framed representative keeps the class. -/
theorem IsFramedRep.isOver {k : ℤ} {R : ℝ} (hF : IsFramedRep F (withFrame r N S) x y k R)
    (hr : r.IsOver φ) (hN : ContDiffOn ℝ ∞ N strip) (hu : ∀ p ∈ strip, IsUnit (N p))
    (hS : ContDiffOn ℝ ∞ S strip) (hSs : IsStatic (F.angle x) (shiftEnd k (F.angle y)) 1 S) :
    (withFrame r N S).IsOver φ := by
  have hunit : ∀ z ∈ Tβ, IsUnit ((F.frameβ z).restrictScalars ℝ) := fun z hz =>
    ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β z hz)
  have hxy := mem_inter_of_isOver hr
  refine isOver_withFrame hr hN hu hS (fun t => ⟨?_, ?_⟩)
    (hasEnd_of_still (R := R) (hunit x hxy.1.2) (F.angle x) fun p hp ht => ?_)
    (hasEnd_of_still (R := R) (hunit y hxy.2.2) (shiftEnd k (F.angle y)) fun p hp ht => ?_)
  · exact (congrArg (· '' realVectors d) (funext (hF.edge_one t))).trans
      (F.image_α _ (map_edge_mem hr t).1)
  · exact (congrArg (· '' realVectors d) (funext (hF.edge_zero t))).trans
      (F.image_β _ (map_edge_mem hr t).2)
  · have ht' : p.2 ≤ -R := by simp at ht; linarith
    obtain ⟨e1, e2⟩ := hF.left p.1 hp.1 p.2 ht'
    exact ⟨e1, e2, (hSs p.1 p.2).1 (ht'.trans (neg_le_neg hF.one_le))⟩
  · have ht' : R ≤ p.2 := by simpa using ht
    obtain ⟨e1, e2⟩ := hF.right p.1 hp.1 p.2 ht'
    exact ⟨e1, e2, (hSs p.1 p.2).2 (hF.one_le.trans ht')⟩

/-- At an end where a representative and a gauge stand still the map is the crossing and the frame
in the gauge is its limit. -/
theorem eq_late_of_still {σ : ℤˣ} {z : X} {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hr : r.IsOver φ) (hG : IsGauge F r x y k G) (he : r.HasEnd z σ) {R : ℝ}
    (hst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
      r.map (s, t) = r.map (s, t') ∧ r.frame (s, t) = r.frame (s, t') ∧ G (s, t) = G (s, t'))
    {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ}
    (hlim : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
      (fun s => B.comp (TR.endRotation θ s)) σ) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ ((σ : ℤ) : ℝ) * t →
      r.map (s, t) = z ∧ r.frame (s, t) * G (s, t) = B * TR.endRotation θ s := by
  intro s hs t ht
  obtain ⟨R₀, l, hR, -, hm, -, -⟩ := exists_rep_end hr he
  have e : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * max R R₀) = max R R₀ := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hmap : ∀ t, R ≤ ((σ : ℤ) : ℝ) * t → r.map (s, t) = z := fun t ht => by
    refine (extChartAt 𝓘(ℝ, Fin d → ℂ) z).injOn ?_ (mem_extChartAt_source z)
      (hm.eq_of_static hs (fun a a' ha ha' => by rw [(hst s hs a a' ha ha').1]) ht)
    rw [(hst s hs t (((σ : ℤ) : ℝ) * max R R₀) ht ((le_max_left _ _).trans_eq e.symm)).1]
    exact hR _ ⟨hs, mem_univ _⟩ ((le_max_right _ _).trans_eq e.symm)
  have hf : ∀ t, R ≤ ((σ : ℤ) : ℝ) * t → r.frameInChart z (s, t) = r.frame (s, t) := fun t ht => by
    rw [frameInChart_eq, hmap t ht, chartDeriv_self]
    rfl
  refine ⟨hmap t ht, ?_⟩
  have h := (hG.endLimit_frameInChart_mul hr he
    (H := fun s => B * TR.endRotation θ s) (contDiffOn_const.mul (contDiffOn_rotation θ))
    hlim).eq_of_static hs (R := R) (fun a a' ha ha' => by
      rw [hf a ha, hf a' ha', (hst s hs a a' ha ha').2.1, (hst s hs a a' ha ha').2.2]) ht
  beta_reduce at h
  rwa [hf t ht] at h

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X]

/-- **Framed representatives** exist over every class. -/
theorem exists_isFramedRep (hfl : HasFlatCharts (d := d) Tα Tβ) (hF : F.ExtendsLocally)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (φ : WhitneyClass Tα Tβ x y) :
    ∃ (k : ℤ) (R : ℝ) (r : StripRep d X), r.IsOver φ ∧ IsFramedRep F r x y k R := by
  obtain ⟨k₀, R₀, r₀, hR₀, hr₀, hst, hI₀, -, -, hend⟩ := exists_isOver_static hfl hF hx hy φ 0
  obtain ⟨k, G, hG, hGst⟩ := exists_gauge hF hr₀
  obtain ⟨R₁, hR₁⟩ := hGst R₀ hst
  obtain ⟨S, hS, hSs⟩ := exists_static_potential (F.angle x) (shiftEnd k (F.angle y))
  set R := max (max R₀ R₁) 1
  have hR : R₀ ≤ R ∧ R₁ ≤ R ∧ 1 ≤ R := ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have hlate : ∀ (σ : ℤˣ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', R ≤ ((σ : ℤ) : ℝ) * t →
      R ≤ ((σ : ℤ) : ℝ) * t' → r₀.map (s, t) = r₀.map (s, t') ∧
        r₀.frame (s, t) = r₀.frame (s, t') ∧ G (s, t) = G (s, t') := by
    intro σ s hs t t' ht ht'
    have habs : ∀ t : ℝ, ((σ : ℤ) : ℝ) * t ≤ |t| := fun t => by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using le_abs_self t
      · simpa using neg_le_abs t
    have htt : 0 ≤ t * t' := by
      have h := mul_nonneg (zero_le_one.trans (hR.2.2.trans ht))
        (zero_le_one.trans (hR.2.2.trans ht'))
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using h
    obtain ⟨e1, e2, -⟩ := hst s t t' htt (hR.1.trans (ht.trans (habs t)))
      (hR.1.trans (ht'.trans (habs t')))
    exact ⟨e1, e2, hR₁ s hs t t' htt (hR.2.1.trans (ht.trans (habs t)))
      (hR.2.1.trans (ht'.trans (habs t')))⟩
  have hx' := eq_late_of_still hr₀ hG hr₀.2.2.2.2.2.1 (hlate (-1)) hG.left
  have hy' := eq_late_of_still hr₀ hG hr₀.2.2.2.2.2.2 (hlate 1) hG.right
  have hF' : IsFramedRep F (withFrame r₀ G S) x y k R := ⟨hR.2.2, hG.map_smul_I, hG.edge_zero,
    hG.edge_one, fun s hs t ht => hx' s hs t (by simp; linarith),
    fun s hs t ht => hy' s hs t (by simpa using ht)⟩
  exact ⟨k, R, _, hF'.isOver hr₀ hG.contDiffOn (fun p hp => hG.isUnit hp) hS.contDiffOn hSs, hF'⟩

end FarFloer.Signs
