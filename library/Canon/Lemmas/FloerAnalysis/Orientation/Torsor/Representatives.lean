/-
The ratio of two systems does not depend on the operator over a class.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SameMap
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SignRatio
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticEnds
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StripHomotopy

/-!
# One ratio for a class

Any two representatives over one class are joined by deformations and changes of frame, and any
two paths of structures by a path.  So two systems of orientations differ over each class by one
sign.

## Main results

* `FloerAnalysis.Orientation.exists_rep_map_eq`: two representatives moved to one map.
* `FloerAnalysis.Orientation.isOver_induction`: what deformations and changes of frame keep.
* `FloerAnalysis.Orientation.exists_hasSignRatio`: the ratio over a class.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {o o' : CoherentOrientation 𝒥 Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {ε : ℤˣ}

omit [T2Space X] in
/-- **One map.** Two representatives over one class are moved to two with the same map. -/
theorem exists_rep_map_eq (hfl : HasFlatCharts (d := d) Tα Tβ) {P P' : StripRep d X → Prop}
    (hP : IsKeptByFlatMoves φ P) (hP' : IsKeptByFlatMoves φ P') {r r' : StripRep d X}
    (hr : r.IsOver φ) (hr' : r'.IsOver φ) (h : P r) (h' : P' r') :
    ∃ q q' : StripRep d X, q.IsOver φ ∧ q'.IsOver φ ∧
      (∀ p ∈ HeegaardFloer.strip, q'.map p = q.map p) ∧ P q ∧ P' q' := by
  obtain ⟨r₀, R₀, hr₀, h₀, hx₀, hy₀⟩ := exists_rep_constant_ends hfl hP hr h
  obtain ⟨r₁, R₁, hr₁, h₁, hx₁, hy₁⟩ := exists_rep_constant_ends hfl hP' hr' h'
  set R := max R₀ R₁
  have hdisc : ∀ {r : StripRep d X}, r.IsOver φ →
      ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ (x : X) y u),
        Quot.mk _ ⟨u, h⟩ = φ ∧ ∀ p ∈ HeegaardFloer.strip,
          r.map p = diskExtension u (HeegaardFloer.stripPoint p) := fun h => h.1
  obtain ⟨H, R', hH, hH0, hH1, hH'⟩ := exists_smooth_homotopy_of_class hfl
    (contMDiffOn_map hr₀) (contMDiffOn_map hr₁) (R := R)
    (fun p hp hpR => ⟨hx₀ p hp (hpR.trans (neg_le_neg (le_max_left _ _))),
      hx₁ p hp (hpR.trans (neg_le_neg (le_max_right _ _)))⟩)
    (fun p hp hpR => ⟨hy₀ p hp ((le_max_left _ _).trans hpR),
      hy₁ p hp ((le_max_right _ _).trans hpR)⟩) (hdisc hr₀) (hdisc hr₁)
  obtain ⟨r₂, hr₂, hmap, h₂⟩ := exists_rep_of_homotopy hfl hP hH (fun τ hτ => (hH' τ hτ).1)
    (R := max R' 0) (fun τ hτ p hp hpR => by
      rcases le_abs.1 ((le_max_left _ _).trans hpR) with hl | hl
      · rw [(hH' τ hτ).2.2 p hp hl, (hH' 0 (left_mem_Icc.2 zero_le_one)).2.2 p hp hl]
      · rw [(hH' τ hτ).2.1 p hp (by linarith),
          (hH' 0 (left_mem_Icc.2 zero_le_one)).2.1 p hp (by linarith)])
    hr₀ h₀ (fun p hp => (hH0 hp).symm)
  exact ⟨r₂, r₁, hr₂, hr₁, fun p hp => by rw [hmap p hp, hH1 hp], h₂, h₁⟩

/-- **All representatives.**  What deformations over a class and changes of frame keep holds for
all its representatives as soon as it holds for one. -/
theorem isOver_induction (hfl : HasFlatCharts (d := d) Tα Tβ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {P : StripRep d X → Prop}
    (hfam : ∀ R : ℝ → StripRep d X, (∀ τ ∈ Icc (0 : ℝ) 1, (R τ).IsOver φ) →
      StripRep.IsContinuousFamily R (x : X) y → (P (R 0) ↔ P (R 1)))
    (hre : ∀ r q : StripRep d X, r.IsOver φ → q.IsOver φ → IsReframed J r q → P r → P q)
    {r r' : StripRep d X} (hr : r.IsOver φ) (hr' : r'.IsOver φ) (h : P r) : P r' := by
  obtain ⟨q, q', hq, hq', hmap, h₀, h₁⟩ := exists_rep_map_eq hfl (P' := fun q => P q → P r')
    (isKeptByFlatMoves_of_family fun R hR hc => (hfam R hR hc).1)
    (isKeptByFlatMoves_of_family fun R hR hc h h' => h ((hfam R hR hc).2 h')) hr hr' h id
  obtain ⟨R, rfl, hR, hc, h0⟩ := exists_family_of_map_eq hJ hq hq' hmap
  exact h₁ ((hfam R (fun τ _ => hR τ) hc).1 (hre q (R 0) hq (hR 0) h0 h₀))

/-- At one path of structures the ratio at one representative over a class is the ratio at every
other. -/
theorem isRatioAt_of_isOver (hfl : HasFlatCharts (d := d) Tα Tβ) (hT : HasTransports 𝒥 Tα Tβ)
    (hac : ∀ J ∈ 𝒥, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ : J ∈ 𝒥) {r r' : StripRep d X}
    (hr : r.IsOver φ) (hr' : r'.IsOver φ) (h : IsRatioAt o o' φ J r ε) :
    IsRatioAt o o' φ J r' ε := by
  refine isOver_induction (P := fun r => IsRatioAt o o' φ J r ε) hfl (hac J hJ) (fun R hR hc =>
    isRatioAt_iff_of_family hT (J := fun _ => J) (r := R) (fun τ hτ => ⟨hJ, hR τ hτ⟩)
      continuousOn_const hc)
    (fun r q hr hq ⟨hm, hop, hf⟩ h => ?_) hr hr' h
  obtain ⟨b, -, -, hb, -, -⟩ := hT φ (fun _ => J) (fun _ => r) (fun _ _ => ⟨hJ, hr⟩)
    continuousOn_const (isContinuousFamily_const hr)
  exact h.reframe (q := (q, 0)) hJ hr hq (fun p hp => by simpa using hm p hp) hop hb (hf b hb)

/-- **The ratio over a class.** When any two paths of structures are joined, two systems differ
over every class that has a representative by exactly one sign. -/
theorem exists_hasSignRatio (hfl : HasFlatCharts (d := d) Tα Tβ) (hT : HasTransports 𝒥 Tα Tβ)
    (hac : ∀ J ∈ 𝒥, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hjoin : ∀ J₀ ∈ 𝒥, ∀ J₁ ∈ 𝒥, ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    (o o' : CoherentOrientation 𝒥 Tα Tβ) (φ : WhitneyClass Tα Tβ (x : X) y) :
    ∃ ε : ℤˣ, HasSignRatio o o' φ ε := by
  by_cases hne : ∃ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X),
      J ∈ 𝒥 ∧ r.IsOver φ
  swap
  · exact ⟨1, fun J r hJ hr => absurd ⟨J, r, hJ, hr⟩ hne⟩
  obtain ⟨J₀, r₀, hJ₀, hr₀⟩ := hne
  obtain ⟨b, -, -, hb, -, -⟩ := hT φ (fun _ => J₀) (fun _ => r₀)
    (fun _ _ => ⟨hJ₀, hr₀⟩) continuousOn_const (isContinuousFamily_const hr₀)
  obtain ⟨ε, h⟩ := exists_isRatioAt o o' hJ₀ hr₀ hb
  refine ⟨ε, fun J r hJ hr => ?_⟩
  obtain ⟨K, hK, hKc, hK0, hK1⟩ := hjoin J₀ hJ₀ J hJ
  have h' := (isRatioAt_iff_of_family hT (J := K) (r := fun _ => r)
    (fun τ hτ => ⟨hK τ hτ, hr⟩) hKc (isContinuousFamily_const hr) (o := o) (o' := o')
    (ε := ε)).1
  rw [hK0, hK1] at h'
  exact h' (isRatioAt_of_isOver hfl hT hac hJ₀ hr₀ hr h)

end FloerAnalysis.Orientation
