/-
The ratio of two coherent systems of orientations.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# The ratio of two systems

Two systems of orientations differ at one operator by a sign that does not depend on the framing.
This sign is carried along deformations of the operator and changes of frame, multiplies under
gluing and is kept by sums with spheres.

## Main definitions

* `FloerAnalysis.Orientation.IsRatioAt o o' φ J r ε`: at one operator the second system is `ε`
  times the first.
* `FloerAnalysis.Orientation.HasSignRatio o o' φ ε`: it is so at every operator over the class.
* `FloerAnalysis.Orientation.HasTransports`: every deformation has framings and a transport sign.

## Main results

* `FloerAnalysis.Orientation.IsRatioAt.transport`, `FloerAnalysis.Orientation.IsRatioAt.reframe`:
  invariance.
* `FloerAnalysis.Orientation.IsRatioAt.glue`, `FloerAnalysis.Orientation.IsRatioAt.sphereSum`:
  gluing and spheres.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- At the operator of `r` for `J` the system `o'` is `ε` times the system `o`. -/
def IsRatioAt (o o' : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (r : StripRep d X) (ε : ℤˣ) : Prop :=
  ∀ b : StripBorder d,
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      o'.sign φ J r b = ε * o.sign φ J r b

/-- Over the class `φ` the system `o'` is `ε` times the system `o`. -/
def HasSignRatio (o o' : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (φ : WhitneyClass Tα Tβ (x : X) y) (ε : ℤˣ) : Prop :=
  ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X), J ∈ 𝒥 → r.IsOver φ →
    IsRatioAt o o' φ J r ε

variable (𝒥 Tα Tβ) in
/-- The operators of every deformation over a class have framings at the two ends and a sign that
transports the one to the other. -/
def HasTransports : Prop :=
  ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : ℝ → StripRep d X),
    (∀ τ ∈ Icc (0 : ℝ) 1, J τ ∈ 𝒥 ∧ (r τ).IsOver φ) → ContinuousOn J (Icc 0 1) →
    StripRep.IsContinuousFamily r (x : X) y →
      ∃ (b b' : StripBorder d) (σ : ℤ),
        b.IsFraming ((r 0).operator (J 0)) (stripSections d) (stripTargets d) (stripForms d) ∧
        b'.IsFraming ((r 1).operator (J 1)) (stripSections d) (stripTargets d) (stripForms d) ∧
        TransportSign (fun τ => (r τ).operator (J τ)) (stripSections d) (stripTargets d)
          (stripForms d) b b' σ

variable {o o' : CoherentOrientation 𝒥 Tα Tβ} {x y z : ↥(Tα ∩ Tβ)}
  {φ φ' : WhitneyClass Tα Tβ (x : X) y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {r r' : StripRep d X} {b b' : StripBorder d} {ε ε' : ℤˣ}

/-- The ratio at one framing is the ratio at all. -/
theorem isRatioAt_of_framing (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (h : o'.sign φ J r b = ε * o.sign φ J r b) : IsRatioAt o o' φ J r ε := fun c hc => by
  rw [o.sign_mul_relSign φ J r b c hJ hr hb hc, o'.sign_mul_relSign φ J r b c hJ hr hb hc, h,
    mul_assoc]

/-- A framed operator has a ratio. -/
theorem exists_isRatioAt (o o' : CoherentOrientation 𝒥 Tα Tβ) {φ : WhitneyClass Tα Tβ (x : X) y}
    (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ ε : ℤˣ, IsRatioAt o o' φ J r ε := by
  rcases o.sign_eq_one_or φ J r b hJ hr hb with h | h <;>
    rcases o'.sign_eq_one_or φ J r b hJ hr hb with h' | h'
  · exact ⟨1, isRatioAt_of_framing hJ hr hb (by simp [h, h'])⟩
  · exact ⟨-1, isRatioAt_of_framing hJ hr hb (by simp [h, h'])⟩
  · exact ⟨-1, isRatioAt_of_framing hJ hr hb (by simp [h, h'])⟩
  · exact ⟨1, isRatioAt_of_framing hJ hr hb (by simp [h, h'])⟩

/-- A framed operator has one ratio. -/
theorem IsRatioAt.unique (h : IsRatioAt o o' φ J r ε) (h' : IsRatioAt o o' φ J r ε') (hJ : J ∈ 𝒥)
    (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    ε = ε' := by
  have := (h b hb).symm.trans (h' b hb)
  refine Units.ext (mul_right_cancel₀ ?_ this)
  rcases o.sign_eq_one_or φ J r b hJ hr hb with e | e <;> simp [e]

/-- **Deformations keep the ratio.** -/
theorem IsRatioAt.transport {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {r : ℝ → StripRep d X} (h : IsRatioAt o o' φ (J 0) (r 0) ε)
    (hJ : ∀ τ ∈ Icc (0 : ℝ) 1, J τ ∈ 𝒥 ∧ (r τ).IsOver φ) (hJc : ContinuousOn J (Icc 0 1))
    (hr : StripRep.IsContinuousFamily r (x : X) y) {σ : ℤ}
    (hb : b.IsFraming ((r 0).operator (J 0)) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming ((r 1).operator (J 1)) (stripSections d) (stripTargets d) (stripForms d))
    (hσ : TransportSign (fun τ => (r τ).operator (J τ)) (stripSections d) (stripTargets d)
      (stripForms d) b b' σ) : IsRatioAt o o' φ (J 1) (r 1) ε := by
  obtain ⟨hJ1, hr1⟩ := hJ 1 (right_mem_Icc.2 zero_le_one)
  refine isRatioAt_of_framing hJ1 hr1 hb' ?_
  rw [o.sign_transport φ J r b b' σ hJ hJc hr hb hb' hσ,
    o'.sign_transport φ J r b b' σ hJ hJc hr hb hb' hσ, h b hb, mul_left_comm]

/-- A deformation keeps the ratio, either way. -/
theorem isRatioAt_iff_of_family (hT : HasTransports 𝒥 Tα Tβ)
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : ℝ → StripRep d X}
    (hJ : ∀ τ ∈ Icc (0 : ℝ) 1, J τ ∈ 𝒥 ∧ (r τ).IsOver φ) (hJc : ContinuousOn J (Icc 0 1))
    (hr : StripRep.IsContinuousFamily r (x : X) y) :
    IsRatioAt o o' φ (J 0) (r 0) ε ↔ IsRatioAt o o' φ (J 1) (r 1) ε := by
  obtain ⟨b, b', σ, hb, hb', hσ⟩ := hT φ J r hJ hJc hr
  refine ⟨fun h => h.transport hJ hJc hr hb hb' hσ, fun h => ?_⟩
  obtain ⟨hJ0, hr0⟩ := hJ 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨hJ1, hr1⟩ := hJ 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨ε₀, h0⟩ := exists_isRatioAt o o' hJ0 hr0 hb
  exact (h0.transport hJ hJc hr hb hb' hσ).unique h hJ1 hr1 hb' ▸ h0

/-- **Changes of frame and of the origin of time keep the ratio.** -/
theorem IsRatioAt.reframe (h : IsRatioAt o o' φ J r ε) (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    {q : StripRep d X × ℝ} (hq : q.1.IsOver φ)
    (hmap : ∀ p ∈ strip, q.1.map p = r.map (p.1, p.2 - q.2))
    (hop : ∀ ξ ∈ stripSections d, ∀ p ∈ strip,
      q.1.operator J (r.reframe q.1 q.2 ξ) p = r.reframe q.1 q.2 (r.operator J ξ) p)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : (b.transport (r.reframe q.1 q.2) (q.1.reframe r (-q.2))).IsFraming (q.1.operator J)
      (stripSections d) (stripTargets d) (stripForms d)) : IsRatioAt o o' φ J q.1 ε := by
  refine isRatioAt_of_framing hJ hq hb' ?_
  rw [o.sign_reframe φ J r q b hJ hr hq hmap hop hb, o'.sign_reframe φ J r q b hJ hr hq hmap hop hb]
  exact h b hb

/-- **Gluing multiplies the ratios.** -/
theorem IsRatioAt.glue {φ' : WhitneyClass Tα Tβ (y : X) z} (h : IsRatioAt o o' φ J r ε)
    (h' : IsRatioAt o o' φ' J r' ε') (hJ : J ∈ 𝒥) (hr : r.IsOver φ) (hr' : r'.IsOver φ') {R : ℝ}
    (hR : r.IsStaticBeyond R) (hR' : r'.IsStaticBeyond R)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ ψ : WhitneyClass Tα Tβ (x : X) z, (r.glue r' T).IsOver ψ →
      ((b.transport (stripShift (-T)) (stripShift T)).append
          (b'.transport (stripShift T) (stripShift (-T)))).IsFraming
        ((r.glue r' T).operator J) (stripSections d) (stripTargets d) (stripForms d) →
      IsRatioAt o o' ψ J (r.glue r' T) (ε * ε') := by
  obtain ⟨T₁, h1⟩ := o.sign_glue φ φ' J r r' b b' R hJ hr hr' hR hR' hm hb hb'
  obtain ⟨T₂, h2⟩ := o'.sign_glue φ φ' J r r' b b' R hJ hr hr' hR hR' hm hb hb'
  refine ⟨max T₁ T₂, fun T hT ψ hψ hg => isRatioAt_of_framing hJ hψ hg ?_⟩
  rw [h1 T ((le_max_left _ _).trans hT) ψ hψ, h2 T ((le_max_right _ _).trans hT) ψ hψ, h b hb,
    h' b' hb', Units.val_mul]
  simp only [StripRep.gluingSign]
  split_ifs <;> ring

/-- **Sums with spheres keep the ratio.** -/
theorem IsRatioAt.sphereSum (h : IsRatioAt o o' φ J r ε) (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') {n : ℕ} {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {p : Fin n → ℝ × ℝ} {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ} (hs : r.IsSphereSum J r' M p v)
    (hQ : ∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = b.Q ξ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : (StripRep.sphereSumBorder b M Q p v).IsFraming (r'.operator J) (stripSections d)
      (stripTargets d) (stripForms d)) : IsRatioAt o o' φ' J r' ε := by
  refine isRatioAt_of_framing hJ hr' hb' ?_
  rw [o.sign_sphereSum φ φ' J r r' b n M p v Q hJ hr hr' hs hQ hb hb',
    o'.sign_sphereSum φ φ' J r r' b n M p v Q hJ hr hr' hs hQ hb hb']
  exact h b hb

end FloerAnalysis.Orientation
