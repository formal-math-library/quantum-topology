/-
The sums of doubly periodic domains of three waves on the Heegaard torus of `S² × S¹`.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FloerAnalysis.Naturality.PeriodicSums
import Canon.Lemmas.FloerAnalysis.SphereCircle.WaveTriple
import Canon.Lemmas.FloerAnalysis.TripleDiagram.PeriodicValues

/-!
# The periodic domains of three waves

The periodic domains of two waves at distance one are the multiples of the domain between them.  So
the sums of doubly periodic domains of three waves are the functions whose jumps across the waves
add up to zero, normalised at the basepoint.

## Main results

* `FloerAnalysis.SphereCircleWaves.exists_eq_between`: the periodic domains of two waves.
* `FloerAnalysis.SphereCircleWaves.exists_domains`, `FloerAnalysis.SphereCircleWaves.exists_level`:
  the sums.
* `FloerAnalysis.SphereCircleWaves.twiceValue_sum`: the values of the sums at a point.
* `FloerAnalysis.SphereCircleWaves.forall_sum_iff`: conditions on the sums in terms of their jumps.
-/

open scoped Manifold ContDiff Topology Real
open Set hiding inclusion
open Filter Manifold3.SphereCircle HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)

noncomputable section

namespace FloerAnalysis

namespace SphereCircleWaves

open SphereCirclePair

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

variable {l m n a : ℤ} {z q : AngleTorus} {w w' : ℂ} {P P₁ P₂ P₃ : AngleTorus → ℤ}

/-- The domain between the waves of `w` and `w'`, taken `a` times and normalised at `z`. -/
abbrev between (w w' : ℂ) (a : ℤ) (z p : AngleTorus) : ℤ :=
  a * (under w (inclusion p) - under w' (inclusion p)) -
    a * (under w (inclusion z) - under w' (inclusion z))

theorem image_circleSet_curve (w : ℂ) :
    inclusion '' Manifold3.circleSet (curve w) = Manifold3.circleSet (wave w) := by
  rw [← Manifold3.circleSet_comp]
  exact congrArg _ (funext (inclusion_comp_curve w))

/-- The domain between two waves is periodic. -/
theorem isPeriodicDomain_between (h₁ : ‖w‖ ≤ 1) (h₂ : ‖w'‖ ≤ 1) (a : ℤ) (z : AngleTorus) :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve w)) (Manifold3.circleSet (curve w'))
      {z} (between w w' a z) := by
  have h := SpinAdmissible.isPeriodicDomain_of_isDual (b := {inclusion z})
    (SphereCircleModel.contMDiff_circlePow a).continuous (fun _ => Circle.norm_coe _)
    (isDual_circlePow h₁ h₂ (-(a * (under w (inclusion z) - under w' (inclusion z)))) a
      fun _ _ => rfl) fun p hp => by rw [mem_singleton_iff.1 hp]; exact neg_add_cancel _
  have h' := Manifold3.IsPeriodicDomain.comp (S := univ) (A := Manifold3.circleSet (curve w))
    (B := Manifold3.circleSet (curve w')) (b := {z}) isSurfaceComplexStructure.isEmbedding
    (by rwa [image_univ, isSurfaceComplexStructure.range_eq, image_circleSet_curve,
      image_circleSet_curve, image_singleton])
  convert h' using 1
  funext p
  simp only [Function.comp_apply, between]
  ring

/-- **The periodic domains of two waves** at distance one. -/
theorem exists_eq_between (h : ‖w' - w‖ = 1) (h₁ : ‖w‖ ≤ 1) (h₂ : ‖w'‖ ≤ 1)
    (hz : z ∉ Manifold3.circleSet (curve w) ∪ Manifold3.circleSet (curve w'))
    (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve w))
      (Manifold3.circleSet (curve w')) {z} P) :
    ∃ a : ℤ, ∀ p ∉ Manifold3.circleSet (curve w) ∪ Manifold3.circleSet (curve w'),
      P p = between w w' a z p := by
  have hι := isSurfaceComplexStructure.isEmbedding
  have he : Function.extend inclusion P 0 ∘ inclusion = P :=
    funext fun p => hι.injective.extend_apply _ _ _
  have h' := Diag.isPeriodicDomain_image hι (he.symm ▸ hP)
  rw [image_univ, isSurfaceComplexStructure.range_eq, image_circleSet_curve,
    image_circleSet_curve, image_singleton] at h'
  obtain ⟨c, a, ha⟩ := exists_eq_of_isPeriodicDomain h h₁ h₂ h'
  have hv : ∀ p ∉ Manifold3.circleSet (curve w) ∪ Manifold3.circleSet (curve w'),
      P p = c + a * (under w (inclusion p) - under w' (inclusion p)) := fun p hp => by
    refine (congrFun he p).symm.trans (ha _ ⟨equator_mem _ _, fun h => hp ?_⟩)
    rwa [← image_circleSet_curve, ← image_circleSet_curve, ← image_union,
      hι.injective.mem_set_image] at h
  have h0 := hv z hz
  rw [hP.2.1 z rfl] at h0
  exact ⟨a, fun p hp => by rw [hv p hp]; simp only [between]; linarith⟩

/-- The doubly periodic domains of the waves are triply periodic, and so are their sums. -/
theorem isTriplyPeriodicDomain_waves
    (h₁ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve 0))
      (Manifold3.circleSet (curve Complex.I)) {z} P₁)
    (h₂ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve Complex.I))
      (Manifold3.circleSet (curve vertex)) {z} P₂)
    (h₃ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve 0))
      (Manifold3.circleSet (curve vertex)) {z} P₃) :
    IsTriplyPeriodicDomain (curve 0) (curve Complex.I) (curve vertex) z (P₁ + P₂ + P₃) :=
  isTriplyPeriodicDomain_sum (isCurveFamily_curve _) (isCurveFamily_curve _)
    (isCurveFamily_curve _) (transverse (by simp)) (transverse norm_vertex.1)
    (transverse norm_vertex.2) h₁ h₂ h₃

/-- **Sums of doubly periodic domains**: their jumps add up to zero. -/
theorem exists_level (hz : z ∈ waveRegions)
    (h₁ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve 0))
      (Manifold3.circleSet (curve Complex.I)) {z} P₁)
    (h₂ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve Complex.I))
      (Manifold3.circleSet (curve vertex)) {z} P₂)
    (h₃ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve 0))
      (Manifold3.circleSet (curve vertex)) {z} P₃) :
    ∃ l m n : ℤ, l + m + n = 0 ∧
      ∀ p ∈ waveRegions, (P₁ + P₂ + P₃) p = level l m n p - level l m n z := by
  have n0 : ‖(0 : ℂ)‖ ≤ 1 := by simp
  have nI : ‖Complex.I‖ ≤ 1 := by simp
  have nv : ‖vertex‖ ≤ 1 := by simpa using norm_vertex.1.le
  have hm : ∀ p ∈ waveRegions,
      p ∉ Manifold3.circleSet (curve 0) ∪ Manifold3.circleSet (curve Complex.I) ∧
        p ∉ Manifold3.circleSet (curve Complex.I) ∪ Manifold3.circleSet (curve vertex) ∧
        p ∉ Manifold3.circleSet (curve 0) ∪ Manifold3.circleSet (curve vertex) := fun p hp =>
    ⟨fun h => hp (.inl h), fun h => hp (h.imp_left .inr), fun h => hp (h.imp_left .inl)⟩
  obtain ⟨a, ha⟩ := exists_eq_between (by simp) n0 nI (hm z hz).1 h₁
  obtain ⟨b, hb⟩ := exists_eq_between norm_vertex.2 nI nv (hm z hz).2.1 h₂
  obtain ⟨c, hc⟩ := exists_eq_between norm_vertex.1 n0 nv (hm z hz).2.2 h₃
  refine ⟨a + c, b - a, -b - c, by ring, fun p hp => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, ha p (hm p hp).1, hb p (hm p hp).2.1, hc p (hm p hp).2.2]
  simp only [between, level]
  ring

/-- **All jumps that add up to zero** occur. -/
theorem exists_domains (z : AngleTorus) (h : l + m + n = 0) : ∃ P₁ P₂ P₃ : AngleTorus → ℤ,
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve 0))
      (Manifold3.circleSet (curve Complex.I)) {z} P₁ ∧
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve Complex.I))
      (Manifold3.circleSet (curve vertex)) {z} P₂ ∧
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve 0))
      (Manifold3.circleSet (curve vertex)) {z} P₃ ∧
    ∀ p, (P₁ + P₂ + P₃) p = level l m n p - level l m n z := by
  have n0 : ‖(0 : ℂ)‖ ≤ 1 := by simp
  have nI : ‖Complex.I‖ ≤ 1 := by simp
  have nv : ‖vertex‖ ≤ 1 := by simpa using norm_vertex.1.le
  obtain rfl : m = -l - n := by linarith
  refine ⟨_, _, _, isPeriodicDomain_between n0 nI l z, isPeriodicDomain_between nI nv (-n) z,
    isPeriodicDomain_between n0 nv 0 z, fun p => ?_⟩
  simp only [Pi.add_apply, between, level]
  ring

/-- **Twice the values at a point** of three doubly periodic domains add up to the value of their
sum. -/
theorem twiceValue_sum
    (h₁ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve 0))
      (Manifold3.circleSet (curve Complex.I)) {z} P₁)
    (h₂ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve Complex.I))
      (Manifold3.circleSet (curve vertex)) {z} P₂)
    (h₃ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve 0))
      (Manifold3.circleSet (curve vertex)) {z} P₃) :
    twiceValue (curve 0) (curve Complex.I) (curve vertex) z q P₁ +
      twiceValue (curve 0) (curve Complex.I) (curve vertex) z q P₂ +
      twiceValue (curve 0) (curve Complex.I) (curve vertex) z q P₃ = 2 * (P₁ + P₂ + P₃) q := by
  have h0 : ∀ A B : Set AngleTorus, Manifold3.IsPeriodicDomain univ A B {z} 0 := fun A B =>
    SpinAdmissible.isPeriodicDomain_zero
  have t₁ := isTriplyPeriodicDomain_waves h₁ (h0 _ _) (h0 _ _)
  have t₂ := isTriplyPeriodicDomain_waves (h0 _ _) h₂ (h0 _ _)
  have t₃ := isTriplyPeriodicDomain_waves (h0 _ _) (h0 _ _) h₃
  simp only [add_zero, zero_add] at t₁ t₂ t₃
  rw [twiceValue_apply t₁, twiceValue_apply t₂, twiceValue_apply t₃, Pi.add_apply, Pi.add_apply]
  ring

/-! ### Conditions on the periodic domains -/

/-- **Conditions on sums** of doubly periodic domains are conditions on three jumps that add up to
zero. -/
theorem forall_sum_iff (hz : z ∈ waveRegions) (hq : q ∈ waveRegions)
    {Q : (AngleTorus → ℤ) → ℤ → Prop} (hQ : ∀ P P' k, EqOn P P' waveRegions → Q P k → Q P' k) :
    (∀ P P₁ P₂ P₃ : AngleTorus → ℤ,
      IsTriplyPeriodicDomain (curve 0) (curve Complex.I) (curve vertex) z P ∧
        (∃ p ∈ waveRegions, P p ≠ 0) ∧
        Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve 0))
          (Manifold3.circleSet (curve Complex.I)) {z} P₁ ∧
        Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve Complex.I))
          (Manifold3.circleSet (curve vertex)) {z} P₂ ∧
        Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve 0))
          (Manifold3.circleSet (curve vertex)) {z} P₃ ∧ P = P₁ + P₂ + P₃ →
      Q P (twiceValue (curve 0) (curve Complex.I) (curve vertex) z q P₁ +
        twiceValue (curve 0) (curve Complex.I) (curve vertex) z q P₂ +
        twiceValue (curve 0) (curve Complex.I) (curve vertex) z q P₃)) ↔
    ∀ l m n : ℤ, l + m + n = 0 → (∃ p ∈ waveRegions, level l m n p ≠ level l m n z) →
      Q (fun p => level l m n p - level l m n z) (2 * (level l m n q - level l m n z)) := by
  constructor
  · rintro h l m n h0 ⟨p, hp, hne⟩
    obtain ⟨P₁, P₂, P₃, h₁, h₂, h₃, hP⟩ := exists_domains z h0
    have := h _ _ _ _ ⟨isTriplyPeriodicDomain_waves h₁ h₂ h₃,
      ⟨p, hp, by rw [hP]; exact sub_ne_zero.2 hne⟩, h₁, h₂, h₃, rfl⟩
    rw [twiceValue_sum h₁ h₂ h₃, hP] at this
    exact hQ _ _ _ (fun p _ => hP p) this
  · rintro h _ P₁ P₂ P₃ ⟨-, ⟨p, hp, hne⟩, h₁, h₂, h₃, rfl⟩
    obtain ⟨l, m, n, h0, hv⟩ := exists_level hz h₁ h₂ h₃
    rw [twiceValue_sum h₁ h₂ h₃, hv q hq]
    exact hQ _ _ _ (fun p hp => (hv p hp).symm) (h l m n h0 ⟨p, hp, fun e => hne (by
      rw [hv p hp, e, sub_self])⟩)

/-- **Conditions on the periodic domains of the last two waves** are conditions on one jump. -/
theorem forall_pair_iff (hz : z ∈ waveRegions) (hq : q ∈ waveRegions)
    {Q : (AngleTorus → ℤ) → ℤ → Prop} (hQ : ∀ P P' k, EqOn P P' waveRegions → Q P k → Q P' k) :
    (∀ P, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve Complex.I))
        (Manifold3.circleSet (curve vertex)) {z} P → (∃ p ∈ waveRegions, P p ≠ 0) →
      Q P (twiceValue (curve 0) (curve Complex.I) (curve vertex) z q P)) ↔
    ∀ m : ℤ, (∃ p ∈ waveRegions, level 0 m (-m) p ≠ level 0 m (-m) z) →
      Q (fun p => level 0 m (-m) p - level 0 m (-m) z)
        (2 * (level 0 m (-m) q - level 0 m (-m) z)) := by
  have hb : ∀ m p, between Complex.I vertex m z p = level 0 m (-m) p - level 0 m (-m) z :=
    fun m p => by simp only [between, level]; ring
  have hm : ∀ p ∈ waveRegions,
      p ∉ Manifold3.circleSet (curve Complex.I) ∪ Manifold3.circleSet (curve vertex) :=
    fun p hp h => hp (h.imp_left .inr)
  have hv : ∀ P, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (curve Complex.I))
      (Manifold3.circleSet (curve vertex)) {z} P →
        twiceValue (curve 0) (curve Complex.I) (curve vertex) z q P = 2 * P q := fun P hP =>
    twiceValue_apply (by
      have h0 : ∀ A B : Set AngleTorus, Manifold3.IsPeriodicDomain univ A B {z} 0 := fun A B =>
        SpinAdmissible.isPeriodicDomain_zero
      simpa using isTriplyPeriodicDomain_waves (h0 _ _) hP (h0 _ _))
  have nI : ‖Complex.I‖ ≤ 1 := by simp
  have nv : ‖vertex‖ ≤ 1 := by simpa using norm_vertex.1.le
  constructor
  · rintro h m ⟨p, hp, hne⟩
    have hP := isPeriodicDomain_between nI nv m z
    have := h _ hP ⟨p, hp, by rw [hb]; exact sub_ne_zero.2 hne⟩
    rw [hv _ hP, hb] at this
    exact hQ _ _ _ (fun p _ => hb m p) this
  · rintro h P hP ⟨p, hp, hne⟩
    obtain ⟨m, hm'⟩ := exists_eq_between norm_vertex.2 nI nv (hm z hz) hP
    rw [hv _ hP, hm' q (hm q hq), hb]
    exact hQ _ _ _ (fun p hp => ((hm' p (hm p hp)).trans (hb m p)).symm)
      (h m ⟨p, hp, fun e => hne (by rw [hm' p (hm p hp), hb, e, sub_self])⟩)

end SphereCircleWaves

end FloerAnalysis
