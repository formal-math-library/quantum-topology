/-
The degree of a field on the meridian sphere of the surgery framed by zero.
-/
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Canon.Lemmas.EulerStructure.ZeroSurgery.Frame

/-!
# The degree on the meridian sphere

The two readings of a field without zeros on the halves of the meridian sphere lift to spinors,
and on the common circle the two lifts differ by a factor, whose number of turns is the degree of
the field on the sphere.  It is an invariant of the Euler structure, changes its sign with the
field, and is the difference of the pole degrees of the halves when these are defined.

## Main results

* `Manifold3.ZeroSurgery.HasSphereDegree`: the degree.
* `Manifold3.ZeroSurgery.HasSphereDegree.congr`: homologous fields have the same degree.
* `Manifold3.ZeroSurgery.HasSphereDegree.neg`: the opposite field has the opposite degree.
* `Manifold3.ZeroSurgery.HasSphereDegree.eq_sub`: the degree from those of the halves.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter PoleDegree EulerVect ComplexConjugate SmoothEulerStructure

noncomputable section

namespace PoleDegree

/-- A positive multiple has the same spinors. -/
theorem IsSpinor.smul {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s) {r : ℝ} (hr : 0 ≤ r) :
    IsSpinor (r • v) s := by
  have hl : len (r • v) = r * len v := by
    rw [len, len, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hr, smul_eq_mul,
      show (r * v.1) ^ 2 + (r * ‖v.2‖) ^ 2 = r ^ 2 * (v.1 ^ 2 + ‖v.2‖ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  refine ⟨?_, ?_⟩ <;> rw [hl] <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Complex.real_smul, map_mul, Complex.conj_ofReal] <;> push_cast
  · linear_combination (r : ℂ) * (by simpa using h.1 : conj v.2 * s.2 =
      ((len v : ℂ) - v.1) * s.1)
  · linear_combination (r : ℂ) * (by simpa using h.2 : v.2 * s.1 =
      ((len v : ℂ) + v.1) * s.2)

/-- A loop run backwards turns the opposite number of times. -/
theorem winds_comp_neg {g : ℝ → ℂ} {n : ℤ} (h : Winds g n)
    (hp : ∀ θ, g (θ + 2 * Real.pi) = g θ) : Winds (fun θ => g (-θ)) (-n) := by
  obtain ⟨ℓ, hℓ, he, hn⟩ := h
  refine ⟨fun θ => ℓ (-θ), hℓ.comp continuous_neg, fun θ => he _, ?_⟩
  have h1 := log_sub_eq (ℓ := fun θ => ℓ (θ + 2 * Real.pi)) (hℓ.comp (by fun_prop)) hℓ
    (fun θ => by rw [he, he, hp]) (-(2 * Real.pi))
  simp only [neg_add_cancel, zero_add] at h1
  simp only [neg_zero]
  push_cast
  linear_combination -h1 - hn

/-- On the conjugate disc a positive multiple has the opposite degree. -/
theorem HasPoleDegree.conj_smul {f : ℂ → ℝ × ℂ} {n : ℤ} (h : HasPoleDegree f n) {r : ℝ}
    (hr : 0 ≤ r) : HasPoleDegree (fun ζ => r • f (conj ζ)) (-n) := by
  obtain ⟨s, hs, hsx, hw⟩ := h
  have hm : ∀ ζ ∈ closedBall (0 : ℂ) 1, conj ζ ∈ closedBall (0 : ℂ) 1 := fun ζ hζ => by
    simpa using hζ
  refine ⟨fun ζ => s (conj ζ), hs.comp Complex.continuous_conj.continuousOn hm,
    fun ζ hζ => ⟨(hsx _ (hm ζ hζ)).1.smul hr, (hsx _ (hm ζ hζ)).2⟩, ?_⟩
  have hper : ∀ θ, rim (θ + 2 * Real.pi) = rim θ := fun θ => by
    simp [rim, add_mul, Complex.exp_add]
  have h1 := winds_comp_neg hw fun θ => by rw [hper]
  have e : ∀ θ, conj (rim θ) = rim (-θ) := fun θ => by
    rw [rim, rim, ← Complex.exp_conj]
    simp
  simpa only [e] using h1

end PoleDegree

namespace Manifold3.ZeroSurgery

open Knot.SphereTube ChargeDetermined UnknotCharge UnknotSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K}
  {G G' : ∀ x : M, TangentSpace (𝓡 3) x} {ρ : ℝ} {d d' : ℤ}

/-- The field `G` has the degree `d` on the meridian sphere split at the radius `ρ`: on the
common circle a lift of the inner reading is a lift of the outer one times a factor which turns
`d` times. -/
def HasSphereDegree (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T' : Knot.Tube K)
    (ρ : ℝ) (G : ∀ x : M, TangentSpace (𝓡 3) x) (d : ℤ) : Prop :=
  ∃ a a' : ℂ → ℂ × ℂ, ContinuousOn a (closedBall 0 1) ∧ ContinuousOn a' (closedBall 0 1) ∧
    (∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (outerReading φ G ρ ζ) (a ζ) ∧ a ζ ≠ 0) ∧
    (∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (innerReading T' G ρ ζ) (a' ζ) ∧ a' ζ ≠ 0) ∧
    Winds (fun θ => spinorFactor (a (rim θ)) (a' (rim θ))) d

variable (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
  (hT' : IsNewTube φ T')

omit [IsManifold (𝓡 3) ∞ M] in
/-- The inner reading vanishes only with the field. -/
theorem innerReading_ne_zero (hG : ∀ x, G x ≠ 0) (ρ : ℝ) (ζ : ℂ) : innerReading T' G ρ ζ ≠ 0 :=
  frameChange_ne_zero fun h => hG _ ((T'.coords_eq_zero_iff 0).1 h)

include hφ in
/-- The outer reading vanishes only with the field. -/
theorem outerReading_ne_zero {ζ : ℂ}
    (hG : G (φ (exteriorPoint (1, (outerScale ρ : ℂ) * conj ζ))) ≠ 0) :
    outerReading φ G ρ ζ ≠ 0 :=
  smul_ne_zero (by positivity : (1 + ρ ^ 2 : ℝ) ≠ 0) fun h => hG
    ((pullBack_eq_zero_iff (bijective_mfderiv hφ
      ((tube 0).exterior_subset_coe_complement (exteriorPoint_mem _)))).1
        (fieldCoord_eq_zero_iff.1 h))

include hφ hT' in
/-- The readings of a moving field on a moving sphere have one degree all the time. -/
theorem exists_common_degree {F : ℝ → ∀ x : M, TangentSpace (𝓡 3) x} {r : ℝ → ℝ} {A : Set M}
    (hr : ContinuousOn r (Icc 0 1)) (hr1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ r t)
    (hF : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) M))
      (Icc 0 1 ×ˢ A))
    (hF0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, F t x ≠ 0)
    (hAi : ∀ w : ℂ, T' 0 (0, w) ∈ A) (hAo : ∀ ζ : ℂ, φ (exteriorPoint (1, ζ)) ∈ A) :
    ∃ d, ∀ t ∈ Icc (0 : ℝ) 1, HasSphereDegree φ T' (r t) (F t) d := by
  set D := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1
  have hr' : ContinuousOn (fun p : ℝ × ℂ => r p.1) D :=
    hr.comp continuousOn_fst fun p hp => hp.1
  set fi : ℝ × ℂ → ℝ × ℂ := fun p => innerReading T' (F p.1) (r p.1) p.2
  set fo : ℝ × ℂ → ℝ × ℂ := fun p => outerReading φ (F p.1) (r p.1) p.2
  have hfi : ContinuousOn fi D := by
    have hw : ContinuousOn (fun p : ℝ × ℂ => (p.1, T' 0 (0, (r p.1 : ℂ) * p.2))) D :=
      continuousOn_fst.prodMk ((T'.continuous 0).comp_continuousOn
        (continuousOn_const.prodMk
          ((Complex.continuous_ofReal.comp_continuousOn hr').mul continuousOn_snd)))
    exact continuousOn_innerReading hr' (hF.comp hw fun p hp => ⟨hp.1, hAi _⟩)
  have hfo : ContinuousOn fo D := by
    have hs : Continuous outerScale := by
      unfold outerScale
      exact Real.continuous_sqrt.comp (continuous_const.div (by fun_prop) fun _ => by positivity)
    have hγ : ContinuousOn (fun p : ℝ × ℂ =>
        exteriorPoint (1, (outerScale (r p.1) : ℂ) * conj p.2)) D :=
      continuous_exteriorPoint.comp_continuousOn (continuousOn_const.prodMk
        ((Complex.continuous_ofReal.comp_continuousOn (hs.comp_continuousOn hr')).mul
          (Complex.continuous_conj.comp_continuousOn continuousOn_snd)))
    have hφγ : ContinuousOn (fun p : ℝ × ℂ =>
        (p.1, φ (exteriorPoint (1, (outerScale (r p.1) : ℂ) * conj p.2)))) D :=
      continuousOn_fst.prodMk (hφ.continuousOn.comp hγ
        fun p _ => (tube 0).exterior_subset_coe_complement (exteriorPoint_mem _))
    exact continuousOn_outerReading hφ hr' (hF.comp hφγ fun p hp => ⟨hp.1, hAo _⟩)
  have hfi0 : ∀ x ∈ D, fi x ≠ 0 := fun x hx =>
    frameChange_ne_zero fun h => hF0 _ hx.1 _ (hAi _) ((T'.coords_eq_zero_iff 0).1 h)
  have hfo0 : ∀ x ∈ D, fo x ≠ 0 := fun x hx =>
    outerReading_ne_zero hφ (hF0 _ hx.1 _ (hAo _))
  obtain ⟨S, hS, hSx⟩ := exists_spinor fo hfo hfo0
  obtain ⟨S', hS', hSx'⟩ := exists_spinor fi hfi hfi0
  obtain ⟨k, hk⟩ := exists_winds_spinorFactor hS hS' hSx hSx'
    (fun t ht θ => hfo0 _ ⟨ht, rim_mem θ⟩)
    fun t ht θ => (outerReading_rim hφ hT' (hr1 t ht) θ).symm
  refine ⟨k, fun t ht => ⟨fun ζ => S (t, ζ), fun ζ => S' (t, ζ), ?_, ?_,
    fun ζ hζ => hSx (t, ζ) ⟨ht, hζ⟩, fun ζ hζ => hSx' (t, ζ) ⟨ht, hζ⟩, hk t ht⟩⟩
  · exact hS.comp (Continuous.continuousOn (by fun_prop)) fun ζ hζ => ⟨ht, hζ⟩
  · exact hS'.comp (Continuous.continuousOn (by fun_prop)) fun ζ hζ => ⟨ht, hζ⟩

include hφ hT' in
/-- A field without zeros has a degree. -/
theorem exists_hasSphereDegree (hG : IsRelativeVectorField (𝓡 3) G) (hρ : 1 ≤ ρ) :
    ∃ d, HasSphereDegree φ T' ρ G d := by
  obtain ⟨d, hd⟩ := exists_common_degree hφ hT' (F := fun _ => G) (r := fun _ => ρ) (A := univ)
    continuousOn_const (fun _ _ => hρ) (hG.1.comp continuous_snd).continuousOn
    (fun _ _ x _ => hG.2.1 x) (fun _ => trivial) fun _ => trivial
  exact ⟨d, hd 0 ⟨le_rfl, zero_le_one⟩⟩

include hφ hT' in
/-- The degree is unique. -/
theorem HasSphereDegree.unique (hG : ∀ x, G x ≠ 0) (hρ : 1 ≤ ρ)
    (h : HasSphereDegree φ T' ρ G d) (h' : HasSphereDegree φ T' ρ G d') : d = d' := by
  obtain ⟨a, a', ha, ha', hax, hax', hw⟩ := h
  obtain ⟨b, b', hb, hb', hbx, hbx', hw'⟩ := h'
  exact (winds_spinorFactor_change (fun ζ _ => outerReading_ne_zero hφ (hG _))
    (fun ζ _ => innerReading_ne_zero hG ρ ζ) ha ha' hb hb' hax hax' hbx hbx'
    (fun θ => (outerReading_rim hφ hT' hρ θ).symm) hw).unique hw'

include hφ hT' in
/-- The degree does not depend on the radius at which the sphere is split. -/
theorem HasSphereDegree.radius (hG : IsRelativeVectorField (𝓡 3) G) (hρ : 1 ≤ ρ)
    {ρ' : ℝ} (hρ' : 1 ≤ ρ') (h : HasSphereDegree φ T' ρ G d) : HasSphereDegree φ T' ρ' G d := by
  obtain ⟨k, hk⟩ := exists_common_degree hφ hT' (F := fun _ => G)
    (r := fun t => (1 - t) * ρ + t * ρ') (A := univ) (by fun_prop)
    (fun t ht => by nlinarith [ht.1, ht.2]) (hG.1.comp continuous_snd).continuousOn
    (fun _ _ x _ => hG.2.1 x) (fun _ => trivial) fun _ => trivial
  have h0 := hk 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hk 1 ⟨zero_le_one, le_rfl⟩
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h0
  simp only [sub_self, zero_mul, one_mul, zero_add] at h1
  rw [h.unique hφ hT' hG.2.1 hρ h0]
  exact h1

include hφ hT' in
/-- A point off the meridian sphere. -/
theorem exists_not_mem_sphere [T2Space M] :
    ∃ x : M, (∀ w : ℂ, T' 0 (0, w) ∈ connectedComponent x \ {x}) ∧
      ∀ ζ : ℂ, φ (exteriorPoint (1, ζ)) ∈ connectedComponent x \ {x} := by
  have hr := range_eq_complement hφ hT'
  set y := exteriorPoint (Circle.exp Real.pi, (0 : ℂ)) with hy
  have hyc : y ∈ greatCircle.complement :=
    (tube 0).exterior_subset_coe_complement (exteriorPoint_mem _)
  have hyw : (wCoord (y : EuclideanSpace ℝ (Fin 4))).re < 0 := by
    rw [hy, wCoord_exteriorPoint, CircleLog.retract_of_mem (by simp)]
    simp
  have himg : IsPreconnected (φ '' (tube 0).exterior) :=
    isPreconnected_exterior.image _ (hφ.continuousOn.mono fun z hz =>
      (tube 0).exterior_subset_coe_complement hz)
  have hdisc : IsPreconnected (range fun w : ℂ => T' 0 (0, w)) :=
    isPreconnected_range ((T'.continuous 0).comp (continuous_const.prodMk continuous_id))
  have hext : ∀ z ∈ (tube 0).exterior, φ z ∈ connectedComponent (φ y) := fun z hz =>
    himg.subset_connectedComponent ⟨y, exteriorPoint_mem _, rfl⟩ ⟨z, hz, rfl⟩
  have hone : T' 0 (0, 1) ∈ connectedComponent (φ y) := by
    have h1 := hT' 0 0 0
    simp at h1
    rw [h1]
    refine hext _ ((mem_exterior_tube_iff 0 _).2 ?_)
    rw [sndSq_tube]
    norm_num
  refine ⟨φ y, fun w => ⟨?_, fun hw => ?_⟩, fun ζ => ⟨hext _ (exteriorPoint_mem _), fun hζ => ?_⟩⟩
  · have h1 := hdisc.subset_connectedComponent (mem_range_self (1 : ℂ)) (mem_range_self w)
    rwa [connectedComponent_eq hone]
  all_goals rw [mem_singleton_iff] at *
  · rcases eq_or_ne w 0 with rfl | hw0
    · exact core_notMem_image hr 0 0 ⟨y, hyc, hw.symm⟩
    · obtain ⟨a, θ, he⟩ := SurgeryData.exists_exp_eq hw0
      rw [← he, hT'] at hw
      have he' := hφ.injOn ((tube 0).mem_complement 0 _ (Complex.exp_ne_zero _)) hyc hw
      rw [← he'] at hyw
      change (wCoord (tubeFun 0 _)).re < 0 at hyw
      rw [wCoord_tubeFun] at hyw
      simp [twist, ← Complex.ofReal_exp] at hyw
      have := mul_pos (inv_pos.2 (rho_pos (-θ, Complex.exp (a : ℂ)))) (Real.exp_pos a)
      simp [← Complex.ofReal_exp] at this
      linarith
  · have he := hφ.injOn ((tube 0).exterior_subset_coe_complement (exteriorPoint_mem _)) hyc hζ
    rw [← he, wCoord_exteriorPoint] at hyw
    simp at hyw
    linarith [Real.sqrt_nonneg (1 - ‖CircleLog.retract ζ‖ ^ 2 / 2)]

include hφ hT' in
/-- **Homologous fields have the same degree.** -/
theorem HasSphereDegree.congr (hρ : 1 ≤ ρ) (hGG : Homologous (𝓡 3) G G')
    (hG : IsRelativeVectorField (𝓡 3) G) (h : HasSphereDegree φ T' ρ G d) :
    HasSphereDegree φ T' ρ G' d := by
  have := hφ.1
  obtain ⟨x₀, hxi, hxo⟩ := exists_not_mem_sphere hφ hT'
  obtain ⟨F, hF, hF0, hF01⟩ := hGG x₀
  obtain ⟨k, hk⟩ := exists_common_degree hφ hT' (F := F) (r := fun _ => ρ) (A := connectedComponent x₀ \ {x₀})
    continuousOn_const (fun _ _ => hρ) hF (fun t ht x hx => (hF0 t ht x hx).1) hxi hxo
  have e : ∀ {F₁ F₂ : ∀ x : M, TangentSpace (𝓡 3) x}, (∀ x ∈ connectedComponent x₀ \ {x₀}, F₁ x = F₂ x) →
      HasSphereDegree φ T' ρ F₁ k → HasSphereDegree φ T' ρ F₂ k := by
    intro F₁ F₂ he hd
    have e1 : outerReading φ F₁ ρ = outerReading φ F₂ ρ := funext fun ζ => by
      simp only [outerReading, exteriorDisc, pullBack, he _ (hxo _)]
    have e2 : innerReading T' F₁ ρ = innerReading T' F₂ ρ := funext fun ζ => by
      simp only [innerReading, Knot.Tube.coords, he _ (hxi _)]
    unfold HasSphereDegree at hd ⊢
    rwa [← e1, ← e2]
  have h0 := e (fun x hx => (hF01 x hx).1) (hk 0 ⟨le_rfl, zero_le_one⟩)
  rw [h.unique hφ hT' hG.2.1 hρ h0]
  exact e (fun x hx => (hF01 x hx).2) (hk 1 ⟨zero_le_one, le_rfl⟩)

include hφ hT' in
/-- **The opposite field has the opposite degree.** -/
theorem HasSphereDegree.neg (hG : ∀ x, G x ≠ 0) (hρ : 1 ≤ ρ)
    (h : HasSphereDegree φ T' ρ G d) : HasSphereDegree φ T' ρ (fun x => -G x) (-d) := by
  obtain ⟨a, a', ha, ha', hax, hax', hw⟩ := h
  have eo : ∀ ζ, outerReading φ (fun x => -G x) ρ ζ = -outerReading φ G ρ ζ := fun ζ => by
    simp only [outerReading, exteriorDisc, pullBack, map_neg, smul_neg]
  have ei : ∀ ζ, innerReading T' (fun x => -G x) ρ ζ = -innerReading T' G ρ ζ := fun ζ => by
    simp only [innerReading, Knot.Tube.coords, map_neg]
    exact frameChange_neg _ _
  have hor : ∀ {s : ℂ → ℂ × ℂ}, ContinuousOn s (closedBall 0 1) →
      ContinuousOn (fun ζ => orth (s ζ)) (closedBall 0 1) := fun hs =>
    (Complex.continuous_conj.comp_continuousOn hs.snd).neg.prodMk
      (Complex.continuous_conj.comp_continuousOn hs.fst)
  refine ⟨fun ζ => orth (a ζ), fun ζ => orth (a' ζ), hor ha, hor ha',
    fun ζ hζ => ⟨eo ζ ▸ (hax ζ hζ).1.orth, orth_ne_zero (hax ζ hζ).2⟩,
    fun ζ hζ => ⟨ei ζ ▸ (hax' ζ hζ).1.orth, orth_ne_zero (hax' ζ hζ).2⟩, ?_⟩
  obtain ⟨ℓ, hℓ, he, hn⟩ := hw.conj
  refine ⟨ℓ, hℓ, fun θ => (he θ).trans ?_, hn⟩
  have hm := rim_mem θ
  have hh := eq_spinorFactor (outerReading_ne_zero hφ (hG _)) (hax _ hm).1 (hax _ hm).2
    ((outerReading_rim hφ hT' hρ θ) ▸ (hax' _ hm).1)
  set μ := spinorFactor (a (rim θ)) (a' (rim θ))
  dsimp only
  rw [show orth (a' (rim θ)) = (conj μ * (orth (a (rim θ))).1, conj μ * (orth (a (rim θ))).2) by
    rw [hh]
    simp [orth], spinorFactor_mul (orth_ne_zero (hax _ hm).2)]

include hφ hT' in
/-- **The degree from those of the halves.** -/
theorem HasSphereDegree.eq_sub (hG : ∀ x, G x ≠ 0) (hρ : 1 ≤ ρ) {m l : ℤ}
    (h : HasSphereDegree φ T' ρ G d) (hm : HasPoleDegree (innerReading T' G ρ) m)
    (hl : HasPoleDegree (outerReading φ G ρ) l) : d = m - l := by
  obtain ⟨a, a', ha, ha', hax, hax', hw⟩ := h
  have h1 := hm.winds_of_lift (fun ζ _ => innerReading_ne_zero hG ρ ζ) ha' hax'
  have h2 := hl.winds_of_lift (fun ζ _ => outerReading_ne_zero hφ (hG _)) ha hax
  obtain ⟨ℓ, hℓ, he, hn⟩ := hw.mul h2
  have h3 : Winds (fun θ => (a' (rim θ)).1) (d + l) := by
    refine ⟨ℓ, hℓ, fun θ => (he θ).trans ?_, hn⟩
    have hm := rim_mem θ
    exact (congrArg Prod.fst (eq_spinorFactor (outerReading_ne_zero hφ (hG _)) (hax _ hm).1
      (hax _ hm).2 ((outerReading_rim hφ hT' hρ θ) ▸ (hax' _ hm).1))).symm
  have := h1.unique h3
  omega

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pole degree of the outer reading. -/
theorem hasPoleDegree_outerReading {n : ℤ}
    (h : HasPoleDegree (fun ζ => exteriorDisc (pullBack φ G) ((outerScale ρ : ℂ) * ζ)) n) :
    HasPoleDegree (outerReading φ G ρ) (-n) :=
  h.conj_smul (by positivity)

end Manifold3.ZeroSurgery
