/-
Fields of the surgery framed by zero are classified by their degree on the meridian sphere.
-/
import Canon.Lemmas.EulerStructure.DiscPush
import Canon.Lemmas.EulerStructure.PunctureMove
import Canon.Lemmas.EulerStructure.ZeroSurgery.SphereDegree
import Canon.Lemmas.EulerStructure.ZeroSurgery.Straight
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Topology.SpinorHomotopy

/-!
# The classification by the degree

Two fields without zeros of the surgery along the great circle framed by `0` with the same degree
on the meridian sphere are homologous: straightened on the new solid torus, they are homotopic
on the disc of the exterior relative to its circle, so off one point of the exterior.

## Main results

* `Manifold3.ZeroSurgery.homologous_of_hasSphereDegree`: the classification.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter PoleDegree EulerVect ComplexConjugate SmoothEulerStructure

noncomputable section

namespace Manifold3.ZeroSurgery

open Knot.SphereTube ChargeDetermined UnknotCharge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K}
  {G G₁ G₂ : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The field runs against the core on the new solid torus. -/
def IsStraight (T' : Knot.Tube K) (G : ∀ x : M, TangentSpace (𝓡 3) x) : Prop :=
  ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → T'.coords 0 G p = (-1, 0)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The inner reading of a straight field. -/
theorem innerReading_straight (hG : IsStraight T' G) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    innerReading T' G 1 ζ =
      (-(1 - 2 * ‖ζ‖ ^ 2), -((‖ζ‖ : ℂ) * Complex.I * ζ)) := by
  rw [innerReading, Complex.ofReal_one, one_mul, hG (0, ζ) hζ, frameChange, min_eq_left hζ]
  refine Prod.ext ?_ ?_
  · simp
    ring
  · simp
    ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- The inner half of a straight field has the degree `-1`. -/
theorem hasPoleDegree_innerReading_straight (hG : IsStraight T' G) :
    HasPoleDegree (innerReading T' G 1) (-1) := by
  have h := hasPoleDegree_model (m := fun ζ : ℂ => -(1 - 2 * ‖ζ‖ ^ 2))
    (k := fun ζ : ℂ => -((‖ζ‖ : ℂ) * Complex.I * ζ)) (by fun_prop) (by fun_prop)
    (fun ζ _ hζ t _ e => ?_) (by simp)
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, Left.neg_pos_iff, show ¬ ((1 : ℝ) < 0) by norm_num, if_false] at h
    obtain ⟨s, hs, hsx, hw⟩ := h
    exact ⟨s, hs, fun z hz => by
      rw [innerReading_straight hG (mem_closedBall_zero_iff.1 hz)]; exact hsx z hz, hw⟩
  · have e' : (((1 - t) * -‖ζ‖ : ℝ) : ℂ) * Complex.I + (t : ℂ) = 0 := by
      refine (mul_eq_zero.1 (?_ : ((((1 - t) * -‖ζ‖ : ℝ) : ℂ) * Complex.I + (t : ℂ)) * ζ = 0)
        ).resolve_right hζ
      push_cast at e ⊢
      linear_combination e
    have h1 := congrArg Complex.re e'
    have h2 := congrArg Complex.im e'
    simp at h1 h2
    rw [h1] at h2
    norm_num at h2
    exact hζ h2

variable (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
  (hT' : IsNewTube φ T')

include hφ hT' in
/-- On the circle of the exterior disc a straight field is not vertical. -/
theorem exteriorDisc_straight_snd_ne_zero (hG : IsStraight T' G) (θ : ℝ) :
    (exteriorDisc (pullBack φ G) (rim θ)).2 ≠ 0 := by
  intro e
  have h := congrArg Prod.snd (outerReading_rim hφ hT' le_rfl (G := G) (-θ))
  rw [innerReading_straight hG (norm_rim (-θ)).le] at h
  have hc : conj (rim (-θ)) = rim θ := by
    rw [rim, rim, ← Complex.exp_conj]
    simp
  simp only [outerReading, hc, show outerScale 1 = 1 by norm_num [outerScale], Complex.ofReal_one,
    one_mul, Prod.smul_snd, e, smul_zero, norm_rim, zero_eq_neg, mul_eq_zero, Complex.I_ne_zero,
    false_or] at h
  exact norm_ne_zero_iff.1 (by rw [norm_rim]; exact one_ne_zero) h

include hφ hT' in
/-- The degree of a straight field from that of its exterior disc. -/
theorem exists_degree_straight (hG : IsRelativeVectorField (𝓡 3) G) (hs : IsStraight T' G)
    {d : ℤ} (hd : HasSphereDegree φ T' 1 G d) :
    HasPoleDegree (exteriorDisc (pullBack φ G)) (d + 1) := by
  have hc : ContinuousOn (exteriorDisc (pullBack φ G)) (closedBall 0 1) := by
    have hγ : Continuous fun ζ : ℂ => exteriorPoint (1, ζ) :=
      continuous_exteriorPoint.comp (continuous_const.prodMk continuous_id)
    exact continuousOn_fieldCoord_pullBack hφ (F := fun _ => G) hγ.continuousOn
      (fun ζ _ => (tube 0).exterior_subset_coe_complement (exteriorPoint_mem _))
      (hG.1.comp_continuousOn (hφ.continuousOn.comp hγ.continuousOn
        fun ζ _ => (tube 0).exterior_subset_coe_complement (exteriorPoint_mem _)))
  obtain ⟨n, hn⟩ := exists_hasPoleDegree hc (fun ζ _ h => hG.2.1 _
    ((pullBack_eq_zero_iff (bijective_mfderiv hφ
      ((tube 0).exterior_subset_coe_complement (exteriorPoint_mem _)))).1
        (fieldCoord_eq_zero_iff.1 h))) (exteriorDisc_straight_snd_ne_zero hφ hT' hs)
  have h1 : HasPoleDegree (fun ζ =>
      exteriorDisc (pullBack φ G) ((outerScale 1 : ℂ) * ζ)) n := by
    simpa [outerScale, show (2 : ℝ) / (1 + 1) = 1 by norm_num] using hn
  have := hd.eq_sub hφ hT' hG.2.1 le_rfl (hasPoleDegree_innerReading_straight hs)
    (hasPoleDegree_outerReading h1)
  rwa [show d + 1 = n by omega]

/-- The tube of the second circle, whose closed solid torus is the exterior. -/
def dualCoreTube : Knot.Tube (greatCircle.mapDiffeo Kirby.swapDiffeomorph) :=
  (tube 0).mapDiffeo Kirby.swapDiffeomorph

/-- The value of `Q` at a point of the tube of the second circle. -/
theorem sndSq_dualCoreTube (p : ℝ × ℂ) :
    sndSq (dualCoreTube 0 p) = (1 + ‖p.2‖ ^ 2)⁻¹ := by
  show sndSq (Kirby.swapDiffeomorph (tube 0 0 p) : sphere _ 1) = _
  rw [sndSq_swap, sndSq_tube]
  field_simp
  ring

/-- A point with `Q > 1/2` lies in the open solid torus of the second circle. -/
theorem mem_openTube_dualCoreTube_iff {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    y ∈ dualCoreTube.openTube ↔ 1 / 2 < sndSq y := by
  constructor
  · intro hy
    obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hy
    obtain rfl := Subsingleton.elim i 0
    rw [mem_ball_zero_iff] at hp
    rw [sndSq_dualCoreTube, one_div, inv_lt_inv₀ two_pos (by positivity)]
    nlinarith [norm_nonneg p.2]
  · intro hy
    have hs : sndSq (Kirby.swapDiffeomorph y : sphere _ 1) = 1 - sndSq y := sndSq_swap y
    obtain ⟨p, hp⟩ := exists_twistedTube_eq 0 (Kirby.swapDiffeomorph y) (by rw [hs]; linarith)
    have hy' : dualCoreTube 0 p = y := by
      show Kirby.swapDiffeomorph (tube 0 0 p) = y
      rw [hp]
      refine Subtype.ext ?_
      change Manifold.swapPairs (Manifold.swapPairs (y : EuclideanSpace ℝ (Fin 4))) = _
      simp only [Manifold.swapPairs_apply]
      ext i
      fin_cases i <;> simp
    rw [← hy', sndSq_dualCoreTube, one_div, inv_lt_inv₀ two_pos (by positivity)] at hy
    refine mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, hy'⟩
    nlinarith [norm_nonneg p.2]

/-- The meridian disc of the tube of the second circle is the spanning disc of the exterior. -/
theorem dualCoreTube_disc {z : ℂ} (hz : ‖z‖ ≤ 1) :
    dualCoreTube 0 (0, z) =
      exteriorPoint (1, ((Real.sqrt 2 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * z) := by
  set c := Real.sqrt 2 / Real.sqrt (1 + ‖z‖ ^ 2)
  have hs : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hn : ‖(c : ℂ) * z‖ = c * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsq : (c * ‖z‖) ^ 2 = 2 * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
    rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
    ring
  have hret : CircleLog.retract ((c : ℂ) * z) = c * z := by
    refine CircleLog.retract_of_mem (mem_closedBall_zero_iff.2 ?_)
    rw [hn, ← sq_le_one_iff₀ (by positivity), hsq, div_le_one (by positivity)]
    nlinarith [norm_nonneg z]
  refine Subtype.ext ?_
  change Manifold.swapPairs (tubeFun 0 (0, z)) = UnknotSurgery.ofCoords _ _
  rw [hret, hn, hsq]
  have hR : rho (0, z) = Real.sqrt (1 + ‖z‖ ^ 2) := rfl
  have h1 : Real.sqrt (1 - 2 * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) / 2) =
      (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ := by
    rw [← Real.sqrt_inv]
    congr 1
    field_simp
    ring
  rw [h1, Manifold.swapPairs_apply]
  ext i
  fin_cases i <;>
    simp [UnknotSurgery.ofCoords, tubeFun_apply_zero, tubeFun_apply_one, tubeFun_apply_two,
      tubeFun_apply_three, hR, twist, ← mul_assoc] <;>
    simp only [c] <;> field_simp <;> simp

/-- The vector of `ℝ³` of a pair. -/
def unpair (h : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[h.1, h.2.re, h.2.im]

/-- The frame of the coordinates of a vector gives the vector back. -/
theorem quatFrame_unpair_fieldCoord {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (v : TangentSpace (𝓡 3) y) : Manifold.quatFrame y (unpair (fieldCoord y v)) = v := by
  have h : unpair (fieldCoord y v) = (Manifold.quatFrame y).symm v := by
    ext i
    fin_cases i <;> simp [unpair, fieldCoord, pairOf]
  rw [h, LinearEquiv.apply_symm_apply]

include hφ hT' in
/-- A point of the image lies on the new solid torus exactly when its preimage does on the old
one. -/
theorem sndSq_le_half_of_mem {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ greatCircle.complement) {q : ℝ × ℂ} (hq : ‖q.2‖ ≤ 1) (e : T' 0 q = φ y) :
    sndSq y ≤ 1 / 2 := by
  have := hφ.1
  have hr := range_eq_complement hφ hT'
  have hq0 : q.2 ≠ 0 := fun h => core_notMem_image hr 0 q.1
    ⟨y, hy, by rw [← e, ← h]⟩
  obtain ⟨a, θ, he⟩ := SurgeryData.exists_exp_eq hq0
  rw [show q = (q.1, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) from Prod.ext rfl he.symm,
    hT'] at e
  have h := hφ.injOn ((tube 0).mem_complement 0 _ (Complex.exp_ne_zero _)) hy e
  rw [← h, sndSq_tube]
  have hn : ‖Complex.exp ((a : ℂ) + (q.1 : ℂ) * Complex.I)‖ = ‖q.2‖ := by
    rw [← he]
    simp [Complex.norm_exp]
  dsimp only
  rw [hn, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg q.2]

omit [IsManifold (𝓡 3) ∞ M] in
include hT' in
/-- A point of the exterior side of the new solid torus lies in it. -/
theorem exists_mem_solidTorus {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ greatCircle.complement) (h : sndSq y ≤ 1 / 2) :
    ∃ q : ℝ × ℂ, ‖q.2‖ ≤ 1 ∧ T' 0 q = φ y := by
  obtain ⟨p, rfl⟩ := exists_twistedTube_eq 0 y (by linarith)
  have hp : p.2 ≠ 0 := fun h0 => (Knot.Link.mem_complement _ _).1 hy 0 p.1 (by
    rw [← (tube 0).core, show p = (p.1, 0) from Prod.ext rfl h0])
  have hn : ‖p.2‖ ≤ 1 := by
    rw [sndSq_tube, div_le_iff₀ (by positivity)] at h
    nlinarith [norm_nonneg p.2]
  obtain ⟨a, t, he⟩ := SurgeryData.exists_exp_eq hp
  refine ⟨(t, Complex.exp ((a : ℂ) + ((-p.1 : ℝ) : ℂ) * Complex.I)), ?_, ?_⟩
  · rw [← he] at hn
    simpa [Complex.norm_exp] using hn
  · rw [hT', neg_neg, he]

include hφ hT' in
/-- A homotopy of the exterior off a point is carried to the manifold. -/
theorem homologous_of_exterior_homotopy (h₁ : IsRelativeVectorField (𝓡 3) G₁)
    (h₂ : IsRelativeVectorField (𝓡 3) G₂) (hs₁ : IsStraight T' G₁) (hs₂ : IsStraight T' G₂)
    {H' : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ × ℂ}
    (hH' : ContinuousOn H' (Icc 0 1 ×ˢ
      ((greatCircle.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) \
        {dualCoreTube 0 (π, 0)})))
    (hH'0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ
      ((greatCircle.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) \
        {dualCoreTube 0 (π, 0)}), H' q ≠ 0)
    (hH'e : ∀ y ∈ (greatCircle.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) \
        {dualCoreTube 0 (π, 0)},
      H' (0, y) = fieldCoord y (pullBack φ G₁ y) ∧ H' (1, y) = fieldCoord y (pullBack φ G₂ y))
    (hH'out : ∀ s, ∀ y ∈ (greatCircle.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      y ∉ dualCoreTube.openTube → H' (s, y) = fieldCoord y (pullBack φ G₁ y)) :
    Homologous (𝓡 3) G₁ G₂ := by
  classical
  have := hφ.1
  have hr := range_eq_complement hφ hT'
  set A := (greatCircle.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  set y₀ := dualCoreTube 0 (π, 0) with hy₀
  set e : greatCircle.complement → M := fun y => φ y
  let F : ℝ → ∀ x : M, TangentSpace (𝓡 3) x := fun s x =>
    if hx : x ∈ range e then
      (mfderiv (𝓡 3) (𝓡 3) φ hx.choose
        (Manifold.quatFrame (hx.choose : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (unpair (H' (s, hx.choose)))) : EuclideanSpace ℝ (Fin 3))
    else G₁ x
  have hFφ : ∀ s, ∀ y ∈ A, (F s (φ y) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) φ y (Manifold.quatFrame y (unpair (H' (s, y)))) := fun s y hy => by
    have hx : φ y ∈ range e := ⟨⟨y, hy⟩, rfl⟩
    refine (dif_pos hx).trans ?_
    have h1 : (hx.choose : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y :=
      hφ.injOn hx.choose.2 hy hx.choose_spec
    rw [h1]
  have hback : ∀ {G : ∀ x : M, TangentSpace (𝓡 3) x}, ∀ y ∈ A,
      (mfderiv (𝓡 3) (𝓡 3) φ y (Manifold.quatFrame y (unpair (fieldCoord y (pullBack φ G y)))) :
        EuclideanSpace ℝ (Fin 3)) = G (φ y) := fun {G} y hy => by
    rw [quatFrame_unpair_fieldCoord, show (pullBack φ G y : EuclideanSpace ℝ (Fin 3)) = _ from
      pullBack_eq (bijective_mfderiv hφ hy)]
    exact (diffEquiv (bijective_mfderiv hφ hy)).apply_symm_apply _
  set x₀ := φ y₀
  have hAne : ∀ y ∈ A, φ y ≠ x₀ → y ∈ A \ {y₀} := fun y hy hne =>
    ⟨hy, fun h => hne (congrArg φ h)⟩
  have hcore : ∀ x, x ∉ range e → ∃ t, T' 0 (t, 0) = x := fun x hx => by
    rw [hr, SetLike.mem_coe, Knot.Link.mem_complement] at hx
    push Not at hx
    obtain ⟨i, t, rfl⟩ := hx
    obtain rfl := Subsingleton.elim i 0
    exact ⟨t, T'.core 0 t⟩
  have hFZ : ∀ s q, ‖q.2‖ ≤ 1 → T' 0 q ≠ x₀ → F s (T' 0 q) = G₁ (T' 0 q) := fun s q hq hne => by
    by_cases hx : T' 0 q ∈ range e
    · obtain ⟨⟨y, hy⟩, hey⟩ := hx
      change φ y = T' 0 q at hey
      have hle := sndSq_le_half_of_mem hφ hT' hy hq hey.symm
      rw [← hey] at hne ⊢
      rw [show (F s (φ y) : EuclideanSpace ℝ (Fin 3)) = _ from hFφ s y hy,
        hH'out s y hy fun h => absurd (mem_openTube_dualCoreTube_iff.1 h) (by linarith)]
      exact hback y hy
    · exact dif_neg hx
  refine homologous_of_homotopy_off_point h₁ h₂ x₀ (F := F) ?_ (fun s hs x hx => ?_)
    fun x hx => ?_
  · rintro ⟨s, x⟩ ⟨hs, hx⟩
    by_cases hxr : x ∈ range e
    · obtain ⟨⟨y, hy⟩, rfl⟩ := hxr
      obtain ⟨-, -, _, _, _, he, -⟩ := id hφ
      set P : ℝ × greatCircle.complement → ℝ × M := fun q => (q.1, e q.2)
      set S := Icc (0 : ℝ) 1 ×ˢ ({x₀}ᶜ : Set M)
      have hsec : ContinuousOn (fun q : ℝ × greatCircle.complement =>
          (⟨(q.2 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
            Manifold.quatFrame _ (unpair (H' (q.1, q.2)))⟩ :
              TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) (P ⁻¹' S) := by
        have hu : Continuous unpair := by
          unfold unpair
          fun_prop
        exact Manifold.continuous_quatFrame.comp_continuousOn
          ((continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
            (hu.comp_continuousOn (hH'.comp (continuous_fst.prodMk
              (continuous_subtype_val.comp continuous_snd)).continuousOn
              fun q hq => ⟨hq.1, hAne _ q.2.2 hq.2⟩)))
      have htm : ContinuousOn (tangentMap (𝓡 3) (𝓡 3) φ)
          (Bundle.TotalSpace.proj ⁻¹' A) := by
        refine (ContMDiffOn.continuousOn_tangentMapWithin (n := ∞)
          (fun z hz => (contMDiffAt hφ hz).contMDiffWithinAt) (by simp)
          greatCircle.complement.isOpen.uniqueMDiffOn).congr fun z hz => ?_
        exact (tangentMapWithin_eq_tangentMap (greatCircle.complement.isOpen.uniqueMDiffOn _ hz)
          ((contMDiffAt hφ hz).mdifferentiableAt (by simp))).symm
      have hlift : ContinuousOn (fun q : ℝ × greatCircle.complement =>
          (⟨(P q).2, F (P q).1 (P q).2⟩ : TangentBundle (𝓡 3) M)) (P ⁻¹' S) :=
        (htm.comp hsec fun q _ => q.2.2).congr fun q _ =>
          Bundle.TotalSpace.ext rfl (heq_of_eq (hFφ q.1 _ q.2.2))
      have hle : 𝓝[S] (s, e ⟨y, hy⟩) ≤ Filter.map P (𝓝[P ⁻¹' S] (s, ⟨y, hy⟩)) := by
        have ho : IsOpenMap P := IsOpenMap.id.prodMap he.isOpenMap
        rw [nhdsWithin, nhdsWithin, ← comap_principal, Filter.push_pull]
        exact inf_le_inf_right _ (ho.nhds_le _)
      exact Tendsto.mono_left (tendsto_map'_iff.2 (hlift (s, ⟨y, hy⟩) ⟨hs, hx⟩)) hle
    · obtain ⟨t, rfl⟩ := hcore x hxr
      refine ((h₁.1.comp continuous_snd).continuousWithinAt).congr_of_eventuallyEq ?_
        (Bundle.TotalSpace.ext rfl (heq_of_eq (dif_neg hxr)))
      have ho : T'.openTube ∈ 𝓝 (T' 0 (t, 0)) := T'.isOpen_openTube.mem_nhds
        (mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, by simp⟩, rfl⟩)
      filter_upwards [nhdsWithin_le_nhds (prod_mem_nhds univ_mem ho), self_mem_nhdsWithin]
        with q hq hq'
      obtain ⟨i, p, ⟨-, hp⟩, hpe⟩ := mem_iUnion.1 hq.2
      obtain rfl := Subsingleton.elim i 0
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show F q.1 q.2 = G₁ q.2
      rw [← hpe]
      exact hFZ q.1 p (mem_closedBall_zero_iff.1 (ball_subset_closedBall hp)) (hpe ▸ hq'.2)
  · by_cases hxr : x ∈ range e
    · obtain ⟨⟨y, hy⟩, rfl⟩ := hxr
      intro h0
      have h := (hFφ s y hy).symm.trans h0
      have h' : Manifold.quatFrame y (unpair (H' (s, y))) = 0 :=
        (diffEquiv (bijective_mfderiv hφ hy)).map_eq_zero_iff.1 h
      have h'' := (Manifold.quatFrame y).map_eq_zero_iff.1 h'
      refine hH'0 (s, y) ⟨hs, hAne y hy hx⟩ (Prod.ext ?_ (Complex.ext ?_ ?_))
      · simpa [unpair] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h''
      · simpa [unpair] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h''
      · simpa [unpair] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h''
    · rw [show F s x = G₁ x from dif_neg hxr]
      exact h₁.2.1 x
  · by_cases hxr : x ∈ range e
    · obtain ⟨⟨y, hy⟩, rfl⟩ := hxr
      obtain ⟨e0, e1⟩ := hH'e y (hAne y hy hx)
      refine ⟨(hFφ 0 y hy).trans ?_, (hFφ 1 y hy).trans ?_⟩
      · rw [e0]; exact hback y hy
      · rw [e1]; exact hback y hy
    · obtain ⟨t, rfl⟩ := hcore x hxr
      refine ⟨dif_neg hxr, (dif_neg hxr).trans ?_⟩
      rw [← T'.mfderiv_coords 0 (u := G₁), ← T'.mfderiv_coords 0 (u := G₂), hs₁ _ (by simp),
        hs₂ _ (by simp)]


include hφ hT' in
/-- **Straight fields with the same degree are homologous.** -/
theorem homologous_of_straight (h₁ : IsRelativeVectorField (𝓡 3) G₁)
    (h₂ : IsRelativeVectorField (𝓡 3) G₂) (hs₁ : IsStraight T' G₁) (hs₂ : IsStraight T' G₂)
    {d : ℤ} (hd₁ : HasSphereDegree φ T' 1 G₁ d) (hd₂ : HasSphereDegree φ T' 1 G₂ d) :
    Homologous (𝓡 3) G₁ G₂ := by
  classical
  have := hφ.1
  have hr := range_eq_complement hφ hT'
  set A := (greatCircle.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) with hA
  set f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ × ℂ :=
    fun y => fieldCoord y (pullBack φ G₁ y)
  set f' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ × ℂ :=
    fun y => fieldCoord y (pullBack φ G₂ y)
  have hf : ∀ {G : ∀ x : M, TangentSpace (𝓡 3) x}, IsRelativeVectorField (𝓡 3) G →
      ContinuousOn (fun y => fieldCoord y (pullBack φ G y)) A ∧
        ∀ y ∈ A, fieldCoord y (pullBack φ G y) ≠ 0 := fun {G} hG =>
    ⟨continuousOn_fieldCoord_pullBack hφ (F := fun _ => G) continuousOn_id (fun _ h => h)
      (hG.1.comp_continuousOn hφ.continuousOn),
      fun y hy h => hG.2.1 _ ((pullBack_eq_zero_iff (bijective_mfderiv hφ hy)).1
        (fieldCoord_eq_zero_iff.1 h))⟩
  have hsame : ∀ y ∈ A, sndSq y ≤ 1 / 2 → G₂ (φ y) = G₁ (φ y) := fun y hy hle => by
    obtain ⟨q, hq, e⟩ := exists_mem_solidTorus hT' hy hle
    rw [← e, ← T'.mfderiv_coords 0 (u := G₁), ← T'.mfderiv_coords 0 (u := G₂), hs₁ q hq, hs₂ q hq]
  have hfeq : ∀ y ∈ A, sndSq y ≤ 1 / 2 → f' y = f y := fun y hy hle => by
    simp only [f, f', pullBack, hsame y hy hle]
  have hVA : dualCoreTube.closedTube ⊆ A := fun y hy => by
    obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hy
    obtain rfl := Subsingleton.elim i 0
    rw [hA, SetLike.mem_coe, UnknotSurgery.mem_complement_greatCircle]
    intro h0
    have := sndSq_eq_norm_sq ((dualCoreTube 0 p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))
    rw [sndSq_dualCoreTube, h0, norm_zero] at this
    simp at this
    nlinarith [sq_nonneg ‖p.2‖]
  -- the discs of the two fields
  set f₁ := exteriorDisc (pullBack φ G₁)
  set f₂ := exteriorDisc (pullBack φ G₂)
  have hce : ∀ ζ, exteriorPoint (1, ζ) ∈ A := fun ζ =>
    (tube 0).exterior_subset_coe_complement (exteriorPoint_mem _)
  have hγ : Continuous fun ζ : ℂ => exteriorPoint (1, ζ) :=
    continuous_exteriorPoint.comp (continuous_const.prodMk continuous_id)
  obtain ⟨H, hH, hH0, hHe, hHr⟩ := exists_homotopy_rel_rim (f := f₁) (g := f₂)
    ((hf h₁).1.comp hγ.continuousOn fun ζ _ => hce ζ)
    ((hf h₂).1.comp hγ.continuousOn fun ζ _ => hce ζ)
    (fun ζ _ => (hf h₁).2 _ (hce ζ)) (fun ζ _ => (hf h₂).2 _ (hce ζ))
    (fun θ => not_south_of_snd_ne_zero (exteriorDisc_straight_snd_ne_zero hφ hT' hs₁ θ))
    (fun θ => hfeq _ (hce _) (by
      rw [sndSq_exteriorPoint, CircleLog.retract_of_mem (rim_mem θ), norm_rim]
      norm_num))
    (exists_degree_straight hφ hT' h₁ hs₁ hd₁) (exists_degree_straight hφ hT' h₂ hs₂ hd₂)
  set sc : ℂ → ℂ := fun z => ((Real.sqrt 2 / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * z with hsc
  have hscc : Continuous sc := (Complex.continuous_ofReal.comp (continuous_const.div
    (by fun_prop) fun z => (Real.sqrt_pos.2 (by positivity)).ne')).mul continuous_id
  have hscn : ∀ z : ℂ, ‖sc z‖ = Real.sqrt 2 / Real.sqrt (1 + ‖z‖ ^ 2) * ‖z‖ := fun z => by
    rw [hsc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hscm : ∀ z ∈ closedBall (0 : ℂ) 1, sc z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [hscn, div_mul_eq_mul_div, div_le_one (Real.sqrt_pos.2 (by positivity)),
      Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith [norm_nonneg z]
  have hsc1 : ∀ z : ℂ, ‖z‖ = 1 → sc z = z := fun z hz => by
    simp only [hsc, hz]
    norm_num
  obtain ⟨H', hH', hH'0, hH'e, hH'out⟩ := dualCoreTube.exists_homotopy_off_point_of_disc hVA
    (f := f) (f' := f') (hf h₁).1 (hf h₂).1 (hf h₁).2 (hf h₂).2
    (fun y hy hn => hfeq y hy (le_of_not_gt fun h => hn (mem_openTube_dualCoreTube_iff.2 h)))
    (K := fun q => H (q.1, sc q.2))
    (hH.comp (continuous_fst.prodMk (hscc.comp continuous_snd)).continuousOn
      fun q hq => ⟨hq.1, hscm _ hq.2⟩)
    (fun q hq => hH0 _ ⟨hq.1, hscm _ hq.2⟩)
    (fun z hz => by
      rw [dualCoreTube_disc (mem_closedBall_zero_iff.1 hz)]
      exact hHe _ (hscm z hz))
    (fun s hs z hz => by
      have e1 := hsc1 z hz
      obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).1 hz
      dsimp only
      rw [e1, dualCoreTube_disc hz.le]
      exact (hHr s hs θ).trans (congrArg (fun ζ => f (exteriorPoint (1, ζ))) e1.symm))
  exact homologous_of_exterior_homotopy hφ hT' h₁ h₂ hs₁ hs₂ hH' hH'0 hH'e hH'out

include hφ hT' in
/-- **Fields with the same degree are homologous.** -/
theorem homologous_of_hasSphereDegree (h₁ : IsRelativeVectorField (𝓡 3) G₁)
    (h₂ : IsRelativeVectorField (𝓡 3) G₂) {d : ℤ} (hd₁ : HasSphereDegree φ T' 1 G₁ d)
    (hd₂ : HasSphereDegree φ T' 1 G₂ d) : Homologous (𝓡 3) G₁ G₂ := by
  have := hφ.1
  obtain ⟨u, hu, h₁u, hus⟩ := T'.exists_straight h₁
  obtain ⟨v, hv, h₂v, hvs⟩ := T'.exists_straight h₂
  exact (h₁u.trans (homologous_of_straight hφ hT' hu hv hus hvs
    (hd₁.congr hφ hT' le_rfl h₁u h₁) (hd₂.congr hφ hT' le_rfl h₂v h₂))).trans h₂v.symm

end Manifold3.ZeroSurgery
