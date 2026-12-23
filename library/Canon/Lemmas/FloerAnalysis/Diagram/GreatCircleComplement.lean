/-
Two combinations of the bigons of two great circles: a disc with two concave corners, and a disc
with a region of coefficient minus one beside it, each as the multiplicities of a class.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Juxtaposition
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleDiscs

/-!
# Combinations of bigons on the Riemann sphere

The three other regions of the real circle and the unit circle make up, with the arcs between
them, the complement of the open upper half of the unit disc.  It is a closed disc with the two
crossings as concave corners, and it is the domain of the juxtaposition of the three bigons from
`1` to `-1`.

The first bigon, the second and the inverse of the third make up a class from `-1` to `1` with
coefficient one on the two halves of the unit disc and minus one on a region outside it.

## Main results

* `FloerAnalysis.GreatCircles.nonempty_closure_complement_homeomorph`: the disc.
* `FloerAnalysis.GreatCircles.exists_class_complement`: the class.
* `FloerAnalysis.GreatCircles.nonempty_closure_signed_homeomorph`,
  `FloerAnalysis.GreatCircles.exists_class_signed`: the disc and class with a negative
  coefficient.
-/

open Set Topology Metric Complex OnePoint
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace FloerAnalysis

namespace GreatCircles

open HeegaardFloer HeegaardFloer.SphereMaslov HeegaardFloer.WhitneyPath

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The function that is one on the three regions other than the first and zero on the first. -/
def complementWeight : OnePoint ℂ → ℤ := fun x => 1 - bigonWeight x

/-- The points of coefficient one are the points off the circles outside the first region. -/
theorem support_complementWeight :
    {q ∈ offCircles | complementWeight q = 1} = offCircles \ sphereRegion 0 := by
  ext q
  by_cases h : q ∈ sphereRegion 0 <;> simp [complementWeight, bigonWeight, indicator, h]

/-- A point of the closed half disc is in the closure of the open one. -/
theorem mem_closure_upperHalf {v : ℂ} (h₁ : 0 ≤ v.im) (h₂ : ‖v‖ ≤ 1) :
    v ∈ closure upperHalf := by
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n => (1 - 1 / (n + 2 : ℝ)) • v + (1 / (n + 2 : ℝ)) • (I / 2), fun n => ?_, ?_⟩
  · set t : ℝ := 1 / (n + 2 : ℝ) with ht
    have t0 : 0 < t := by positivity
    have t1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
    refine ⟨?_, ?_⟩
    · simp only [add_im, smul_im, smul_eq_mul, div_ofNat_im, I_im]
      nlinarith
    · refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t),
        Real.norm_of_nonneg t0.le, norm_div, norm_I, RCLike.norm_ofNat]
      nlinarith [norm_nonneg v]
  · have h0 : Filter.Tendsto (fun n : ℕ => 1 / (n + 2 : ℝ)) Filter.atTop (𝓝 0) := by
      simp_rw [one_div]
      exact (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using ((h0.const_sub 1).smul_const v).add (h0.smul_const (I / 2))

/-- A point of a closed region, given in the coordinate of its symmetry. -/
theorem mem_closure_sphereRegion (i : Fin 4) {v : ℂ} (h₁ : 0 ≤ v.im) (h₂ : ‖v‖ ≤ 1) :
    symmetryMap i v ∈ closure (sphereRegion i) := by
  rw [closure_sphereRegion]
  exact ⟨v, mem_closure_upperHalf h₁ h₂, rfl⟩

/-- The closure of the three regions is the complement of the first. -/
theorem closure_support_complementWeight :
    closure (offCircles \ sphereRegion 0) = (sphereRegion 0)ᶜ := by
  refine Subset.antisymm (closure_minimal (fun _ h => h.2) (isOpen_sphereRegion 0).isClosed_compl)
    fun x hx => ?_
  have key : ∀ i : Fin 4, i ≠ 0 → closure (sphereRegion i) ⊆
      closure (offCircles \ sphereRegion 0) := fun i hi => closure_mono fun q hq =>
    ⟨iUnion_sphereRegion ▸ mem_iUnion.2 ⟨i, hq⟩,
      fun h => disjoint_left.1 (disjoint_sphereRegion hi) hq h⟩
  induction x using OnePoint.rec with
  | infty =>
    refine key 2 (by decide) ?_
    have h := mem_closure_sphereRegion 2 (v := 0) le_rfl (by simp)
    simpa [symmetryMap, toBigon, sphereInv_zero] using h
  | coe v =>
    rcases le_total v.im 0 with him | him <;> rcases le_total ‖v‖ 1 with hn | hn
    · refine key 1 (by decide) ?_
      have h := mem_closure_sphereRegion 1 (v := -v) (by simpa using him) (by simpa using hn)
      simpa [symmetryMap, toBigon] using h
    · refine key 3 (by decide) ?_
      have hv : v ≠ 0 := fun h => by simp [h] at hn; linarith
      have h := mem_closure_sphereRegion 3 (v := v⁻¹)
        (by rw [inv_im]; exact div_nonneg (neg_nonneg.2 him) (normSq_nonneg v))
        (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hn)
      rwa [symmetryMap, toBigon_coe 3 (inv_ne_zero hv),
        show moved 3 v⁻¹ = v by simp [moved]] at h
    · rcases him.eq_or_lt with h0 | hpos
      · refine key 1 (by decide) ?_
        have h := mem_closure_sphereRegion 1 (v := -v) (by simp [← h0]) (by simpa using hn)
        simpa [symmetryMap, toBigon] using h
      · rcases hn.eq_or_lt with h1 | hlt
        · refine key 2 (by decide) ?_
          have hv : v ≠ 0 := fun h => by simp [h] at hpos
          have h := mem_closure_sphereRegion 2 (v := -v⁻¹)
            (by rw [neg_im, inv_im, neg_div, neg_neg]; exact div_nonneg hpos.le (normSq_nonneg v))
            (by rw [norm_neg, norm_inv, h1, inv_one])
          rwa [symmetryMap, toBigon_coe 2 (by simpa using hv),
            show moved 2 (-v⁻¹) = v by simp [moved]] at h
        · exact absurd ⟨v, moved_mem_regionSet (i := 0) (show v ∈ upperHalf from ⟨hpos, hlt⟩),
            rfl⟩ hx
    · refine key 2 (by decide) ?_
      have hv : v ≠ 0 := fun h => by simp [h] at hn; linarith
      have h := mem_closure_sphereRegion 2 (v := -v⁻¹)
        (by rw [neg_im, inv_im, neg_div, neg_neg]; exact div_nonneg him (normSq_nonneg v))
        (by rw [norm_neg, norm_inv]; exact inv_le_one_of_one_le₀ hn)
      rwa [symmetryMap, toBigon_coe 2 (by simpa using hv),
        show moved 2 (-v⁻¹) = v by simp [moved]] at h

/-- The complement of the first region is a closed disc. -/
theorem nonempty_compl_sphereRegion_homeomorph :
    Nonempty (↥((sphereRegion 0)ᶜ) ≃ₜ closedBall (0 : ℂ) 1) := by
  have ho : IsOpen upperHalf := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_norm continuous_const)
  obtain ⟨h, hint, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_upperHalf (by rw [ho.interior_eq]; exact upperHalf_nonempty)
    ((isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
      fun _ hv => mem_closedBall_zero_iff.2 hv.2.le)
  rw [ho.interior_eq] at hint
  set H := h.onePointCongr
  have h0 : sphereRegion 0 = ((↑) : ℂ → OnePoint ℂ) '' upperHalf := by
    rw [sphereRegion_eq_image]; rfl
  have himg : H '' (sphereRegion 0)ᶜ = (((↑) : ℂ → OnePoint ℂ) '' ball 0 1)ᶜ := by
    rw [Homeomorph.image_compl, h0, image_image, ← hint, image_image]
    rfl
  set g : closedBall (0 : ℂ) 1 → OnePoint ℂ := fun v => sphereInv (v.1 : OnePoint ℂ)
  have hg : Topology.IsClosedEmbedding g :=
    (continuous_sphereInv.comp (OnePoint.continuous_coe.comp continuous_subtype_val)).isClosedEmbedding
      fun v w hvw => Subtype.ext (OnePoint.coe_injective
        ((Function.LeftInverse.injective sphereInv_sphereInv) hvw))
  have hrange : range g = (((↑) : ℂ → OnePoint ℂ) '' ball 0 1)ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩ ⟨w, hw, hwv⟩
      have hv1 := mem_closedBall_zero_iff.1 hv
      have hw1 := mem_ball_zero_iff.1 hw
      by_cases hv0 : v = 0
      · subst hv0; simp [g] at hwv
      · simp only [g, sphereInv_coe_of_ne hv0, OnePoint.coe_eq_coe] at hwv
        subst hwv
        rw [norm_inv] at hw1
        have := one_le_inv₀ (norm_pos_iff.2 hv0) |>.2 hv1
        linarith
    · intro hx
      induction x using OnePoint.rec with
      | infty => exact ⟨⟨0, by simp⟩, by simp [g]⟩
      | coe w =>
        have hw : 1 ≤ ‖w‖ := by
          by_contra hlt
          exact hx ⟨w, mem_ball_zero_iff.2 (not_le.1 hlt), rfl⟩
        have hw0 : w ≠ 0 := fun h => by simp [h] at hw; linarith
        exact ⟨⟨w⁻¹, mem_closedBall_zero_iff.2 (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw)⟩,
          by simp [g, sphereInv_coe_of_ne (inv_ne_zero hw0)]⟩
  exact ⟨((H.image _).trans (Homeomorph.setCongr (himg.trans hrange.symm))).trans
    hg.isEmbedding.toHomeomorph.symm⟩

/-- The closure of the three regions is a closed disc. -/
theorem nonempty_closure_complement_homeomorph :
    Nonempty (↥(closure {q ∈ offCircles | complementWeight q = 1}) ≃ₜ
      closedBall (0 : ℂ) 1) := by
  rw [support_complementWeight, closure_support_complementWeight]
  exact nonempty_compl_sphereRegion_homeomorph

/-- The class of a bigon in the first symmetric product has the indicator of its region as
multiplicities. -/
theorem exists_class_bigon (i : Fin 4) :
    ∃ φ : WhitneyClass (torus realCircle) (torus unitCircle)
        (SymmetricProductSpace.mk (pt (corner i))) (SymmetricProductSpace.mk (pt (-corner i))),
      ∀ x ∈ offCircles, HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle x φ
        ((sphereRegion i).indicator (1 : OnePoint ℂ → ℤ) x) := by
  let u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (OnePoint ℂ) 1) :=
    ⟨fun z => SymmetricProductSpace.mk (bigon i z),
      SymmetricProductSpace.isQuotientMap_mk.continuous.comp (bigon i).continuous⟩
  have hext : ∀ z, diskExtension u z = SymmetricProductSpace.mk (diskExtension (bigon i) z) :=
    fun z => by unfold diskExtension; split_ifs <;> rfl
  obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_bigon i
  have hu : IsWhitneyDisk (torus realCircle) (torus unitCircle)
      (SymmetricProductSpace.mk (pt (corner i))) (SymmetricProductSpace.mk (pt (-corner i))) u := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun z hn hre => ?_⟩
    · change SymmetricProductSpace.mk (bigon i z) = _; rw [h1 z hz]
    · change SymmetricProductSpace.mk (bigon i z) = _; rw [h2 z hz]
    · obtain ⟨q, hq, he⟩ := h3 z hn hre
      exact ⟨q, hq, congrArg SymmetricProductSpace.mk he⟩
    · obtain ⟨q, hq, he⟩ := h4 z hn hre
      exact ⟨q, hq, congrArg SymmetricProductSpace.mk he⟩
  refine ⟨Quot.mk _ ⟨u, hu⟩, fun x hx => ⟨u, hu, rfl, ?_⟩⟩
  have hm : HasMultiplicity qS x (bigon i) ((sphereRegion i).indicator 1 x) := by
    induction x using OnePoint.rec with
    | infty => exact absurd hx infty_notMem_offCircles
    | coe v =>
      obtain ⟨hr, hn⟩ := coe_mem_offCircles.1 hx
      by_cases hs : SameRegion (regionPoint i) v
      · rw [indicator_of_mem (show (v : OnePoint ℂ) ∈ sphereRegion i from ⟨v, ⟨hr, hn, hs⟩, rfl⟩)]
        exact (hasMultiplicity_bigon i hr hn).1 hs
      · rw [indicator_of_notMem (s := sphereRegion i) (a := (v : OnePoint ℂ))
          fun ⟨w, hw, hwv⟩ => hs (OnePoint.coe_injective hwv ▸ hw.2.2)]
        exact (hasMultiplicity_bigon i hr hn).2 hs
  obtain ⟨Z, ε, e1, e2, e3⟩ := hm
  have hinj := FirstPower.mk_injective (S := OnePoint ℂ)
  refine ⟨Z, ε, fun z hz => ?_, fun z₀ hz₀ => ?_, e3⟩
  · simp only [hext, hinj.eq_iff]
    exact e1 z hz
  · obtain ⟨hn, hq, r, L, hr⟩ := e2 z₀ hz₀
    refine ⟨hn, fun p hp => hq p (hinj (hp.trans (hext z₀))), r, L, ?_⟩
    simpa only [hext, hinj.eq_iff] using hr

/-- The crossings give points of both tori. -/
theorem pt_mem_tori {s : ℂ} (hs : s = 1 ∨ s = -1) :
    SymmetricProductSpace.mk (pt s) ∈
      torus.model SymmetricProductSpace.mk realCircle ∩
        torus.model SymmetricProductSpace.mk unitCircle := by
  refine ⟨⟨pt s, fun k => ?_, rfl⟩, ⟨pt s, fun k => ?_, rfl⟩⟩ <;>
    rw [Subsingleton.elim k 0] <;>
    rcases hs with rfl | rfl <;> simp [coe_mem_realCircle, coe_mem_unitCircle]

/-- The complement of the first region gives the multiplicities of a class from `1` to `-1`. -/
theorem exists_class_complement :
    ∃ φ : WhitneyClass (torus realCircle) (torus unitCircle)
        (SymmetricProductSpace.mk (pt 1)) (SymmetricProductSpace.mk (pt (-1))),
      ∀ p ∈ offCircles, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle
        p φ n ↔ n = complementWeight p := by
  have hP := pt_mem_tori (Or.inl rfl : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1)
  have hM := pt_mem_tori (Or.inr rfl : (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1)
  obtain ⟨φ₁, h₁⟩ : ∃ φ : WhitneyClass (torus realCircle) (torus unitCircle)
      (SymmetricProductSpace.mk (pt 1)) (SymmetricProductSpace.mk (pt (-1))),
      ∀ x ∈ offCircles, HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle x φ
        ((sphereRegion 1).indicator (1 : OnePoint ℂ → ℤ) x) := exists_class_bigon 1
  obtain ⟨φ₂, h₂⟩ : ∃ φ : WhitneyClass (torus realCircle) (torus unitCircle)
      (SymmetricProductSpace.mk (pt 1)) (SymmetricProductSpace.mk (pt (-1))),
      ∀ x ∈ offCircles, HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle x φ
        ((sphereRegion 2).indicator (1 : OnePoint ℂ → ℤ) x) := exists_class_bigon 2
  obtain ⟨φ₃, h₃⟩ : ∃ φ : WhitneyClass (torus realCircle) (torus unitCircle)
      (SymmetricProductSpace.mk (pt (-1))) (SymmetricProductSpace.mk (pt 1)),
      ∀ x ∈ offCircles, HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle x φ
        ((sphereRegion 3).indicator (1 : OnePoint ℂ → ℤ) x) := by
    have h := exists_class_bigon 3
    rwa [show corner 3 = -1 from rfl, neg_neg] at h
  let φ₁₃ := (classEquiv hP hP).symm
    (Path.Homotopic.Quotient.trans (classEquiv hP hM φ₁) (classEquiv hM hP φ₃))
  let φ := (classEquiv hP hM).symm
    (Path.Homotopic.Quotient.trans (classEquiv hP hP φ₁₃) (classEquiv hP hM φ₂))
  refine ⟨φ, fun p hp' n => ?_⟩
  have hn := notMem_of_mem_offCircles hp'
  obtain ⟨k, hk, -⟩ := CLS.existsUnique_hasClassMultiplicity (fun k => (hn k).1)
    (fun k => (hn k).2) φ₁₃
  obtain ⟨m, hm, huniq⟩ := CLS.existsUnique_hasClassMultiplicity (fun k => (hn k).1)
    (fun k => (hn k).2) φ
  have e₁ := hasClassMultiplicity_trans (χ := φ₁₃) SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun k => (hn k).1) (fun k => (hn k).2) hP hM hP
    (Equiv.apply_symm_apply _ _) (h₁ p hp') (h₃ p hp') hk
  have e₂ := hasClassMultiplicity_trans (χ := φ) SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun k => (hn k).1) (fun k => (hn k).2) hP hP hM
    (Equiv.apply_symm_apply _ _) hk (h₂ p hp') hm
  rw [show (HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle p φ n ↔ n = m)
    from ⟨huniq n, fun h => h ▸ hm⟩, e₂, e₁]
  have key : (sphereRegion 1).indicator (1 : OnePoint ℂ → ℤ) p +
      (sphereRegion 3).indicator (1 : OnePoint ℂ → ℤ) p +
      (sphereRegion 2).indicator (1 : OnePoint ℂ → ℤ) p = complementWeight p := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (iUnion_sphereRegion ▸ hp')
    have hne : ∀ j, j ≠ i → p ∉ sphereRegion j := fun j hj =>
      disjoint_right.1 (disjoint_sphereRegion hj) hi
    fin_cases i <;>
      simp_all [complementWeight, bigonWeight, indicator]
  rw [key]

/-- The function that is one on the two halves of the unit disc, minus one on the third region
and zero on the fourth. -/
def signedWeight : OnePoint ℂ → ℤ := fun x =>
  (sphereRegion 0).indicator 1 x + (sphereRegion 1).indicator 1 x -
    (sphereRegion 2).indicator 1 x

/-- The value of `signedWeight` on a region. -/
theorem signedWeight_of_mem {i : Fin 4} {x : OnePoint ℂ} (h : x ∈ sphereRegion i) :
    signedWeight x = ![1, 1, -1, 0] i := by
  have hne : ∀ j, j ≠ i → x ∉ sphereRegion j := fun j hj =>
    disjoint_right.1 (disjoint_sphereRegion hj) h
  fin_cases i <;> simp_all [signedWeight, indicator]

/-- The points of coefficient one are the two halves of the unit disc. -/
theorem support_signedWeight :
    {q ∈ offCircles | signedWeight q = 1} = sphereRegion 0 ∪ sphereRegion 1 := by
  ext q
  constructor
  · rintro ⟨hq, h1⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (iUnion_sphereRegion ▸ hq)
    rw [signedWeight_of_mem hi] at h1
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
    · simp at h1
    · simp at h1
  · rintro (h | h) <;>
      exact ⟨iUnion_sphereRegion ▸ mem_iUnion.2 ⟨_, h⟩, by rw [signedWeight_of_mem h]; rfl⟩

/-- The closure of the two halves is the closed unit disc. -/
theorem closure_support_signedWeight :
    closure (sphereRegion 0 ∪ sphereRegion 1) =
      ((↑) : ℂ → OnePoint ℂ) '' closedBall 0 1 := by
  have hsub : closure upperHalf ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (fun v hv => mem_closedBall_zero_iff.2 hv.2.le) isClosed_closedBall
  have hneg : ∀ v : ℂ, symmetryMap 1 v = ((-v : ℂ) : OnePoint ℂ) := fun v => rfl
  rw [closure_union, closure_sphereRegion, closure_sphereRegion]
  refine Subset.antisymm (union_subset ?_ ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hsub hv, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨-v, by simpa using hsub hv, (hneg v).symm⟩
  · rintro _ ⟨v, hv, rfl⟩
    have hv' := mem_closedBall_zero_iff.1 hv
    rcases le_total 0 v.im with h | h
    · exact Or.inl ⟨v, mem_closure_upperHalf h hv', rfl⟩
    · exact Or.inr ⟨-v, mem_closure_upperHalf (by simpa using h) (by simpa using hv'),
        by rw [hneg, neg_neg]⟩

/-- The closure of the two halves is a closed disc. -/
theorem nonempty_closure_signed_homeomorph :
    Nonempty (↥(closure {q ∈ offCircles | signedWeight q = 1}) ≃ₜ closedBall (0 : ℂ) 1) := by
  rw [support_signedWeight, closure_support_signedWeight]
  exact ⟨(OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage _).symm⟩

/-- The crossings are not in the interior of the closed disc. -/
theorem notMem_interior_closure_support_signedWeight {s : ℂ} (hs : s = 1 ∨ s = -1) :
    (s : OnePoint ℂ) ∉ interior (closure {q ∈ offCircles | signedWeight q = 1}) := by
  rw [support_signedWeight, closure_support_signedWeight]
  intro h
  have h' : s ∈ interior (((↑) : ℂ → OnePoint ℂ) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 1)) :=
    preimage_interior_subset_interior_preimage OnePoint.continuous_coe h
  rw [preimage_image_eq _ OnePoint.coe_injective, interior_closedBall _ one_ne_zero,
    mem_ball_zero_iff] at h'
  rcases hs with rfl | rfl <;> simp at h'

/-- The function `signedWeight` gives the multiplicities of a class from `-1` to `1`. -/
theorem exists_class_signed :
    ∃ φ : WhitneyClass (torus realCircle) (torus unitCircle)
        (SymmetricProductSpace.mk (pt (-1))) (SymmetricProductSpace.mk (pt 1)),
      ∀ p ∈ offCircles, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle
        p φ n ↔ n = signedWeight p := by
  have hP := pt_mem_tori (Or.inl rfl : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1)
  have hM := pt_mem_tori (Or.inr rfl : (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1)
  obtain ⟨φ₀, h₀⟩ : ∃ φ : WhitneyClass (torus realCircle) (torus unitCircle)
      (SymmetricProductSpace.mk (pt (-1))) (SymmetricProductSpace.mk (pt 1)),
      ∀ x ∈ offCircles, HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle x φ
        ((sphereRegion 0).indicator (1 : OnePoint ℂ → ℤ) x) := by
    have h := exists_class_bigon 0
    rwa [show corner 0 = -1 from rfl, neg_neg] at h
  obtain ⟨φ₁, h₁⟩ : ∃ φ : WhitneyClass (torus realCircle) (torus unitCircle)
      (SymmetricProductSpace.mk (pt 1)) (SymmetricProductSpace.mk (pt (-1))),
      ∀ x ∈ offCircles, HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle x φ
        ((sphereRegion 1).indicator (1 : OnePoint ℂ → ℤ) x) := exists_class_bigon 1
  obtain ⟨φ₂, h₂⟩ : ∃ φ : WhitneyClass (torus realCircle) (torus unitCircle)
      (SymmetricProductSpace.mk (pt 1)) (SymmetricProductSpace.mk (pt (-1))),
      ∀ x ∈ offCircles, HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle x φ
        ((sphereRegion 2).indicator (1 : OnePoint ℂ → ℤ) x) := exists_class_bigon 2
  let ψ := (classEquiv hM hP).symm (Path.Homotopic.Quotient.symm (classEquiv hP hM φ₂))
  let φ₀₁ := (classEquiv hM hM).symm
    (Path.Homotopic.Quotient.trans (classEquiv hM hP φ₀) (classEquiv hP hM φ₁))
  let φ := (classEquiv hM hP).symm
    (Path.Homotopic.Quotient.trans (classEquiv hM hM φ₀₁) (classEquiv hM hP ψ))
  refine ⟨φ, fun p hp' n => ?_⟩
  have hn := notMem_of_mem_offCircles hp'
  obtain ⟨k, hk, -⟩ := CLS.existsUnique_hasClassMultiplicity (fun k => (hn k).1)
    (fun k => (hn k).2) φ₀₁
  obtain ⟨l, hl, -⟩ := CLS.existsUnique_hasClassMultiplicity (fun k => (hn k).1)
    (fun k => (hn k).2) ψ
  obtain ⟨m, hm, huniq⟩ := CLS.existsUnique_hasClassMultiplicity (fun k => (hn k).1)
    (fun k => (hn k).2) φ
  have e₁ := hasClassMultiplicity_trans (χ := φ₀₁) SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun k => (hn k).1) (fun k => (hn k).2) hM hP hM
    (Equiv.apply_symm_apply _ _) (h₀ p hp') (h₁ p hp') hk
  have e₂ := hasClassMultiplicity_symm (ψ := ψ) SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun k => (hn k).1) (fun k => (hn k).2) hP hM
    (Equiv.apply_symm_apply _ _) (h₂ p hp') hl
  have e₃ := hasClassMultiplicity_trans (χ := φ) SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun k => (hn k).1) (fun k => (hn k).2) hM hM hP
    (Equiv.apply_symm_apply _ _) hk hl hm
  rw [show (HasClassMultiplicity SymmetricProductSpace.mk realCircle unitCircle p φ n ↔ n = m)
    from ⟨huniq n, fun h => h ▸ hm⟩, e₃, e₁, e₂, signedWeight, ← sub_eq_add_neg]

end GreatCircles

end FloerAnalysis
