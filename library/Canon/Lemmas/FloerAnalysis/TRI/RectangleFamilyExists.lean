/-
A family over the rectangles of every height that is plumbed at both ends of the height.
-/
import Canon.Lemmas.FloerAnalysis.TRI.LocalInterpolation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndModels
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Existence of families over rectangles

For the four triangle families of the two degenerations of a rectangle there is one family over
the rectangles of all heights that is exactly the plumbing of the first pair for large and of the
second pair, flipped, for small heights, the path of each vertex near it, and tamed with one
constant for all heights.  In between, the two models and the four paths are interpolated by their
deviations from the complex structure (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.exists_rectangleFamily_of_models`: two models joined to one family.
* `FloerAnalysis.exists_rectangleFamily`: existence.
* `FloerAnalysis.exists_isTamedField_rectangleFamily`: one constant for all heights.
-/

open Complex Set Metric Function HeegaardFloer SymmetricProductSpace
open scoped Real Manifold ContDiff Topology NNReal

noncomputable section

namespace FloerAnalysis

/-- Where `π h < e^{-2πT}` the dual modulus of half the height exceeds `T`. -/
theorem lt_dualModulus_half {T h : ℝ} (hh : 0 < h) (hs : π * h < Real.exp (-(2 * π * T))) :
    T < dualModulus (h / 2) := by
  have hx : 0 ≤ π * (h / 2) := by positivity
  have hlt : Real.tanh (π * (h / 2)) < Real.exp (-(2 * π * T)) := by
    refine lt_of_le_of_lt ?_ hs
    rw [tanh_eq_one_sub_exp]
    have he := Real.add_one_le_exp (-(2 * (π * (h / 2))))
    refine (div_le_self ?_ (by linarith [Real.exp_pos (-(2 * (π * (h / 2))))])).trans (by linarith)
    linarith [Real.exp_le_one_iff.2 (show -(2 * (π * (h / 2))) ≤ 0 from neg_nonpos.2
        (mul_nonneg zero_le_two hx))]
  rw [← exp_neg_dualModulus (half_pos hh), Real.exp_lt_exp] at hlt
  nlinarith [Real.pi_pos]

/-- Discs of radius `ε` about points at mutual distance `3 ε` do not meet, so a sum of cutoff
functions at the points is at most one. -/
theorem sum_bump_le_one {ι : Type*} [Fintype ι] {ε : ℝ} {v : ι → ℂ} (f : ContDiffBump (0 : ℂ))
    (hout : f.rOut = ε) (hsep : ∀ i j, i ≠ j → 3 * ε ≤ ‖v i - v j‖) (z : ℂ) :
    ∑ i, f (z - v i) ≤ 1 := by
  classical
  by_cases hex : ∃ i, ‖z - v i‖ < ε
  · obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_single i (fun j _ hj => f.zero_of_le_dist ?_)
      (fun hn => absurd (Finset.mem_univ i) hn)]
    · exact f.le_one
    · rw [dist_zero_right, hout]
      have := norm_sub_le_norm_sub_add_norm_sub (v j) z (v i)
      rw [norm_sub_rev (v j) z] at this
      linarith [hsep j i hj, norm_nonneg (z - v i)]
  · rw [Finset.sum_eq_zero fun j _ => f.zero_of_le_dist (by
      rw [dist_zero_right, hout]; exact not_lt.1 (not_exists.1 hex j))]
    exact zero_le_one

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (I * v) (I * w) = g.inner p v w)
  {Jab Jbc Jce Jae Jac Jbe : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T : ℝ} {F₁ F₂ F₃ F₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

include hV hg in
/-- **Two models join to one family.**  A model for the heights above `v` and one for those below
`2 u`, each the paths of the vertices near them, give one family that equals them for the heights
above `v + 2` and below `u / 2`. -/
theorem exists_rectangleFamily_of_models
    {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (P k)) {δ : ℝ → ℝ}
    (hδs : ContDiffOn ℝ ∞ δ (Ioi 0)) {u v : ℝ} (hu0 : 0 < u) (huv : u < v)
    {A B' : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hAs : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun q : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨q.2.1, A q.1 q.2.1 q.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      ((rectangleDomain ∩ {q | v < q.1}) ×ˢ univ))
    (hBs : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun q : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨q.2.1, B' q.1 q.2.1 q.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      ((rectangleDomain ∩ {q | q.1 < 2 * u}) ×ˢ univ))
    (hnA : ∀ q ∈ rectangleDomain, v < q.1 →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => A q)
    (hnB : ∀ q ∈ rectangleDomain, q.1 < 2 * u →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => B' q)
    (hA : ∀ lo hi, v + 1 ≤ lo → ∃ ε > 0, ∀ h ∈ Icc lo hi, ∀ (k : Fin 4) (z : ℂ),
      (h, z) ∈ rectangleDomain → ‖z - rectangleCorner h k‖ < ε →
        A (h, z) = P k (rectangleAbscissa δ h k z))
    (hB : ∀ lo hi, 0 < lo → hi ≤ u → ∃ ε > 0, ∀ h ∈ Icc lo hi, ∀ (k : Fin 4) (z : ℂ),
      (h, z) ∈ rectangleDomain → ‖z - rectangleCorner h k‖ < ε →
        B' (h, z) = P k (rectangleAbscissa δ h k z)) :
    ∃ J : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      IsRectangleFamily V g P δ J ∧
      (∀ q ∈ rectangleDomain, q.1 ≤ u / 2 → J q = B' q) ∧
      ∀ q ∈ rectangleDomain, v + 2 ≤ q.1 → J q = A q := by
  let ρA : ℝ → ℝ := fun h => Real.smoothTransition (h - (v + 1))
  let ρB : ℝ → ℝ := fun h => Real.smoothTransition (2 - 2 * h / u)
  have hρA0 : ∀ h, h ≤ v + 1 → ρA h = 0 := fun h hh =>
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hh)
  have hρA1 : ∀ h, v + 2 ≤ h → ρA h = 1 := fun h hh =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hρB0 : ∀ h, u ≤ h → ρB h = 0 := fun h hh =>
    Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, le_div_iff₀ hu0]; exact mul_le_mul_of_nonneg_left hh zero_le_two)
  have hρB1 : ∀ h, h ≤ u / 2 → ρB h = 1 := fun h hh =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_sub_comm, div_le_iff₀ hu0]; linarith)
  have hρAB : ∀ h, ρA h + ρB h ≤ 1 := fun h => by
    rcases le_total h (v + 1) with hh | hh
    · linarith [hρA0 h hh, Real.smoothTransition.le_one (2 - 2 * h / u)]
    · linarith [hρB0 h ((le_add_of_le_of_nonneg huv.le zero_le_one).trans hh),
        Real.smoothTransition.le_one (h - (v + 1))]
  -- the radius of the corners of the middle part
  obtain ⟨ε, hε, hsep, habs⟩ := exists_radius_rectangleAbscissa (δ := δ) (a := u / 4)
    (b := v + 3) (div_pos hu0 zero_lt_four)
        (hδs.mono fun h hh => lt_of_lt_of_le (div_pos hu0 zero_lt_four) hh.1)
  let f : ContDiffBump (0 : ℂ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let w : Bool ⊕ Fin 4 → ℝ × ℂ → ℝ := Sum.elim
    (fun i q => if i then ρA q.1 else ρB q.1)
    fun k q => (1 - ρA q.1 - ρB q.1) * f (q.2 - rectangleCorner q.1 k)
  let F : Bool ⊕ Fin 4 → ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x := Sum.elim
    (fun i => if i then A else B')
    fun k q => P k (rectangleAbscissa δ q.1 k q.2)
  let O : Bool ⊕ Fin 4 → Set (ℝ × ℂ) := Sum.elim
    (fun i => if i then {q | v < q.1} else {q | q.1 < 2 * u})
    fun k => {q | q.1 ∈ Ioo (u / 4) (v + 3) ∧ ‖q.2 - rectangleCorner q.1 k‖ < 2 * ε}
  let C : Bool ⊕ Fin 4 → Set (ℝ × ℂ) := Sum.elim
    (fun i => if i then {q | v + 1 ≤ q.1} else {q | q.1 ≤ u})
    fun k => {q | q.1 ∈ Icc (u / 2) (v + 2) ∧ ‖q.2 - rectangleCorner q.1 k‖ ≤ ε}
  have hv : ∀ k, Continuous fun q : ℝ × ℂ => ‖q.2 - rectangleCorner q.1 k‖ := fun k =>
    (continuous_snd.sub ((contDiff_rectangleCorner k).continuous.comp continuous_fst)).norm
  have hO : ∀ i, IsOpen (O i) := by
    rintro ((_ | _) | k)
    · exact isOpen_lt continuous_fst continuous_const
    · exact isOpen_lt continuous_const continuous_fst
    · exact (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt (hv k) continuous_const)
  have hC : ∀ i, IsClosed (C i) := by
    rintro ((_ | _) | k)
    · exact isClosed_le continuous_fst continuous_const
    · exact isClosed_le continuous_const continuous_fst
    · exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_le (hv k) continuous_const)
  have hCO : ∀ i, rectangleDomain ∩ C i ⊆ O i := by
    rintro ((_ | _) | k) q ⟨-, hq⟩
    · exact lt_of_le_of_lt (show q.1 ≤ u from hq) (lt_mul_of_one_lt_left hu0 one_lt_two)
    · show v < q.1
      exact (lt_add_of_pos_right _ zero_lt_one).trans_le (show v + 1 ≤ q.1 from hq)
    · exact ⟨⟨lt_of_lt_of_le (by linarith) hq.1.1, lt_of_le_of_lt hq.1.2
        (add_lt_add_of_le_of_lt le_rfl (by norm_num))⟩,
        lt_of_le_of_lt hq.2 (lt_mul_of_one_lt_left hε one_lt_two)⟩
  have hc0 : ∀ i, ∀ q ∈ rectangleDomain, q ∉ C i → w i q = 0 := by
    rintro ((_ | _) | k) q - hq
    · exact hρB0 _ (not_le.1 hq).le
    · exact hρA0 _ (not_le.1 hq).le
    · show (1 - ρA q.1 - ρB q.1) * f (q.2 - rectangleCorner q.1 k) = 0
      by_cases hI : q.1 ∈ Icc (u / 2) (v + 2)
      · rw [f.zero_of_le_dist (by
          rw [dist_zero_right]; exact (not_le.1 fun hle => hq ⟨hI, hle⟩).le), mul_zero]
      · rcases not_and_or.1 hI with h' | h'
        · rw [hρB1 _ (not_le.1 h').le, hρA0 _ (by linarith [not_le.1 h'])]
          ring
        · rw [hρA1 _ (not_le.1 h').le, hρB0 _ (by linarith [not_le.1 h'])]
          ring
  have hρAs : ContDiff ℝ ∞ fun q : ℝ × ℂ => ρA q.1 :=
    Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)
  have hρBs : ContDiff ℝ ∞ fun q : ℝ × ℂ => ρB q.1 :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_fst).div_const u))
  have hcs : ∀ i, ContDiffOn ℝ ∞ (w i) rectangleDomain := by
    rintro ((_ | _) | k)
    · exact hρBs.contDiffOn
    · exact hρAs.contDiffOn
    · exact (((contDiff_const.sub hρAs).sub hρBs).mul (f.contDiff.comp
        (contDiff_snd.sub ((contDiff_rectangleCorner k).comp contDiff_fst)))).contDiffOn
  have hc : ∀ i, ∀ q ∈ rectangleDomain, 0 ≤ w i q := by
    rintro ((_ | _) | k) q -
    · exact Real.smoothTransition.nonneg _
    · exact Real.smoothTransition.nonneg _
    · exact mul_nonneg (sub_nonneg.2 (le_sub_iff_add_le'.2 (hρAB q.1))) f.nonneg
  have hsum : ∀ q ∈ rectangleDomain, ∑ i, w i q ≤ 1 := by
    intro q _
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, w, Sum.elim_inl, Sum.elim_inr, if_true,
      Bool.false_eq_true, if_false, ← Finset.mul_sum]
    have h0 : 0 ≤ 1 - ρA q.1 - ρB q.1 := by linarith [hρAB q.1]
    by_cases hI : q.1 ∈ Icc (u / 4) (v + 3)
    · have := mul_le_of_le_one_right h0
        (sum_bump_le_one (v := rectangleCorner q.1) f rfl (hsep q.1 hI) q.2)
      linarith
    · rcases not_and_or.1 hI with h' | h'
      · rw [hρB1 _ (by linarith [not_le.1 h']), hρA0 _ (by linarith [not_le.1 h'])]
        simp
      · rw [hρA1 _ (by linarith [not_le.1 h']), hρB0 _ (by linarith [not_le.1 h'])]
        simp
  have hFs : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent)
      𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun q : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨q.2.1, F i q.1 q.2.1 q.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      ((rectangleDomain ∩ O i) ×ˢ univ) := by
    rintro ((_ | _) | k)
    · exact hBs
    · exact hAs
    · exact contMDiffOn_path_comp (hP k).1
        ((habs k).1.mono fun q hq => ⟨hq.1, Ioo_subset_Icc_self hq.2.1, hq.2.2⟩)
        fun q hq => (habs k).2 q hq.1 (Ioo_subset_Icc_self hq.2.1) hq.2.2
  have hF : ∀ i, ∀ q ∈ rectangleDomain ∩ O i,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F i q := by
    rintro ((_ | _) | k) q ⟨hq, hqO⟩
    · exact hnB q hq hqO
    · exact hnA q hq hqO
    · exact isNearlySymmetricPathFor_const (hP k)
        ((habs k).2 q hq (Ioo_subset_Icc_self hqO.1) hqO.2)
  have hσ : ∀ q ∈ rectangleDomain, ‖q.2‖ ≤ 1 ∧ q.2 ≠ -I ∧ q.2 ≠ I := by
    rintro q ⟨-, hz, hv⟩
    simp only [rectangleCorners, mem_insert_iff, mem_singleton_iff, not_or] at hv
    exact ⟨mem_closedBall_zero_iff.1 hz, hv.1, hv.2.2.2⟩
  have hσ01 : MapsTo (fun q : ℝ × ℂ => stripCoordinate q.2) rectangleDomain (Icc (0 : ℝ) 1) :=
    fun q hq => stripCoordinate_mem_Icc_of_norm_le (hσ q hq).1 (hσ q hq).2.1 (hσ q hq).2.2
  obtain ⟨hJs, hJn⟩ := interpolatedFamily_of_local hV hg hO hC hCO hc0 hFs hF
    (H := fun q : ℝ × ℂ => P 0 (stripCoordinate q.2))
    (contMDiffOn_path_comp (hP 0).1
      (contDiffOn_stripCoordinate.comp contDiff_snd.contDiffOn hσ) hσ01)
    (fun q hq => isNearlySymmetricPathFor_const (hP 0) (hσ01 hq)) hcs hc hsum
  refine ⟨interpolatedFamily w F, ⟨hJs, hJn, hδs, fun lo hi hlo => ?_⟩, fun q hq hh => ?_,
    fun q hq hh => ?_⟩
  -- the corners
  · obtain ⟨εA, hεA, hA⟩ := hA (max lo (v + 1)) hi (le_max_right _ _)
    obtain ⟨εB, hεB, hB⟩ := hB lo (min hi u) hlo (min_le_right _ _)
    obtain ⟨ε', hε', -, habs'⟩ := exists_radius_rectangleAbscissa (δ := δ) (b := hi) hlo
      (hδs.mono fun h hh => lt_of_lt_of_le hlo hh.1)
    refine ⟨min (min εA εB) (min (ε / 2) ε'), lt_min (lt_min hεA hεB) (lt_min (half_pos hε) hε'),
      fun h hh k z hq hd => ?_⟩
    obtain ⟨hdAB, hdM, hd'⟩ : ‖z - rectangleCorner h k‖ < min εA εB ∧
        ‖z - rectangleCorner h k‖ < ε / 2 ∧ ‖z - rectangleCorner h k‖ < ε' := by
      exact ⟨hd.trans_le (min_le_left _ _), (hd.trans_le (min_le_right _ _)).trans_le
        (min_le_left _ _), (hd.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)⟩
    have hf1 : f (z - rectangleCorner h k) = 1 :=
      f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hdM.le)
    have hf0 : ∀ j, j ≠ k → h ∈ Icc (u / 4) (v + 3) → f (z - rectangleCorner h j) = 0 := by
      intro j hj hI
      refine f.zero_of_le_dist ?_
      show ε ≤ dist (z - rectangleCorner h j) 0
      rw [dist_zero_right]
      have := norm_sub_le_norm_sub_add_norm_sub (rectangleCorner h j) z (rectangleCorner h k)
      rw [norm_sub_rev (rectangleCorner h j) z] at this
      linarith [hsep h hI j k hj]
    have hout : h ∉ Icc (u / 4) (v + 3) → 1 - ρA h - ρB h = 0 := by
      intro hI
      rcases not_and_or.1 hI with h' | h'
      · rw [hρB1 _ (by linarith [not_le.1 h']), hρA0 _ (by linarith [not_le.1 h'])]
        exact by norm_num
      · rw [hρA1 _ (by linarith [not_le.1 h']), hρB0 _ (by linarith [not_le.1 h'])]
        exact by norm_num
    have hwj : ∀ j, j ≠ k → (1 - ρA h - ρB h) * f (z - rectangleCorner h j) = 0 := by
      intro j hj
      by_cases hI : h ∈ Icc (u / 4) (v + 3)
      · rw [hf0 j hj hI, mul_zero]
      · rw [hout hI, zero_mul]
    refine interpolatedFamily_eq_of_sum_eq_one hV hg
      (isNearlySymmetricPathFor_const (hP k) ((habs' k).2 (h, z) hq hh
          ((lt_add_of_lt_of_nonneg hd' hε'.le).trans_eq (two_mul _).symm))) ?_ ?_
    · rintro ((_ | _) | j) hne
      · have hlt : h < u := not_le.1 fun hle => hne (hρB0 h hle)
        exact hB h ⟨hh.1, le_min hh.2 hlt.le⟩ k z hq (hdAB.trans_le (min_le_right _ _))
      · have hlt : v + 1 < h := not_le.1 fun hle => hne (hρA0 h hle)
        exact hA h ⟨max_le hh.1 hlt.le, hh.2⟩ k z hq (hdAB.trans_le (min_le_left _ _))
      · rcases eq_or_ne j k with rfl | hj
        · rfl
        · exact absurd (hwj j hj) hne
    · simp only [Fintype.sum_sum_type, Fintype.sum_bool, w, Sum.elim_inl, Sum.elim_inr, if_true,
        Bool.false_eq_true, if_false]
      rw [Finset.sum_eq_single k (fun j _ hj => hwj j hj)
        (fun hn => absurd (Finset.mem_univ k) hn), hf1]
      ring
  -- the two ends
  · refine interpolatedFamily_eq_of_sum_eq_one hV hg (hnB q hq (by linarith)) ?_ ?_
    · rintro ((_ | _) | j) hne
      · rfl
      · exact absurd (hρA0 _ (by linarith)) hne
      · refine absurd ?_ hne
        show (1 - ρA q.1 - ρB q.1) * f (q.2 - rectangleCorner q.1 j) = 0
        rw [hρB1 _ hh, hρA0 _ (by linarith)]
        ring
    · simp only [Fintype.sum_sum_type, Fintype.sum_bool, w, Sum.elim_inl, Sum.elim_inr, if_true,
        Bool.false_eq_true, if_false, hρB1 _ hh, hρA0 q.1 (by linarith)]
      simp
  · refine interpolatedFamily_eq_of_sum_eq_one hV hg (hnA q hq
      ((lt_add_of_pos_right _ zero_lt_two).trans_le hh)) ?_ ?_
    · rintro ((_ | _) | j) hne
      · exact absurd (hρB0 _ ((le_add_of_le_of_nonneg huv.le zero_le_two).trans hh)) hne
      · rfl
      · refine absurd ?_ hne
        show (1 - ρA q.1 - ρB q.1) * f (q.2 - rectangleCorner q.1 j) = 0
        rw [hρA1 _ hh, hρB0 _ ((le_add_of_le_of_nonneg huv.le zero_le_two).trans hh)]
        ring
    · simp only [Fintype.sum_sum_type, Fintype.sum_bool, w, Sum.elim_inl, Sum.elim_inr, if_true,
        Bool.false_eq_true, if_false, hρA1 _ hh, hρB0 q.1
            ((le_add_of_le_of_nonneg huv.le zero_le_two).trans hh)]
      simp

include hV hg in
/-- **A family over the rectangles of all heights exists**: plumbed from the first pair for large
heights and from the second, flipped, for small ones, and the path of each vertex near it. -/
theorem exists_rectangleFamily (hT : 1 ≤ T)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbc)
    (hce : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jce)
    (hae : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jae)
    (h₁ : IsTriangleFamily a b c B V g Jab Jbc Jac T F₁)
    (h₂ : IsTriangleFamily a c e B V g Jac Jce Jae T F₂)
    (h₃ : IsTriangleFamily b c e B V g Jbc Jce Jbe T F₃)
    (h₄ : IsTriangleFamily a b e B V g Jab Jbe Jae T F₄) :
    ∃ (J : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
      (δ : ℝ → ℝ) (lo hi : ℝ), 0 < lo ∧ lo ≤ hi ∧ 2 * T < hi ∧
      IsRectangleFamily V g ![Jab, Jbc, Jce, Jae] δ J ∧
      (∀ h, 0 < h → h ≤ lo → T < dualModulus (h / 2) ∧
        δ h = Real.cosh (π * h) / Real.sinh (π * h) ∧
        ∀ z, (h, z) ∈ rectangleDomain → J (h, z) = flippedFamily h F₃ F₄ z) ∧
      ∀ h, hi ≤ h → δ h = 0 ∧
        ∀ z, (h, z) ∈ rectangleDomain → J (h, z) = rectangleFamily (h / 2) F₁ F₂ z := by
  set P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x := ![Jab, Jbc, Jce, Jae]
  have hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (P k) := by
    intro k
    fin_cases k
    exacts [hab, hbc, hce, hae]
  set u : ℝ := Real.exp (-(2 * π * T)) / (2 * π) with hu
  have hu0 : 0 < u := div_pos (Real.exp_pos _) Real.two_pi_pos
  have hu1 : u < 1 := by
    rw [hu, div_lt_one Real.two_pi_pos]
    calc Real.exp (-(2 * π * T)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
      _ < 2 * π := by linarith [Real.pi_gt_three]
  have hdual : ∀ h, 0 < h → h < 2 * u → T < dualModulus (h / 2) := fun h h0 hlt =>
    lt_dualModulus_half h0 (by rw [hu] at hlt; field_simp at hlt; linarith)
  let δ : ℝ → ℝ := fun h => Real.smoothTransition ((2 * T + 1 - h) / (2 * T + 1 - u)) *
    (Real.cosh (π * h) / Real.sinh (π * h))
  have hden : 0 < 2 * T + 1 - u := by linarith
  have hδA : ∀ h, 2 * T + 1 ≤ h → δ h = 0 := fun h hh => by
    simp only [δ]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hh)
        hden.le),
      zero_mul]
  have hδB : ∀ h, h ≤ u → δ h = Real.cosh (π * h) / Real.sinh (π * h) := fun h hh => by
    simp only [δ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden).2 (sub_le_sub le_rfl hh)), one_mul]
  have hδs : ContDiffOn ℝ ∞ δ (Ioi 0) := fun h hh =>
    (((Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _)).contDiffAt).mul
      ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).contDiffAt.div
        (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).contDiffAt
        (Real.sinh_pos_iff.2 (mul_pos Real.pi_pos hh)).ne')).contDiffWithinAt
  obtain ⟨J, hJ, hJB, hJA⟩ := exists_rectangleFamily_of_models hV hg hP hδs hu0
    (v := 2 * T) (by linarith) (A := fun q => rectangleFamily (q.1 / 2) F₁ F₂ q.2)
    (B' := fun q => flippedFamily q.1 F₃ F₄ q.2)
    ((contMDiffOn_rectangleFamily h₁ h₂).mono
      (prod_mono (fun q hq => ⟨hq.1, show T < q.1 / 2 by linarith [show 2 * T < q.1 from hq.2]⟩)
        subset_rfl))
    ((contMDiffOn_flippedFamily h₃ h₄).mono
      (prod_mono (fun q hq => ⟨hq.1, hdual _ hq.1.1 hq.2⟩) subset_rfl))
    (fun q hq hh => rectangleFamily_induction (p := fun L => IsNearlySymmetricPathFor
      SymmetricProductSpace.mk V g fun _ => L) (T := T) (by linarith)
      (fun ζ hζ => (h₁.2.1 ζ hζ).1.2)
      (fun ζ hζ => (h₂.2.1 ζ hζ).1.2) hq)
    (fun q hq hh => flippedFamily_induction (p := fun L => IsNearlySymmetricPathFor
      SymmetricProductSpace.mk V g fun _ => L) (hdual _ hq.1 hh) (fun ζ hζ => (h₃.2.1 ζ hζ).1.2)
      (fun ζ hζ => (h₄.2.1 ζ hζ).1.2) hq)
    (fun lo hi hlo => exists_radius_rectangleFamily h₁ h₂ hT (by linarith)
      fun h hh => hδA h (hlo.trans hh.1))
    (fun lo hi hlo hhi => exists_radius_flippedFamily h₃ h₄ hT hlo
      (fun h hh => hdual h (hlo.trans_le hh.1) (lt_of_le_of_lt (hh.2.trans hhi)
          (lt_mul_of_one_lt_left hu0 one_lt_two)))
      fun h hh => hδB h (hh.2.trans hhi))
  exact ⟨J, δ, u / 2, 2 * T + 2, half_pos hu0, by linarith, lt_add_of_pos_right _ zero_lt_two, hJ,
    fun h h0 hh => ⟨hdual h h0 (by linarith), hδB h (by linarith),
      fun z hq => hJB (h, z) hq hh⟩,
    fun h hh => ⟨hδA h ((add_le_add le_rfl one_le_two).trans hh), fun z hq => hJA (h, z) hq hh⟩⟩

variable [CompactSpace S]
  {G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {δ : ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

include hV hg in
/-- **One constant tames a family over the rectangles of all heights** that has the values of
triangle families outside a compact interval of positive heights. -/
theorem exists_isTamedField_rectangleFamily (hJ : IsRectangleFamily V g P δ J)
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (P k)) (hVo : IsOpen V)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jac)
    (hbe : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbe)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbc)
    (hce : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jce)
    (hae : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jae)
    (h₁ : IsTriangleFamily a b c B V g Jab Jbc Jac T F₁)
    (h₂ : IsTriangleFamily a c e B V g Jac Jce Jae T F₂)
    (h₃ : IsTriangleFamily b c e B V g Jbc Jce Jbe T F₃)
    (h₄ : IsTriangleFamily a b e B V g Jab Jbe Jae T F₄) {lo hi : ℝ} (hlo : 0 < lo)
    (hhi : 2 * T < hi)
    (hsmall : ∀ h, 0 < h → h ≤ lo → T < dualModulus (h / 2) ∧
      ∀ z, (h, z) ∈ rectangleDomain → J (h, z) = flippedFamily h F₃ F₄ z)
    (hlarge : ∀ h, hi ≤ h → ∀ z, (h, z) ∈ rectangleDomain →
      J (h, z) = rectangleFamily (h / 2) F₁ F₂ z) :
    ∃ C : ℝ≥0, ∀ q ∈ rectangleDomain, IsTamedField g G V C (J q) := by
  obtain ⟨C₀, hC₀, hmid⟩ := hJ.exists_isTamedField (G := G) hg hP hVo hV (b := hi) hlo
  obtain ⟨C₁, hC₁⟩ := h₁.exists_isTamedField (G := G) hg hab hbc hac hVo hV
  obtain ⟨C₂, hC₂⟩ := h₂.exists_isTamedField (G := G) hg hac hce hae hVo hV
  obtain ⟨C₃, hC₃⟩ := h₃.exists_isTamedField (G := G) hg hbc hce hbe hVo hV
  obtain ⟨C₄, hC₄⟩ := h₄.exists_isTamedField (G := G) hg hab hbe hae hVo hV
  refine ⟨C₀.toNNReal + C₁ + C₂ + C₃ + C₄, fun q hq => ?_⟩
  have hle : ∀ x : ℝ≥0, x = C₁ ∨ x = C₂ ∨ x = C₃ ∨ x = C₄ →
      (x : ℝ) ≤ ((C₀.toNNReal + C₁ + C₂ + C₃ + C₄ : ℝ≥0) : ℝ) := by
    intro x hx
    push_cast
    have := NNReal.coe_nonneg C₁
    have := NNReal.coe_nonneg C₂
    have := NNReal.coe_nonneg C₃
    have := NNReal.coe_nonneg C₄
    have := NNReal.coe_nonneg C₀.toNNReal
    rcases hx with rfl | rfl | rfl | rfl <;> linarith
  rcases le_total q.1 lo with hh | hh
  · obtain ⟨hT', hJ'⟩ := hsmall q.1 hq.1 hh
    rw [show J q = flippedFamily q.1 F₃ F₄ q.2 from hJ' q.2 hq]
    exact flippedFamily_induction (p := fun L => IsTamedField g G V _ L) hT'
      (fun ζ hζ => (hC₃ ζ hζ).mono (hle _ (by simp)))
      (fun ζ hζ => (hC₄ ζ hζ).mono (hle _ (by simp)))
      hq
  rcases le_total hi q.1 with hh' | hh'
  · rw [show J q = rectangleFamily (q.1 / 2) F₁ F₂ q.2 from hlarge q.1 hh' q.2 hq]
    exact rectangleFamily_induction (p := fun L => IsTamedField g G V _ L) (T := T) (by linarith)
      (fun ζ hζ => (hC₁ ζ hζ).mono (hle _ (by simp)))
      (fun ζ hζ => (hC₂ ζ hζ).mono (hle _ (by simp)))
      hq
  · refine (hmid q.1 ⟨hh, hh'⟩ q.2 hq).mono ?_
    push_cast
    rw [Real.coe_toNNReal _ hC₀.le]
    linarith [NNReal.coe_nonneg C₁, NNReal.coe_nonneg C₂, NNReal.coe_nonneg C₃,
      NNReal.coe_nonneg C₄]

end FloerAnalysis
