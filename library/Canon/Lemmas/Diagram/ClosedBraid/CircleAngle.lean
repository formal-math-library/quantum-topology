/-
Polar angles along closed plane curves that turn forward on a closed set of parameters.
-/
import Canon.Diagram.ClosedBraidDiagram
import Canon.Lemmas.Surface.SimpleLoopDegree
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Polar angles about a point

The angle about a point `O` is read as a point of the circle.  In a closed disc that misses `O`
it has a continuous real branch with values within a quarter turn of that of the centre.  A
continuous function that increases strictly on a closed set, unbounded in both directions, passes
every level exactly once, either at a point of the set or by a jump over a gap of the set.

## Main results

* `Diagram.exists_angle_lift`: a continuous angle along a curve that misses `O`.
* `Diagram.relAngle`: the angle relative to that of a given point.
* `Diagram.strictMonoOn_of_forward`: strict growth on a closed set from growth at each point and
  across each gap.
* `Diagram.existsUnique_level`, `Diagram.exists_gap_of_lt`: passing a level.
* `Diagram.abs_turns_le_one`: a simple closed curve turns at most once.
* `Diagram.isNestedFamily_of_windsOnceAround`: disjoint simple curves around one point are
  nested.
-/

open Set Filter Topology

namespace Diagram

/-! ### Polar coordinates as complex numbers -/

/-- A polar point, read as a complex number about its base point. -/
theorem repr_symm_polarPoint_sub (O : EuclideanSpace ℝ (Fin 2)) (r φ : ℝ) :
    Complex.orthonormalBasisOneI.repr.symm (polarPoint O r φ - O) =
      r * (Circle.exp φ : ℂ) := by
  simp [polarPoint, Complex.orthonormalBasisOneI_repr_symm_apply, Circle.coe_exp,
    Complex.exp_mul_I]
  ring

/-- Two polar points with positive radius are equal only if radius and direction are. -/
theorem polarPoint_eq_polarPoint {O : EuclideanSpace ℝ (Fin 2)} {r r' φ φ' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (h : polarPoint O r φ = polarPoint O r' φ') :
    r = r' ∧ Circle.exp φ = Circle.exp φ' := by
  have h1 := congrArg (fun x => Complex.orthonormalBasisOneI.repr.symm (x - O)) h
  simp only [repr_symm_polarPoint_sub] at h1
  have h2 : r = r' := by
    have := congrArg (fun z : ℂ => ‖z‖) h1
    simpa [abs_of_pos hr, abs_of_pos hr'] using this
  subst h2
  exact ⟨rfl, Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h1)⟩

/-- Polar points with the same radius and direction are equal. -/
theorem polarPoint_congr {O : EuclideanSpace ℝ (Fin 2)} {r φ φ' : ℝ}
    (h : Circle.exp φ = Circle.exp φ') : polarPoint O r φ = polarPoint O r φ' := by
  have := (repr_symm_polarPoint_sub O r φ).trans
    ((congrArg (fun z : Circle => r * (z : ℂ)) h).trans (repr_symm_polarPoint_sub O r φ').symm)
  exact sub_left_injective (Complex.orthonormalBasisOneI.repr.symm.injective this)

/-- A point read in polar coordinates about another one, from any argument of its complex
coordinate. -/
theorem eq_polarPoint_norm_arg (O x : EuclideanSpace ℝ (Fin 2)) :
    x = polarPoint O ‖x - O‖ (Complex.arg (Complex.orthonormalBasisOneI.repr.symm (x - O))) := by
  apply sub_left_injective (b := O)
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  rw [repr_symm_polarPoint_sub, Circle.coe_exp,
    ← Complex.orthonormalBasisOneI.repr.symm.norm_map, Complex.norm_mul_exp_arg_mul_I]

/-- A curve that misses `O` has a continuous polar angle about it. -/
theorem exists_angle_lift {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {O : EuclideanSpace ℝ (Fin 2)}
    (hγ : Continuous γ) (hO : ∀ t, γ t ≠ O) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ t, γ t = polarPoint O ‖γ t - O‖ (θ t) := by
  set z : ℝ → ℂ := fun t => Complex.orthonormalBasisOneI.repr.symm (γ t - O) with hz
  have hz0 : ∀ t, z t ≠ 0 := fun t h =>
    hO t (sub_eq_zero.1 ((LinearIsometryEquiv.map_eq_zero_iff _).1 h))
  have hzc : Continuous z := by fun_prop
  let d : C(ℝ, Circle) := ⟨fun t => ⟨z t / ‖z t‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hz0 t))])⟩,
    Continuous.subtype_mk (hzc.div (Complex.continuous_ofReal.comp hzc.norm)
      fun t => by simpa using hz0 t) _⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (d 0)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    d (0 : ℝ) e₀ he₀
  refine ⟨θ, θ.continuous, fun t => ?_⟩
  apply sub_left_injective (b := O)
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  rw [repr_symm_polarPoint_sub, ← Complex.orthonormalBasisOneI.repr.symm.norm_map,
    show Circle.exp (θ t) = d t from congrFun hθ t]
  exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hz0 t)))).symm

/-- The angle about `O` of the point `x`, relative to that of the point `p`. -/
noncomputable def relAngle (O p x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (Complex.orthonormalBasisOneI.repr.symm (x - O) /
    Complex.orthonormalBasisOneI.repr.symm (p - O))

section relAngle

variable {O p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- Seen from outside a disc, the quotient of the coordinates of a point of the disc and of the
centre has positive real part. -/
theorem re_div_pos (hO : O ∉ Metric.closedBall p r) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall p r) :
    0 < (Complex.orthonormalBasisOneI.repr.symm (x - O) /
      Complex.orthonormalBasisOneI.repr.symm (p - O)).re := by
  have hlt : ‖x - p‖ < ‖p - O‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, not_le, ← norm_neg, neg_sub] at hO
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact hx.trans_lt hO
  set P := Complex.orthonormalBasisOneI.repr.symm (p - O) with hP
  set X := Complex.orthonormalBasisOneI.repr.symm (x - O)
  have hP0 : 0 < ‖P‖ := by
    rw [hP, LinearIsometryEquiv.norm_map]
    exact (norm_nonneg _).trans_lt hlt
  have hXP : ‖X - P‖ < ‖P‖ := by
    rw [hP, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    rwa [sub_sub_sub_cancel_right]
  have h1 : ‖X / P - 1‖ < 1 := by
    rw [div_sub_one (norm_pos_iff.1 hP0), norm_div, div_lt_one hP0]
    exact hXP
  have h2 := (Complex.abs_re_le_norm (X / P - 1)).trans_lt h1
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith [(abs_lt.1 h2).1]

/-- The relative angle is continuous on a disc that misses the base point. -/
theorem continuousOn_relAngle (hO : O ∉ Metric.closedBall p r) :
    ContinuousOn (relAngle O p) (Metric.closedBall p r) := fun x hx =>
  (ContinuousAt.comp (g := Complex.arg)
    (f := fun y => Complex.orthonormalBasisOneI.repr.symm (y - O) /
      Complex.orthonormalBasisOneI.repr.symm (p - O))
    (Complex.continuousAt_arg (Or.inl (re_div_pos hO hx))) (by fun_prop)).continuousWithinAt

/-- In a disc that misses the base point the relative angle is within a quarter turn of zero. -/
theorem abs_relAngle_lt (hO : O ∉ Metric.closedBall p r) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall p r) : |relAngle O p x| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_div_pos hO hx))

/-- The relative angle of the point itself is zero. -/
theorem relAngle_self (hp : p ≠ O) : relAngle O p p = 0 := by
  rw [relAngle, div_self fun h => hp
    (sub_eq_zero.1 ((LinearIsometryEquiv.map_eq_zero_iff _).1 h)), Complex.arg_one]

/-- A polar angle is the relative angle plus that of the centre, up to full turns. -/
theorem exp_relAngle_add {ρ σ θ β : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hρ : 0 < ρ) (hσ : 0 < σ)
    (hx : x = polarPoint O ρ θ) (hp : p = polarPoint O σ β) :
    Circle.exp θ = Circle.exp (relAngle O p x + β) := by
  have h : Complex.orthonormalBasisOneI.repr.symm (x - O) /
      Complex.orthonormalBasisOneI.repr.symm (p - O) = (ρ / σ : ℝ) * (Circle.exp (θ - β) : ℂ) := by
    rw [hx, hp, repr_symm_polarPoint_sub, repr_symm_polarPoint_sub, Circle.exp_sub,
      Circle.coe_div, mul_div_mul_comm, Complex.ofReal_div]
  rw [relAngle, h, Complex.arg_real_mul _ (div_pos hρ hσ), Circle.exp_add, Circle.exp_arg,
    ← Circle.exp_add, sub_add_cancel]

end relAngle

/-! ### Passing levels -/

section Levels

variable {T : Set ℝ} {θ : ℝ → ℝ}

/-- A continuous function increases strictly on a closed set if it does so just to the right of
each of its points and across each of its gaps. -/
theorem strictMonoOn_of_forward (hT : IsClosed T) (hθ : Continuous θ)
    (hloc : ∀ t ∈ T, ∀ᶠ s in 𝓝[>] t, s ∈ T → θ t < θ s)
    (hgap : ∀ a ∈ T, ∀ e ∈ T, a < e → Ioo a e ∩ T = ∅ → θ a < θ e) : StrictMonoOn θ T := by
  have next_point : ∀ t ∈ T, ∀ t₁ ∈ T, t < t₁ → ∃ e ∈ T, t < e ∧ e ≤ t₁ ∧ θ t < θ e := by
    intro t ht t₁ ht₁ hlt
    set e := sInf (T ∩ Ioc t t₁) with he
    have hne : (T ∩ Ioc t t₁).Nonempty := ⟨t₁, ht₁, hlt, le_rfl⟩
    have hbd : BddBelow (T ∩ Ioc t t₁) := ⟨t, fun s hs => hs.2.1.le⟩
    have hte : t ≤ e := le_csInf hne fun s hs => hs.2.1.le
    rcases hte.lt_or_eq with h | h
    · have heT : e ∈ T :=
        hT.closure_subset ((closure_mono inter_subset_left) (csInf_mem_closure hne hbd))
      have hle : e ≤ t₁ := csInf_le hbd ⟨ht₁, hlt, le_rfl⟩
      refine ⟨e, heT, h, hle, hgap t ht e heT h ?_⟩
      rw [eq_empty_iff_forall_notMem]
      rintro s ⟨⟨hs, hse⟩, hsT⟩
      exact (not_le.2 hse) (csInf_le hbd ⟨hsT, hs, hse.le.trans hle⟩)
    · obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hloc t ht)
      obtain ⟨s, hs, hsδ⟩ := exists_lt_of_csInf_lt hne (show e < δ from h ▸ hδ)
      exact ⟨s, hs.1, hs.2.1, hs.2.2, hδ' ⟨hs.2.1, hsδ⟩ hs.1⟩
  have mono : ∀ t ∈ T, ∀ t₁ ∈ T, t ≤ t₁ → θ t ≤ θ t₁ := by
    intro t ht t₁ ht₁ hle
    set A := T ∩ Icc t t₁ ∩ {s | θ t ≤ θ s}
    have hA : IsClosed A := (hT.inter isClosed_Icc).inter (isClosed_le continuous_const hθ)
    have hne : A.Nonempty := ⟨t, ⟨ht, le_rfl, hle⟩, show θ t ≤ θ t from le_rfl⟩
    have hbd : BddAbove A := ⟨t₁, fun s hs => hs.1.2.2⟩
    obtain ⟨⟨hsT, hts, hst⟩, hs⟩ := hA.csSup_mem hne hbd
    rcases hst.lt_or_eq with h | h
    · obtain ⟨e, heT, hse, het, hθe⟩ := next_point _ hsT t₁ ht₁ h
      have he : e ≤ sSup A :=
        le_csSup hbd ⟨⟨heT, hts.trans hse.le, het⟩, show θ t ≤ θ e from hs.trans hθe.le⟩
      exact absurd he (not_le.2 hse)
    · exact h ▸ hs
  intro t ht t₁ ht₁ hlt
  obtain ⟨e, heT, -, het, hθe⟩ := next_point t ht t₁ ht₁ hlt
  exact hθe.trans_le (mono e heT t₁ ht₁ het)

/-- A function that increases strictly and unboundedly on a closed set has exactly one last
parameter of the set at which it has not passed a given level. -/
theorem existsUnique_level (hT : IsClosed T) (hθ : Continuous θ) (hm : StrictMonoOn θ T)
    (hlow : ∀ M, ∃ t ∈ T, θ t ≤ M) (hhigh : ∀ M, ∃ t ∈ T, M < θ t) (l : ℝ) :
    ∃! t, t ∈ T ∧ θ t ≤ l ∧ ∀ s ∈ T, t < s → l < θ s := by
  set A := T ∩ {s | θ s ≤ l}
  obtain ⟨u, huT, hu⟩ := hhigh l
  have hbd : BddAbove A := ⟨u, fun s hs => by
    by_contra hlt
    exact (hu.trans (hm huT hs.1 (not_le.1 hlt))).not_ge hs.2⟩
  obtain ⟨t₀, ht₀T, ht₀⟩ := hlow l
  have hne : A.Nonempty := ⟨t₀, ht₀T, ht₀⟩
  have hA : IsClosed A := hT.inter (isClosed_le hθ continuous_const)
  refine ⟨sSup A, ⟨(hA.csSup_mem hne hbd).1, (hA.csSup_mem hne hbd).2, fun s hs hlt => ?_⟩, ?_⟩
  · by_contra hle
    exact (not_le.2 hlt) (le_csSup hbd ⟨hs, not_lt.1 hle⟩)
  · rintro t ⟨htT, htl, hafter⟩
    refine le_antisymm (le_csSup hbd ⟨htT, htl⟩) (csSup_le hne fun s hs => ?_)
    by_contra hlt
    exact (hafter s hs.1 (not_le.1 hlt)).not_ge hs.2

/-- Where a level is passed strictly, it is passed by a jump over a gap. -/
theorem exists_gap_of_lt (hT : IsClosed T) (hθ : Continuous θ) {t u l : ℝ} (hu : u ∈ T)
    (htu : t < u) (htl : θ t < l) (hafter : ∀ s ∈ T, t < s → l < θ s) :
    ∃ e ∈ T, t < e ∧ Ioo t e ∩ T = ∅ ∧ l < θ e := by
  set e := sInf (T ∩ Ioi t) with he
  have hne : (T ∩ Ioi t).Nonempty := ⟨u, hu, htu⟩
  have hbd : BddBelow (T ∩ Ioi t) := ⟨t, fun s hs => le_of_lt hs.2⟩
  have hte : t ≤ e := le_csInf hne fun s hs => le_of_lt hs.2
  have hlt : t < e := hte.lt_of_ne fun h => by
    obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (mem_nhdsWithin_of_mem_nhds (hθ.continuousAt.preimage_mem_nhds (Iio_mem_nhds htl)))
    obtain ⟨s, hs, hsδ⟩ := exists_lt_of_csInf_lt hne (show e < δ from h ▸ hδ)
    exact (lt_asymm (hafter s hs.1 hs.2)) (hδ' ⟨hs.2, hsδ⟩)
  have heT : e ∈ T :=
    hT.closure_subset ((closure_mono inter_subset_left) (csInf_mem_closure hne hbd))
  refine ⟨e, heT, hlt, ?_, hafter e heT hlt⟩
  rw [eq_empty_iff_forall_notMem]
  rintro s ⟨⟨hs, hse⟩, hsT⟩
  exact (not_le.2 hse) (csInf_le hbd ⟨hsT, hs⟩)

end Levels

/-- Some direction misses the directions of countably many angles. -/
theorem exists_exp_ne {B : Set ℝ} (hB : B.Countable) :
    ∃ φ : ℝ, ∀ β ∈ B, Circle.exp φ ≠ Circle.exp β := by
  by_contra h
  push Not at h
  refine Cardinal.not_countable_real
    ((hB.biUnion fun β _ => countable_range fun k : ℤ => β + k * (2 * Real.pi)).mono fun φ _ => ?_)
  obtain ⟨β, hβ, he⟩ := h φ
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
  exact mem_iUnion₂.2 ⟨β, hβ, k, hk.symm⟩

/-- The number of two intervals around zero, each from one of two left ends to one of two right
ends, that contain a level does not depend on the pairing of the ends. -/
theorem straddle_count_swap {a a' b b' l : ℝ} (ha : a < 0) (ha' : a' < 0) (hb : 0 < b)
    (hb' : 0 < b') :
    ((if a < l ∧ l < b' then 1 else 0) + if a' < l ∧ l < b then 1 else 0 : ℕ) =
      (if a < l ∧ l < b then 1 else 0) + if a' < l ∧ l < b' then 1 else 0 := by
  rcases lt_or_ge l 0 with h | h
  · simp [h.trans hb, h.trans hb']
  · simp [ha.trans_le h, ha'.trans_le h, add_comm]

/-! ### Simple closed curves around a point -/

section Winding

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {O : EuclideanSpace ℝ (Fin 2)}

/-- A closed curve about `O` as a loop of complex numbers, with the degree of its direction. -/
theorem exists_complex_loop (hγ : Continuous γ) (hper : Function.Periodic γ (2 * Real.pi))
    {ρ θ : ℝ → ℝ} (hθ : Continuous θ) (hpolar : ∀ t, 0 < ρ t ∧ γ t = polarPoint O (ρ t) (θ t))
    {d : ℤ} (hd : ∀ t, θ (t + 2 * Real.pi) = θ t + d * (2 * Real.pi)) :
    ∃ (c : C(_root_.Circle, ℂ)) (hc : ∀ u, c u ≠ 0),
      (∀ t, c (Circle.exp t) = Complex.orthonormalBasisOneI.repr.symm (γ t - O)) ∧
      Circle.degree (Surface.Disc.directionFrom 0 c hc) = d := by
  have hexp : ∀ t, γ (Complex.arg (Circle.exp t : ℂ)) = γ t := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    rw [hm]
    exact hper.int_mul m t
  have hcont : Continuous fun u : _root_.Circle =>
      Complex.orthonormalBasisOneI.repr.symm (γ (Complex.arg (u : ℂ)) - O) := by
    rw [(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff]
    exact (show Continuous fun t => Complex.orthonormalBasisOneI.repr.symm (γ t - O) by
      fun_prop).congr fun t => by simp only [Function.comp_apply, hexp t]
  have hval : ∀ t, Complex.orthonormalBasisOneI.repr.symm (γ t - O) =
      ρ t * (Circle.exp (θ t) : ℂ) := fun t => by
    rw [(hpolar t).2, repr_symm_polarPoint_sub]
  have hne : ∀ t, Complex.orthonormalBasisOneI.repr.symm (γ t - O) ≠ 0 := fun t => by
    rw [hval t]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hpolar t).1.ne') (Circle.coe_ne_zero _)
  refine ⟨⟨_, hcont⟩, fun u => hne _, fun t => by simp only [ContinuousMap.coe_mk, hexp t],
    Circle.degree_eq_of_lift hθ (fun t => ?_) (hd 0)⟩
  apply Circle.ext
  rw [Surface.Disc.coe_directionFrom, sub_zero,
    show (⟨_, hcont⟩ : C(_root_.Circle, ℂ)) (Circle.exp t) = ρ t * (Circle.exp (θ t) : ℂ) from
      (congrArg (fun x => Complex.orthonormalBasisOneI.repr.symm (x - O)) (hexp t)).trans (hval t),
    norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hpolar t).1.le]
  exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (hpolar t).1.ne')).symm

/-- A simple closed curve turns at most once around a point off it. -/
theorem abs_turns_le_one (hγ : Continuous γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hinj : ∀ s t, γ s = γ t → Circle.exp s = Circle.exp t)
    {ρ θ : ℝ → ℝ} (hθ : Continuous θ) (hpolar : ∀ t, 0 < ρ t ∧ γ t = polarPoint O (ρ t) (θ t))
    {d : ℤ} (hd : ∀ t, θ (t + 2 * Real.pi) = θ t + d * (2 * Real.pi)) : |d| ≤ 1 := by
  obtain ⟨c, hc, hcz, hdeg⟩ := exists_complex_loop hγ hper hθ hpolar hd
  have h := Surface.SimpleLoop.natAbs_degree_directionFrom_zero_le_one c (fun u v e => by
    rw [← Circle.exp_arg u, ← Circle.exp_arg v] at e ⊢
    rw [hcz, hcz, EmbeddingLike.apply_eq_iff_eq, sub_left_inj] at e
    exact hinj _ _ e) hc
  rw [hdeg] at h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

/-- The component of `O` in the complement of a closed curve that winds once around it is
bounded. -/
theorem WindsOnceAround.isBounded_connectedComponentIn (hγ : Continuous γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (h : WindsOnceAround γ O) :
    O ∉ range γ ∧ Bornology.IsBounded (connectedComponentIn (range γ)ᶜ O) := by
  obtain ⟨-, -, ρ, θ, hθ, hθp, hpolar⟩ := h
  obtain ⟨c, hc, hcz, hdeg⟩ := exists_complex_loop (d := 1) hγ hper hθ hpolar
    (fun t => by rw [hθp t]; simp)
  have hO : O ∉ range γ := by
    rintro ⟨t, ht⟩
    exact hc (Circle.exp t) (by rw [hcz, ht, sub_self, map_zero])
  refine ⟨hO, ?_⟩
  have hb : Bornology.IsBounded (connectedComponentIn (range c)ᶜ 0) := by
    by_contra hnb
    have hnull := Surface.SimpleLoop.nullhomotopic_directionFrom_of_not_isBounded c hc hnb
    rw [← Circle.degree_eq_zero_iff_nullhomotopic, hdeg] at hnull
    exact one_ne_zero hnull
  set f : EuclideanSpace ℝ (Fin 2) → ℂ := fun x => Complex.orthonormalBasisOneI.repr.symm (x - O)
    with hf
  have himage : f '' connectedComponentIn (range γ)ᶜ O ⊆ connectedComponentIn (range c)ᶜ 0 := by
    refine (isPreconnected_connectedComponentIn.image f (by fun_prop)).subset_connectedComponentIn
      ⟨O, mem_connectedComponentIn hO, by simp [hf]⟩ ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨u, hu⟩
    refine connectedComponentIn_subset _ _ hx ⟨Complex.arg (u : ℂ), ?_⟩
    rw [← Circle.exp_arg u, hcz] at hu
    exact sub_left_injective (Complex.orthonormalBasisOneI.repr.symm.injective hu)
  obtain ⟨C, hC⟩ := (hb.subset himage).exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨C + ‖O‖, fun x hx => ?_⟩
  have h1 := hC _ ⟨x, hx, rfl⟩
  rw [hf, LinearIsometryEquiv.norm_map] at h1
  exact (norm_le_norm_sub_add x O).trans (by gcongr)

/-- Pairwise disjoint closed curves that wind once around one point are nested. -/
theorem isNestedFamily_of_windsOnceAround {m : ℕ} {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ i, Continuous (γ i)) (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi))
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j)))
    (hinj : ∀ i, InjOn (γ i) (Ico 0 (2 * Real.pi)))
    (hwind : ∀ i, WindsOnceAround (γ i) O) : IsNestedFamily γ := by
  refine ⟨fun i => ⟨hγ i, hper i, hinj i⟩, fun i j hij => ?_⟩
  by_contra hcon
  obtain ⟨hnot₁, hnot₂⟩ := not_or.1 hcon
  set U : Fin m → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun l => connectedComponentIn (range (γ l))ᶜ O with hU
  have key : ∀ a b, a ≠ b → ¬ range (γ b) ⊆ enclosedBy (γ a) → U a ⊆ U b := by
    intro a b hab hnot
    obtain ⟨hOa, hUa⟩ := (hwind a).isBounded_connectedComponentIn (hγ a) (hper a)
    obtain ⟨hOb, -⟩ := (hwind b).isBounded_connectedComponentIn (hγ b) (hper b)
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hOa) fun x hx hxb => hnot fun y hy => ?_
    have hsub : range (γ b) ⊆ connectedComponentIn (range (γ a))ᶜ x :=
      (isPreconnected_range (hγ b)).subset_connectedComponentIn hxb
        fun z hz hza => disjoint_left.1 (hdisj a b hab) hza hz
    refine ⟨fun hya => disjoint_left.1 (hdisj a b hab) hya hy, ?_⟩
    rw [← connectedComponentIn_eq (hsub hy)]
    rw [← connectedComponentIn_eq hx]
    exact hUa
  have hUeq : U i = U j := (key i j hij hnot₂).antisymm (key j i hij.symm hnot₁)
  obtain ⟨hOi, hUi⟩ := (hwind i).isBounded_connectedComponentIn (hγ i) (hper i)
  have hfr : ∀ l, IsClosed (range (γ l)) → frontier (U l) ⊆ range (γ l) := by
    intro l hl x hx
    by_contra hxl
    have hUo : IsOpen (U l) := hl.isOpen_compl.connectedComponentIn
    have hxU : x ∉ U l := (hUo.frontier_eq ▸ hx).2
    obtain ⟨y, hy₁, hy₂⟩ := mem_closure_iff.1 (frontier_subset_closure hx) _
      hl.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hxl)
    refine hxU ?_
    simp only [hU] at hy₂ ⊢
    rw [connectedComponentIn_eq hy₂, ← connectedComponentIn_eq hy₁]
    exact mem_connectedComponentIn hxl
  have hclosed : ∀ l, IsClosed (range (γ l)) := fun l =>
    (Function.Periodic.compact_of_continuous (hper l) Real.two_pi_pos.ne' (hγ l)).isClosed
  have hempty : frontier (U i) = ∅ := eq_empty_iff_forall_notMem.2 fun x hx =>
    disjoint_left.1 (hdisj i j hij) (hfr i (hclosed i) hx) (hfr j (hclosed j) (hUeq ▸ hx))
  rcases frontier_eq_empty_iff.1 hempty with h | h
  · exact (eq_empty_iff_forall_notMem.1 h) O (mem_connectedComponentIn hOi)
  · exact NoncompactSpace.noncompact_univ (X := EuclideanSpace ℝ (Fin 2))
      (Metric.isCompact_of_isClosed_isBounded isClosed_univ (h ▸ hUi))

end Winding

end Diagram
