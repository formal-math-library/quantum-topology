/-
Maps to the circle with one surface as fibre.
-/
import Canon.Lemmas.Knot.RayLevelPeriod
import Canon.Lemmas.Knot.SeifertComplementConnected
import Canon.Lemmas.Knot.SeifertOpens
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.RegularSides
import Canon.Lemmas.Topology.CircleDegree

/-!
# Maps to the circle with one surface as fibre

A connected surface in a 3-manifold is the fibre over `1` of two continuous maps to the circle.  If
near one of its points both maps cross `1` in the same direction, then they do so everywhere, and
they have one class.

## Main results

* `PreferredClosure.sameClassOn_of_isSurfaceAt`: the two maps have one class.
* `PreferredClosure.eventually_im_of_degree_eq_one`: a map of the circle to itself of degree one
  that is `1` at one point alone crosses `1` upwards there.
-/

open Filter Set Topology
open FurtherProofs.InstantonKnot (SameClassOn eq_one_iff_im_eq_zero)

namespace ComplementaryLemmas.PreferredClosure

/-- **Maps to the circle with one surface as fibre** have one class, if they cross `1` in the same
direction near one point of the surface. -/
theorem sameClassOn_of_isSurfaceAt {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {F : Set X} (hF : ∀ p ∈ F, Knot.IsSurfaceAt F p)
    (hFc : IsPreconnected F) {θ η : X → ℂ} (hθ : Continuous θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (hη : Continuous η) (hη1 : ∀ x, ‖η x‖ = 1) (hθF : ∀ x, θ x = 1 ↔ x ∈ F)
    (hηF : ∀ x, η x = 1 ↔ x ∈ F) {p : X} (hp : p ∈ F)
    (hpos : ∃ᶠ x in 𝓝 p, 0 < (θ x).im ∧ 0 < (η x).im)
    (hneg : ∃ᶠ x in 𝓝 p, (θ x).im < 0 ∧ (η x).im < 0) : SameClassOn univ θ η := by
  let U : TopologicalSpace.Opens X := ⟨{x | 0 < (θ x).re ∧ 0 < (η x).re},
    (isOpen_lt continuous_const (Complex.continuous_re.comp hθ)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hη))⟩
  have hU : ∀ x ∈ F, x ∈ U := fun x hx => by
    constructor
    · rw [(hθF x).2 hx]; norm_num
    · rw [(hηF x).2 hx]; norm_num
  let S (x : X) : Prop := SignType.sign (η x).im = SignType.sign (θ x).im
  -- next to a point of the surface the signs are constant on each side
  have hside {W : Set U} (hW : IsPreconnected W) (hWF : ∀ x ∈ W, x.1 ∉ F) {x y : U} (hx : x ∈ W)
      (hy : y ∈ W) : SignType.sign (θ x).im = SignType.sign (θ y).im ∧
        SignType.sign (η x).im = SignType.sign (η y).im := by
    have key {ζ : X → ℂ} (hζ : Continuous ζ) (h0 : ∀ x ∈ W, (ζ x).im ≠ 0) :
        SignType.sign (ζ x).im = SignType.sign (ζ y).im := by
      have hc : ContinuousOn (fun x : U => (ζ x).im) W :=
        (Complex.continuous_im.comp (hζ.comp continuous_subtype_val)).continuousOn
      by_contra hne
      have h1 : (0 : ℝ) ∈ (fun x : U => (ζ x).im) '' W := by
        rcases lt_or_gt_of_ne (h0 x hx) with h1 | h1 <;>
          rcases lt_or_gt_of_ne (h0 y hy) with h2 | h2
        · exact absurd ((sign_neg h1).trans (sign_neg h2).symm) hne
        · exact hW.intermediate_value hx hy hc ⟨h1.le, h2.le⟩
        · exact hW.intermediate_value hy hx hc ⟨h2.le, h1.le⟩
        · exact absurd ((sign_pos h1).trans (sign_pos h2).symm) hne
      obtain ⟨z, hz, hz0⟩ := h1
      exact h0 z hz hz0
    exact ⟨key hθ fun x hx h => hWF x hx ((hθF x).1 ((eq_one_iff_im_eq_zero (hθ1 _) x.2.1).2 h)),
      key hη fun x hx h => hWF x hx ((hηF x).1 ((eq_one_iff_im_eq_zero (hη1 _) x.2.2).2 h))⟩
  -- the two sides of a point of the surface
  have hloc (q : X) (hq : q ∈ F) : ∃ N ∈ 𝓝 q, ∃ W : Bool → Set U, (∀ b, IsPreconnected (W b)) ∧
      (∀ b, ∀ x ∈ W b, x.1 ∉ F) ∧ (∀ x ∈ N, x ∉ F → ∃ b, ∃ y ∈ W b, y.1 = x) ∧
        ∀ q' ∈ N, q' ∈ F → ∀ b, ∀ O ∈ 𝓝 q', ∃ x ∈ W b, x.1 ∈ O := by
    obtain ⟨V, W₁, W₂, hV, hqV, h1, h2, hVF, hc1, hc2⟩ :=
      (Knot.IsSurfaceAt.restrict (U := U) (p := ⟨q, hU q hq⟩) (hF q hq)).exists_isOpen_diff_eq_union
    refine ⟨Subtype.val '' V, (U.isOpen.isOpenMap_subtype_val V hV).mem_nhds ⟨_, hqV, rfl⟩,
      fun b => cond b W₁ W₂, fun b => by cases b <;> assumption, fun b x hx => ?_, ?_, ?_⟩
    · cases b
      exacts [(hVF.ge (.inr hx)).2, (hVF.ge (.inl hx)).2]
    · rintro _ ⟨x, hx, rfl⟩ hxF
      rcases hVF.le ⟨hx, hxF⟩ with h | h
      exacts [⟨true, x, h, rfl⟩, ⟨false, x, h, rfl⟩]
    · rintro _ ⟨x, hx, rfl⟩ hxF b O hO
      have h3 : x ∈ closure (cond b W₁ W₂) := by
        cases b
        exacts [hc2 ⟨hx, hxF⟩, hc1 ⟨hx, hxF⟩]
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 h3 _ (continuous_subtype_val.continuousAt hO)
      exact ⟨y, hy', hy⟩
  have hP {q : X} (hq : q ∈ F) {N : Set X} (hN : N ∈ 𝓝 q) {W : Bool → Set U}
      (hW : ∀ b, IsPreconnected (W b)) (hWF : ∀ b, ∀ x ∈ W b, x.1 ∉ F)
      (hNW : ∀ x ∈ N, x ∉ F → ∃ b, ∃ y ∈ W b, y.1 = x) (h : ∀ b, ∃ x ∈ W b, S x) :
      ∀ᶠ x in 𝓝 q, S x := by
    refine mem_of_superset hN fun x hx => ?_
    by_cases hxF : x ∈ F
    · show SignType.sign (η x).im = SignType.sign (θ x).im
      rw [(hθF x).2 hxF, (hηF x).2 hxF]
    · obtain ⟨b, y, hy, rfl⟩ := hNW x hx hxF
      obtain ⟨z, hz, hzS⟩ := h b
      obtain ⟨h1, h2⟩ := hside (hW b) (hWF b) hy hz
      exact h2.trans (hzS.trans h1.symm)
  have hstart : ∀ᶠ x in 𝓝 p, S x := by
    obtain ⟨N, hN, W, hW, hWF, hNW, -⟩ := hloc p hp
    obtain ⟨x, ⟨hx, hx'⟩, hxN⟩ := (hpos.and_eventually hN).exists
    obtain ⟨y, ⟨hy, hy'⟩, hyN⟩ := (hneg.and_eventually hN).exists
    have hne {z : X} (hz : (θ z).im ≠ 0) : z ∉ F := fun h => hz (by rw [(hθF z).2 h]; rfl)
    obtain ⟨b, x, hxb, rfl⟩ := hNW x hxN (hne hx.ne')
    obtain ⟨c, y, hyc, rfl⟩ := hNW y hyN (hne hy.ne)
    have hbc : b ≠ c := by
      rintro rfl
      have := (hside (hW b) (hWF b) hxb hyc).1
      rw [sign_pos hx, sign_neg hy] at this
      exact absurd this (by decide)
    refine hP hp hN hW hWF hNW fun d => ?_
    obtain rfl | rfl := (by decide : ∀ b c d : Bool, b ≠ c → d = b ∨ d = c) b c d hbc
    · exact ⟨x, hxb, (sign_pos hx').trans (sign_pos hx).symm⟩
    · exact ⟨y, hyc, (sign_neg hy').trans (sign_neg hy).symm⟩
  have : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.1 hFc
  have hclopen : IsClopen {q : F | ∀ᶠ x in 𝓝 q.1, S x} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_),
      isOpen_setOfPred_eventually_nhds.preimage continuous_subtype_val⟩
    obtain ⟨N, hN, W, hW, hWF, hNW, hcl⟩ := hloc q q.2
    filter_upwards [continuous_subtype_val.continuousAt hN] with q' hq' h'
    exact hq (hP q.2 hN hW hWF hNW fun b => hcl q' hq' q'.2 b _ h')
  have hall := hclopen.eq_univ ⟨⟨p, hp⟩, hstart⟩
  exact .of_sign hθ hθ1 hη hη1 (fun x _ => (hθF x).trans (hηF x).symm) fun x _ hx =>
    eq_univ_iff_forall.1 hall ⟨x, (hθF x).1 hx⟩

/-- **A crossing of degree one.**  A map of the circle to itself of degree one that is `1` at the
point `z` alone crosses `1` upwards there. -/
theorem eventually_im_of_degree_eq_one {f : C(Circle, Circle)} (hf : Circle.degree f = 1)
    {z : Circle} (hz : ∀ w, f w = 1 ↔ w = z) :
    (∀ᶠ s : ℝ in 𝓝[>] 0, 0 < (f (z * Circle.exp s) : ℂ).im) ∧
      ∀ᶠ s : ℝ in 𝓝[<] 0, (f (z * Circle.exp s) : ℂ).im < 0 := by
  obtain ⟨L, hL⟩ := Circle.exists_lift f
  set a := Complex.arg z
  have ha : Circle.exp a = z := Circle.exp_arg z
  let φ (s : ℝ) : ℝ := L (a + s) - L a
  have hφ : Continuous φ := by fun_prop
  have hφf (s : ℝ) : Circle.exp (φ s) = f (z * Circle.exp s) := by
    rw [Circle.exp_sub, hL, hL, ha, (hz z).2 rfl, div_one, Circle.exp_add, ha]
  have him (s : ℝ) : (f (z * Circle.exp s) : ℂ).im = Real.sin (φ s) := by
    rw [← hφf, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have h0 : φ 0 = 0 := by simp [φ]
  have hturn (s : ℝ) : φ (s + 2 * Real.pi) = φ s + 2 * Real.pi := by
    have := Circle.lift_add_two_pi L.continuous hL (a + s)
    rw [hf, add_assoc] at this
    simp only [φ, this]
    push_cast
    ring
  obtain ⟨k, hk⟩ := exists_forall_mem_Ioo_period (isPreconnected_Ioo (a := 0) (b := 2 * Real.pi))
    hφ.continuousOn Real.two_pi_pos fun s hs m hm => by
      have h1 : z * Circle.exp s = z := (hz _).1 (by rw [← hφf, hm, Circle.exp_int_mul_two_pi])
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (mul_eq_left.1 h1)
      rw [hn] at hs
      have h2 : (0 : ℝ) < n := pos_of_mul_pos_left hs.1 Real.two_pi_pos.le
      have h3 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (hs.2.trans_eq (one_mul _).symm)
        Real.two_pi_pos.le
      have h4 : 0 < n := by exact_mod_cast h2
      have h5 : n < 1 := by exact_mod_cast h3
      omega
  have hcl {s : ℝ} (hs : s ∈ Icc 0 (2 * Real.pi)) :
      φ s ∈ Icc (k * (2 * Real.pi)) ((k + 1) * (2 * Real.pi)) := by
    rw [← closure_Ioo Real.two_pi_pos.ne] at hs
    exact closure_minimal Ioo_subset_Icc_self isClosed_Icc (map_mem_closure hφ hs hk)
  have hk0 : k = 0 := by
    have h1 := (hcl ⟨le_rfl, Real.two_pi_pos.le⟩).1
    have h2 := (hcl ⟨Real.two_pi_pos.le, le_rfl⟩).2
    have h3 := hturn 0
    rw [h0, zero_add] at h3
    rw [h0] at h1
    rw [h3] at h2
    have h4 : (k : ℝ) ≤ 0 := nonpos_of_mul_nonpos_left h1 Real.two_pi_pos
    have h5 : (1 : ℝ) ≤ k + 1 := le_of_mul_le_mul_right ((one_mul _).trans_le h2) Real.two_pi_pos
    have h6 : k ≤ 0 := by exact_mod_cast h4
    have h7 : 1 ≤ k + 1 := by exact_mod_cast h5
    omega
  simp only [hk0, Int.cast_zero, zero_mul, zero_add, one_mul] at hk
  have hlt : ∀ᶠ s in 𝓝 (0 : ℝ), φ s < Real.pi ∧ -Real.pi < φ s := by
    have h1 := hφ.tendsto 0
    rw [h0] at h1
    exact (h1.eventually_lt_const Real.pi_pos).and
      (h1.eventually_const_lt (neg_lt_zero.2 Real.pi_pos))
  constructor
  · filter_upwards [nhdsWithin_le_nhds hlt, Ioo_mem_nhdsGT Real.two_pi_pos] with s hs hs'
    rw [him]
    exact Real.sin_pos_of_pos_of_lt_pi (hk s hs').1 hs.1
  · filter_upwards [nhdsWithin_le_nhds hlt, Ioo_mem_nhdsLT (neg_lt_zero.2 Real.two_pi_pos)]
      with s hs hs'
    rw [him]
    have h1 := (hk (s + 2 * Real.pi) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩).2
    rw [hturn] at h1
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hs.2

end ComplementaryLemmas.PreferredClosure
