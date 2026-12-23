/-
Two copies of the zero level of a sided height represent the class of `R(γ)`.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Basic
import Canon.Lemmas.CircleFibration.PeriodicLift
import Canon.Lemmas.CircleFibration.RegularFibre
import Canon.Lemmas.Surface.ChiMinus

/-!
# The double of a zero level

The zero level of a sided height has a product neighbourhood.  The height, clamped and turned into
an angle from `0` to `4π`, is a map to the circle that is one on `R(γ)`, turns twice from `R₋` to
`R₊` and has two parallel copies of the zero level as a fibre.  So these represent the class of
`R(γ)`.

## Main results

* `Sutured.NotTaut.IsRegularHeight.exists_levelProduct`: the product neighbourhood.
* `Sutured.NotTaut.IsSidedHeight.exists_isHomologousToR`: the two copies.
-/

open Set Filter Function Real
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Surface

/-- Two copies of a surface of complexity `c` have complexity `2 c`. -/
theorem HasChiMinus.prod_bool {S : Type*} [TopologicalSpace S] {c : ℕ} (h : HasChiMinus S c) :
    HasChiMinus (S × Bool) (2 * c) := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := h
  have e := hasChiMinus_of_fintype (S := S × Bool) (fun q : Fin k × Bool => C q.1 ×ˢ {q.2})
    (fun q => g q.1) (fun q => n q.1) (fun q => (hopen _).prod (isOpen_discrete _))
    (fun q q' hqq => ?_) ?_ (fun q => ?_)
  · rwa [Fintype.sum_prod_type, show ∑ j : Fin k, ∑ _b : Bool, chiMinusOfType (g j) (n j) =
      2 * ∑ j, chiMinusOfType (g j) (n j) by simp [Finset.mul_sum, two_mul]] at e
  · refine disjoint_left.2 fun x hx hx' => hqq (Prod.ext ?_ (hx.2.symm.trans hx'.2))
    by_contra hne
    exact disjoint_left.1 (hdisj hne) hx.1 hx'.1
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm.subset (mem_univ x.1))
    exact mem_iUnion.2 ⟨(j, x.2), hj, rfl⟩
  · exact (htype q.1).of_homeomorph
      { toFun := fun x => ⟨(x.1, q.2), x.2, rfl⟩
        invFun := fun x => ⟨x.1.1, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext (Prod.ext rfl x.2.2.symm)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }

end Surface

namespace Sutured.NotTaut

/-- The circle less one is the interval from `0` to `2π`. -/
theorem exists_slitHomeomorph :
    ∃ A : ↥({1}ᶜ : Set Circle) ≃ₜ ↥(Ioo 0 (2 * π)), ∀ u, Circle.exp (A u : ℝ) = (u : Circle) := by
  let p₀ : ↥(Ioo 0 (2 * π)) → ↥({1}ᶜ : Set Circle) := fun a => ⟨Circle.exp a, fun h1 => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (show Circle.exp (a : ℝ) = 1 from h1)
    have ha := a.2
    rw [hm] at ha
    have h0 : (0 : ℝ) < m := by nlinarith [ha.1, Real.pi_pos]
    have h1 : (m : ℝ) < 1 := by nlinarith [ha.2, Real.pi_pos]
    have : (0 : ℤ) < m := by exact_mod_cast h0
    have : m < (1 : ℤ) := by exact_mod_cast h1
    omega⟩
  have hp₀ : IsHomeomorph p₀ := by
    refine ⟨(Circle.exp.continuous.comp continuous_subtype_val).subtype_mk _, ?_, ?_, ?_⟩
    · intro V hV
      refine isOpen_induced_iff.2 ⟨(fun t : ℝ => Circle.exp t) '' (Subtype.val '' V),
        Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _
          (isOpen_Ioo.isOpenMap_subtype_val _ hV), ?_⟩
      ext z
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hz⟩
        exact ⟨a, ha, Subtype.ext hz⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ⟨a, ha, rfl⟩, rfl⟩
    · intro a b hab
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Subtype.val hab)
      have h1 : (m : ℝ) < 1 := by nlinarith [a.2.2, b.2.1, Real.pi_pos]
      have h2 : (-1 : ℝ) < m := by nlinarith [a.2.1, b.2.2, Real.pi_pos]
      have h1' : m < (1 : ℤ) := by exact_mod_cast h1
      have h2' : (-1 : ℤ) < m := by exact_mod_cast h2
      have : m = 0 := by omega
      exact Subtype.ext (by rw [hm, this]; simp)
    · rintro ⟨z, hz⟩
      have hne : Complex.arg z ≠ 0 := fun h0 => hz (by
        show z = 1
        rw [← Circle.exp_arg z, h0, Circle.exp_zero])
      rcases lt_or_gt_of_ne hne with h0 | h0
      · exact ⟨⟨Complex.arg z + 2 * π, by linarith [Complex.neg_pi_lt_arg z], by linarith⟩,
          Subtype.ext (show Circle.exp _ = z by
            rw [Circle.exp_add, Circle.exp_arg, Circle.exp_two_pi, mul_one])⟩
      · exact ⟨⟨_, h0, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩,
          Subtype.ext (Circle.exp_arg z)⟩
  exact ⟨(hp₀.homeomorph p₀).symm, fun u =>
    congrArg Subtype.val ((hp₀.homeomorph p₀).apply_symm_apply u)⟩

/-- An angle that rises from `0` to `4π` across `[-η, η]`: off one of the two full turns the levels
are two intervals, each of which the angle takes onto the circle less one. -/
theorem exists_doublingAngle {η : ℝ} (hη : 0 < η) :
    ∃ α : ℝ → ℝ, Continuous α ∧ (∀ t, t ≤ -η → α t = 0) ∧ (∀ t, η ≤ t → α t = 4 * π) ∧
      (∀ t, Circle.exp (α t) ≠ 1 → t ∈ Ioo (-η) η) ∧
      ∃ κ : ↥{t : ℝ | Circle.exp (α t) ≠ 1} ≃ₜ
          ↥({1}ᶜ : Set Circle) × ↥({-(η / 2), η / 2} : Set ℝ),
        (∀ t, ((κ t).1 : Circle) = Circle.exp (α t)) ∧
          ∀ t, Circle.exp (α t) = Circle.exp π ↔ t ∈ ({-(η / 2), η / 2} : Set ℝ) := by
  obtain ⟨A, hA⟩ := exists_slitHomeomorph
  have hπ := Real.pi_pos
  let α : ℝ → ℝ := fun t => max 0 (min (4 * π) (2 * π * ((t + η) / η)))
  have hαc : Continuous α := continuous_const.max (continuous_const.min
    (continuous_const.mul ((continuous_id.add continuous_const).div_const η)))
  have hin : ∀ {t}, t ∈ Ioo (-η) η → α t = 2 * π * ((t + η) / η) := fun {t} ht => by
    have h1 : 0 ≤ (t + η) / η := div_nonneg (by linarith [ht.1]) hη.le
    have h2 : (t + η) / η ≤ 2 := by rw [div_le_iff₀ hη]; linarith [ht.2]
    show max 0 (min _ _) = _
    rw [min_eq_right (by nlinarith), max_eq_right (by positivity)]
  have hlo : ∀ t, t ≤ -η → α t = 0 := fun t ht => by
    have h1 : (t + η) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    exact max_eq_left ((min_le_right _ _).trans (by nlinarith))
  have hhi : ∀ t, η ≤ t → α t = 4 * π := fun t ht => by
    have h1 : 2 ≤ (t + η) / η := by rw [le_div_iff₀ hη]; linarith
    show max 0 (min _ _) = _
    rw [min_eq_left (by nlinarith), max_eq_right (by positivity)]
  have hmem : ∀ t, Circle.exp (α t) ≠ 1 → t ∈ Ioo (-η) η ∧ t ≠ 0 := fun t ht => by
    have h1 : t ∈ Ioo (-η) η := by
      refine ⟨not_le.1 fun h' => ht ?_, not_le.1 fun h' => ht ?_⟩
      · rw [hlo t h', Circle.exp_zero]
      · rw [hhi t h', show 4 * π = 2 * π + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi,
          one_mul]
    refine ⟨h1, fun h0 => ht ?_⟩
    rw [hin h1, h0, zero_add, div_self hη.ne', mul_one, Circle.exp_two_pi]
  let back : ↥({1}ᶜ : Set Circle) × ↥({-(η / 2), η / 2} : Set ℝ) → ℝ := fun q =>
    (q.2 : ℝ) + ((A q.1 : ℝ) / (2 * π) - 1 / 2) * η
  have hback : ∀ q, back q ∈ Ioo (-η) η ∧ back q ≠ 0 ∧ Circle.exp (α (back q)) = q.1 ∧
      η / 2 * (back q / |back q|) = q.2 := fun q => by
    have hr0 : 0 < (A q.1 : ℝ) / (2 * π) := div_pos (A q.1).2.1 (by positivity)
    have hr1 : (A q.1 : ℝ) / (2 * π) < 1 := (div_lt_one (by positivity)).2 (A q.1).2.2
    rcases q.2.2 with hq | hq
    · have hneg : back q < 0 := by
        show (q.2 : ℝ) + _ < 0
        rw [hq]
        nlinarith
      have hb : back q ∈ Ioo (-η) η := by
        refine ⟨?_, by linarith⟩
        show -η < (q.2 : ℝ) + _
        rw [hq]
        nlinarith
      refine ⟨hb, hneg.ne, ?_, ?_⟩
      · rw [hin hb, show 2 * π * ((back q + η) / η) = (A q.1 : ℝ) by
          show 2 * π * (((q.2 : ℝ) + _ + η) / η) = _
          rw [hq]; field_simp; ring, hA]
      · rw [abs_of_neg hneg, div_neg, div_self hneg.ne, hq]
        ring
    · have hpos : 0 < back q := by
        show 0 < (q.2 : ℝ) + _
        rw [hq]
        nlinarith
      have hb : back q ∈ Ioo (-η) η := by
        refine ⟨by linarith, ?_⟩
        show (q.2 : ℝ) + _ < η
        rw [hq]
        nlinarith
      refine ⟨hb, hpos.ne', ?_, ?_⟩
      · rw [hin hb, show 2 * π * ((back q + η) / η) = 2 * π + (A q.1 : ℝ) by
          show 2 * π * (((q.2 : ℝ) + _ + η) / η) = _
          rw [hq]; field_simp; ring, Circle.exp_add, Circle.exp_two_pi, one_mul, hA]
      · rw [abs_of_pos hpos, div_self hpos.ne', mul_one, hq]
  have hlev : ∀ t : ↥{t : ℝ | Circle.exp (α t) ≠ 1},
      η / 2 * ((t : ℝ) / |(t : ℝ)|) ∈ ({-(η / 2), η / 2} : Set ℝ) := fun t => by
    rcases lt_or_gt_of_ne (hmem t t.2).2 with ht | ht
    · left
      rw [abs_of_neg ht, div_neg, div_self ht.ne]
      ring
    · right
      rw [abs_of_pos ht, div_self ht.ne', mul_one]
      rfl
  let κ : ↥{t : ℝ | Circle.exp (α t) ≠ 1} ≃ₜ
      ↥({1}ᶜ : Set Circle) × ↥({-(η / 2), η / 2} : Set ℝ) :=
    { toFun := fun t => (⟨Circle.exp (α t), t.2⟩, ⟨η / 2 * ((t : ℝ) / |(t : ℝ)|), hlev t⟩)
      invFun := fun q => ⟨back q, fun h1 => q.1.2 ((hback q).2.2.1.symm.trans h1)⟩
      left_inv := fun t => Subtype.ext (by
        obtain ⟨ht, ht0⟩ := hmem t t.2
        have ha := (A ⟨Circle.exp (α t), t.2⟩).2
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hA ⟨Circle.exp (α t), t.2⟩)
        replace hm := hm.trans (congrArg (· + (m : ℝ) * (2 * π)) (hin ht))
        show η / 2 * ((t : ℝ) / |(t : ℝ)|) +
          ((A ⟨Circle.exp (α t), t.2⟩ : ℝ) / (2 * π) - 1 / 2) * η = t
        have hw : ((A ⟨Circle.exp (α t), t.2⟩ : ℝ)) / (2 * π) = ((t : ℝ) + η) / η + m := by
          rw [hm]; field_simp
        have hw0 : 0 < ((t : ℝ) + η) / η + m := hw ▸ div_pos ha.1 (by positivity)
        have hw1 : ((t : ℝ) + η) / η + m < 1 :=
          hw ▸ (div_lt_one (by positivity)).2 ha.2
        rw [hw]
        rcases lt_or_gt_of_ne ht0 with hn | hn
        · have h1 : (0 : ℝ) < ((t : ℝ) + η) / η := div_pos (by linarith [ht.1]) hη
          have h2 : ((t : ℝ) + η) / η < 1 := by rw [div_lt_one hη]; linarith
          have h3 : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
          have h4 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
          rw [abs_of_neg hn, div_neg, div_self hn.ne, show m = 0 by omega]
          push_cast
          field_simp
          ring
        · have h1 : (1 : ℝ) < ((t : ℝ) + η) / η := by rw [one_lt_div hη]; linarith
          have h2 : ((t : ℝ) + η) / η < 2 := by rw [div_lt_iff₀ hη]; linarith [ht.2]
          have h3 : m < (0 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 0)
          have h4 : (-2 : ℤ) < m := by exact_mod_cast (by linarith : (-2 : ℝ) < m)
          rw [abs_of_pos hn, div_self hn.ne', show m = -1 by omega]
          push_cast
          field_simp
          ring)
      right_inv := fun q => Prod.ext (Subtype.ext (hback q).2.2.1) (Subtype.ext (hback q).2.2.2)
      continuous_toFun := (((Circle.exp.continuous.comp hαc).comp continuous_subtype_val).subtype_mk
        _).prodMk ((continuous_const.mul (continuous_subtype_val.div
          continuous_subtype_val.abs fun t => abs_ne_zero.2 (hmem t t.2).2)).subtype_mk hlev)
      continuous_invFun := ((continuous_subtype_val.comp continuous_snd).add
        ((((continuous_subtype_val.comp (A.continuous.comp continuous_fst)).div_const _).sub
          continuous_const).mul continuous_const)).subtype_mk fun q =>
            show Circle.exp (α (back q)) ≠ 1 from fun h1 => q.1.2 ((hback q).2.2.1.symm.trans h1) }
  refine ⟨α, hαc, hlo, hhi, fun t ht => (hmem t ht).1, κ, fun t => rfl, fun t => ?_⟩
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have h1 : Circle.exp (α t) ≠ 1 := by rw [ht]; exact Circle.exp_pi_ne_one
    have := (κ ⟨t, h1⟩).2.2
    rw [← show back (κ ⟨t, h1⟩) = t from congrArg Subtype.val (κ.symm_apply_apply ⟨t, h1⟩)]
    show _ + ((A (κ ⟨t, h1⟩).1 : ℝ) / (2 * π) - 1 / 2) * η ∈ _
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hA (κ ⟨t, h1⟩).1).trans ht)
    have ha := (A (κ ⟨t, h1⟩).1).2
    rw [hm] at ha
    have h3 : m < (1 : ℤ) := by exact_mod_cast (by nlinarith [ha.2] : (m : ℝ) < 1)
    have h4 : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith [ha.1] : (-1 : ℝ) < m)
    rw [hm, show m = 0 by omega,
      show (π + ((0 : ℤ) : ℝ) * (2 * π)) / (2 * π) - 1 / 2 = 0 by push_cast; field_simp; ring,
      zero_mul, add_zero]
    exact this
  · rcases ht with rfl | rfl
    · rw [hin ⟨by linarith, by linarith⟩]
      congr 1
      field_simp
      ring
    · rw [hin ⟨by linarith, by linarith⟩,
        show 2 * π * ((η / 2 + η) / η) = 2 * π + π by field_simp; ring,
        Circle.exp_add, Circle.exp_two_pi, one_mul]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {G : M → ℝ}

/-- About the zero level of a regular height the manifold is a product over an interval. -/
theorem IsRegularHeight.exists_levelProduct (h : IsRegularHeight G) :
    ∃ (η : ℝ) (Φ : ↥(G ⁻¹' Ioo (-η) η) ≃ₜ ↥(Ioo (-η) η) × ↥(G ⁻¹' {0})),
      0 < η ∧ ∀ x, ((Φ x).1 : ℝ) = G x := by
  let g : M → Circle := fun x => Circle.exp (arctan (G x))
  have ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun x => arctan (G x) :=
    Real.contDiff_arctan.contMDiff.comp h.contMDiff
  have hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ) := Circle.contMDiff_exp_comp ha
  have hinj : InjOn (fun t : ℝ => Circle.exp (arctan t)) univ := fun a _ b _ hab => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hab
    have h1 := Real.arctan_mem_Ioo a
    have h2 := Real.arctan_mem_Ioo b
    have hm0 : m = 0 := by
      have hlt : |(m : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2, hm]
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    subst hm0
    exact Real.arctan_injective (by simpa using hm)
  have hzero : g ⁻¹' {1} = G ⁻¹' {0} := by
    ext x
    refine ⟨fun hx => hinj (mem_univ _) (mem_univ _) ?_, fun hx => ?_⟩
    · show Circle.exp (arctan (G x)) = Circle.exp (arctan 0)
      rw [Real.arctan_zero, Circle.exp_zero]
      exact hx
    · show Circle.exp (arctan (G x)) = 1
      rw [show G x = 0 from hx, Real.arctan_zero, Circle.exp_zero]
  obtain ⟨U, e, hU, h1, he⟩ := Circle.exists_homeomorph_prod_of_regular hg 1 fun x hx => by
    have hx0 : G x = 0 := hzero.subset hx
    obtain ⟨v, hv, hd⟩ := h.regular x hx0
    refine ⟨v, fun hb => hv hb, ?_⟩
    rw [Circle.angularSpeed_exp_comp (ha.of_le (by simp)) x v]
    have hd' : HasDerivAt arctan (1 / (1 + G x ^ 2)) (G x) := Real.hasDerivAt_arctan _
    show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (arctan ∘ G) x v) ≠ 0
    rw [((hasMFDerivAt_iff_hasFDerivAt.2 hd'.hasFDerivAt).comp x
      ((h.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v) • (1 / (1 + G x ^ 2)) ≠ (0 : ℝ)
    rw [hx0, smul_eq_mul]
    show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G x v) * (1 / (1 + (0 : ℝ) ^ 2)) ≠ 0
    rw [zero_pow two_ne_zero, add_zero, div_one, mul_one]
    exact hd
  let u : ℝ → Circle := fun t => Circle.exp (arctan t)
  have hu : Continuous u := Circle.exp.continuous.comp Real.continuous_arctan
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hu) 0
    (by show Circle.exp (arctan 0) ∈ U; rwa [Real.arctan_zero, Circle.exp_zero])
  have hmem : ∀ t ∈ Ioo (-η) η, u t ∈ U := fun t ht => hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ht)
  let fwd : ↥(G ⁻¹' Ioo (-η) η) → ↥(g ⁻¹' U) := fun x => ⟨x.1, hmem _ x.2⟩
  have hfwd : Continuous fwd := continuous_subtype_val.subtype_mk _
  let back : ↥(Ioo (-η) η) × ↥(G ⁻¹' {0}) → ↥(g ⁻¹' U) := fun q =>
    e.symm (⟨u q.1, hmem _ q.1.2⟩, ⟨q.2, hzero.symm.subset q.2.2⟩)
  have hbackG : ∀ q, G (back q) = q.1 := fun q => hinj (mem_univ _) (mem_univ _) (by
    show g (back q : M) = u q.1
    rw [← he, e.apply_symm_apply])
  have hback : Continuous back := e.symm.continuous.comp
    ((((hu.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _)).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  refine ⟨η,
    { toFun := fun x => (⟨G x, x.2⟩, ⟨(e (fwd x)).2, hzero.subset (e (fwd x)).2.2⟩)
      invFun := fun q => ⟨back q, by
        show G (back q) ∈ Ioo (-η) η
        rw [hbackG]
        exact q.1.2⟩
      left_inv := fun x => Subtype.ext ?_
      right_inv := fun q => ?_
      continuous_toFun := ((h.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp hfwd))).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp hback).subtype_mk fun q =>
        (show G (back q) ∈ Ioo (-η) η by rw [hbackG]; exact q.1.2) }, hη, fun x => rfl⟩
  · show ((e.symm (⟨u (G x), _⟩, ⟨((e (fwd x)).2 : M), _⟩) : ↥(g ⁻¹' U)) : M) = x
    rw [show ((⟨u (G x), hmem _ x.2⟩, ⟨((e (fwd x)).2 : M), (e (fwd x)).2.2⟩) :
      ↥U × ↥(g ⁻¹' {1})) = e (fwd x) from Prod.ext (Subtype.ext (he (fwd x)).symm) rfl,
      e.symm_apply_apply]
  · refine Prod.ext (Subtype.ext (hbackG q)) (Subtype.ext ?_)
    show ((e (fwd ⟨back q, _⟩)).2 : M) = q.2
    rw [show fwd ⟨back q, _⟩ = back q from rfl, e.apply_symm_apply]

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [T2Space M] in
/-- Over a set of levels inside a product neighbourhood the manifold is the product of that set
with the zero level. -/
theorem exists_levelHomeomorph {η : ℝ}
    (Φ : ↥(G ⁻¹' Ioo (-η) η) ≃ₜ ↥(Ioo (-η) η) × ↥(G ⁻¹' {0}))
    (hΦ : ∀ x, ((Φ x).1 : ℝ) = G x) {T : Set ℝ} (hT : T ⊆ Ioo (-η) η) (hG : Continuous G) :
    ∃ e : ↥(G ⁻¹' T) ≃ₜ ↥T × ↥(G ⁻¹' {0}), ∀ x, ((e x).1 : ℝ) = G x := by
  have hback : ∀ q : ↥T × ↥(G ⁻¹' {0}), G (Φ.symm (⟨q.1, hT q.1.2⟩, q.2) : M) = q.1 := fun q => by
    rw [← hΦ, Φ.apply_symm_apply]
  exact ⟨{ toFun := fun x => (⟨G x, x.2⟩, (Φ ⟨x, hT x.2⟩).2)
           invFun := fun q => ⟨(Φ.symm (⟨q.1, hT q.1.2⟩, q.2) : M), by
            show G _ ∈ T
            rw [hback]
            exact q.1.2⟩
           left_inv := fun x => Subtype.ext (by
            show ((Φ.symm (⟨G x, _⟩, (Φ ⟨x, hT x.2⟩).2)) : M) = x
            rw [show ((⟨G x, hT x.2⟩, (Φ ⟨x, hT x.2⟩).2) : ↥(Ioo (-η) η) × ↥(G ⁻¹' {0})) =
              Φ ⟨x, hT x.2⟩ from Prod.ext (Subtype.ext (hΦ ⟨x, hT x.2⟩).symm) rfl,
              Φ.symm_apply_apply])
           right_inv := fun q => Prod.ext (Subtype.ext (hback q)) (by
            show (Φ ⟨(Φ.symm (⟨q.1, _⟩, q.2) : M), _⟩).2 = q.2
            exact congrArg Prod.snd (Φ.apply_symm_apply _))
           continuous_toFun := ((hG.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_snd.comp (Φ.continuous.comp (continuous_subtype_val.subtype_mk _)))
           continuous_invFun := (continuous_subtype_val.comp (Φ.symm.continuous.comp
            (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
              continuous_snd))).subtype_mk fun q =>
                show G (Φ.symm (⟨q.1, hT q.1.2⟩, q.2) : M) ∈ T from (hback q).symm ▸ q.1.2 },
    fun _ => rfl⟩

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- Two copies of the zero level of a sided height represent the class of `R(γ)`. -/
theorem IsSidedHeight.exists_isHomologousToR (h : IsSidedHeight γ G) {c : ℕ}
    (hc : Surface.HasChiMinus ↥(G ⁻¹' {0}) c) :
    ∃ S : Set M, γ.IsHomologousToR S ∧ Surface.HasChiMinus ↥S (2 * c) := by
  classical
  obtain ⟨η₀, Φ₀, hη₀, hΦ₀⟩ := h.toIsRegularHeight.exists_levelProduct
  have hGc := h.contMDiff.continuous
  -- a width inside the product that stays off `R(γ)`
  obtain ⟨η, hη, hle, hR⟩ : ∃ η, 0 < η ∧ η ≤ η₀ ∧ ∀ x ∈ γ.surfaceR, η ≤ |G x| := by
    rcases γ.surfaceR.eq_empty_or_nonempty with hR | hR
    · exact ⟨η₀, hη₀, le_rfl, fun x hx => by rw [hR] at hx; exact hx.elim⟩
    obtain ⟨x₀, hx₀, hmin⟩ := (γ.isClosed_rPlus.union γ.isClosed_rMinus).isCompact.exists_isMinOn
      hR hGc.abs.continuousOn
    have h0 : 0 < |G x₀| := abs_pos.2 fun h0 => by
      rcases hx₀ with hx₀ | hx₀
      · exact (h.pos_of_mem _ hx₀).ne' h0
      · exact (h.neg_of_mem _ hx₀).ne h0
    exact ⟨min η₀ |G x₀|, lt_min hη₀ h0, min_le_left _ _,
      fun x hx => (min_le_right _ _).trans (hmin hx)⟩
  obtain ⟨α, hαc, hαlo, hαhi, hα, κ, hκ⟩ := exists_doublingAngle hη
  have hT : ∀ t : ↥{t : ℝ | Circle.exp (α t) ≠ 1}, (t : ℝ) ∈ Ioo (-η₀) η₀ := fun t =>
    ⟨by linarith [(hα t t.2).1], by linarith [(hα t t.2).2]⟩
  have hL : ({-(η / 2), η / 2} : Set ℝ) ⊆ Ioo (-η₀) η₀ := by
    rintro t (rfl | rfl) <;> constructor <;> linarith
  obtain ⟨e₁, he₁⟩ := exists_levelHomeomorph Φ₀ hΦ₀ (fun t ht => hT ⟨t, ht⟩) hGc
  obtain ⟨e₂, -⟩ := exists_levelHomeomorph Φ₀ hΦ₀ hL hGc
  let f : C(M, Circle) := ⟨fun x => Circle.exp (α (G x)), Circle.exp.continuous.comp (hαc.comp hGc)⟩
  let S : Set M := f ⁻¹' {Circle.exp π}
  have hS : S = G ⁻¹' {-(η / 2), η / 2} := by
    ext x
    exact hκ.2 (G x)
  let eS : S ≃ₜ ↥({-(η / 2), η / 2} : Set ℝ) × ↥(G ⁻¹' {0}) := (Homeomorph.setCongr hS).trans e₂
  let prodU : ↥(f ⁻¹' {1}ᶜ) ≃ₜ ↥({1}ᶜ : Set Circle) × ↥S :=
    e₁.trans ((κ.prodCongr (Homeomorph.refl _)).trans
      ((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr eS.symm)))
  refine ⟨S, ⟨f, Circle.exp π, {1}ᶜ, prodU, fun x hx => ?_, Circle.exp_pi_ne_one,
    isOpen_compl_singleton, Circle.exp_pi_ne_one, rfl, fun x => ?_, fun cp θ' hθ' => ?_⟩, ?_⟩
  · by_contra hx'
    have hin := hα (G x) hx'
    exact absurd (hR x hx) (not_le.2 (abs_lt.2 ⟨hin.1, hin.2⟩))
  · show (((κ (e₁ x).1).1 : Circle)) = f x
    rw [hκ.1]
    exact congrArg (fun t => Circle.exp (α t)) (he₁ x)
  · have hlift : ∀ t, θ' t = α (G (cp t)) + (θ' 0 - α (G (cp 0))) := fun t => by
      refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq θ'.continuous
        (((hαc.comp hGc).comp cp.continuous).add continuous_const) (funext fun s => ?_) 0
          (by simp)) t
      have h0 : Circle.exp (θ' 0 - α (G (cp 0))) = 1 := by
        rw [Circle.exp_sub, hθ']
        exact div_self' _
      show Circle.exp (θ' s) = Circle.exp (α (G (cp s)) + _)
      rw [Circle.exp_add, h0, mul_one, hθ']
      rfl
    refine ⟨fun heq => by rw [hlift 1, heq]; ring, fun ha hb => ?_⟩
    have hval : ∀ x ∈ γ.surfaceR, α (G x) = 4 * π * (if x ∈ γ.rPlus then 1 else 0) := fun x hx => by
      rcases hx with hx | hx
      · rw [if_pos hx, mul_one]
        refine hαhi _ ?_
        rw [← abs_of_pos (h.pos_of_mem x hx)]
        exact hR x (Or.inl hx)
      · rw [if_neg fun h' => γ.disjoint_rPlus_rMinus.ne_of_mem h' hx rfl, mul_zero]
        refine hαlo _ ?_
        have h' := hR x (Or.inr hx)
        rw [abs_of_neg (h.neg_of_mem x hx)] at h'
        linarith
    rw [hlift 1, hlift 0, hval _ hb, hval _ ha]
    ring
  · let b : Bool ≃ ↥({-(η / 2), η / 2} : Set ℝ) :=
      Equiv.ofBijective (fun t => if t then ⟨η / 2, Or.inr rfl⟩ else ⟨-(η / 2), Or.inl rfl⟩) ⟨by
        intro s t hst
        have h' := congrArg Subtype.val hst
        cases s <;> cases t <;> first
          | rfl
          | (simp only [Bool.false_eq_true, if_false, if_true] at h'; linarith), fun ⟨x, hx⟩ => by
        rcases hx with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩⟩
    exact hc.prod_bool.of_homeomorph (((Homeomorph.refl _).prodCongr
      { toEquiv := b
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }).trans
      ((Homeomorph.prodComm _ _).trans eS.symm))

end Sutured.NotTaut
